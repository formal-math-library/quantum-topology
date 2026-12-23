import Canon.Lemmas.FurtherNotions.SingularManifold.ConeProfile
import Canon.Lemmas.FurtherNotions.SingularManifold.CutOpenForm
import Canon.Lemmas.FurtherNotions.SingularManifold.Width

/-!
# A manifold with singularities is glued from its cut-open strata

The coordinates place the open strata of a compact manifold with singularities off the walls of its
cut-open strata.  Together they are a homeomorphism of the manifold with the space glued from the
cut-open strata, and the maps from its cones become the collars of the walls.

## Main results

* `ConeMaps.CollarSystem.IsBody.exists_homeomorph`: the homeomorphism.
* `ConeMaps.CollarSystem.IsBody.exists_isCutOpen`: a tuple with these strata and walls is the
  cut-open form of the manifold.
-/

open Bundle HigherBord Set Function Real Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}
  (B : C.IsBody r β) {j : Fin (k + 1)}

include B

/-- The coordinates less than `r` are all. -/
theorem IsBody.extendZero_coords (y : S.Stratum j) :
    extendZero r (C.coords β r j y) = C.profile β j y := by
  funext q
  unfold extendZero
  split_ifs with h
  · rfl
  · exact (B.profile_eq_zero_of_le (not_lt.1 h)).symm

/-- The coordinates are continuous. -/
theorem IsBody.continuous_profile : Continuous (C.profile β j) :=
  continuous_pi fun q => (B.contMDiff_profile q).continuous

/-- The coordinates determine the point. -/
theorem IsBody.injective_profile : Injective (C.profile β j) := fun _ _ h =>
  (B.isProfile j).injective (funext fun p : Fin r => congrFun h p)

/-- The tangent vectors of a stratum, with their values, are vectors of the cut-open stratum. -/
theorem IsBody.mem_graph (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)) :
    ((((C.profile β j w.1, (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      (extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ) (C.coords β r j) w.1 w.2), 0)),
        S.frame j w) : X.toStructuredShape.Graph j 0) ∈ C.graph β r j := by
  have h0 : ∀ i, 0 < C.coords β r j w.1 (place B.le j i) :=
    fun i => (B.isProfile j).pos_apply (C.isCollared j) i w.1
  rw [← B.graphOf_eq, ← B.extendZero_coords]
  exact ⟨w, _, ⟨fun i => Or.inl (abs_of_pos (h0 i)), fun _ _ => rfl⟩, fun i => (h0 i).le, rfl⟩

/-- The points of a cut-open stratum off its walls are those of the stratum. -/
theorem IsBody.exists_profile_eq {w : S.Stratum j}
    (h : ∀ i : Fin k, (j : ℕ) ≤ i → C.a / 2 < C.height i j w) :
    ∃ y : S.Stratum j, C.profile β j y = mapFirst (stretch C.a) (k - j) (C.profile β j w) := by
  classical
  have ha := C.pos
  let J : Finset (Deeper k j) := Finset.univ.filter fun i => C.height i j w < C.a
  have hJ : ∀ i, i ∈ J ↔ C.height i j w < C.a := fun i => by simp [J]
  obtain ⟨y, h1, h2⟩ := (B.isProfile j).exists_slide (C.isCollared j) J w
    (fun i => stretch C.a (C.height i j w)) fun i hi => by
      have h3 := h i.1 i.2
      have h4 := (hJ i).1 hi
      exact ⟨h4.le, lt_min (by linarith) (by linarith), (min_le_left _ _).trans h4.le⟩
  refine ⟨y, funext fun q => ?_⟩
  by_cases hq : q < k - j
  · obtain ⟨i, rfl⟩ : ∃ i : Deeper k j, q = radialCoord k i :=
      ⟨⟨⟨k - 1 - q, by omega⟩, by simp only; omega⟩, by unfold radialCoord; simp only; omega⟩
    rw [mapFirst, if_pos hq, B.profile_radial i.2 (y := w)]
    by_cases hi : i ∈ J
    · have h4 := (hJ i).1 hi
      rw [levelOff_of_le ha (by linarith)]
      exact h1 i hi
    · have h3 : C.a ≤ C.height i j w := not_lt.1 fun h => hi ((hJ i).2 h)
      rw [stretch_of_le ((le_levelOff_iff ha (by linarith)).2 h3), ← B.profile_radial i.2]
      refine h2 ⟨radialCoord k i, radialCoord_lt.trans_le B.le⟩ fun i' hi' e => hi ?_
      rwa [(B.isProfile j).injective_pos e]
  · rw [mapFirst, if_neg hq]
    by_cases hr : q < r
    · exact h2 ⟨q, hr⟩ fun i _ e => hq ((congrArg Fin.val e).trans_lt (radialCoord_lt_sub i.2))
    · rw [B.profile_eq_zero_of_le (not_lt.1 hr), B.profile_eq_zero_of_le (not_lt.1 hr)]

/-- Points of a stratum converge in it when their coordinates converge to those of a point off the
walls. -/
theorem IsBody.exists_le_nhds {U : Ultrafilter (S.Stratum j)} {z : ℕ → ℝ}
    (hU : Tendsto (C.profile β j) U (𝓝 z))
    (hz : ∀ i : Fin k, (j : ℕ) ≤ i → z (radialCoord k i) ≠ 0) :
    ∃ y, ↑U ≤ 𝓝 y ∧ C.profile β j y = z := by
  have ha := C.pos
  have hr : ∀ q, Tendsto (fun y => C.profile β j y q) U (𝓝 (z q)) := tendsto_pi_nhds.1 hU
  have hpos : ∀ i : Fin k, (j : ℕ) ≤ i → 0 < z (radialCoord k i) := fun i hi =>
    lt_of_le_of_ne (ge_of_tendsto' (hr _) fun y => by
      rw [B.profile_radial hi]
      exact (levelOff_pos ha (C.height_pos i j y)).le) (hz i hi).symm
  obtain ⟨δ, h0, hδa, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 2 * C.a ∧
      ∀ i : Fin k, (j : ℕ) ≤ i → δ < z (radialCoord k i) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : Fin k, (j : ℕ) ≤ i → δ < z (radialCoord k i) := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : (j : ℕ) ≤ i
      · filter_upwards [(eventually_lt_nhds (hpos i hi)).filter_mono nhdsWithin_le_nhds] with δ hδ _
        exact hδ
      · exact Eventually.of_forall fun _ h => absurd h hi
    obtain ⟨δ, h2, h3, h4⟩ := (h1.and ((eventually_mem_nhdsWithin).and
      ((eventually_lt_nhds (show 0 < 2 * C.a by linarith)).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨δ, h3, h4.le, h2⟩
  have hmem : {y : S.Stratum j | ∀ i : Fin k, (j : ℕ) ≤ i → δ ≤ C.height i j y} ∈ U := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : (j : ℕ) ≤ i
    · filter_upwards [(hr _).eventually (eventually_gt_nhds (hδ i hi))] with y hy _
      rw [B.profile_radial hi] at hy
      exact (le_levelOff_iff ha hδa).1 hy.le
    · exact Eventually.of_forall fun _ h => absurd h hi
  obtain ⟨y, _, hy⟩ := (C.isCompact_le j δ h0).ultrafilter_le_nhds U (le_principal_iff.2 hmem)
  exact ⟨y, hy, tendsto_nhds_unique ((B.continuous_profile.tendsto y).mono_left hy) hU⟩

/-- A compact manifold with singularities is homeomorphic to the space glued from its cut-open
strata, by its coordinates. -/
theorem IsBody.exists_homeomorph [CompactSpace M] [T2Space M] (hS : S.IsSingularManifold)
    {P : Fin (k + 1) → Set (TotalInf n 0)} {A : Set ((Fin n → ℝ) × ExtSimplex 0)}
    (h : ConeSpace.IsConfiguration P A) (hP : ∀ j, P j = (fun z => z.1.1) '' C.graph β r j) :
    ∃ φ : M ≃ₜ ConeSpace.Space h k, ∀ (j : Fin (k + 1)) (y : S.Stratum j), (φ y.1).idx = j ∧
      (φ y.1).point = (C.profile β j y, (fun _ => 1 / 2, ExtSimplex.vertex 0)) := by
  classical
  have ha := C.pos
  let t₀ : (Fin n → ℝ) × ExtSimplex 0 := (fun _ => 1 / 2, ExtSimplex.vertex 0)
  have hmem : ∀ (j : Fin (k + 1)) (y : S.Stratum j), (C.profile β j y, t₀) ∈ P j := fun j y => by
    rw [hP]
    exact ⟨_, B.mem_graph ⟨y, 0⟩, rfl⟩
  let f : M → ConeSpace.Space h k := fun x => ⟨S.codim x, Nat.le_of_lt_succ (S.codim x).isLt,
    (C.profile β _ ⟨x, rfl⟩, t₀), hmem _ _, fun i hi _ => by
      show C.profile β _ _ (radialCoord k i) ≠ 0
      rw [B.profile_radial hi]
      exact (levelOff_pos ha (C.height_pos _ _ _)).ne'⟩
  have hf : ∀ (j : Fin (k + 1)) (y : S.Stratum j), (f y.1).idx = j ∧
      (f y.1).point = (C.profile β j y, t₀) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨rfl, rfl⟩
  have hglue : ∀ (j : Fin (k + 1)) (y : S.Stratum j), f y.1 = ConeSpace.glue h
      ⟨⟨j, Nat.le_of_lt_succ j.isLt⟩, (C.profile β j y, t₀), hmem j y⟩ := by
    rintro _ ⟨x, rfl⟩
    exact (ConeSpace.glue_repr h (f x)).symm
  have hinj : Injective f := fun x x' e => by
    have e1 : S.codim x = S.codim x' := congrArg ConeSpace.Space.idx e
    have e2 := ((hf _ ⟨x, e1⟩).2.symm.trans (congrArg ConeSpace.Space.point e)).trans
      (hf _ ⟨x', rfl⟩).2
    exact congrArg Subtype.val (B.injective_profile (congrArg Prod.fst e2))
  have hsurj : Surjective f := fun a => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (hP a.idx).subset a.mem
    obtain ⟨y, hy⟩ := B.exists_profile_eq (w := w.1) fun i hi => by
      refine lt_of_le_of_ne (hw i hi) fun e' => a.offWalls i hi i.isLt ?_
      rw [← e]
      show (C.cut β r a.idx w).1 (radialCoord k i) = 0
      rw [B.cut_fst_radialCoord hi, ← e', levelOff_of_le ha (by linarith), stretch]
      exact (min_eq_right (by linarith)).trans (by ring)
    refine ⟨y.1, ConeSpace.space_ext h (hf _ y).1 ((hf _ y).2.trans ?_)⟩
    rw [hy]
    exact e
  have hcont : Continuous f := by
    refine continuous_iff_ultrafilter.2 fun x₀ U hU => ?_
    obtain ⟨j, hj⟩ : ∃ j, {x | S.codim x = j} ∈ U := by
      obtain ⟨j, hj⟩ := (U.map S.codim).eq_pure_of_finite
      exact ⟨j, (hj ▸ Ultrafilter.mem_pure.2 rfl : {j} ∈ U.map S.codim)⟩
    rw [← Subtype.range_coe_subtype] at hj
    obtain ⟨V, rfl⟩ : ∃ V : Ultrafilter (S.Stratum j), V.map Subtype.val = U :=
      ⟨U.comap Subtype.val_injective hj, Ultrafilter.coe_injective (map_comap_of_mem hj)⟩
    have hx₀ : ∀ x : M, Tendsto (Subtype.val : S.Stratum j → M) V (𝓝 x) → x = x₀ := fun x hx =>
      tendsto_nhds_unique hx hU
    obtain ⟨y₀⟩ : Nonempty (S.Stratum j) := V.nonempty_of_mem univ_mem |>.to_type
    obtain ⟨⟨z, t⟩, ⟨hz, rfl : t = t₀⟩, hV⟩ := (h.compact j {t₀} (singleton_subset_iff.2
      (h.subset_box j _ (hmem j y₀))) isCompact_singleton).ultrafilter_le_nhds
        (V.map fun y => (C.profile β j y, t₀))
        (tendsto_principal.2 (Eventually.of_forall fun y => ⟨hmem j y, rfl⟩))
    have hVz : Tendsto (C.profile β j) V (𝓝 z) := (continuous_fst.tendsto _).comp hV
    have hlim : Tendsto (fun y : S.Stratum j => f y.1) V
        (𝓝 (ConeSpace.glue h ⟨⟨j, Nat.le_of_lt_succ j.isLt⟩, (z, t₀), hz⟩)) :=
      ((((ConeSpace.continuous_iff h).1 continuous_id _).tendsto _).comp
        ((tendsto_subtype_rng (f := fun y => (⟨(C.profile β j y, t₀), hmem j y⟩ : P j))
          (x := ⟨(z, t₀), hz⟩)).2 hV)).congr fun y => (hglue j y).symm
    suffices e : ConeSpace.glue h ⟨⟨j, Nat.le_of_lt_succ j.isLt⟩, (z, t₀), hz⟩ = f x₀ from
      e ▸ tendsto_map'_iff.2 hlim
    by_cases hne : ∃ i : Fin k, (j : ℕ) ≤ i ∧ z (radialCoord k i) = 0
    · obtain ⟨i, ⟨hi, h0⟩, hmax⟩ : ∃ i : Fin k, ((j : ℕ) ≤ i ∧ z (radialCoord k i) = 0) ∧
          ∀ i' : Fin k, i < i' → z (radialCoord k i') ≠ 0 := by
        obtain ⟨i, hi⟩ := (Set.toFinite {i : Fin k | (j : ℕ) ≤ i ∧
          z (radialCoord k i) = 0}).exists_maximal hne
        exact ⟨i, hi.1, fun i' hi' h0 => hi.not_gt ⟨hi.1.1.trans hi'.le, h0⟩ hi'⟩
      have hq : ∀ q, Tendsto (fun y => C.profile β j y q) V (𝓝 (z q)) := tendsto_pi_nhds.1 hVz
      have hlt : ∀ᶠ y in V, C.height i j y < C.a := by
        have h1 := hq (radialCoord k i)
        rw [h0] at h1
        filter_upwards [h1.eventually (eventually_lt_nhds ha)] with y hy
        rw [B.profile_radial hi] at hy
        exact (levelOff_lt_iff ha (by linarith)).1 hy
      have hheight : Tendsto (C.height i j) V (𝓝 0) := by
        refine (h0 ▸ hq (radialCoord k i)).congr' ?_
        filter_upwards [hlt] with y hy
        rw [B.profile_radial hi, levelOff_of_le ha (by linarith)]
      obtain ⟨y₁, hy₁⟩ := hlt.exists
      have hne₁ : Nonempty (S.linkPoints i (linkIdx hi)) :=
        ⟨(C.exists_cone i j hi y₁ (by linarith)).choose⟩
      choose! x hx ex using C.exists_cone i j hi
      have hi' : Nonempty (S.Stratum i.succ) := ⟨(x y₁).1.2⟩
      have hfoot : ∀ᶠ y in V, C.foot i j hi' y = (x y).1.2 := by
        filter_upwards [hlt] with y hy
        have hy4 : C.height i j y < 4 * C.a := by linarith
        exact (C.apply_cone i j hi hi' _ (hx y hy4) _ (C.height_pos i j y) hy4 y (ex y hy4)).2.1
      have hr : ∀ i' : Fin k, (i : ℕ) + 1 ≤ i' →
          (stratumCoords k ((i : ℕ) + 1)).indicator z (radialCoord k i') = z (radialCoord k i') :=
        fun i' hi' => indicator_of_mem
          ((ConeSpace.radialCoord_mem_stratumCoords_iff i' _).2 hi') _
      obtain ⟨s₀, hs₀, es₀⟩ := B.exists_le_nhds (U := V.map (C.foot i j hi'))
        (z := (stratumCoords k ((i : ℕ) + 1)).indicator z) (by
          refine tendsto_map'_iff.2 (tendsto_pi_nhds.2 fun q => ?_)
          by_cases h2 : q ∈ stratumCoords k ((i : ℕ) + 1)
          · rw [indicator_of_mem h2]
            refine (hq q).congr' ?_
            filter_upwards [hlt] with y hy
            exact B.profile_foot hi hi' hy.le h2
          · rw [indicator_of_notMem h2]
            exact tendsto_const_nhds.congr fun y => (B.profile_eq_zero h2).symm) fun i' h2 => by
          rw [hr i' h2]
          exact hmax i' (Fin.lt_def.2 h2)
      obtain ⟨b, hb, hb'⟩ := hS.exists_tendsto_cone (U := V) (i := i)
        (p := fun y => (C.height i j y, GluedSpace.mk (linkIdx hi) (x y))) (s := s₀) (r := 0)
        (by
          filter_upwards [hlt] with y hy
          exact ⟨(C.height_pos i j y).le, (hy.trans (by linarith)).trans (C.lt_width _)⟩)
        (Tendsto.congr' hfoot hs₀) hheight (S.width_pos _)
      rw [hS.cone_zero, hb] at hb'
      rw [← hx₀ s₀.1 (hb'.congr' (by
        filter_upwards [hlt] with y hy
        exact (ex y (by linarith)).symm)), hglue]
      refine (ConeSpace.glue_step h (c := k) ⟨⟨j, Nat.le_of_lt_succ j.isLt⟩, (z, t₀), hz⟩ i hi
        i.isLt h0).symm.trans (congrArg (ConeSpace.glue h) (Sigma.ext rfl (heq_of_eq
          (Subtype.ext (Prod.ext es₀.symm rfl)))))
    · obtain ⟨y, hy, rfl⟩ := B.exists_le_nhds hVz fun i hi h0 => hne ⟨i, hi, h0⟩
      rw [← hx₀ y.1 ((continuous_subtype_val.tendsto y).mono_left hy), hglue]
  have := ConeSpace.t2Space h (c := k)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), hf⟩

/-- **The cut-open form of a compact manifold with singularities.**  A vertex tuple with the
cut-open strata of the manifold and their walls is its cut-open form. -/
theorem IsBody.exists_isCutOpen [CompactSpace M] [T2Space M] (hS : S.IsSingularManifold)
    (p : X.toStructuredShape.Tuple 1 (fun _ => 1) 0) (hG : ∀ j, p.strata j 0 = C.graph β r j)
    (hW : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), p.walls i j 0 =
      C.wallGraph β r (j := linkCodim j) (Nat.lt_succ_iff.1 j.isLt)) :
    ∃ φ : M ≃ₜ GluedSpace (p.pointSets 0), S.IsCutOpen p 0 φ := by
  have ha := C.pos
  obtain ⟨φ, hφ⟩ := B.exists_homeomorph hS (p.isConfiguration_pointSets 0) fun j => by
    rw [← hG]
    rfl
  have hg : S.toStratifiedFrames.IsGluedFrom p 0 φ := by
    refine ⟨fun x => (hφ _ ⟨x, rfl⟩).1.symm, fun j s => ?_⟩
    refine ⟨_, (hG j).symm.subset (B.mem_graph ⟨s, 0⟩), ?_, rfl⟩
    rw [(hφ j s).2]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show extendZero r (mfderiv _ _ _ _ 0) = 0
    rw [map_zero]
    exact funext fun q => dite_eq_right_iff.2 fun _ => rfl
  obtain ⟨w, _, hw0, hw, _⟩ := p.exists_width 0
  have ht : ∀ x, (φ x).point.2 = (fun _ => 1 / 2, ExtSimplex.vertex 0) := fun x =>
    congrArg Prod.snd (hφ _ ⟨x, rfl⟩).2
  refine ⟨_, hg.isCutOpen (fun j => ⟨r, fun y => (C.coords β r j y, fun _ => 1 / 2),
    (B.isProfile j).smooth.prodMk_space contMDiff_const, fun x => ⟨?_, fun v => ?_⟩⟩) hw
    (δ := fun x => min C.a (w (φ x).point.2)) (by simpa only [ht] using continuous_const)
    (fun x => lt_min ha (hw0 _ (ConeSpace.time_mem _ (φ x)))) (fun x => min_le_right _ _)
    fun i z t h0 hlt => ?_⟩
  · rw [(hφ j x).2, B.extendZero_coords]
  · have h1 := HasMFDerivAt.comp (f := C.coords β r j)
      (g := fun z => (z, fun _ : Fin n => (1 / 2 : ℝ))) x
      (((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)).hasMFDerivAt)
      ((B.isProfile j).smooth.mdifferentiable (by simp) x).hasMFDerivAt
    rw [show mfderiv _ _ (fun y => (C.coords β r j y, fun _ : Fin n => (1 / 2 : ℝ))) x = _ from
      h1.mfderiv, B.extendZero_coords, hG]
    exact B.mem_graph ⟨x, v⟩
  · obtain ⟨j, x, hx, rfl⟩ := S.exists_mem_openLinkPoints i z
    rcases h0.eq_or_lt with rfl | h0
    · rw [ConeSpace.cone_zero, hg.openWallPoint_linksHomeo, hS.cone_zero]
    · obtain ⟨hm, hc⟩ := hg.cone_toWall (hw i) x h0.le (hlt.trans_le (min_le_right _ _))
      have hj : (linkCodim j : ℕ) ≤ i := Nat.lt_succ_iff.1 j.isLt
      let y : S.Stratum (linkCodim j) := ⟨_, hS.codim_cone i j x t hx h0
        ((hlt.trans_le (min_le_left _ _)).trans ((by linarith : C.a < 4 * C.a).trans
          (C.lt_width _)))⟩
      obtain ⟨v, q, v', -, -, ⟨⟨hq, hv'⟩, -⟩, e⟩ := (hW i j).subset
        (StructuredSingularityDatum.mem_walls_wallMap (hg.mem_pullback i x))
      obtain rfl : (x.1.1, 0) = q := congrArg (fun g : WallGraph n 0 => g.1.2) e
      have e1 := congrArg (fun g : WallGraph n 0 => g.1.1.1.1) e
      have e2 := congrArg (fun g : WallGraph n 0 => update g.2.1 (radialCoord k i) t) e
      have e3 := B.profile_cone hS hj hx (v := v.1)
        ((congrArg Prod.fst (hφ _ x.1.2).2).symm.trans e1) hq hv' h0
        (hlt.trans_le (min_le_left _ _)) (y := y) rfl
      rw [hg.linksHomeo_mk, hc]
      have h2 : ∀ (b : ConeSpace.Space (p.isConfiguration_pointSets 0) k) j' (_ : b.idx = j') z
          (_ : b.point = z) hz, b = ConeSpace.glue _ ⟨⟨j', Nat.le_of_lt_succ j'.isLt⟩, z, hz⟩ := by
        rintro b _ rfl _ rfl _
        exact (ConeSpace.glue_repr _ b).symm
      refine h2 _ _ (hφ _ y).1 _ ((hφ _ y).2.trans ?_) _
      exact Prod.ext (e3.trans e2.symm) (ht x.1.2).symm

end ConeMaps.CollarSystem

end CobordismSingularities
