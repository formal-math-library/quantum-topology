import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkFolds
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Sections

/-!
# Charts of a fold in which the points over a wall are a product

A link map that is a fibre bundle over a wall is a fold, and near a point of the wall the points
over it are the product of the wall with a fibre.  The charts of the fold may be chosen in such a
way that their heights over the wall are those of the fibre.

## Main results

* `HigherFusion.WalledFamily.IsLinkMap.exists_flat_charts`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledFamily

/-- The difference between a function of `ℝ³` and its values on a vertical line is smooth, and at a
point of the line its derivative in the direction of the height vanishes. -/
theorem contDiffAt_vertical_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : (Fin 3 → ℝ) → ℝ} {a : Fin 3 → ℝ} (hT : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ T y) (v : V) :
    (∀ᶠ y in 𝓝 (a, v),
      ContDiffAt ℝ ∞ (fun y : (Fin 3 → ℝ) × V => T ![a 0, a 1, y.1 2] - T y.1) y) ∧
        fderiv ℝ (fun y : (Fin 3 → ℝ) × V => T ![a 0, a 1, y.1 2] - T y.1) (a, v)
          (Pi.single 2 1, 0) = 0 := by
  have hA : ContDiff ℝ ∞ fun y : (Fin 3 → ℝ) × V => ![a 0, a 1, y.1 2] := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> dsimp <;> fun_prop
  have ha : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  have hs : ∀ᶠ y in 𝓝 (a, v),
      ContDiffAt ℝ ∞ (fun y : (Fin 3 → ℝ) × V => T ![a 0, a 1, y.1 2] - T y.1) y := by
    filter_upwards [(continuous_fst.tendsto (a, v)).eventually hT,
      (hA.continuous.tendsto' (a, v) a ha).eventually hT] with y h1 h2
    exact (ContDiffAt.comp y (g := T) h2 hA.contDiffAt).sub
      (ContDiffAt.comp y (g := T) h1 contDiffAt_fst)
  refine ⟨hs, fderiv_single_eq_zero (hs.self_of_nhds.differentiableAt (by simp)) fun t => ?_⟩
  have h1 : ![a 0, a 1, t] = Function.update a 2 t := by
    funext i
    fin_cases i <;> simp
  simp only [Function.update_self, ha, h1, sub_self]

variable {Q : ParameterSpace} {W W' : WalledFamily Q} {q : Q.Point} {m' : Set ℝ × Set ℝ}
  {φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ' : (Fin 3 → ℝ) × Q.Vec → Fin W'.dim → ℝ}
  {f : Q.Points W.dim → Fin W'.dim → ℝ} {b : Fin W'.dim → ℝ}

/-- **Charts at the points over a point of a wall.**  In them a link map that is a fibre bundle over
the wall keeps the first two coordinates, and the side of the wall on which the image of a point
lies depends only on the side on which the point lies.  The map `τ` moves the points over the wall
to the fibre over the given point, and it keeps the heights. -/
theorem IsLinkMap.exists_flat_charts [FiniteDimensional ℝ Q.Vec] (hf : W.IsLinkMap W' id {q} f)
    (hW : W.IsManifold {q}) (hW' : W'.IsManifold {q}) (hfs : Q.IsSmoothOn f W.space)
    (hc : ((W.withFrame 0).fibres f).IsFibreBundle {z | (z.1, z.2) ∈ W'.wall ∧ z.2 ∈ ({q} : Set _)})
    (hb : (b, q) ∈ W'.wall) (h' : (W'.withFrame 0).IsChartAt {q} (b, q) m' φ' κ') :
    ∃ τ : Q.Points W.dim → Fin W.dim → ℝ,
      (∀ᶠ c in 𝓝[W'.wall] (b, q), ∀ y ∈ W.space, ∀ y' ∈ W.space, (f y, y.2) = c →
        (f y', y'.2) = c → τ y = τ y' → y = y') ∧
      ∀ x, (x, q) ∈ W.space → f (x, q) = b → ∃ m φ κ, ∃ e : SignType → SignType,
        (W.withFrame 0).IsChartAt {q} (x, q) m φ κ ∧ φ (x, Q.vec q) 2 = 0 ∧
          ∀ᶠ z in 𝓝[W.space] (x, q), φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧
            φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1 ∧
              SignType.sign (φ' (Q.toVec (f z, z.2)) 2) = e (SignType.sign (φ (Q.toVec z) 2)) ∧
                ((f z, z.2) ∈ W'.wall → κ (![φ' (b, Q.vec q) 0, φ' (b, Q.vec q) 1,
                  φ (Q.toVec z) 2], Q.vec q) = τ z) := by
  have hbase : ∀ z ∈ W.space, z.2 = q := fun z hz => hW.mem_base hz
  have hS : {z : ((ParameterSpace.cube W'.dim).prod Q).Point |
      (z.1, z.2) ∈ W'.wall ∧ z.2 ∈ ({q} : Set _)} = W'.wall :=
    Set.ext fun z => and_iff_left_of_imp fun h => hW'.mem_base (hW'.subset h)
  obtain ⟨O, hO, hOS, τ, σ, hτs, hτ, hσ⟩ :=
    FramedFamily.IsFibreBundle.exists_sections (S := W'.wall) (hS ▸ hc) hfs hb
  refine ⟨τ, ?_, fun x hx hxb => ?_⟩
  · filter_upwards [hO] with c hcO y hy y' hy' hyc hyc' h
    obtain ⟨-, -, h1⟩ := hτ y hy (hyc ▸ hcO)
    obtain ⟨-, -, h2⟩ := hτ y' hy' (hyc' ▸ hcO)
    rw [← h1, ← h2, hyc, hyc', h]
  subst hxb
  obtain ⟨m, φ, κ, e, h, h0, hφ⟩ := hf.exists_fold_chart hW hW' hfs hx hb h' hc
  let R : Set (Q.Points W.dim) := {y ∈ W.space | (f y, y.2) ∈ O}
  have hw : (x, q) ∈ R := ⟨hx, mem_of_mem_nhdsWithin hb hO⟩
  obtain ⟨g, hg, hτg⟩ := hτs _ hw
  have hfw : Tendsto (fun z => (f z, z.2)) (𝓝[W.space] (x, q)) (𝓝 (f (x, q), q)) :=
    (hfs.continuousOn _ hx).tendsto.prodMk_nhds continuous_snd.continuousWithinAt
  have hwR : ∀ᶠ z in 𝓝[W.space] (x, q), (f z, z.2) ∈ W'.wall → z ∈ R := by
    filter_upwards [hfw.eventually (mem_nhdsWithin_iff_eventually.1 hO), self_mem_nhdsWithin]
      with z h1 hz h2
    exact ⟨hz, h1 h2⟩
  have hτw : ∀ y ∈ R, f y = f (x, q) → τ y = y.1 := fun y hy hyb => by
    obtain ⟨h1, h2, -⟩ := hσ y hy.1 (Prod.ext hyb (hbase y hy.1))
    have h3 := (h2 _ hw.2).2.2.1
    rwa [h1] at h3
  have hgx : g (x, Q.vec q) = x := (hτg.self_of_nhdsWithin hw).symm.trans (hτw _ hw rfl)
  let a₀ : Fin 3 → ℝ := φ (x, Q.vec q)
  -- the points with given coordinates
  let k : (Fin 3 → ℝ) → Q.Points W.dim := fun a => (κ (a, Q.vec q), q)
  have hv : Tendsto (fun a : Fin 3 → ℝ => (a, Q.vec q)) (𝓝 (a₀))
      (𝓝 (a₀, Q.vec q)) := (Continuous.prodMk_left (Q.vec q)).tendsto _
  have hk : Tendsto k (𝓝 (a₀)) (𝓝 (x, q)) := by
    have h1 := (tendsto_chart h hx).comp hv
    refine h1.congr fun a => ?_
    exact Prod.ext rfl (Q.retract_vec q)
  have hkφ : ∀ᶠ a in 𝓝 (a₀), φ (Q.toVec (k a)) = a ∧ (k a ∈ W.space ↔ a 2 ∈ m.1) := by
    filter_upwards [hv.eventually h.left_inv, hk.eventually h.mem_space] with a h1 h2
    refine ⟨h1, h2.trans ((and_iff_right rfl).trans ?_)⟩
    have h3 : φ (Q.toVec (k a)) = a := h1
    rw [h3]
    exact and_iff_left rfl
  -- the height in the fibre over the point of the wall
  let T : (Fin 3 → ℝ) → ℝ := fun a => φ (g (κ (a, Q.vec q), Q.vec q), Q.vec q) 2
  have hT : ∀ᶠ a in 𝓝 (a₀), ContDiffAt ℝ ∞ T a := by
    have h1 : Tendsto (fun a => Q.toVec (k a)) (𝓝 (a₀)) (𝓝 (Q.toVec (x, q))) :=
      (Q.continuous_toVec.tendsto _).comp hk
    have h2 : Tendsto (fun a => (g (Q.toVec (k a)), Q.vec q)) (𝓝 (a₀))
        (𝓝 (Q.toVec (x, q))) := by
      have h3 := hg.self_of_nhds.continuousAt.tendsto.comp h1
      rw [show g (Q.toVec (x, q)) = x from hgx] at h3
      exact h3.prodMk_nhds tendsto_const_nhds
    filter_upwards [hv.eventually h.contDiffAt_symm, h1.eventually hg, h2.eventually h.contDiffAt]
      with a h3 h4 h5
    have h6 : ContDiffAt ℝ ∞ (fun a => κ (a, Q.vec q)) a :=
      ContDiffAt.comp a (g := κ) h3 (contDiffAt_id.prodMk contDiffAt_const)
    have h7 : ContDiffAt ℝ ∞ (fun a => g (κ (a, Q.vec q), Q.vec q)) a :=
      ContDiffAt.comp a (g := g) h4 (h6.prodMk contDiffAt_const)
    exact contDiffAt_pi.1 (ContDiffAt.comp a (g := φ) h5 (h7.prodMk contDiffAt_const)) 2
  let A : (Fin 3 → ℝ) → Fin 3 → ℝ := fun a => ![a₀ 0, a₀ 1, a 2]
  have hAx : A a₀ = a₀ := by
    funext i
    fin_cases i <;> rfl
  have hA : Tendsto A (𝓝 a₀) (𝓝 a₀) := by
    refine Continuous.tendsto' (continuous_pi fun i => ?_) _ _ hAx
    fin_cases i
    exacts [continuous_const, continuous_const, continuous_apply 2]
  let s : (Fin 3 → ℝ) × Q.Vec → ℝ := fun y => T (A y.1) - T y.1
  obtain ⟨hs, hs2⟩ : (∀ᶠ y in 𝓝 (a₀, Q.vec q), ContDiffAt ℝ ∞ s y) ∧
    fderiv ℝ s (a₀, Q.vec q) (Pi.single 2 1, 0) = 0 := contDiffAt_vertical_sub hT (Q.vec q)
  -- over the wall the new height is that of the point of the fibre
  have hR : 𝓝[R] (x, q) ≤ 𝓝[W.space] (x, q) := nhdsWithin_mono _ fun z hz => hz.1
  have hφc : Tendsto (fun z => φ (Q.toVec z)) (𝓝 (x, q)) (𝓝 a₀) :=
    h.contDiffAt.self_of_nhds.continuousAt.tendsto.comp (Q.continuous_toVec.tendsto (x, q))
  have hwall : ∀ᶠ z in 𝓝[W.space] (x, q),
      (f z, z.2) ∈ W'.wall ↔ φ' (Q.toVec (f z, z.2)) 2 = 0 := by
    filter_upwards [hfw.eventually (eventually_mem_wall_iff h' hb), self_mem_nhdsWithin]
      with z h1 hz
    exact h1 (hf.mapsTo z hz (hbase z hz))
  have hAk : Tendsto (fun z => k (A (φ (Q.toVec z)))) (𝓝[W.space] (x, q)) (𝓝[W.space] (x, q)) := by
    have h1 : Tendsto (fun z => A (φ (Q.toVec z))) (𝓝 (x, q)) (𝓝 a₀) := hA.comp hφc
    refine tendsto_nhdsWithin_iff.2 ⟨(hk.comp h1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (h1.eventually hkφ), nhdsWithin_le_nhds h.mem_space,
      self_mem_nhdsWithin] with z h2 h3 hz
    exact h2.2.2 (h3.1 hz).2.1
  have hTA : ∀ᶠ z in 𝓝[R] (x, q), T (A (φ (Q.toVec z))) = φ (Q.toVec z) 2 := by
    have h1 : Tendsto (fun z => A (φ (Q.toVec z))) (𝓝 (x, q)) (𝓝 a₀) := hA.comp hφc
    filter_upwards [hR (nhdsWithin_le_nhds (h1.eventually hkφ)), hR hφ, hR (hAk.eventually hφ),
      hR hwall, hR ((hfw.comp hAk).eventually h'.mem_space), hR (hAk self_mem_nhdsWithin),
      hR (hAk.eventually (nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 hτg))),
      self_mem_nhdsWithin] with z ⟨h2, _⟩ h3 h4 h5 h6 h7 h8 hz
    have h9 := hφ.self_of_nhdsWithin hx
    have h10 : φ' (Q.toVec (f (k (A (φ (Q.toVec z)))), q)) = φ' (Q.toVec (f (x, q), q)) := by
      funext i
      fin_cases i
      · exact h4.1.symm.trans ((congrFun h2 0).trans h9.1)
      · exact h4.2.1.symm.trans ((congrFun h2 1).trans h9.2.1)
      · have h11 := h4.2.2
        rw [h2] at h11
        have h12 : SignType.sign (φ' (Q.toVec (f z, z.2)) 2) = 0 :=
          sign_eq_zero_iff.2 (h5.1 (hOS hz.2))
        exact (sign_eq_zero_iff.1 (h11.trans (h3.2.2.symm.trans h12))).trans
          ((hwall.self_of_nhdsWithin hx).1 hb).symm
    have h11 : f (k (A (φ (Q.toVec z)))) = f (x, q) := by
      have h12 := (h6.1 (hf.mapsTo _ h7 rfl)).2.2
      have h13 := (h'.mem_space.self_of_nhds.1 (hf.mapsTo _ hx rfl)).2.2
      exact h12.symm.trans ((congrArg (fun a => κ' (a, Q.vec q)) h10).trans h13)
    have h12 : k (A (φ (Q.toVec z))) ∈ R := ⟨h7, (congrArg (fun c => (c, q) ∈ O) h11).mpr hw.2⟩
    have h13 := (h8 h12).symm.trans (hτw _ h12 h11)
    exact (congrArg (fun y => φ (y, Q.vec q) 2) h13).trans (congrFun h2 2)
  have hsτ : ∀ᶠ z in 𝓝[R] (x, q),
      φ (Q.toVec z) 2 - s (φ (Q.toVec z), Q.vec z.2) = φ (τ z, Q.vec q) 2 := by
    filter_upwards [hTA, hτg, hR (nhdsWithin_le_nhds h.mem_space), self_mem_nhdsWithin]
      with z h1 h2 h3 hz
    have h4 : T (φ (Q.toVec z)) = φ (τ z, Q.vec q) 2 := by
      have h5 := (h3.1 hz.1).2.2
      rw [hbase z hz.1] at h5
      change φ (g (κ (φ (Q.toVec z), Q.vec q), Q.vec q), Q.vec q) 2 = _
      rw [h5, h2, ParameterSpace.toVec, hbase z hz.1]
    change φ (Q.toVec z) 2 - (T (A (φ (Q.toVec z))) - T (φ (Q.toVec z))) = _
    rw [h1, h4, sub_sub_cancel]
  have hτR : Tendsto (fun z => (τ z, q)) (𝓝[R] (x, q)) (𝓝[R] (x, q)) := by
    have h1 := (hτs.continuousOn _ hw).tendsto
    rw [hτw _ hw rfl] at h1
    refine tendsto_nhdsWithin_iff.2 ⟨h1.prodMk_nhds tendsto_const_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨h2, h3, -⟩ := hτ z hz.1 hz.2
    exact ⟨h2, (congrArg (fun c => (c, q) ∈ O) h3).mpr hw.2⟩
  have he : ∀ᶠ z in 𝓝[R] (x, q), e (SignType.sign (φ (Q.toVec z) 2)) = 0 := by
    filter_upwards [hR hφ, hR hwall, self_mem_nhdsWithin] with z h1 h2 hz
    exact h1.2.2.symm.trans (sign_eq_zero_iff.2 (h2.1 (hOS hz.2)))
  have he0 : e 0 = 0 := by
    have h1 := he.self_of_nhdsWithin hw
    rwa [h0, sign_zero] at h1
  have key : (x, q) ∈ W.wall ∨ ¬(e 1 = 0 ∧ e (-1) = 0) →
      ∀ᶠ z in 𝓝[R] (x, q), φ (Q.toVec z) 2 = 0 → φ (τ z, Q.vec q) 2 = 0 := by
    rintro (hxW | hne)
    · have hm0 : (0 : ℝ) ∈ m.2 := by
        have h1 := (h.mem_wall.self_of_nhds.1 hxW).2
        rwa [h0] at h1
      filter_upwards [hR (nhdsWithin_le_nhds h.mem_wall),
        hτR.eventually (hR (nhdsWithin_le_nhds h.mem_wall)), self_mem_nhdsWithin] with z h1 h2 hz h3
      obtain ⟨h4, h5, h6⟩ := hτ z hz.1 hz.2
      have h7 := ((hσ (τ z, q) h4 (Prod.ext h5 rfl)).2.1 _ hz.2).2.2.2
      have h8 : (τ z, q) ∈ W.wall := h7.1 (h6.symm ▸ h1.2 ⟨hz.1, by rwa [h3]⟩)
      exact subset_zero_of_mem_wallModels h.mem_wallModels (h2.1 h8).2
    · obtain ⟨hσx, hσO, g₂, hg₂, hσg⟩ := hσ (x, q) hx rfl
      have hz₁ : Tendsto (fun z => σ (x, q) (f z, z.2)) (𝓝[R] (x, q)) (𝓝[R] (x, q)) := by
        have h1 : Tendsto (fun z => (f z, z.2)) (𝓝[R] (x, q)) (𝓝[W'.wall] (f (x, q), q)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hfw.mono_left hR, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact hOS hz.2
        have h2 : Tendsto (σ (x, q)) (𝓝[W'.wall] (f (x, q), q)) (𝓝 (x, q)) := by
          have h3 := (hg₂.self_of_nhds.continuousAt.tendsto.comp
            (Q.continuous_toVec.tendsto _)).prodMk_nhds (continuous_snd.tendsto (f (x, q), q))
          have h4 := hσg.self_of_nhdsWithin hb
          rw [hσx] at h4
          have h5 := h3.mono_left (nhdsWithin_le_nhds (s := W'.wall))
          refine (h5.congr' (hσg.mono fun _ => Eq.symm)).trans (le_of_eq (congrArg 𝓝 h4.symm))
        refine tendsto_nhdsWithin_iff.2 ⟨h2.comp h1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨h3, h4, -⟩ := hσO _ hz.2
        exact ⟨h3, h4.symm ▸ hz.2⟩
      have hlt := eventually_lt_of_fderiv_pos (e := (Pi.single 2 1, 0))
        (((ContinuousLinearMap.proj 2).comp (.fst ℝ (Fin 3 → ℝ) Q.Vec)).hasStrictFDerivAt.sub
          (hs.self_of_nhds.hasStrictFDerivAt (by simp))) (by rw [sub_apply, hs2]; simp)
      have hφR : Tendsto (fun z => (φ (Q.toVec z), Q.vec z.2)) (𝓝[R] (x, q)) (𝓝 (a₀, Q.vec q)) :=
        h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [(hφR.prodMk_nhds (hφR.comp hz₁)).eventually hlt,
        ((hφR.comp hz₁).prodMk_nhds hφR).eventually hlt, hsτ, hz₁.eventually hsτ, hz₁.eventually he,
        hτR.eventually he, hR hφ, hz₁.eventually (hR hφ), self_mem_nhdsWithin]
        with z h1 h2 h3 h4 h5 h6 h7 h8 hz hz0
      obtain ⟨-, h9, h10, -⟩ := hσO _ hz.2
      rw [h10] at h4
      rw [h9] at h8
      have h11 : (φ (Q.toVec (σ (x, q) (f z, z.2))), Q.vec (σ (x, q) (f z, z.2)).2) =
          (φ (Q.toVec z), Q.vec z.2) +
            φ (Q.toVec (σ (x, q) (f z, z.2))) 2 • ((Pi.single 2 1, 0) : (Fin 3 → ℝ) × Q.Vec) := by
        refine Prod.ext (funext fun i => ?_) ?_
        · fin_cases i
          · simpa using h8.1.trans h7.1.symm
          · simpa using h8.2.1.trans h7.2.1.symm
          · simp [hz0]
        · simpa using congrArg (fun c => Q.vec c.2) h9
      have h12 : φ (Q.toVec (σ (x, q) (f z, z.2))) 2 -
          s (φ (Q.toVec (σ (x, q) (f z, z.2))), Q.vec (σ (x, q) (f z, z.2)).2) = 0 := h4.trans h0
      rcases lt_trichotomy (φ (Q.toVec (σ (x, q) (f z, z.2))) 2) 0 with ht | ht | ht
      · have h14 := h2 _ (neg_pos.2 ht) (by
          change (φ (Q.toVec z), Q.vec z.2) = (φ (Q.toVec (σ (x, q) (f z, z.2))), _) + _
          rw [h11, neg_smul, add_neg_cancel_right])
        have h15 : 0 < φ (τ z, Q.vec q) 2 := h12.symm.trans_lt (h14.trans_eq h3)
        rw [sign_neg ht] at h5
        rw [show φ (Q.toVec (τ z, q)) 2 = φ (τ z, Q.vec q) 2 from rfl, sign_pos h15] at h6
        exact (hne ⟨h6, h5⟩).elim
      · rw [ht, zero_smul, add_zero] at h11
        rw [h11, ht] at h12
        rw [← h3, hz0]
        exact h12
      · have h14 := h1 _ ht h11
        have h15 : φ (τ z, Q.vec q) 2 < 0 := h3.symm.trans_lt (h14.trans_eq h12)
        rw [sign_pos ht] at h5
        rw [show φ (Q.toVec (τ z, q)) 2 = φ (τ z, Q.vec q) 2 from rfl, sign_neg h15] at h6
        exact (hne ⟨h5, h6⟩).elim
  have hs0 : (m = (univ, ∅) ∧ ∀ a, e a = 0) ∨ ∀ᶠ y in 𝓝 (a₀, Q.vec q), y.1 2 = 0 → s y = 0 := by
    by_cases h1 : (x, q) ∈ W.wall ∨ ¬(e 1 = 0 ∧ e (-1) = 0)
    · have hm1 : (0 : ℝ) ∈ m.1 := by
        have h2 := (h.mem_space.self_of_nhds.1 hx).2.1
        rwa [h0] at h2
      have h2 : Tendsto (fun y : (Fin 3 → ℝ) × Q.Vec => k y.1) (𝓝 (a₀, Q.vec q)) (𝓝 (x, q)) :=
        hk.comp (continuous_fst.tendsto (a₀, Q.vec q))
      right
      filter_upwards [(continuous_fst.tendsto (a₀, Q.vec q)).eventually hkφ,
        h2.eventually (eventually_nhdsWithin_iff.1 hφ),
        h2.eventually (eventually_nhdsWithin_iff.1 hwall),
        h2.eventually (eventually_nhdsWithin_iff.1 hwR),
        h2.eventually (eventually_nhdsWithin_iff.1 hsτ),
        h2.eventually (eventually_nhdsWithin_iff.1 (key h1))] with y ⟨h3, h4⟩ h5 h6 h7 h8 h9 hy
      have h10 : k y.1 ∈ W.space := h4.2 (hy ▸ hm1)
      have h11 := (h5 h10).2.2
      rw [h3, hy, sign_zero, he0] at h11
      have h12 : k y.1 ∈ R := h7 h10 ((h6 h10).2 (sign_eq_zero_iff.1 h11))
      have h13 := h8 h12
      rw [h9 h12 (by rw [h3]; exact hy), h3, hy, zero_sub, neg_eq_zero] at h13
      exact h13
    · rw [not_or, not_not] at h1
      refine .inl ⟨?_, fun a => ?_⟩
      · have h2 : (0 : ℝ) ∉ m.2 := fun h2 =>
          h1.1 (h.mem_wall.self_of_nhds.2 ⟨hx, by rw [h0]; exact h2⟩)
        rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
        exacts [rfl, (h2 rfl).elim, (h2 rfl).elim, (h2 rfl).elim, (h2 rfl).elim]
      · cases a
        exacts [he0, h1.2.2, h1.2.1]
  obtain ⟨κ₁, h₁⟩ := exists_shear h hs hs2 (hs0.imp And.left fun h1 => ⟨h0, h1⟩)
  refine ⟨m, _, κ₁, e, h₁, ?_, ?_⟩
  · change a₀ 2 - (T (A a₀) - T a₀) = 0
    rw [hAx, sub_self, sub_zero]
    exact h0
  have h1 : ∀ᶠ z in 𝓝 (x, q), e (SignType.sign (φ (Q.toVec z) 2)) =
      e (SignType.sign (φ (Q.toVec z) 2 - s (φ (Q.toVec z), Q.vec z.2))) := by
    obtain ⟨-, h1⟩ | h1 := hs0
    · exact .of_forall fun z => (h1 _).trans (h1 _).symm
    · filter_upwards [h.continuousAt.eventually
        (eventually_sign_sub_eq hs.self_of_nhds hs2 h0 h1)] with z h2
      exact congrArg e h2.symm
  have h2 : ∀ᶠ z in 𝓝[R] (x, q), κ₁ (![φ' (f (x, q), Q.vec q) 0, φ' (f (x, q), Q.vec q) 1,
      φ (Q.toVec z) 2 - s (φ (Q.toVec z), Q.vec z.2)], Q.vec q) = τ z := by
    filter_upwards [hsτ, hτR.eventually hsτ, hτR.eventually (hR hφ),
      hτR.eventually (hR (nhdsWithin_le_nhds h₁.mem_space)), hτR.eventually self_mem_nhdsWithin,
      self_mem_nhdsWithin] with z h3 h4 h5 h6 h7 hz
    have h8 : f (τ z, q) = f (x, q) := (hτ z hz.1 hz.2).2.1
    rw [hτw _ h7 h8] at h4
    refine (congrArg (fun a => κ₁ (a, Q.vec q)) (funext fun i => ?_)).trans (h6.1 h7.1).2.2
    fin_cases i
    · exact (h5.1.trans (congrArg (fun c => φ' (c, Q.vec q) 0) h8)).symm
    · exact (h5.2.1.trans (congrArg (fun c => φ' (c, Q.vec q) 1) h8)).symm
    · exact h3.trans h4.symm
  filter_upwards [hφ, nhdsWithin_le_nhds h1, hwR,
    nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 h2)] with z h3 h4 h5 h6
  exact ⟨h3.1, h3.2.1, h3.2.2.trans h4, fun h7 => h6 (h5 h7)⟩

end HigherFusion.WalledFamily
