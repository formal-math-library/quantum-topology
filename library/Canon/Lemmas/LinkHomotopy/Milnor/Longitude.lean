/-
Longitudes of smooth string links in the complement of the other strands.
-/
import Canon.Lemmas.LinkHomotopy.Milnor.LastValue
import Canon.Lemmas.LinkHomotopy.Parallel.Parallels
import Canon.Lemmas.LinkHomotopy.Monotone

/-!
# Longitudes in the complement of the other strands

In the complement of the other strands a parallel slides back onto its strand, so the longitude
of every parallel becomes the strand closed along the arc and the wall.  Hence a word congruent
to a longitude in the complement of the link is congruent to this loop in the larger space.

## Main definitions and results

* `LinkHomotopy.Config.ofSmooth`: the configuration of a smooth string link.
* `LinkHomotopy.Config.IsLongitudeWord`: a bottom loop congruent to the closed strand.
* `LinkHomotopy.isLongitudeWord_of_isParallel`.
-/

open Set Filter Metric
open scoped Topology unitInterval
open DiscStringLink (cylinder complement IsSmoothStringLink puncturedDisc IsArcSystem)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {b : ℂ} {a : Fin n → C(I, ℂ)} {L : Fin n → ℝ → ℂ × ℝ}

/-- An arc of a system, as a path. -/
def Plane.arcPath (ha : IsArcSystem p b a) (j : Fin n) : Path b (p j) :=
  ⟨a j, (ha.2.1 j).1, (ha.2.1 j).2⟩

/-- An arc passes through no end point but its own. -/
theorem Plane.arcPath_ne (ha : IsArcSystem p b a) {i j : Fin n} (h : i ≠ j) (t : I) :
    Plane.arcPath ha j t ≠ p i :=
  fun e => h (ha.2.2.2.2.2 j i t e)

/-- The configuration of a smooth string link. -/
def Config.ofSmooth (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) : Config p where
  path i :=
    { toFun := fun s => L i s
      continuous_toFun := (hL.1 i).continuousOn.comp_continuous continuous_subtype_val fun s => s.2
      source' := (hL.2.2.1 i).1
      target' := (hL.2.2.1 i).2 }
  mem i s := by
    show L i s ∈ cylinder
    rcases eq_or_ne s 0 with rfl | h0
    · rw [show ((0 : I) : ℝ) = 0 from rfl, (hL.2.2.1 i).1]
      exact ⟨mem_closedBall_zero_iff.2 (hp i).le, left_mem_Icc.2 zero_le_one⟩
    rcases eq_or_ne s 1 with rfl | h1
    · rw [show ((1 : I) : ℝ) = 1 from rfl, (hL.2.2.1 i).2]
      exact ⟨mem_closedBall_zero_iff.2 (hp i).le, right_mem_Icc.2 zero_le_one⟩
    exact innerCylinder_subset (hL.2.2.2.1 i s
      ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩)
  height_mem i s h0 h1 := (hL.2.2.2.1 i s
    ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩).2
  path_ne i j hij s t e := hij (hL.2.2.2.2 i j s s.2 t t.2 e).1

/-- The strands of a smooth string link stay off the wall. -/
theorem Config.norm_ofSmooth_lt (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) (i : Fin n)
    (s : I) : ‖((Config.ofSmooth hL hp).path i s).1‖ < 1 := by
  rcases eq_or_ne s 0 with rfl | h0
  · rw [Path.source]; exact hp i
  rcases eq_or_ne s 1 with rfl | h1
  · rw [Path.target]; exact hp i
  exact mem_ball_zero_iff.1 (hL.2.2.2.1 i s
    ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩).1

/-- In the complement of the strands other than the `k`-th, and modulo the `N`-th term of the lower
central series, the `k`-th strand closed along `γ` and the wall is the bottom loop `δ`. -/
def Config.IsLongitudeWord (c : Config p) (k : Fin n) (γ : Path b (p k)) (δ : Path b b) (N : ℕ) :
    Prop :=
  ∃ (T : Set (ℂ × ℝ)) (x : T) (l ω : Path x x), T ⊆ cylinder \ c.others k ∧
    (∀ t, (l t : ℂ × ℝ) = c.longitudeLoop k γ t) ∧ (∀ t, (ω t : ℂ × ℝ) = levelPath 0 δ t) ∧
    (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
      (⊤ : Subgroup (FundamentalGroup T x)ᵐᵒᵖ).lowerCentralSeries N

/-- A longitude word modulo a term is one modulo the earlier terms. -/
theorem Config.IsLongitudeWord.anti {c : Config p} {k : Fin n} {γ : Path b (p k)}
    {δ : Path b b} {M N : ℕ} (h : c.IsLongitudeWord k γ δ N) (hMN : M ≤ N) :
    c.IsLongitudeWord k γ δ M :=
  let ⟨T, x, l, ω, hT, hl, hω, hmem⟩ := h
  ⟨T, x, l, ω, hT, hl, hω, Subgroup.lowerCentralSeries_antitone _ hMN hmem⟩

/-- Longitude words stay longitude words when strands are renumbered or deleted. -/
theorem Config.IsLongitudeWord.restrict {c : Config p} {k : Fin n} {γ : Path b (p k)}
    {δ : Path b b} {N m : ℕ} (h : c.IsLongitudeWord k γ δ N) {f : Fin m → Fin n}
    (hf : Function.Injective f) {k' : Fin m} (hk : f k' = k) {γ' : Path b (p (f k'))}
    (hγ : ∀ t, γ' t = γ t) : (c.restrict f hf).IsLongitudeWord k' γ' δ N := by
  subst hk
  obtain ⟨T, x, l, ω, hT, hl, hω, hmem⟩ := h
  refine ⟨T, x, l, ω, fun w hw => ⟨(hT hw).1, fun hw' => ?_⟩, fun t => ?_, hω, hmem⟩
  · obtain ⟨i, hi, s, hs⟩ := Config.mem_others.1 hw'
    exact (hT hw).2 (Config.mem_others.2 ⟨f i, hf.ne hi, s, hs⟩)
  · rw [hl, show γ' = γ from Path.ext (funext hγ)]
    rfl

/-- **A word congruent to a longitude is a longitude word in the complement of the other
strands.** -/
theorem isLongitudeWord_of_isParallel (hL : IsSmoothStringLink p L) (ha : IsArcSystem p b a)
    (hp : ∀ i, ‖p i‖ < 1) (hb : ‖b‖ = 1) {j : Fin n} {τ : I} {K : C(I × I, ℂ × ℝ)}
    (hK : IsParallel L a j τ K) {x : complement L} {l ω : Path x x}
    (hl : ∀ t : I, (l t : ℂ × ℝ) =
      if (t : ℝ) ≤ 1 / 4 then (a j (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then (a j (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else (b, 4 * (1 - t)))
    {δ : Path b b} (hω : ∀ t, (ω t : ℂ × ℝ) = levelPath 0 δ t) {N : ℕ}
    (hmem : (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
      (⊤ : Subgroup (FundamentalGroup (complement L) x)ᵐᵒᵖ).lowerCentralSeries N) :
    (Config.ofSmooth hL hp).IsLongitudeWord j (Plane.arcPath ha j) δ N := by
  set c := Config.ofSmooth hL hp
  set T := cylinder \ c.others j
  have hsub : complement L ⊆ T := fun w hw => ⟨hw.1, fun h => by
    obtain ⟨i, -, s, rfl⟩ := Config.mem_others.1 h
    exact hw.2 (mem_iUnion.2 ⟨i, s, s.2, rfl⟩)⟩
  have hface : ∀ (z : ℂ) (h : ℝ), h = 0 ∨ h = 1 → ‖z‖ ≤ 1 → (∀ i, i ≠ j → z ≠ p i) →
      (z, h) ∈ T := by
    refine fun z h hh hz hne => ⟨⟨mem_closedBall_zero_iff.2 hz,
      by rcases hh with rfl | rfl <;> norm_num⟩,
      fun hmem => ?_⟩
    obtain ⟨i, hi, s, hs⟩ := Config.mem_others.1 hmem
    rcases c.eq_zero_or_one_of_height i (t := s) (by rw [hs]; rcases hh with rfl | rfl <;> simp)
      with rfl | rfl
    · exact hne i hi (congrArg Prod.fst ((Path.source _).symm.trans hs)).symm
    · exact hne i hi (congrArg Prod.fst ((Path.target _).symm.trans hs)).symm
  have hwall : ∀ h ∈ Icc (0 : ℝ) 1, (b, h) ∈ T := fun h hh =>
    ⟨⟨mem_closedBall_zero_iff.2 hb.le, hh⟩, fun hmem => by
      obtain ⟨i, -, s, hs⟩ := Config.mem_others.1 hmem
      have := Config.norm_ofSmooth_lt hL hp i s
      rw [show (c.path i s).1 = b from congrArg Prod.fst hs] at this
      linarith⟩
  have harc : ∀ t, ‖a j t‖ ≤ 1 := fun t => by
    rcases eq_or_ne t 0 with rfl | h
    · rw [(ha.2.1 j).1]; exact hb.le
    · exact (ha.2.2.2.1 j t h).le
  choose v hv hv0 hv1 using hK.ends
  have hvc : Continuous v := by
    refine continuous_induced_rng.2 ?_
    exact (by fun_prop : Continuous fun u : I => 1 - (u : ℝ) * (1 - τ)).congr fun u => (hv u).symm
  -- the family of longitudes, from the parallel back to the strand
  let A : ∀ u : I, Path ((b, 0) : ℂ × ℝ) (K (u, 0)) := fun u =>
    { toFun := fun t => (a j (projIcc 0 1 zero_le_one (t * v u)), 0)
      continuous_toFun := by fun_prop
      source' := by simp [(ha.2.1 j).1]
      target' := by simp [hv0 u] }
  let B : ∀ u : I, Path (K (u, 0)) (K (u, 1)) := fun u =>
    { toFun := fun s => K (u, s)
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  let C : ∀ u : I, Path (K (u, 1)) ((b, 1) : ℂ × ℝ) := fun u =>
    { toFun := fun t => (a j (projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * v u)), 1)
      continuous_toFun := by fun_prop
      source' := by simp [hv1 u]
      target' := by simp [(ha.2.1 j).1] }
  let D : Path ((b, 1) : ℂ × ℝ) (b, 0) := Path.segment ((b, 1) : ℂ × ℝ) (b, 0)
  let F : I → Path ((b, 0) : ℂ × ℝ) (b, 0) := fun u => ((A u).trans (B u)).trans ((C u).trans D)
  have hvr : Continuous fun w : I × I => (v w.1 : ℝ) :=
    continuous_subtype_val.comp (hvc.comp continuous_fst)
  have hAc : Continuous fun w : I × I => A w.1 w.2 :=
    ((a j).continuous.comp (continuous_projIcc.comp
      ((continuous_subtype_val.comp continuous_snd).mul hvr))).prodMk continuous_const
  have hBc : Continuous fun w : I × I => B w.1 w.2 := K.continuous
  have hCc : Continuous fun w : I × I => C w.1 w.2 :=
    ((a j).continuous.comp (continuous_projIcc.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul hvr))).prodMk
        continuous_const
  have hDc : Continuous fun w : I × I => (fun _ : I => D) w.1 w.2 :=
    D.continuous.comp continuous_snd
  have hAB : Continuous fun w : I × I => (A w.1).trans (B w.1) w.2 :=
    Path.trans_continuous_family A hAc B hBc
  have hCD : Continuous fun w : I × I => (C w.1).trans D w.2 :=
    Path.trans_continuous_family C hCc (fun _ => D) hDc
  have hF : Continuous fun w : I × I => F w.1 w.2 :=
    Path.trans_continuous_family (fun u => (A u).trans (B u)) hAB (fun u => (C u).trans D) hCD
  have hD : ∀ t : I, D t = (b, 1 - (t : ℝ)) := fun t => Prod.ext
    (by simp only [D, Path.segment_apply, AffineMap.lineMap_apply_module]
        exact Convex.combo_self (by ring) _)
    (by simp [D, Path.segment_apply, AffineMap.lineMap_apply_module])
  have hFT : ∀ u t, F u t ∈ T := by
    intro u
    refine Path.trans_mem (Path.trans_mem (fun t => ?_) (fun t => ?_))
      (Path.trans_mem (fun t => ?_) (fun t => ?_))
    · exact hface _ _ (Or.inl rfl) (harc _) fun i hi e => hi (ha.2.2.2.2.2 j i _ e)
    · rcases eq_or_ne u 0 with rfl | hu
      · refine ⟨?_, fun h => ?_⟩
        · rw [show B 0 t = c.path j t from hK.start t]
          exact c.mem j t
        · obtain ⟨i, hi, s, hs⟩ := Config.mem_others.1 h
          exact c.path_ne i j hi s t (hs.trans (hK.start t))
      · exact hsub (hK.mem u t hu)
    · exact hface _ _ (Or.inr rfl) (harc _) fun i hi e => hi (ha.2.2.2.2.2 j i _ e)
    · rw [hD]
      exact hwall _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hv_one : v 1 = τ := Subtype.ext (by simpa using hv 1)
  have hv_zero : v 0 = 1 := Subtype.ext (by simpa using hv 0)
  have hA : ∀ u t, A u t = (a j (projIcc 0 1 zero_le_one (t * v u)), 0) := fun _ _ => rfl
  have hB : ∀ u t, B u t = K (u, t) := fun _ _ => rfl
  have hC : ∀ u t, C u t = (a j (projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * v u)), 1) :=
    fun _ _ => rfl
  have hF1 : ∀ t : I, F 1 t = (l t : ℂ × ℝ) := fun t => by
    rw [hl]
    simp only [F, Path.trans_apply]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h]
      by_cases h' : 2 * (t : ℝ) ≤ 1 / 2
      · rw [dif_pos h', if_pos (by linarith), hA, hv_one]
        exact congrArg (fun x => (a j (projIcc 0 1 zero_le_one x), (0 : ℝ)))
          (show 2 * (2 * (t : ℝ)) * τ = 4 * t * τ by ring)
      · rw [dif_neg h', if_neg (by linarith), if_pos h, hB]
        refine congrArg (fun x => K ((1 : I), x)) (Subtype.ext ?_)
        rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
        exact (show 2 * (2 * (t : ℝ)) - 1 = 4 * t - 1 by ring)
    · rw [dif_neg h, if_neg (by linarith), if_neg h]
      by_cases h' : 2 * (t : ℝ) - 1 ≤ 1 / 2
      · rw [dif_pos h', if_pos (by linarith), hC, hv_one]
        exact congrArg (fun x => (a j (projIcc 0 1 zero_le_one x), (1 : ℝ)))
          (show (1 - 2 * (2 * (t : ℝ) - 1)) * τ = (3 - 4 * t) * τ by ring)
      · rw [dif_neg h', if_neg (by linarith), hD]
        exact Prod.ext rfl (show 1 - (2 * (2 * (t : ℝ) - 1) - 1) = 4 * (1 - t) by ring)
  have hA0 : ∀ t, A 0 t = levelPath 0 (Plane.arcPath ha j) t := fun t => by
    rw [hA, hv_zero, Icc.coe_one, mul_one, projIcc_val]
    rfl
  have hC0 : ∀ t, C 0 t = levelPath 1 (Plane.arcPath ha j).symm t := fun t => by
    rw [hC, hv_zero, Icc.coe_one, mul_one, ← unitInterval.coe_symm_eq, projIcc_val]
    rfl
  have hF0 : ∀ t : I, F 0 t = c.longitudeLoop j (Plane.arcPath ha j) t := fun t => by
    simp only [F, Config.longitudeLoop, Path.trans_apply]
    split_ifs
    · exact hA0 _
    · exact hK.start _
    · exact hC0 _
    · rfl
  let g : C(complement L, T) := ⟨fun w => ⟨w, hsub w.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hx : (g x : ℂ × ℝ) = (b, 0) := by
    show (x : ℂ × ℝ) = _
    rw [← congrArg Subtype.val ω.source, hω, levelPath_apply, δ.source]
  let l₀ : Path (g x) (g x) :=
    { toFun := fun t => ⟨F 0 t, hFT 0 t⟩
      continuous_toFun := ((F 0).continuous).subtype_mk _
      source' := Subtype.ext (((F 0).source).trans hx.symm)
      target' := Subtype.ext (((F 0).target).trans hx.symm) }
  have hhom : (l.map g.continuous).Homotopic l₀ := ⟨
    { toFun := fun w => ⟨F (unitInterval.symm w.1) w.2, hFT _ _⟩
      continuous_toFun := (hF.comp (by fun_prop :
        Continuous fun w : I × I => (unitInterval.symm w.1, w.2))).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simpa [g] using hF1 t)
      map_one_left := fun t => Subtype.ext (by simp [l₀])
      prop' := fun u t ht => by
        refine Subtype.ext ?_
        rcases ht with rfl | rfl
        · show F _ 0 = _
          rw [(F _).source]
          exact hx.symm.trans (congrArg Subtype.val (l.map g.continuous).source).symm
        · show F _ 1 = _
          rw [(F _).target]
          exact hx.symm.trans (congrArg Subtype.val (l.map g.continuous).target).symm }⟩
  refine ⟨T, g x, l₀, ω.map g.continuous, subset_rfl, hF0, fun t => hω t, ?_⟩
  have h := Subgroup.mem_map_of_mem (FundamentalGroup.map g x).op hmem
  rw [Subgroup.map_lowerCentralSeries] at h
  have h' := Subgroup.lowerCentralSeries_mono N (le_top : Subgroup.map _ _ ≤ ⊤) h
  simp only [map_mul, map_inv] at h'
  rwa [show (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l₀))) =
      (FundamentalGroup.map g x).op
        (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) from
    congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 hhom)).symm]

end LinkHomotopy

end
