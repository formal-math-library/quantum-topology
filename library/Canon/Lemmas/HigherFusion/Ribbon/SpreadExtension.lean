/-
Extension of spread tubes from closed sets of parameters.
-/
import Canon.Lemmas.HigherFusion.Ribbon.SpreadTube
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of spread tubes

A pair of normal coordinates of a family of curves, whose logarithm of a radius is given over a
closed set of parameters, is a spread tube after shrinking its set and lowering the logarithm
away from that set of parameters.

The strand region is relatively compact in the first two directions, and the curves cross the
horizontal planes over the two end intervals of the last direction.  So the logarithm is lowered
by a function of the height and the parameter that is constant in the height between the end
intervals: over these intervals only horizontal vectors are used, and between them it does not
change along the slices.

## Main definitions

* `HigherFusion.endHeight`: zero between the end intervals, tending to infinity at the ends.

## Main results

* `HigherFusion.exists_isSpreadTube_extension`: the extension.
-/

open scoped ContDiff Manifold
open Set Filter Topology HigherBord

noncomputable section

namespace HigherFusion

variable {J : Cell}

/-- Between the end intervals of a direction, outside the intervals. -/
theorem gap_of_not_inSlab (i : Fin 3) {x : SpacePoint J.dim} (hx : x ∈ boxFamily J.I)
    (h : ¬ J.InSlab i x) :
    (J.I i).b 0 x.2 < x.1 i ∧ x.1 i < (J.I i).a (Fin.last _) x.2 :=
  ⟨lt_of_not_ge fun hle => h ⟨0, (hx i).1.le, hle⟩,
    lt_of_not_ge fun hle => h ⟨Fin.last _, hle, (hx i).2.le⟩⟩

/-- Surjectivity of a linear map between finite-dimensional spaces persists nearby. -/
theorem eventually_surjective {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : X → E →L[ℝ] F} {x₀ : X} (hA : ContinuousAt A x₀) (h : Function.Surjective (A x₀)) :
    ∀ᶠ x in 𝓝 x₀, Function.Surjective (A x) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨R, hR⟩ := (A x₀).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h)
  let R' : F →L[ℝ] E := LinearMap.toContinuousLinearMap R
  have hc : ContinuousAt (fun x => (A x).comp R') x₀ := hA.clm_comp continuousAt_const
  have h1 : IsUnit ((A x₀).comp R') := by
    have : (A x₀).comp R' = 1 := ContinuousLinearMap.ext fun w => LinearMap.congr_fun hR w
    rw [this]
    exact isUnit_one
  filter_upwards [hc.preimage_mem_nhds (Units.isOpen.mem_nhds h1)] with x hx w
  obtain ⟨u, hu⟩ : IsUnit ((A x).comp R') := hx
  refine ⟨R' (u.inv w), ?_⟩
  have := DFunLike.congr_fun u.val_inv w
  rw [hu] at this
  exact this

/-- Zero between the two end intervals of the last direction, and tending to infinity towards
the ends of the box. -/
def endHeight (J : Cell) (x : SpacePoint J.dim) : ℝ :=
  Real.smoothTransition (2 * (((J.I 2).b 0 x.2 - x.1 2) /
      ((J.I 2).b 0 x.2 - (J.I 2).a 0 x.2))) / (x.1 2 - (J.I 2).a 0 x.2) +
    Real.smoothTransition (2 * ((x.1 2 - (J.I 2).a (Fin.last _) x.2) /
      ((J.I 2).b (Fin.last _) x.2 - (J.I 2).a (Fin.last _) x.2))) /
        ((J.I 2).b (Fin.last _) x.2 - x.1 2)

/-- The end height is smooth on the box. -/
theorem contDiffOn_endHeight :
    ContDiffOn ℝ ∞ (fun v => endHeight J (spaceRetract v))
      (spaceRetract ⁻¹' boxFamily J.I) := by
  have hs : ∀ {g : ExtSimplex J.dim → ℝ}, ExtSimplex.IsSmooth g →
      ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) => g (spaceRetract v).2 :=
    fun {g} hg => by
      obtain ⟨G, hG, hg⟩ := hg
      have := hG.comp ((contDiff_retractToSimplex J.dim).comp
        (contDiff_snd (E := Fin 3 → ℝ) (F := Fin (J.dim + 1) → ℝ)))
      simpa [Function.comp_def, spaceRetract, hg] using this
  have ha := hs ((J.I 2).smooth_a 0)
  have hb := hs ((J.I 2).smooth_b 0)
  have ha' := hs ((J.I 2).smooth_a (Fin.last _))
  have hb' := hs ((J.I 2).smooth_b (Fin.last _))
  have ht : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) => (spaceRetract v).1 2 :=
    (contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst
  refine ContDiffOn.add ?_ ?_
  · refine ContDiffOn.div ?_ (ht.sub ha).contDiffOn fun v hv => (sub_pos.2 (hv 2).1).ne'
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul ((hb.sub ht).div (hb.sub ha)
      fun v => (sub_pos.2 ((J.I 2).lt 0 _)).ne'))).contDiffOn
  · refine ContDiffOn.div ?_ (hb'.sub ht).contDiffOn fun v hv => (sub_pos.2 (hv 2).2).ne'
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul ((ht.sub ha').div
      (hb'.sub ha') fun v => (sub_pos.2 ((J.I 2).lt _ _)).ne'))).contDiffOn

/-- The end height depends on a point only through its height and parameter. -/
theorem endHeight_congr {x y : SpacePoint J.dim} (h : x.1 2 = y.1 2) (h' : x.2 = y.2) :
    endHeight J x = endHeight J y := by
  rw [endHeight, endHeight, h, h']

/-- Between the end intervals the end height vanishes. -/
theorem endHeight_eq_zero {x : SpacePoint J.dim} (h₀ : (J.I 2).b 0 x.2 ≤ x.1 2)
    (h₁ : x.1 2 ≤ (J.I 2).a (Fin.last _) x.2) : endHeight J x = 0 := by
  have e₀ : 2 * (((J.I 2).b 0 x.2 - x.1 2) / ((J.I 2).b 0 x.2 - (J.I 2).a 0 x.2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h₀) (sub_pos.2 ((J.I 2).lt 0 _)).le)
  have e₁ : 2 * ((x.1 2 - (J.I 2).a (Fin.last _) x.2) /
      ((J.I 2).b (Fin.last _) x.2 - (J.I 2).a (Fin.last _) x.2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h₁) (sub_pos.2 ((J.I 2).lt _ _)).le)
  rw [endHeight, Real.smoothTransition.zero_of_nonpos e₀,
    Real.smoothTransition.zero_of_nonpos e₁, zero_div, zero_div, add_zero]

/-- Over a compact set of parameters the points of the strand region with bounded end height lie
in a compact part of the box. -/
theorem exists_isCompact_endHeight_le {R : ℝ} (hR : 0 < R) {K : Set (ExtSimplex J.dim)}
    (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ L ⊆ boxFamily J.I ∧
      ∀ x ∈ J.tubeSpace, x.2 ∈ K → endHeight J x ≤ R → x ∈ L := by
  let lo : ExtSimplex J.dim → Fin 3 → ℝ := fun s i => if i = 2 then
    (J.I 2).a 0 s + min (((J.I 2).b 0 s - (J.I 2).a 0 s) / 2) R⁻¹ else (J.I i).b 0 s
  let hi : ExtSimplex J.dim → Fin 3 → ℝ := fun s i => if i = 2 then
    (J.I 2).b (Fin.last _) s -
      min (((J.I 2).b (Fin.last _) s - (J.I 2).a (Fin.last _) s) / 2) R⁻¹
    else (J.I i).a (Fin.last _) s
  have hc : ∀ (i : Fin 3) j, Continuous ((J.I i).a j) ∧ Continuous ((J.I i).b j) := fun i j =>
    ⟨Cell.continuous_of_isSmooth ((J.I i).smooth_a j),
      Cell.continuous_of_isSmooth ((J.I i).smooth_b j)⟩
  have hlo : Continuous lo := continuous_pi fun i => by
    by_cases h : i = 2
    · simp only [lo, if_pos h]
      exact (hc 2 0).1.add ((((hc 2 0).2.sub (hc 2 0).1).div_const 2).min continuous_const)
    · simp only [lo, if_neg h]
      exact (hc i 0).2
  have hhi : Continuous hi := continuous_pi fun i => by
    by_cases h : i = 2
    · simp only [hi, if_pos h]
      exact (hc 2 _).2.sub ((((hc 2 _).2.sub (hc 2 _).1).div_const 2).min continuous_const)
    · simp only [hi, if_neg h]
      exact (hc i _).1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hlo.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hhi.continuousOn
  refine ⟨{x | x.2 ∈ K ∧ lo x.2 ≤ x.1 ∧ x.1 ≤ hi x.2}, ?_, fun x hx i => ?_, fun x hx hxK hle =>
    ⟨hxK, fun i => ?_, fun i => ?_⟩⟩
  · refine ((isCompact_closedBall (0 : Fin 3 → ℝ) (max C C')).prod hK).of_isClosed_subset
      ((hK.isClosed.preimage continuous_snd).inter
        ((isClosed_le (hlo.comp' continuous_snd) continuous_fst).inter
          (isClosed_le continuous_fst (hhi.comp' continuous_snd)))) fun x hx => ⟨?_, hx.1⟩
    have hm : (0 : ℝ) ≤ max C C' := ((norm_nonneg _).trans (hC _ hx.1)).trans (le_max_left _ _)
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hm).2 fun i => abs_le.2 ?_)
    have e₀ := abs_le.1 ((norm_le_pi_norm (lo x.2) i).trans (hC _ hx.1))
    have e₁ := abs_le.1 ((norm_le_pi_norm (hi x.2) i).trans (hC' _ hx.1))
    have m₀ : C ≤ max C C' := le_max_left _ _
    have m₁ : C' ≤ max C C' := le_max_right _ _
    exact ⟨le_trans (by linarith) (hx.2.1 i), (hx.2.2 i).trans (by linarith)⟩
  · have h₀ := hx.2.1 i
    have h₁ := hx.2.2 i
    by_cases h : i = 2
    · subst h
      simp only [lo, hi, if_pos] at h₀ h₁
      have p₀ := lt_min (half_pos (sub_pos.2 ((J.I 2).lt 0 x.2))) (inv_pos.2 hR)
      have p₁ := lt_min (half_pos (sub_pos.2 ((J.I 2).lt (Fin.last _) x.2))) (inv_pos.2 hR)
      exact ⟨by linarith, by linarith⟩
    · simp only [lo, hi, if_neg h] at h₀ h₁
      exact ⟨((J.I i).lt 0 _).trans_le h₀, h₁.trans_lt ((J.I i).lt _ _)⟩
  · by_cases h : i = 2
    · subst h
      simp only [lo, if_pos]
      refine le_of_not_gt fun hlt => hle.not_gt ?_
      have p₀ := sub_pos.2 ((J.I 2).lt 0 x.2)
      have d₀ := sub_pos.2 (hx.1 2).1
      have hS : 1 ≤ 2 * (((J.I 2).b 0 x.2 - x.1 2) / ((J.I 2).b 0 x.2 - (J.I 2).a 0 x.2)) := by
        rw [← mul_div_assoc, one_le_div p₀]
        linarith [min_le_left (((J.I 2).b 0 x.2 - (J.I 2).a 0 x.2) / 2) R⁻¹]
      rw [endHeight, Real.smoothTransition.one_of_one_le hS]
      refine lt_add_of_lt_of_nonneg ?_
        (div_nonneg (Real.smoothTransition.nonneg _) (sub_pos.2 (hx.1 2).2).le)
      rw [lt_div_iff₀ d₀, ← lt_inv_mul_iff₀ hR, mul_one]
      linarith [min_le_right (((J.I 2).b 0 x.2 - (J.I 2).a 0 x.2) / 2) R⁻¹]
    · simp only [lo, if_neg h]
      refine (gap_of_not_inSlab i hx.1 ?_).1.le
      fin_cases i <;> first | exact hx.2.1 | exact hx.2.2 | exact absurd rfl h
  · by_cases h : i = 2
    · subst h
      simp only [hi, if_pos]
      refine le_of_not_gt fun hlt => hle.not_gt ?_
      have p₁ := sub_pos.2 ((J.I 2).lt (Fin.last _) x.2)
      have d₁ := sub_pos.2 (hx.1 2).2
      have hS : 1 ≤ 2 * ((x.1 2 - (J.I 2).a (Fin.last _) x.2) /
          ((J.I 2).b (Fin.last _) x.2 - (J.I 2).a (Fin.last _) x.2)) := by
        rw [← mul_div_assoc, one_le_div p₁]
        linarith [min_le_left (((J.I 2).b (Fin.last _) x.2 - (J.I 2).a (Fin.last _) x.2) / 2) R⁻¹]
      rw [endHeight, Real.smoothTransition.one_of_one_le hS]
      refine lt_add_of_nonneg_of_lt
        (div_nonneg (Real.smoothTransition.nonneg _) (sub_pos.2 (hx.1 2).1).le) ?_
      rw [lt_div_iff₀ d₁, ← lt_inv_mul_iff₀ hR, mul_one]
      linarith [min_le_right (((J.I 2).b (Fin.last _) x.2 - (J.I 2).a (Fin.last _) x.2) / 2) R⁻¹]
    · simp only [hi, if_neg h]
      refine (gap_of_not_inSlab i hx.1 ?_).2.le
      fin_cases i <;> first | exact hx.2.1 | exact hx.2.2 | exact absurd rfl h

/-- A function of the end height and the parameter does not change along the slices outside the
intervals of the last direction, nor in the horizontal directions. -/
theorem sliceDeriv_endHeight {G : ℝ × (Fin (J.dim + 1) → ℝ) → ℝ} (hG : ContDiff ℝ ∞ G)
    {x : SpacePoint J.dim} (hx : x ∈ boxFamily J.I) :
    (∀ v, v 2 = 0 → sliceDeriv (fun y => G (endHeight J y, y.2.1)) x v = 0) ∧
      (¬ J.InSlab 2 x → sliceDeriv (fun y => G (endHeight J y, y.2.1)) x = 0) := by
  let g : ℝ → ℝ := fun t => G (endHeight J (Function.update x.1 2 t, x.2), x.2.1)
  have hg : (fun y => G (endHeight J (y, x.2), x.2.1)) = fun y => g (y 2) := funext fun y =>
    congrArg (fun r => G (r, x.2.1)) (endHeight_congr (by simp) rfl)
  have hd : HasFDerivAt (fun y => G (endHeight J (y, x.2), x.2.1))
      (sliceDeriv (fun y => G (endHeight J y, y.2.1)) x) x.1 := by
    have hE := hasFDerivAt_slice_of_contDiffOn J.isOpen_box contDiffOn_endHeight hx
    exact ((hG.differentiable (by simp) _).comp x.1
      (hE.differentiableAt.prodMk (differentiableAt_const x.2.1))).hasFDerivAt
  refine ⟨fun v hv => ?_, fun hn => ?_⟩
  · have hline : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
    have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h2 : HasDerivAt ((fun y => G (endHeight J (y, x.2), x.2.1)) ∘ fun t : ℝ => x.1 + t • v)
        (0 : ℝ) 0 := by
      rw [hg]
      simpa [Function.comp_def, hv] using hasDerivAt_const (0 : ℝ) (g (x.1 2))
    exact h1.unique h2
  · obtain ⟨h₀, h₁⟩ := gap_of_not_inSlab 2 hx hn
    refine hd.unique ((hasFDerivAt_const (G (0, x.2.1)) x.1).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_Ioo.preimage (continuous_apply (2 : Fin 3))).mem_nhds
      (show x.1 ∈ (fun y : Fin 3 → ℝ => y 2) ⁻¹' Ioo _ _ from ⟨h₀, h₁⟩)] with y hy
    rw [endHeight_eq_zero (x := (y, x.2)) hy.1.le hy.2.le]

/-- The derivatives of the slices of a map that is smooth on an open set are continuous there. -/
theorem continuousOn_sliceDeriv {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (SpacePoint l)} {f : SpacePoint l → F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' U)) :
    ContinuousOn (sliceDeriv f) U := by
  refine ContinuousOn.congr (f := fun x : SpacePoint l => (fderiv ℝ (fun v => f (spaceRetract v))
    (x.1, x.2.1)).comp (ContinuousLinearMap.inl ℝ _ _)) ?_
    fun x hx => (hasFDerivAt_slice_of_contDiffOn hU hf hx).fderiv
  exact ((hf.continuousOn_fderiv_of_isOpen (hU.preimage (continuous_spaceRetract _))
    (by simp)).comp (continuous_fst.prodMk (continuous_subtype_val.comp'
      continuous_snd)).continuousOn fun x hx => coord_mem_preimage hx).clm_comp continuousOn_const

/-- If at a point the derivative of the coordinates less any part in `[0, 1]` of `δ` times them
is onto, from the horizontal vectors over the intervals of the last direction, then so it is
near the point. -/
theorem eventually_onto {O : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
    {δ : SpacePoint J.dim → ℝ} (hO : IsOpen O) (hOJ : O ⊆ J.tubeSpace)
    (hφ : ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' O))
    (hδ : ContDiffOn ℝ ∞ (fun v => δ (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I))
    {x : SpacePoint J.dim} (hx : x ∈ O) (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
      ∃ v, sliceDeriv φ x v - (t * sliceDeriv δ x v) • φ x = w ∧ (J.InSlab 2 x → v 2 = 0)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
      ∃ v, sliceDeriv φ y v - (t * sliceDeriv δ y v) • φ y = w ∧ (J.InSlab 2 y → v 2 = 0) := by
  let T : SpacePoint J.dim × ℝ → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ := fun p =>
    sliceDeriv φ p.1 - (p.2 • sliceDeriv δ p.1).smulRight (φ p.1)
  let P : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi fun i =>
    if i = 2 then 0 else ContinuousLinearMap.proj i
  have hT : ∀ p v, T p v = sliceDeriv φ p.1 v - (p.2 * sliceDeriv δ p.1 v) • φ p.1 :=
    fun _ _ => by simp [T]
  have hP : ∀ v, P v 2 = 0 := fun v => by simp [P]
  have hPv : ∀ v, v 2 = 0 → P v = v := fun v hv => funext fun i => by
    by_cases hi : i = 2
    · subst hi
      simp [P, hv]
    · simp [P, hi]
  have hc : ∀ t, ContinuousAt T (x, t) := fun t => by
    have h1 : ContinuousAt (fun p : SpacePoint J.dim × ℝ => sliceDeriv φ p.1) (x, t) :=
      ((continuousOn_sliceDeriv hO hφ).continuousAt (hO.mem_nhds hx)).comp' continuousAt_fst
    have h2 : ContinuousAt (fun p : SpacePoint J.dim × ℝ => sliceDeriv δ p.1) (x, t) :=
      ((continuousOn_sliceDeriv J.isOpen_box hδ).continuousAt
        (J.isOpen_box.mem_nhds (hOJ hx).1)).comp' continuousAt_fst
    have h3 : ContinuousAt (fun p : SpacePoint J.dim × ℝ => φ p.1) (x, t) :=
      ((continuousOn_of_contDiffOn hφ).continuousAt (hO.mem_nhds hx)).comp' continuousAt_fst
    exact h1.sub ((isBoundedBilinearMap_smulRight.continuous.continuousAt).comp
      ((continuousAt_snd.smul h2).prodMk h3))
  by_cases hs : J.InSlab 2 x
  · have := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun y t => Function.Surjective ((T (y, t)).comp P)) (x₀ := x) fun t ht =>
      eventually_surjective (A := fun p => (T p).comp P) ((hc t).clm_comp continuousAt_const)
        fun w => let ⟨v, hv, hv'⟩ := h t ht w
          ⟨v, by rw [ContinuousLinearMap.comp_apply, hPv v (hv' hs), hT]; exact hv⟩
    exact this.mono fun y hy t ht w =>
      let ⟨v, hv⟩ := hy t ht w
      ⟨P v, (hT _ _).symm.trans hv, fun _ => hP v⟩
  · have := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun y t => Function.Surjective (T (y, t))) (x₀ := x) fun t ht =>
      eventually_surjective (A := T) (hc t) fun w =>
        let ⟨v, hv, _⟩ := h t ht w
        ⟨v, (hT _ _).trans hv⟩
    filter_upwards [this, (J.isClosed_setOf_inSlab 2).isOpen_compl.eventually_mem hs]
      with y hy hy' t ht w
    obtain ⟨v, hv⟩ := hy t ht w
    exact ⟨v, (hT _ _).symm.trans hv, fun h' => absurd h' hy'⟩

/-- A function on a closed part of the strand region that is negative over the closed set `S` of
parameters lies below a smooth function of the end height and the parameter that is nowhere
negative and vanishes over `S`. -/
theorem exists_lowering {S : Set (ExtSimplex J.dim)} (hS : IsClosed S)
    {A : Set (SpacePoint J.dim)} (hAJ : A ⊆ J.tubeSpace)
    (hA : ∀ x ∈ boxFamily J.I, x ∈ closure A → x ∈ A) {f : SpacePoint J.dim → ℝ}
    (hf : ContinuousOn f A) (hfS : ∀ x ∈ A, x.2 ∈ S → f x < 0) :
    ∃ g : ℝ × (Fin (J.dim + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ z, ∀ s ∈ S, s.1 = z.2 → g z = 0) ∧ ∀ x ∈ A, f x < g (endHeight J x, x.2.1) := by
  let q : SpacePoint J.dim → ℝ × (Fin (J.dim + 1) → ℝ) := fun x => (endHeight J x, x.2.1)
  have hqc : ContinuousOn q (boxFamily J.I) :=
    (continuousOn_of_contDiffOn contDiffOn_endHeight).prodMk
      (continuous_subtype_val.comp' continuous_snd).continuousOn
  have hsimp : IsClosed {v : Fin (J.dim + 1) → ℝ | ∑ i, v i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  obtain ⟨g, hg⟩ : ∃ g : C^∞⟮𝓘(ℝ, ℝ × (Fin (J.dim + 1) → ℝ)), ℝ × (Fin (J.dim + 1) → ℝ);
      𝓘(ℝ, ℝ), ℝ⟯, ∀ z, g z ∈ {c : ℝ | 0 ≤ c ∧ (∀ s ∈ S, s.1 = z.2 → c = 0) ∧
        ∀ x ∈ A, q x = z → f x < c} := by
    refine exists_contMDiffMap_forall_mem_convex_of_local_const _
      (fun z c hc d hd a b ha hb hab => ?_) fun z => ?_
    · exact ⟨by simp only [smul_eq_mul]; exact add_nonneg (mul_nonneg ha hc.1) (mul_nonneg hb hd.1),
        fun s hs he => by simp [hc.2.1 s hs he, hd.2.1 s hs he],
        fun x hx he => (convex_Ioi (f x)) (hc.2.2 x hx he) (hd.2.2 x hx he) ha hb hab⟩
    · obtain ⟨L, hLc, hLJ, hL⟩ := exists_isCompact_endHeight_le (J := J) (R := |z.1| + 2)
        (by positivity)
        (hsimp.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall z.2 1))
      have hAL : IsCompact (A ∩ L) := hLc.of_isClosed_subset (isClosed_of_closure_subset
        fun x hx => have hxL := closure_minimal inter_subset_right hLc.isClosed hx
          ⟨hA x (hLJ hxL) (closure_mono inter_subset_left hx), hxL⟩) inter_subset_right
      have hnear : ∀ᶠ w in 𝓝 z, ∀ x ∈ A, q x = w → x ∈ A ∩ L := by
        filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw x hx he
        subst he
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hw
        obtain ⟨h1, h2⟩ := hw
        refine ⟨hx, hL x (hAJ hx) (Metric.mem_closedBall.2 h2.le) ?_⟩
        have := (abs_lt.1 h1).2
        have := le_abs_self z.1
        simp only [q] at *
        linarith
      by_cases hzS : z.2 ∈ Subtype.val '' S
      · have hZ : IsCompact (q '' {x ∈ A ∩ L | 0 ≤ f x}) := (hAL.of_isClosed_subset
          ((hf.mono inter_subset_left).preimage_isClosed_of_isClosed hAL.isClosed
            isClosed_Ici) inter_subset_left).image_of_continuousOn
              (hqc.mono fun x hx => hLJ hx.1.2)
        have hzZ : z ∉ q '' {x ∈ A ∩ L | 0 ≤ f x} := by
          rintro ⟨x, ⟨⟨hx, -⟩, hfx⟩, rfl⟩
          obtain ⟨s, hs, hse⟩ := hzS
          exact hfx.not_gt (hfS x hx ((Subtype.ext hse : s = x.2) ▸ hs))
        refine ⟨0, ?_⟩
        filter_upwards [hnear, hZ.isClosed.isOpen_compl.mem_nhds hzZ] with w hw hwZ
        exact ⟨le_rfl, fun _ _ _ => rfl, fun x hx he =>
          lt_of_not_ge fun hge => hwZ ⟨x, ⟨hw x hx he, hge⟩, he⟩⟩
      · obtain ⟨C, hC⟩ := hAL.exists_bound_of_continuousOn (hf.mono inter_subset_left)
        refine ⟨|C| + 1, ?_⟩
        filter_upwards [hnear, continuous_snd.continuousAt.eventually_mem
          ((hsimp.isClosedEmbedding_subtypeVal.isClosedMap S hS).isOpen_compl.mem_nhds hzS)]
            with w hw hwS
        refine ⟨by positivity, fun s hs he => absurd ⟨s, hs, he⟩ hwS, fun x hx he => ?_⟩
        have := abs_le.1 (hC x (hw x hx he))
        linarith [le_abs_self C]
  exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun z => (hg z).1, fun z => (hg z).2.1,
    fun x hx => (hg (q x)).2.2 x hx rfl⟩

/-- **Extension of spread tubes.**  Let `φ` be normal coordinates of the family of curves `M` on
the open set `O`, and let `δ` be a smooth function on the box which over the closed set `S` of
parameters is the logarithm of the radius of a spread tube with centre `M`.  Then a part of `O`
that contains `M` and all of `O` over `S` is a spread tube with centre `M` for a logarithm that
agrees with `δ` over `S`. -/
theorem exists_isSpreadTube_extension {S : Set (ExtSimplex J.dim)} (hS : IsClosed S)
    {M O : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
    {δ : SpacePoint J.dim → ℝ} (hO : IsOpen O) (hOJ : O ⊆ J.tubeSpace) (hMO : M ⊆ O)
    (hφ : ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' O))
    (hδ : ContDiffOn ℝ ∞ (fun v => δ (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I))
    (hMclosed : ∀ x ∈ boxFamily J.I, x ∈ closure M → x ∈ M) (hMzero : ∀ x ∈ M, φ x = 0)
    (hMnear : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, φ y = 0 → y ∈ M)
    (hOonto : ∀ x ∈ O, ∀ w, ∃ v, sliceDeriv φ x v = w ∧ (J.InSlab 2 x → v 2 = 0))
    (hclosed : ∀ x ∈ boxFamily J.I,
      x ∈ closure {y ∈ O | y.2 ∈ S ∧ ‖φ y‖ ≤ Real.exp (δ y)} →
        x ∈ O ∧ ‖φ x‖ ≤ Real.exp (δ x))
    (hzero : ∀ x ∈ O, x.2 ∈ S → φ x = 0 → x ∈ M)
    (honto : ∀ x ∈ O, x.2 ∈ S → ‖φ x‖ ≤ Real.exp (δ x) → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w : Fin 2 → ℝ, ∃ v, sliceDeriv φ x v - (t * sliceDeriv δ x v) • φ x = w ∧
        (J.InSlab 2 x → v 2 = 0)) :
    ∃ W δ', IsSpreadTube J W (W.indicator φ) δ' ∧ W ⊆ O ∧ M ⊆ W ∧
      (∀ x ∈ O, x.2 ∈ S → x ∈ W) ∧ (∀ x ∈ W, φ x = 0 → x ∈ M) ∧
      ∀ x, x.2 ∈ S → δ' x = δ x := by
  have hφc : ContinuousOn φ O := continuousOn_of_contDiffOn hφ
  have hδc : ContinuousOn δ (boxFamily J.I) := continuousOn_of_contDiffOn hδ
  set G₀ := {x ∈ O | (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
    ∃ v, sliceDeriv φ x v - (t * sliceDeriv δ x v) • φ x = w ∧ (J.InSlab 2 x → v 2 = 0)) ∧
    (φ x = 0 → x ∈ M)}
  set K₀ := M ∪ {x ∈ O | x.2 ∈ S ∧ ‖φ x‖ ≤ Real.exp (δ x)}
  have hKO : K₀ ⊆ O := union_subset hMO fun x hx => hx.1
  have hG₀ : ∀ x ∈ K₀, G₀ ∈ 𝓝 x := by
    intro x hx
    have hxO := hKO hx
    have h3 : ∀ᶠ y in 𝓝 x, φ y = 0 → y ∈ M := by
      rcases hx with hx | ⟨-, hxS, -⟩
      · exact hMnear x hx
      · by_cases h0 : φ x = 0
        · exact hMnear x (hzero x hxO hxS h0)
        · exact ((hφc.continuousAt (hO.mem_nhds hxO)).eventually_ne h0).mono
            fun y hy h => absurd h hy
    have h1 := eventually_onto hO hOJ hφ hδ hxO fun t ht w => by
      rcases hx with hx | ⟨hx, hxS, hle⟩
      · obtain ⟨v, hv, hv'⟩ := hOonto x (hMO hx) w
        exact ⟨v, by simp [hMzero x hx, hv], hv'⟩
      · exact honto x hx hxS hle t ht w
    filter_upwards [hO.mem_nhds hxO, h1, h3] with y hy hy1 hy3
    exact ⟨hy, hy1, hy3⟩
  have hKclosed : ∀ x ∈ boxFamily J.I, x ∈ closure K₀ → x ∈ K₀ := by
    intro x hx hcl
    rw [closure_union] at hcl
    rcases hcl with hcl | hcl
    · exact Or.inl (hMclosed x hx hcl)
    · obtain ⟨hxO, hle⟩ := hclosed x hx hcl
      exact Or.inr ⟨hxO, closure_minimal (fun y hy => hy.2.1) (hS.preimage continuous_snd) hcl,
        hle⟩
  -- an open neighbourhood with its closure in the box among these points
  obtain ⟨V, hV, hKV, hVG⟩ : ∃ V : Set (SpacePoint J.dim), IsOpen V ∧ K₀ ⊆ V ∧
      ∀ x ∈ boxFamily J.I, x ∈ closure V → x ∈ interior G₀ := by
    have hcl : IsClosed ((↑) ⁻¹' K₀ : Set (boxFamily J.I)) := by
      refine isClosed_of_closure_subset fun x hx => hKclosed x.1 x.2 ?_
      exact closure_mono (image_preimage_subset _ _) (closure_subtype.1 hx)
    obtain ⟨u, hu, hKu, huG⟩ := normal_exists_closure_subset hcl
      (isOpen_interior.preimage continuous_subtype_val)
      fun x hx => mem_interior_iff_mem_nhds.2 (hG₀ x.1 hx)
    refine ⟨(↑) '' u, J.isOpen_box.isOpenMap_subtype_val u hu,
      fun x hx => ⟨⟨x, (hOJ (hKO hx)).1⟩, hKu hx, rfl⟩, fun x hx hxV => ?_⟩
    exact huG (closure_subtype.2 hxV : (⟨x, hx⟩ : boxFamily J.I) ∈ closure u)
  have hVJ : ∀ x ∈ boxFamily J.I, x ∈ closure V → x ∈ G₀ := fun x hx h =>
    interior_subset (hVG x hx h)
  -- the frontier of the neighbourhood, on which the logarithm must fall below that of `‖φ‖`
  set A := {x | x ∈ boxFamily J.I ∧ x ∈ closure V ∧ x ∉ V}
  let f : SpacePoint J.dim → ℝ := fun x => δ x - Real.log ‖φ x‖
  have hA0 : ∀ x ∈ A, 0 < ‖φ x‖ := fun x hx => norm_pos_iff.2 fun h0 =>
    hx.2.2 (hKV (Or.inl ((hVJ x hx.1 hx.2.1).2.2 h0)))
  have hfc : ContinuousOn f A := (hδc.mono fun x hx => hx.1).sub
    ((hφc.mono fun x hx => (hVJ x hx.1 hx.2.1).1).norm.log fun x hx => (hA0 x hx).ne')
  obtain ⟨g, hgd, hg0, hgS, hgA⟩ := exists_lowering (A := A) hS
    (fun x hx => hOJ (hVJ x hx.1 hx.2.1).1)
    (fun x hx hcl => ⟨hx, closure_minimal (fun y hy => hy.2.1) isClosed_closure hcl,
      closure_minimal (fun y hy => hy.2.2) hV.isClosed_compl hcl⟩)
    hfc fun x hx hxS => lt_of_not_ge fun hfx =>
      hx.2.2 (hKV (Or.inr ⟨(hVJ x hx.1 hx.2.1).1, hxS, by
        rw [← Real.exp_log (hA0 x hx)]
        exact Real.exp_le_exp.2 (sub_nonneg.1 hfx)⟩))
  let δ' : SpacePoint J.dim → ℝ := fun x => δ x - g (endHeight J x, x.2.1)
  have hδS : ∀ x, x.2 ∈ S → δ' x = δ x := fun x hx => by
    simp [δ', hgS (endHeight J x, x.2.1) x.2 hx rfl]
  have hδs : ContDiffOn ℝ ∞ (fun v => δ' (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I) :=
    hδ.sub (hgd.comp_contDiffOn (contDiffOn_endHeight.prodMk
      ((contDiff_retractToSimplex _).comp contDiff_snd).contDiffOn))
  have hδ'c := continuousOn_of_contDiffOn hδs
  set W := V ∩ boxFamily J.I ∪ {x ∈ O | Real.exp (δ' x) < ‖φ x‖}
  have hVO : V ∩ boxFamily J.I ⊆ O := fun x hx => (hVJ x hx.2 (subset_closure hx.1)).1
  have hWO : W ⊆ O := union_subset hVO fun x hx => hx.1
  have hW : IsOpen W := by
    refine (hV.inter J.isOpen_box).union ?_
    convert ((Real.continuous_exp.comp_continuousOn
      (hδ'c.mono fun x hx => (hOJ hx).1)).sub hφc.norm).isOpen_inter_preimage hO
        (isOpen_Iio (a := (0 : ℝ))) using 1
    ext x
    simp
  have hin : ∀ x ∈ W, ‖φ x‖ ≤ Real.exp (δ' x) → x ∈ V ∩ boxFamily J.I := fun x hx hle =>
    hx.resolve_right fun h => hle.not_gt h.2
  have hsl : ∀ x ∈ W, sliceDeriv (W.indicator φ) x = sliceDeriv φ x := fun x hx => by
    refine (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [(hW.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show (x.1, x.2) ∈ W from hx)] with y hy
    exact indicator_of_mem (s := W) (a := (y, x.2)) hy φ
  have hdecomp : ∀ x ∈ boxFamily J.I, ∀ v, sliceDeriv δ' x v =
      sliceDeriv δ x v - sliceDeriv (fun y => g (endHeight J y, y.2.1)) x v := fun x hx v => by
    have h1 := (hasFDerivAt_slice_of_contDiffOn J.isOpen_box hδ hx).differentiableAt
    have h2 : DifferentiableAt ℝ (fun y => g (endHeight J (y, x.2), x.2.1)) x.1 :=
      (hgd.differentiable (by simp) _).comp x.1
        ((hasFDerivAt_slice_of_contDiffOn J.isOpen_box contDiffOn_endHeight hx).differentiableAt
          |>.prodMk (differentiableAt_const _))
    exact DFunLike.congr_fun (fderiv_fun_sub h1 h2) v
  have key : ∀ x ∈ W, ‖W.indicator φ x‖ ≤ Real.exp (δ' x) → ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w : Fin 2 → ℝ, ∃ v, (sliceDeriv (W.indicator φ) x v -
        (t * sliceDeriv δ' x v) • W.indicator φ x = w) ∧ (J.InSlab 2 x → v 2 = 0) := by
    intro x hx hle t ht w
    rw [indicator_of_mem hx] at hle ⊢
    obtain ⟨hxV, hxJ⟩ := hin x hx hle
    obtain ⟨-, hT, -⟩ := hVJ x hxJ (subset_closure hxV)
    obtain ⟨e1, e2⟩ := sliceDeriv_endHeight hgd hxJ
    obtain ⟨v, hv, hv'⟩ := hT t ht w
    refine ⟨v, ?_, hv'⟩
    simp only [hsl x hx, hdecomp x hxJ]
    by_cases hs : J.InSlab 2 x
    · rw [e1 v (hv' hs), sub_zero]
      exact hv
    · rw [e2 hs, zero_apply, sub_zero]
      exact hv
  refine ⟨W, δ', ⟨hW, fun x hx => hOJ (hWO hx), fun x hx => indicator_of_notMem hx φ,
    (hφ.mono fun v hv => hWO hv).congr fun v hv => indicator_of_mem (s := W) hv φ, hδs,
    fun x hx w => hsl x hx ▸ hOonto x (hWO hx) w, fun x hx hcl => ?_, fun x hx hle t ht w =>
      (key x hx hle t ht w).imp fun v hv => hv.1,
    fun x hx hle hs t ht w => (key x hx hle t ht w).imp fun v hv => ⟨hv.2 hs, hv.1⟩⟩, hWO,
    fun x hx => Or.inl ⟨hKV (Or.inl hx), (hOJ (hMO hx)).1⟩, fun x hx hxS => ?_,
    fun x hx h0 => ?_, hδS⟩
  · have hsub : {y ∈ W | ‖W.indicator φ y‖ ≤ Real.exp (δ' y)} ⊆
        {y ∈ V ∩ boxFamily J.I | ‖φ y‖ ≤ Real.exp (δ' y)} := fun y ⟨hy, hle⟩ => by
      rw [indicator_of_mem hy] at hle
      exact ⟨hin y hy hle, hle⟩
    have hxV : x ∈ closure V := closure_mono (fun y hy => hy.1.1) (closure_mono hsub hcl)
    have hxO := (hVJ x hx hxV).1
    have hle : ‖φ x‖ ≤ Real.exp (δ' x) := by
      by_contra hgt
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 (closure_mono hsub hcl) _
        ((((hφc.continuousAt (hO.mem_nhds hxO)).norm).sub
          (Real.continuous_exp.continuousAt.comp (hδ'c.continuousAt (J.isOpen_box.mem_nhds hx)))
            ).preimage_mem_nhds (isOpen_Ioi.mem_nhds (sub_pos.2 (lt_of_not_ge hgt))))
      exact (sub_pos.1 (show (0 : ℝ) < _ from hy)).not_ge hy'.2
    have hxW : x ∈ W := by
      by_contra hn
      have hxA : x ∈ A := ⟨hx, hxV, fun h => hn (Or.inl ⟨h, hx⟩)⟩
      have := hgA x hxA
      refine hle.not_gt ?_
      rw [← Real.exp_log (hA0 x hxA), Real.exp_lt_exp]
      simp only [δ', f] at this ⊢
      linarith
    exact ⟨hxW, by rwa [indicator_of_mem hxW]⟩
  · by_cases hle : ‖φ x‖ ≤ Real.exp (δ x)
    · exact Or.inl ⟨hKV (Or.inr ⟨hx, hxS, hle⟩), (hOJ hx).1⟩
    · exact Or.inr ⟨hx, by rw [hδS x hxS]; exact lt_of_not_ge hle⟩
  · obtain ⟨hxV, hxJ⟩ := hin x hx (by rw [h0, norm_zero]; exact (Real.exp_pos _).le)
    exact (hVJ x hxJ (subset_closure hxV)).2.2 h0

end HigherFusion
