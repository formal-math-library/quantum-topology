/-
Small perturbations of a singular long knot that separate all its double points are embedded.
-/
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Lemmas.Vassiliev.Perturbation

/-!
# Small perturbations of a singular long knot

A family `P (δ, s, ·)` of curves with `P (0, s, ·)` a singular long knot is looked at for small
`δ ≠ 0`.  If at every double point the velocity in `δ` of the difference of the two branches is
independent of the two velocities, then these curves are long knots for all `s` of `[0, 1]`.

## Main results

* `Knot.SingularLongKnot.eventually_embedded`: the perturbed curves are embedded.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Knot.SingularLongKnot

variable {k : ℕ} (K : SingularLongKnot k) {P : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The directional derivatives of a smooth function of three real variables. -/
theorem fderiv_apply_eq (hP : ContDiff ℝ ∞ P) (δ s t : ℝ) :
    fderiv ℝ P (δ, s, t) (1, 0, 0) = deriv (fun x => P (x, s, t)) δ ∧
      fderiv ℝ P (δ, s, t) (0, 0, 1) = deriv (fun x => P (δ, s, x)) t := by
  have hd := (hP.differentiable (by simp) (δ, s, t)).hasFDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (x, s, t)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) δ :=
    (hasDerivAt_id δ).prodMk ((hasDerivAt_const δ s).prodMk (hasDerivAt_const δ t))
  have h2 : HasDerivAt (fun x : ℝ => (δ, s, x)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t δ).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact ⟨(hd.comp_hasDerivAt δ h1).deriv.symm, (hd.comp_hasDerivAt t h2).deriv.symm⟩

/-- The derivative of a function of three variables at a triple, split by its directions. -/
theorem fderiv_apply_triple (δ s t x y z : ℝ) :
    fderiv ℝ P (δ, s, t) (x, y, z) = x • fderiv ℝ P (δ, s, t) (1, 0, 0) +
      y • fderiv ℝ P (δ, s, t) (0, 1, 0) + z • fderiv ℝ P (δ, s, t) (0, 0, 1) := by
  have h : (x, y, z) = x • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      z • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  rw [h]
  simp only [map_add, map_smul]

/-- Near a parameter on the diagonal the perturbed curves are injective. -/
theorem eventually_eq_diagonal (hP : ContDiff ℝ ∞ P) (h0 : ∀ s t, P (0, s, t) = K.toFun t)
    (s₀ t₀ : ℝ) : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, s₀, t₀, t₀),
      P (z.1, z.2.1, z.2.2.1) = P (z.1, z.2.1, z.2.2.2) → z.2.2.1 = z.2.2.2 := by
  let L := fderiv ℝ P (0, s₀, t₀)
  have hstrict : HasStrictFDerivAt P L (0, s₀, t₀) := hP.contDiffAt.hasStrictFDerivAt (by simp)
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin 3) := fun x => (x.1, x.2.1, P x)
  let Φ' : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod L)
  have hΦ : HasStrictFDerivAt Φ Φ' (0, s₀, t₀) :=
    hasStrictFDerivAt_fst.prodMk
      ((hasStrictFDerivAt_fst.comp (0, s₀, t₀) hasStrictFDerivAt_snd).prodMk hstrict)
  have hinj : Function.Injective Φ' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y, z⟩ h
    simp only [Φ', ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [show L (0, 0, z) = z • L (0, 0, 1) by
      simp only [L, fderiv_apply_triple 0 s₀ t₀ 0 0 z, zero_smul, zero_add],
      (fderiv_apply_eq hP _ _ _).2] at h
    rw [show (fun x => P (0, s₀, x)) = K.toFun from funext (h0 s₀)] at h
    rw [(smul_eq_zero.1 h).resolve_right (K.deriv_ne_zero' t₀)]
    rfl
  have hev := Vassiliev.Perturbation.eventually_eq_of_hasStrictFDerivAt hΦ hinj
  have hmap : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ =>
      ((z.1, z.2.1, z.2.2.1), (z.1, z.2.1, z.2.2.2))) (𝓝 (0, s₀, t₀, t₀))
      (𝓝 ((0, s₀, t₀), (0, s₀, t₀))) :=
    Continuous.tendsto (by fun_prop) _
  filter_upwards [hmap.eventually hev] with z hz h
  have h2 := hz (by simp only [Φ, h])
  exact (Prod.mk.inj (Prod.mk.inj h2).2).2

/-- Near a double point the perturbed curves are separated. -/
theorem eventually_eq_branch (hP : ContDiff ℝ ∞ P) (h0 : ∀ s t, P (0, s, t) = K.toFun t)
    (s₀ : ℝ) (j : Fin k) (b : Bool)
    (hw : LinearIndependent ℝ ![deriv K.toFun (K.branch j true), deriv K.toFun (K.branch j false),
      deriv (fun x => P (x, s₀, K.branch j true)) 0 -
        deriv (fun x => P (x, s₀, K.branch j false)) 0]) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, s₀, K.branch j b, K.branch j !b),
      P (z.1, z.2.1, z.2.2.1) = P (z.1, z.2.1, z.2.2.2) → z.1 = 0 := by
  set a := K.branch j b
  set a' := K.branch j !b
  let π₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
  let π₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))
  let p : ℝ × ℝ × ℝ × ℝ := (0, s₀, a, a')
  let Φ : ℝ × ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun z => (z.2.1, P (π₁ z) - P (π₂ z))
  let Φ' : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
      ((fderiv ℝ P (π₁ p)).comp π₁ - (fderiv ℝ P (π₂ p)).comp π₂)
  have hΦ : HasStrictFDerivAt Φ Φ' p :=
    (hasStrictFDerivAt_fst.comp p hasStrictFDerivAt_snd).prodMk
      (((hP.contDiffAt.hasStrictFDerivAt (by simp)).comp p π₁.hasStrictFDerivAt).sub
        ((hP.contDiffAt.hasStrictFDerivAt (by simp)).comp p π₂.hasStrictFDerivAt))
  have hinj : Function.Injective Φ' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y, z, z'⟩ h
    simp only [Φ', π₁, π₂, p, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.mk_eq_zero] at h
    obtain ⟨rfl, h⟩ := h
    rw [fderiv_apply_triple 0 s₀ a x 0 z, fderiv_apply_triple 0 s₀ a' x 0 z'] at h
    simp only [zero_smul, add_zero, (fderiv_apply_eq hP _ _ _).1,
      (fderiv_apply_eq hP _ _ _).2] at h
    simp only [show (fun x => P (0, s₀, x)) = K.toFun from funext (h0 s₀)] at h
    rw [Fintype.linearIndependent_iff] at hw
    have hzero : x = 0 ∧ z = 0 ∧ z' = 0 := by
      cases b
      · have h3 := hw ![-z', z, -x] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [← h]
          simp only [a, a', Bool.not_false]
          module)
        exact ⟨by simpa using h3 2, by simpa using h3 1, by simpa using h3 0⟩
      · have h3 := hw ![z, -z', x] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [← h]
          simp only [a, a', Bool.not_true]
          module)
        exact ⟨by simpa using h3 2, by simpa using h3 0, by simpa using h3 1⟩
    obtain ⟨rfl, rfl, rfl⟩ := hzero
    rfl
  have hev := Vassiliev.Perturbation.eventually_eq_of_hasStrictFDerivAt hΦ hinj
  have hmap : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z, ((0 : ℝ), z.2.1, a, a'))) (𝓝 p) (𝓝 (p, p)) :=
    Continuous.tendsto (by fun_prop) _
  filter_upwards [hmap.eventually hev] with z hz h
  have hj : K.toFun a = K.toFun a' := (K.eq_iff' _ _).2 (Or.inr ⟨j, b, rfl, rfl⟩)
  have h2 := hz (by simp [Φ, π₁, π₂, h, h0, hj])
  exact (Prod.mk.inj h2).1

/-- **Small separating perturbations are embedded.** -/
theorem eventually_embedded (hP : ContDiff ℝ ∞ P)
    (hline : ∃ R : ℝ, ∀ δ s t, R ≤ |t| → P (δ, s, t) = LongKnot.line t)
    (h0 : ∀ s t, P (0, s, t) = K.toFun t)
    (hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv K.toFun (K.branch j true), deriv K.toFun (K.branch j false),
        deriv (fun x => P (x, s, K.branch j true)) 0 -
          deriv (fun x => P (x, s, K.branch j false)) 0]) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (fun t => P (δ, s, t)) ∧ ∀ t, deriv (fun x => P (δ, s, x)) t ≠ 0 := by
  obtain ⟨R, hR⟩ := hline
  obtain ⟨M, hM⟩ := (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -|R|) (b := |R|)))).image hP.continuous.norm).bddAbove
  set R' : ℝ := |R| + |M| + 1 with hR'
  have hI := isCompact_Icc (a := -R') (b := R')
  have hderiv : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R') R',
      fderiv ℝ P (δ, q.1, q.2) (0, 0, 1) ≠ 0 := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hI).eventually_forall_of_forall_eventually
      fun q _ => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ => fderiv ℝ P (z.1, z.2.1, z.2.2) (0, 0, 1) :=
      (hP.continuous_fderiv (by simp)).clm_apply continuous_const
    refine hc.continuousAt.eventually_ne ?_
    rw [(fderiv_apply_eq hP _ _ _).2,
      show (fun x => P (0, q.1, x)) = K.toFun from funext (h0 q.1)]
    exact K.deriv_ne_zero' _
  have hinj : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R') R' ×ˢ Icc (-R') R',
      δ ≠ 0 → P (δ, q.1, q.2.1) = P (δ, q.1, q.2.2) → q.2.1 = q.2.2 := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (hI.prod hI)).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, t, t'⟩ ⟨hs, -, -⟩
    by_cases heq : K.toFun t = K.toFun t'
    swap
    · have hc : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
          P (z.1, z.2.1, z.2.2.1) - P (z.1, z.2.1, z.2.2.2) :=
        (hP.continuous.comp (by fun_prop)).sub (hP.continuous.comp (by fun_prop))
      filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : ℝ), s, t, t')) (y := 0)
        (by simpa [h0, sub_eq_zero] using heq)] with z hz _ h
      exact absurd (sub_eq_zero.2 h) hz
    rcases (K.eq_iff' t t').1 heq with rfl | ⟨j, b, rfl, rfl⟩
    · filter_upwards [K.eventually_eq_diagonal hP h0 s t] with z hz _ h using hz h
    · filter_upwards [K.eventually_eq_branch hP h0 s j b (hw s hs j)] with z hz hδ h
      exact absurd (hz h) hδ
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ∈ Icc (-1 : ℝ) 1 := Icc_mem_nhds (by norm_num) one_pos
  filter_upwards [hderiv, hinj, hsmall] with δ hd hi hδ1 hδ s hs
  have hout : ∀ t, t ∉ Icc (-R') R' → R < |t| ∧ R' < |t| := by
    intro t ht
    rw [mem_Icc, ← abs_le, not_le] at ht
    exact ⟨by linarith [le_abs_self R, abs_nonneg M], ht⟩
  refine ⟨fun t t' h => ?_, fun t => ?_⟩
  · have key : ∀ t t', t ∉ Icc (-R') R' → P (δ, s, t) = P (δ, s, t') → t = t' := by
      intro t t' ht h
      obtain ⟨ht1, ht2⟩ := hout t ht
      have hx : ∀ x, LongKnot.line x 0 = x := fun x => by simp [LongKnot.line]
      by_cases ht' : R ≤ |t'|
      · rw [hR δ s t ht1.le, hR δ s t' ht'] at h
        rw [← hx t, h, hx t']
      · have h1 : ‖P (δ, s, t')‖ ≤ M := hM ⟨(δ, s, t'), ⟨hδ1, hs,
          abs_le.1 ((le_of_not_ge ht').trans (le_abs_self R))⟩, rfl⟩
        rw [← h, hR δ s t ht1.le] at h1
        have h2 := PiLp.norm_apply_le (LongKnot.line t) (0 : Fin 3)
        rw [hx t, Real.norm_eq_abs] at h2
        linarith [le_abs_self M, abs_nonneg R]
    by_cases ht : t ∈ Icc (-R') R'
    · by_cases ht' : t' ∈ Icc (-R') R'
      · exact hi (s, t, t') ⟨hs, ht, ht'⟩ hδ h
      · exact (key t' t ht' h.symm).symm
    · exact key t t' ht h
  · by_cases ht : t ∈ Icc (-R') R'
    · rw [← (fderiv_apply_eq hP δ s t).2]
      exact hd (s, t) ⟨hs, ht⟩
    · have hev : (fun x => P (δ, s, x)) =ᶠ[𝓝 t] LongKnot.line := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (hout t ht).1]
          with x hx using hR δ s x (le_of_lt hx)
      intro hzero
      rw [hev.deriv_eq] at hzero
      have hl : HasDerivAt LongKnot.line (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
        have e : LongKnot.line = fun x : ℝ => x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
          funext x; ext i; fin_cases i <;> simp [LongKnot.line]
        rw [e]
        simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      rw [hl.deriv] at hzero
      simp at hzero

end Knot.SingularLongKnot

end
