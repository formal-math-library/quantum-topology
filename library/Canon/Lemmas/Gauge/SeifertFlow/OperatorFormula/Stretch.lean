/-
The twisted operators of the metrics stretched along a unit field.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Calculus

/-!
# Stretching the fibre

For the metric `g₂ = g + (ε ² - 1) η ⊗ η` the map which multiplies the vertical part of a form by
`ε` carries the star of `g` to that of `g₂`.  Hence the twisted operator of `g₂` is, up to this
map, the stretched operator of the calculus, which splits as `ε⁻¹ P + H + ε R`.

## Main results

* `Gauge.FibreData.hodgeStar_stretch_one`, `Gauge.FibreData.hodgeStar_stretch_two`: the two stars.
* `Gauge.FibreData.twistedSignature_stretchEmbed`: the operator.
-/

open scoped Manifold ContDiff Bundle
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M}

namespace CircleCalculus

variable {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module ℝ (F k)] (C : CircleCalculus F)

/-- Stretchings compose by multiplying the factors. -/
theorem stretch_stretch (u v : ℝ) (k : ℕ) (β : F (k + 1)) :
    C.stretch u k (C.stretch v k β) = C.stretch (u * v) k β := by
  have h : C.wedge k (C.contract k (C.wedge k (C.contract k β))) = C.wedge k (C.contract k β) := by
    cases k with
    | zero => rw [C.contract_wedge_zero]
    | succ j => rw [C.contract_wedge_eq, C.contract_contract, map_zero, sub_zero]
  simp only [stretch, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_add, map_smul, h]
  match_scalars <;> ring

/-- Stretching by one does nothing. -/
theorem stretch_one (k : ℕ) (β : F (k + 1)) : C.stretch 1 k β = β := by
  simp [stretch]

end CircleCalculus

namespace FibreData

variable (D : FibreData g o)

/-- A form with its vertical part multiplied by `u`. -/
def stretchForm (u : ℝ) (k : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W :=
  β + (u - 1) • D.wedgeForm k (D.contractForm k β)

/-- The metric `g₂` is `g` with the field stretched to length `ε`. -/
def IsStretched (g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (ε : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    g₂.inner x v w = g.inner x v w + (ε ^ 2 - 1) * (D.form x ![v] * D.form x ![w])

variable {D} {ε : ℝ} (h3 : finrank ℝ E = 3)

include h3 in
/-- The frames adapted to a stretched metric. -/
theorem IsStretched.exists_frame (hg : D.IsStretched g₂ ε) (hε : 0 < ε) (x : M) :
    ∃ B B' : Basis (Fin 3) ℝ (TangentSpace I x),
      ((∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr h3.symm)).orientation = o.toFun x ∧ B 0 = D.field x) ∧
      ((∀ i j, g₂.inner x (B' i) (B' j) = if i = j then 1 else 0) ∧
        (B'.reindex (finCongr h3.symm)).orientation = o.toFun x) ∧
      B' 0 = ε⁻¹ • B 0 ∧ B' 1 = B 1 ∧ B' 2 = B 2 := by
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝˣ,
      u = Function.update (1 : Fin 3 → ℝˣ) 0 (Units.mk0 ε⁻¹ (inv_ne_zero hε.ne')) := ⟨_, rfl⟩
  have he : ∀ k, B.unitsSMul u k = (u k : ℝ) • B k := fun k => by
    rw [Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨B, B.unitsSMul u, ⟨hB, ho, h0⟩, ⟨fun i j => ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hη : ∀ (k : Fin 3) (c : ℝ), D.form x ![c • B k] = c * if k = 0 then 1 else 0 :=
      fun k c => by
        rw [← form_frame hB h0 k, D.form_apply, D.form_apply]
        exact (g.inner x (D.field x)).map_smul c (B k)
    rw [hg, he, he, hη, hη]
    simp only [map_smul, smul_apply, hB, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [hu]
    field_simp
    ring
  · have hr : (B.unitsSMul u).reindex (finCongr h3.symm) =
        (B.reindex (finCongr h3.symm)).unitsSMul (u ∘ (finCongr h3.symm).symm) := by
      ext i
      simp [Basis.unitsSMul_apply]
    rw [hr, Basis.orientation_unitsSMul, ho]
    refine Module.Ray.units_smul_of_pos _ ?_ _
    rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
    refine Finset.prod_pos fun i _ => ?_
    simp only [Function.comp_apply, hu, Function.update_apply]
    split_ifs
    · simpa using hε
    · simp
  all_goals simp [Basis.unitsSMul_apply, hu, Units.smul_def]

variable {x : M} {B B' : Basis (Fin 3) ℝ (TangentSpace I x)}
  (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) (h0 : B 0 = D.field x)
  (e0 : B' 0 = ε⁻¹ • B 0) (e1 : B' 1 = B 1) (e2 : B' 2 = B 2)

include hB h0 e0 e1 e2 in
/-- A stretched one-form takes on the stretched frame the values of the form on the frame. -/
theorem stretchForm_zero_frame (hε : ε ≠ 0) (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W)
    (i : Fin 3) : D.stretchForm ε 0 a x ![B' i] = a x ![B i] := by
  have key : ∀ j, D.stretchForm ε 0 a x ![B j] = if j = 0 then ε • a x ![B 0] else a x ![B j] :=
    fun j => by
      simp only [stretchForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, wedgeForm_zero_frame hB h0, contractForm_apply, ← h0]
      split_ifs with h
      · subst h
        module
      · simp
  fin_cases i
  · have h : ![B' 0] = Function.update ![B 0] 0 (ε⁻¹ • B 0) := by
      funext j
      fin_cases j
      simp [e0]
    change D.stretchForm ε 0 a x ![B' 0] = a x ![B 0]
    rw [h, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self_iff.mpr (by simp),
      key, if_pos rfl, smul_smul, inv_mul_cancel₀ hε, one_smul]
  · simpa [e1] using key 1
  · simpa [e2] using key 2

include hB h0 e0 e1 e2 in
/-- A stretched two-form takes on the stretched frame the values of the form on the frame. -/
theorem stretchForm_one_frame (hε : ε ≠ 0) (b : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] W)
    (i : Fin 3) :
    D.stretchForm ε 1 b x ![B' (i + 1), B' (i + 2)] = b x ![B (i + 1), B (i + 2)] := by
  have key : ∀ j k, D.stretchForm ε 1 b x ![B j, B k] =
      b x ![B j, B k] + (ε - 1) • ((if j = 0 then b x ![B 0, B k] else 0) -
        if k = 0 then b x ![B 0, B j] else 0) := fun j k => by
    simp only [stretchForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, wedgeForm_one_frame hB h0, contractForm_apply, ← h0]
  fin_cases i
  · change D.stretchForm ε 1 b x ![B' 1, B' 2] = b x ![B 1, B 2]
    simp [e1, e2, key]
  · change D.stretchForm ε 1 b x ![B' 2, B' 0] = b x ![B 2, B 0]
    have h : ![B' 2, B' 0] = Function.update ![B 2, B 0] 1 (ε⁻¹ • B 0) := by
      funext j
      fin_cases j <;> simp [e0, e2]
    rw [h, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self_iff.mpr (by simp),
      key, swap_two (b x) (B 0) (B 2)]
    simp only [show (2 : Fin 3) ≠ 0 by decide, if_false, if_true, zero_sub]
    match_scalars
    field_simp
    ring
  · change D.stretchForm ε 1 b x ![B' 0, B' 1] = b x ![B 0, B 1]
    have h : ![B' 0, B' 1] = Function.update ![B 0, B 1] 0 (ε⁻¹ • B 0) := by
      funext j
      fin_cases j <;> simp [e0, e1]
    rw [h, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self_iff.mpr (by simp),
      key]
    simp only [show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, sub_zero]
    match_scalars
    field_simp
    ring

include hB h0 e0 e1 e2 in
/-- A stretched three-form takes on the stretched frame the value of the form on the frame. -/
theorem stretchForm_two_frame (hε : ε ≠ 0) (c : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W) :
    D.stretchForm ε 2 c x ![B' 0, B' 1, B' 2] = c x ![B 0, B 1, B 2] := by
  have h : ![B' 0, B' 1, B' 2] = Function.update ![B 0, B 1, B 2] 0 (ε⁻¹ • B 0) := by
    funext j
    fin_cases j <;> simp [e0, e1, e2]
  rw [h, ContinuousAlternatingMap.map_update_smul, Function.update_eq_self_iff.mpr (by simp)]
  simp only [stretchForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, wedgeForm_two_frame hB h0, contractForm_apply, ← h0]
  match_scalars
  field_simp
  ring

variable (hg : D.IsStretched g₂ ε) (hε : 0 < ε)

include h3 hg hε in
/-- **The stretched star of a one-form.** -/
theorem hodgeStar_stretch_one (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) :
    Manifold.hodgeStar g₂ o 2 (D.stretchForm ε 0 a) =
      D.stretchForm ε 1 (Manifold.hodgeStar g o 2 a) := by
  funext x
  obtain ⟨B, B', ⟨hB, ho, h0⟩, ⟨hB', ho'⟩, e0, e1, e2⟩ := hg.exists_frame h3 hε x
  refine ext_two B' fun i => ?_
  rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis g₂ o h3 B' hB' ho',
    stretchForm_zero_frame hB h0 e0 e1 e2 hε.ne', stretchForm_one_frame hB h0 e0 e1 e2 hε.ne',
    Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho]

include h3 hg hε in
/-- **The stretched star of a two-form.** -/
theorem hodgeStar_stretch_two (b : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] W) :
    Manifold.hodgeStar g₂ o 1 (D.stretchForm ε 1 b) =
      D.stretchForm ε 0 (Manifold.hodgeStar g o 1 b) := by
  funext x
  obtain ⟨B, B', ⟨hB, ho, h0⟩, ⟨hB', ho'⟩, e0, e1, e2⟩ := hg.exists_frame h3 hε x
  refine ext_one B' fun i => ?_
  rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g₂ o h3 B' hB' ho',
    stretchForm_one_frame hB h0 e0 e1 e2 hε.ne', stretchForm_zero_frame hB h0 e0 e1 e2 hε.ne',
    Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho]

include h3 hg hε in
/-- The stretched star of a three-form. -/
theorem hodgeStar_stretch_three (c : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W) :
    Manifold.hodgeStar g₂ o 0 (D.stretchForm ε 2 c) = Manifold.hodgeStar g o 0 c := by
  funext x
  obtain ⟨B, B', ⟨hB, ho, h0⟩, ⟨hB', ho'⟩, e0, e1, e2⟩ := hg.exists_frame h3 hε x
  refine ext_zero ?_
  rw [Manifold.hodgeStar_three_form_apply_orthonormal_basis g₂ o h3 B' hB' ho',
    stretchForm_two_frame hB h0 e0 e1 e2 hε.ne',
    Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3 B hB ho]

variable {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} (hstar : HasSmoothStar g o W)
  (hF : ∀ (x : M) (v : TangentSpace I x), twistedCurvature Φ x (D.field x) v = 0)
  (hΦ : Manifold.IsSmoothForm I Φ)

/-- The smooth pairs of the calculus sent to the pairs of forms of the stretched metric. -/
def stretchEmbed (D : FibreData g o) (h3 : finrank ℝ E = 3) (hstar : HasSmoothStar g o W)
    (hF : ∀ (x : M) (v : TangentSpace I x), twistedCurvature Φ x (D.field x) v = 0)
    (hΦ : Manifold.IsSmoothForm I Φ) (ε : ℝ) :
    valuedForms I M W 1 × valuedForms I M W 3 →ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W) :=
  ((valuedForms I M W 1).subtype ∘ₗ (D.calculus h3 hstar hF hΦ).stretch ε 0).prodMap
    ((valuedForms I M W 3).subtype ∘ₗ (D.calculus h3 hstar hF hΦ).stretch ε 2)

include h3 hg hε hstar hF hΦ in
/-- The stretched pairs are in the domain of the operator of the stretched metric. -/
theorem stretchEmbed_mem_twistedPairs (p : valuedForms I M W 1 × valuedForms I M W 3) :
    D.stretchEmbed h3 hstar hF hΦ ε p ∈ twistedPairs g₂ o W := by
  set C := D.calculus h3 hstar hF hΦ with hC
  refine ⟨⟨(C.stretch ε 0 p.1).2, (C.stretch ε 2 p.2).2⟩, ?_, ?_⟩
  · change Manifold.hodgeStar g₂ o 2 (D.stretchForm ε 0 p.1.1) ∈ valuedForms I M W 2
    rw [hodgeStar_stretch_one h3 hg hε]
    exact (C.stretch ε 1 (C.star 1 2 p.1)).2
  · change Manifold.hodgeStar g₂ o 0 (D.stretchForm ε 2 p.2.1) ∈ valuedForms I M W 0
    rw [hodgeStar_stretch_three h3 hg hε]
    exact (C.star 3 0 p.2).2

include h3 hg hε hstar hF hΦ in
/-- **The twisted operator of a stretched metric** is the stretched operator of the calculus. -/
theorem twistedSignature_stretchEmbed (p : valuedForms I M W 1 × valuedForms I M W 3) :
    twistedSignature Φ g₂ o
        ⟨_, stretchEmbed_mem_twistedPairs (W := W) h3 hg hε hstar hF hΦ p⟩ =
      D.stretchEmbed h3 hstar hF hΦ ε
        ((D.calculus h3 hstar hF hΦ).stretchedSignature ε p) := by
  set C := D.calculus h3 hstar hF hΦ with hC
  have hv : ∀ (k : ℕ) (u : ℝ) (β : valuedForms I M W (k + 1)),
      ((C.stretch u k β : valuedForms I M W (k + 1)) :
        (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) = D.stretchForm u k β.1 :=
    fun k u β => rfl
  have hinv : ∀ (k : ℕ) (β : valuedForms I M W (k + 1)),
      C.stretch ε k (C.stretch ε⁻¹ k β) = β := fun k β => by
    rw [C.stretch_stretch, mul_inv_cancel₀ hε.ne', C.stretch_one]
  change (Manifold.hodgeStar g₂ o 1 (C.d 1 (C.stretch ε 0 p.1)).1 -
      twistedExtDeriv Φ (Manifold.hodgeStar g₂ o 0 (D.stretchForm ε 2 p.2.1)),
    twistedExtDeriv Φ (Manifold.hodgeStar g₂ o 2 (D.stretchForm ε 0 p.1.1))) =
    ((C.stretch ε 0 (C.stretchedSignature ε p).1).1,
      (C.stretch ε 2 (C.stretchedSignature ε p).2).1)
  rw [← hinv 1 (C.d 1 (C.stretch ε 0 p.1)), hv, hodgeStar_stretch_two h3 hg hε,
    hodgeStar_stretch_three h3 hg hε, hodgeStar_stretch_one h3 hg hε]
  simp only [CircleCalculus.stretchedSignature, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_sub,
    hinv, Submodule.coe_sub]
  rfl

end FibreData

end Gauge

end
