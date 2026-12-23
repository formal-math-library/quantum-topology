/-
A unit vector field on an oriented Riemannian three-manifold and the operations on forms it gives.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Curvature
import Canon.Lemmas.Manifold.HodgeStarFrame
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Canon.Lemmas.Manifold.FormExt

/-!
# The operations of a unit field on forms

Let `X` be a unit vector field on an oriented Riemannian three-manifold, `η` its dual one-form and
let `dη = e ⋆η`.  This file has the contraction with `X`, the products with `η` and with `dη`, and
their identities with the Hodge star, all checked in an orthonormal frame that starts with `X`.

## Main results

* `Gauge.FibreData.exists_frame`: the adapted frame.
* `Gauge.FibreData.hodgeStar_wedgeForm`: `⋆(η ∧ β) = (-1) ^ k ι ⋆β`.
-/

open scoped Manifold ContDiff Bundle
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Hodge star into a wrong degree vanishes. -/
theorem hodgeStar_eq_zero_of_add_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) {k l : ℕ} (h : l + k ≠ finrank ℝ E)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) : Manifold.hodgeStar g o l η = 0 := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  change (o.toFun x).hodgeStar l (η x) = 0
  simp [Orientation.hodgeStar, h]

/-- The Hodge star is linear over functions. -/
theorem hodgeStar_fun_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) {k l : ℕ} (f : M → ℝ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    Manifold.hodgeStar g o l (fun x => f x • η x) =
      fun x => f x • Manifold.hodgeStar g o l η x := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact ((o.toFun x).hodgeStar l).map_smul (f x) (η x)

/-- A unit vector field with smooth dual form `η`, and the function `e` with `dη = e ⋆η`. -/
structure FibreData
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) where
  /-- The vector field. -/
  field : (x : M) → TangentSpace I x
  /-- The dual one-form. -/
  form : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ
  /-- The coefficient of the derivative of the form. -/
  curvature : M → ℝ
  /-- The form is dual to the field. -/
  form_apply : ∀ (x : M) (v : TangentSpace I x), form x ![v] = g.inner x (field x) v
  /-- The field has length one. -/
  inner_field : ∀ x, g.inner x (field x) (field x) = 1
  /-- The form is smooth. -/
  isSmoothForm_form : Manifold.IsSmoothForm I form
  /-- The derivative of the form is horizontal. -/
  extDeriv_form : Manifold.extDeriv I form =
    fun x => curvature x • Manifold.hodgeStar g o 2 form x
  /-- The coefficient is smooth. -/
  contMDiff_curvature : ContMDiff I 𝓘(ℝ, ℝ) ∞ curvature

namespace FibreData

variable {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} (D : FibreData g o)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The field is completed to a positively oriented orthonormal frame. -/
theorem exists_frame (h3 : finrank ℝ E = 3) (x : M) :
    ∃ B : Basis (Fin 3) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr h3.symm)).orientation = o.toFun x ∧ B 0 = D.field x := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hs : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => D.field x) :=
    orthonormal_iff_ite.mpr fun i j => by
      have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
      rw [if_pos hij]
      exact D.inner_field x
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq
    (show finrank ℝ (TangentSpace I x) = Fintype.card (Fin 3) by
      rw [Fintype.card_fin]; exact h3)
  have h0 : b 0 = D.field x := hb 0 rfl
  rcases (b.toBasis.reindex (finCongr h3.symm)).orientation_eq_or_eq_neg (o.toFun x) with h | h
  · refine ⟨b.toBasis, fun i j => ?_, h.symm, by simpa using h0⟩
    rw [OrthonormalBasis.coe_toBasis]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · obtain ⟨u, hu⟩ : ∃ u : Fin 3 → ℝˣ, u = Function.update (1 : Fin 3 → ℝˣ) 2 (-1) := ⟨_, rfl⟩
    refine ⟨b.toBasis.unitsSMul u, fun i j => ?_, ?_, ?_⟩
    · have hsq : ∀ k, (u k : ℝ) * (u k : ℝ) = 1 := fun k => by
        fin_cases k <;> simp [hu]
      have he : ∀ k, b.toBasis.unitsSMul u k = (u k : ℝ) • b k := fun k => by
        rw [Basis.unitsSMul_apply]
        simp [Units.smul_def]
      rw [he, he]
      change inner ℝ ((u i : ℝ) • b i) ((u j : ℝ) • b j) = _
      rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with hij
      · rw [hij, mul_one, hsq]
      · simp
    · have hr : (b.toBasis.unitsSMul u).reindex (finCongr h3.symm) =
          (b.toBasis.reindex (finCongr h3.symm)).unitsSMul
            (Function.update 1 (finCongr h3.symm 2) (-1)) := by
        ext i
        simp only [Basis.reindex_apply, Basis.unitsSMul_apply, hu]
        congr 1
        simp [Function.update_apply, Fin.ext_iff]
      rw [hr, Basis.orientation_neg_single, h]
    · rw [Basis.unitsSMul_apply, hu]
      simp [h0]

/-- The contraction with the field. -/
def contractForm (k : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) :
    (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W := fun x =>
  show E [⋀^Fin k]→L[ℝ] W from
    (show E [⋀^Fin (k + 1)]→L[ℝ] W from β x).curryLeft (D.field x)

/-- The product with the dual form. -/
def wedgeForm (k : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W :=
  Manifold.wedgeOne I (ContinuousLinearMap.lsmul ℝ ℝ) D.form β

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A zero-form at a point is determined by its value. -/
theorem ext_zero {x : M} {a a' : TangentSpace I x [⋀^Fin 0]→L[ℝ] W} (h : a ![] = a' ![]) :
    a = a' :=
  ContinuousAlternatingMap.eq_of_eq_vec0 (W := E) h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A one-form at a point is determined by its values on a frame. -/
theorem ext_one {x : M} (B : Basis (Fin 3) ℝ (TangentSpace I x))
    {a a' : TangentSpace I x [⋀^Fin 1]→L[ℝ] W} (h : ∀ i, a ![B i] = a' ![B i]) : a = a' :=
  ContinuousAlternatingMap.eq_of_eq_basis1 (W := E) B h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A two-form at a point is determined by its values on a frame. -/
theorem ext_two {x : M} (B : Basis (Fin 3) ℝ (TangentSpace I x))
    {a a' : TangentSpace I x [⋀^Fin 2]→L[ℝ] W}
    (h : ∀ i, a ![B (i + 1), B (i + 2)] = a' ![B (i + 1), B (i + 2)]) : a = a' :=
  ContinuousAlternatingMap.eq_of_eq_basis2 (W := E) B h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A three-form at a point is determined by its value on a frame. -/
theorem ext_three {x : M} (B : Basis (Fin 3) ℝ (TangentSpace I x))
    {a a' : TangentSpace I x [⋀^Fin 3]→L[ℝ] W}
    (h : a ![B 0, B 1, B 2] = a' ![B 0, B 1, B 2]) : a = a' :=
  ContinuousAlternatingMap.eq_of_eq_basis3 (W := E) B h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Exchanging the arguments of a two-form changes the sign. -/
theorem swap_two {x : M} (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] W) (u v : TangentSpace I x) :
    a ![v, u] = -a ![u, v] :=
  ContinuousAlternatingMap.vec2_eq_neg_swap (W := E) a u v

/-- The values of the contraction. -/
theorem contractForm_apply {k : ℕ} (β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W)
    (x : M) (v : Fin k → TangentSpace I x) :
    D.contractForm k β x v = β x (Matrix.vecCons (D.field x) v) :=
  rfl

/-- The form is one on the field. -/
theorem form_field (x : M) : D.form x ![D.field x] = 1 := by
  rw [D.form_apply, D.inner_field]

variable {D} (h3 : finrank ℝ E = 3) {x : M} {B : Basis (Fin 3) ℝ (TangentSpace I x)}
  (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) (h0 : B 0 = D.field x)

include hB h0 in
/-- The values of the dual form on an adapted frame. -/
theorem form_frame (i : Fin 3) : D.form x ![B i] = if i = 0 then 1 else 0 := by
  rw [D.form_apply, ← h0, hB]
  simp [eq_comm]

include hB h0 in
/-- The product with the dual form of a function, on an adapted frame. -/
theorem wedgeForm_zero_frame (h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W) (i : Fin 3) :
    D.wedgeForm 0 h x ![B i] = if i = 0 then h x ![] else 0 := by
  rw [wedgeForm, Manifold.wedgeOne_apply_zero, form_frame hB h0]
  split_ifs <;> simp

include hB h0 in
/-- The product with the dual form of a one-form, on an adapted frame. -/
theorem wedgeForm_one_frame (β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) (i j : Fin 3) :
    D.wedgeForm 1 β x ![B i, B j] =
      (if i = 0 then β x ![B j] else 0) - (if j = 0 then β x ![B i] else 0) := by
  rw [wedgeForm, Manifold.wedgeOne_apply_one, form_frame hB h0, form_frame hB h0]
  split_ifs <;> simp

include hB h0 in
/-- The product with the dual form of a two-form, on an adapted frame. -/
theorem wedgeForm_two_frame (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] W) :
    D.wedgeForm 2 β x ![B 0, B 1, B 2] = β x ![B 1, B 2] := by
  rw [wedgeForm, Manifold.wedgeOne_apply_two, form_frame hB h0, form_frame hB h0,
    form_frame hB h0]
  simp

variable (ho : (B.reindex (finCongr h3.symm)).orientation = o.toFun x)

include hB ho in
/-- The Hodge star of a function takes its value on a positive orthonormal frame. -/
theorem hodgeStar_zero_form_apply_frame (h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W) :
    Manifold.hodgeStar g o 3 h x ![B 0, B 1, B 2] = h x ![] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hvol := Manifold.volumeFormL_orthonormalBasis_eq_one g o h3 B hB ho (m := 3 + 0) h3.symm rfl
  have hv : (⇑B ∘ Fin.cast (rfl : 3 = 3 + 0).symm) = ![B 0, B 1, B 2] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at hvol
  change (o.toFun x).hodgeStar 3 (h x) ![B 0, B 1, B 2] = _
  simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk,
    dif_pos (h3.symm : 3 + 0 = finrank ℝ E), Fintype.sum_unique,
    ContinuousAlternatingMap.iteratedCurryLeft, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, ContinuousAlternatingMap.smulRight_apply, hvol]
  exact congrArg (h x) (Subsingleton.elim _ _)

/-- The product with the derivative of the dual form. -/
def curvForm (D : FibreData g o) : ∀ k, ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) →
    (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] W
  | 0, h => fun x => D.curvature x • Manifold.hodgeStar g o 2 (D.wedgeForm 0 h) x
  | 1, β => fun x => D.curvature x • Manifold.hodgeStar g o 3 (D.contractForm 0 β) x
  | _ + 2, _ => 0

variable (D)

omit [IsManifold I ∞ M] in
/-- Forms of degree above the dimension vanish. -/
theorem eq_zero_of_finrank_lt (h3 : finrank ℝ E = 3) {k : ℕ}
    (β : (x : M) → TangentSpace I x [⋀^Fin (k + 4)]→L[ℝ] W) : β = 0 := by
  funext x
  ext v
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine (β x).toAlternatingMap.map_linearDependent v fun hli => ?_
  have h1 := hli.fintype_card_le_finrank
  have h2 : finrank ℝ (TangentSpace I x) = 3 := h3
  simp only [Fintype.card_fin, h2] at h1
  omega

variable {D}

/-- Contracting twice with the field gives zero. -/
theorem contractForm_contractForm {k : ℕ}
    (β : (x : M) → TangentSpace I x [⋀^Fin (k + 2)]→L[ℝ] W) :
    D.contractForm k (D.contractForm (k + 1) β) = 0 := by
  funext x
  ext v
  exact (β x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)

/-- The contraction of the product of a function with the dual form. -/
theorem contractForm_wedgeForm_zero (h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W) :
    D.contractForm 0 (D.wedgeForm 0 h) = h := by
  funext x
  refine ext_zero ?_
  rw [contractForm_apply, wedgeForm, Manifold.wedgeOne_apply_zero, D.form_field]
  simp

include h3 in
/-- A form is the sum of its horizontal and its vertical part. -/
theorem contractForm_wedgeForm (k : ℕ)
    (β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) :
    D.contractForm (k + 1) (D.wedgeForm (k + 1) β) + D.wedgeForm k (D.contractForm k β) = β := by
  match k, β with
  | 0, β =>
    funext x
    obtain ⟨B, hB, -, h0⟩ := D.exists_frame h3 x
    refine ext_one B fun i => ?_
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply, ← h0,
      wedgeForm_one_frame hB h0, wedgeForm_zero_frame hB h0, contractForm_apply, ← h0]
    fin_cases i <;> simp
  | 1, β =>
    funext x
    obtain ⟨B, hB, -, h0⟩ := D.exists_frame h3 x
    refine ext_two B fun i => ?_
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply,
      wedgeForm_one_frame hB h0, contractForm_apply, contractForm_apply, ← h0, wedgeForm,
      Manifold.wedgeOne_apply_two, form_frame hB h0, form_frame hB h0, form_frame hB h0]
    fin_cases i <;> simp [swap_two (β x) (B 0) (B 2)]
  | 2, β =>
    funext x
    obtain ⟨B, hB, -, h0⟩ := D.exists_frame h3 x
    refine ext_three B ?_
    rw [eq_zero_of_finrank_lt h3 (k := 0) (D.wedgeForm 3 β)]
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, contractForm_apply,
      wedgeForm_two_frame hB h0, contractForm_apply, ← h0]
    simp
  | _ + 3, β =>
    exact (eq_zero_of_finrank_lt h3 _).trans (eq_zero_of_finrank_lt h3 β).symm

include h3 in
/-- A three-form is the product of the dual form with its contraction. -/
theorem wedgeForm_contractForm_two (β : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W) :
    D.wedgeForm 2 (D.contractForm 2 β) = β := by
  have h := contractForm_wedgeForm (D := D) h3 2 β
  have hz : D.contractForm 3 (D.wedgeForm 3 β) = 0 := by
    rw [eq_zero_of_finrank_lt h3 (k := 0) (D.wedgeForm 3 β)]
    funext x
    ext v
    rfl
  rwa [hz, zero_add] at h

include h3 in
/-- The product with the dual form squares to zero. -/
theorem wedgeForm_wedgeForm (k : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) :
    D.wedgeForm (k + 1) (D.wedgeForm k β) = 0 := by
  match k, β with
  | 0, β =>
    funext x
    obtain ⟨B, hB, -, h0⟩ := D.exists_frame h3 x
    refine ext_two B fun i => ?_
    rw [wedgeForm_one_frame hB h0, wedgeForm_zero_frame hB h0, wedgeForm_zero_frame hB h0]
    fin_cases i <;> simp
  | 1, β =>
    funext x
    obtain ⟨B, hB, -, h0⟩ := D.exists_frame h3 x
    refine ext_three B ?_
    rw [wedgeForm_two_frame hB h0, wedgeForm_one_frame hB h0]
    simp
  | _ + 2, β => exact eq_zero_of_finrank_lt h3 _

include h3 in
/-- The derivative of the dual form is horizontal. -/
theorem contractForm_curvForm_zero (h : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] W) :
    D.contractForm 1 (curvForm D 0 h) = 0 := by
  funext x
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
  refine ext_one B fun i => ?_
  have hs := Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho
    (D.wedgeForm 0 h)
  rw [contractForm_apply, curvForm, ContinuousAlternatingMap.smul_apply, ← h0]
  have h1 : Manifold.hodgeStar g o 2 (D.wedgeForm 0 h) x ![B 0, B 1] = 0 := by
    refine (hs 2).trans ?_
    rw [wedgeForm_zero_frame hB h0]
    simp
  have h2 : Manifold.hodgeStar g o 2 (D.wedgeForm 0 h) x ![B 2, B 0] = 0 := by
    refine (hs 1).trans ?_
    rw [wedgeForm_zero_frame hB h0]
    simp
  fin_cases i
  · simp [ContinuousAlternatingMap.map_eq_zero_of_eq _ ![B 0, B 0] (i := 0) (j := 1) rfl]
  · simp [h1]
  · simp [swap_two _ (B 2) (B 0), h2]

include h3 in
/-- The contraction commutes with the product with the derivative of the dual form. -/
theorem contractForm_curvForm (k : ℕ)
    (β : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] W) :
    D.contractForm (k + 2) (curvForm D (k + 1) β) = curvForm D k (D.contractForm k β) := by
  match k, β with
  | 0, β =>
    funext x
    obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
    refine ext_two B fun i => ?_
    have hs := Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho
      (D.wedgeForm 0 (D.contractForm 0 β)) i
    rw [contractForm_apply, curvForm, curvForm, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, hs, wedgeForm_zero_frame hB h0, ← h0]
    congr 1
    fin_cases i
    · simp [hodgeStar_zero_form_apply_frame h3 hB ho]
    · simp [ContinuousAlternatingMap.map_eq_zero_of_eq _ ![B 0, B 2, B 0] (i := 0) (j := 2) rfl]
    · simp [ContinuousAlternatingMap.map_eq_zero_of_eq _ ![B 0, B 0, B 1] (i := 0) (j := 1) rfl]
  | 1, β =>
    funext x
    ext v
    simp only [curvForm]
    rw [contractForm_contractForm, map_zero]
    simp [contractForm_apply]
  | _ + 2, β =>
    funext x
    ext v
    rfl

include h3 in
/-- The products with the dual form and with its derivative commute. -/
theorem wedgeForm_curvForm (k : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W) :
    D.wedgeForm (k + 2) (curvForm D k β) = curvForm D (k + 1) (D.wedgeForm k β) := by
  match k, β with
  | 0, β =>
    funext x
    obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
    refine ext_three B ?_
    rw [wedgeForm_two_frame hB h0]
    simp only [curvForm]
    rw [contractForm_wedgeForm_zero, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, hodgeStar_zero_form_apply_frame h3 hB ho]
    refine congrArg (D.curvature x • ·) ?_
    refine (Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho
      (D.wedgeForm 0 β) 0).trans ?_
    rw [wedgeForm_zero_frame hB h0]
    simp
  | _ + 1, β =>
    exact (eq_zero_of_finrank_lt h3 _).trans (eq_zero_of_finrank_lt h3 _).symm

include h3 in
/-- The Hodge star is an involution. -/
theorem hodgeStar_hodgeStar (k l : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W)
    (h : l + k = 3) (D : FibreData g o) :
    Manifold.hodgeStar g o k (Manifold.hodgeStar g o l β) = β := by
  funext x
  obtain ⟨B, hB, ho, -⟩ := D.exists_frame h3 x
  match k, l, β, h with
  | 0, 3, β, _ =>
    refine ext_zero ?_
    rw [Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3 B hB ho,
      hodgeStar_zero_form_apply_frame h3 hB ho]
  | 1, 2, β, _ =>
    refine ext_one B fun i => ?_
    rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho,
      Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho]
  | 2, 1, β, _ =>
    refine ext_two B fun i => ?_
    rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho,
      Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho]
  | 3, 0, β, _ =>
    refine ext_three B ?_
    rw [hodgeStar_zero_form_apply_frame h3 hB ho,
      Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3 B hB ho]
  | k + 4, l, β, h => omega

include h3 in
/-- **The star of a product with the dual form.** -/
theorem hodgeStar_wedgeForm (k l : ℕ) (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W)
    (h : l + (k + 1) = 3) :
    Manifold.hodgeStar g o l (D.wedgeForm k β) =
      (-1 : ℝ) ^ k • D.contractForm l (Manifold.hodgeStar g o (l + 1) β) := by
  funext x
  obtain ⟨B, hB, ho, h0⟩ := D.exists_frame h3 x
  match k, l, β, h with
  | 0, 2, β, _ =>
    refine ext_two B fun i => ?_
    rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho,
      wedgeForm_zero_frame hB h0, pow_zero, one_smul, contractForm_apply, ← h0]
    fin_cases i
    · simp [hodgeStar_zero_form_apply_frame h3 hB ho]
    · simp [ContinuousAlternatingMap.map_eq_zero_of_eq _ ![B 0, B 2, B 0] (i := 0) (j := 2) rfl]
    · simp [ContinuousAlternatingMap.map_eq_zero_of_eq _ ![B 0, B 0, B 1] (i := 0) (j := 1) rfl]
  | 1, 1, β, _ =>
    refine ext_one B fun i => ?_
    have hs := Manifold.hodgeStar_one_form_apply_orthonormal_basis g o h3 B hB ho β
    have h1 : Manifold.hodgeStar g o 2 β x ![B 2, B 0] = β x ![B 1] := hs 1
    have h2 : Manifold.hodgeStar g o 2 β x ![B 0, B 1] = β x ![B 2] := hs 2
    rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho,
      wedgeForm_one_frame hB h0, pow_one, Pi.smul_apply, neg_one_smul,
      ContinuousAlternatingMap.neg_apply, contractForm_apply, ← h0]
    fin_cases i
    · simp [ContinuousAlternatingMap.map_eq_zero_of_eq _ ![B 0, B 0] (i := 0) (j := 1) rfl]
    · simp [h2]
    · simp [swap_two _ (B 2) (B 0), h1]
  | 2, 0, β, _ =>
    refine ext_zero ?_
    rw [Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3 B hB ho,
      wedgeForm_two_frame hB h0, neg_one_sq, one_smul, contractForm_apply, ← h0]
    exact (Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 B hB ho β 0).symm
  | k + 3, l, β, h => omega

end FibreData

end Gauge

end
