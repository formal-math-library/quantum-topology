/-
Properties of the clasp element, of full twist forms, of clasp forms and of ad-invariant bilinear
forms.
-/
import Canon.Hopf.Clasp
import Canon.Lemmas.Hopf.TwistForm


/-!
# The clasp element, full twist forms and clasp forms: basic properties

* `Hopf.claspElement_tmul`, `Hopf.claspElement_one`: the clasp element of a pure tensor and of
  `1 ⊗ 1`; `(ε ⊗ id)(c) = (id ⊗ ε)(c) = 1` for a universal R-matrix.
* `Hopf.IsFullTwistForms.apply_one`: full twist forms of a ribbon Hopf algebra take the value `1`
  at `1`; `Hopf.isFullTwistForms_one_iff`: the case `R = 1 ⊗ 1`.
* `Hopf.IsClaspForm.bijective`, `Hopf.IsClaspForm.unique`: a clasp form makes the clasp element
  non-degenerate, and it is unique.
* `Hopf.isAdInvariant₂_counit_mul_iff`: the form `(a, b) ↦ ε(a) f(b)` is ad-invariant exactly
  when `f` is; `Hopf.isAdInvariant₂_of_commutative`.
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The clasp element -/

/-- The clasp element of a pure tensor: for `R = a ⊗ b` it is `S(a) S(b) ⊗ a b`. -/
theorem claspElement_tmul (a b : A) :
    claspElement k (a ⊗ₜ[k] b) = (antipode k a * antipode k b) ⊗ₜ[k] (a * b) := by
  rw [claspElement, TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.rTensor_tmul, antipode_mul_antidistrib]

/-- The clasp element of `R = 1 ⊗ 1` is `1 ⊗ 1`. -/
theorem claspElement_one : claspElement k (1 : A ⊗[k] A) = 1 := by
  rw [Algebra.TensorProduct.one_def, claspElement_tmul, antipode_one, one_mul]

/-- The clasp element of a triangular structure is `1 ⊗ 1`. -/
theorem IsTriangular.claspElement_eq_one {R : A ⊗[k] A} (hR : IsTriangular k R) :
    claspElement k R = 1 := by
  rw [claspElement, hR.flip_mul, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
    antipode_one]

/-- `(ε ⊗ id)(c) = 1` for the clasp element `c` of a universal R-matrix. -/
theorem IsUniversalRMatrix.lid_counit_rTensor_claspElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    TensorProduct.lid k A ((counit (R := k) (A := A)).rTensor A (claspElement k R)) = 1 := by
  have h : (counit (R := k) (A := A)) ∘ₗ antipode k = counit (R := k) (A := A) := by
    ext x
    simp
  rw [claspElement, lid_rTensor_rTensor, h, ← counitLeft_apply, map_mul, counitLeft_comm,
    hR.counitRight_eq_one, hR.counitLeft_eq_one, one_mul]

/-- `(id ⊗ ε)(c) = 1` for the clasp element `c` of a universal R-matrix. -/
theorem IsUniversalRMatrix.rid_counit_lTensor_claspElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    TensorProduct.rid k A ((counit (R := k) (A := A)).lTensor A (claspElement k R)) = 1 := by
  have h : ∀ Z : A ⊗[k] A,
      TensorProduct.rid k A ((counit (R := k) (A := A)).lTensor A ((antipode k).rTensor A Z)) =
        antipode k (counitRight k A Z) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [claspElement, h, map_mul, ← counitLeft_comm, TensorProduct.comm_comm,
    hR.counitLeft_eq_one, hR.counitRight_eq_one, one_mul, antipode_one]

/-! ### Full twist forms -/

/-- `ε((T ⊗ id)(Z)) = T((id ⊗ ε)(Z))`. -/
theorem counit_lid_rTensor (T : A →ₗ[k] k) (Z : A ⊗[k] A) :
    counit (R := k) (TensorProduct.lid k A (T.rTensor A Z)) =
      T (TensorProduct.rid k A ((counit (R := k) (A := A)).lTensor A Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Full twist forms of a ribbon Hopf algebra take the value `1` at `1`. -/
theorem IsFullTwistForms.apply_one {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (h : IsFullTwistForms k R v Tp Tm) : Tp 1 = 1 ∧ Tm 1 = 1 := by
  have hv := h.isRibbonElement
  have hR := hv.toIsUniversalRMatrix
  have hu : counit (R := k) (Ring.inverse v) = 1 := by
    have h1 := congrArg (counit (R := k)) (Ring.mul_inverse_cancel v hv.isUnit_ribbon)
    rwa [Bialgebra.counit_mul, hv.counit_eq, one_mul, Bialgebra.counit_one] at h1
  constructor
  · have h1 := congrArg (counit (R := k)) h.apply_pos
    rwa [counit_lid_rTensor, hR.rid_counit_lTensor_claspElement, hv.counit_eq] at h1
  · have h1 := congrArg (counit (R := k)) h.apply_neg
    rwa [counit_lid_rTensor, hR.rid_counit_lTensor_claspElement, hu] at h1

/-- For `R = 1 ⊗ 1`, two linear forms are full twist forms for `v` exactly when `v` is a ribbon
element for `1 ⊗ 1`, the forms are ad-invariant and take the values `T₊(1) 1 = v` and
`T₋(1) 1 = v⁻¹`. -/
theorem isFullTwistForms_one_iff (v : A) (Tp Tm : A →ₗ[k] k) :
    IsFullTwistForms k (1 : A ⊗[k] A) v Tp Tm ↔
      IsRibbonElement k (1 : A ⊗[k] A) v ∧ IsAdInvariant k Tp ∧ IsAdInvariant k Tm ∧
        Tp 1 • (1 : A) = v ∧ Tm 1 • (1 : A) = Ring.inverse v := by
  have h : ∀ T : A →ₗ[k] k,
      TensorProduct.lid k A (T.rTensor A (claspElement k (1 : A ⊗[k] A))) = T 1 • (1 : A) := by
    intro T
    rw [claspElement_one, Algebra.TensorProduct.one_def]
    simp
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rw [h] at h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, by rw [h, h3], by rw [h, h4]⟩

/-- For a triangular structure `R`, where `R₂₁ R = 1` and `1` is a ribbon element, the counit,
taken twice, is a pair of full twist forms for `v = 1`. -/
theorem IsTriangular.isFullTwistForms_counit {R : A ⊗[k] A} (hR : IsTriangular k R) :
    IsFullTwistForms k R (1 : A) (counit (R := k) (A := A)) (counit (R := k) (A := A)) := by
  have h : ∀ T : A →ₗ[k] k,
      TensorProduct.lid k A (T.rTensor A (claspElement k R)) = T 1 • (1 : A) := by
    intro T
    rw [hR.claspElement_eq_one, Algebra.TensorProduct.one_def]
    simp
  refine ⟨isRibbonElement_one_iff.mpr hR, isAdInvariant_counit, isAdInvariant_counit, ?_, ?_⟩
  · rw [h]
    simp
  · rw [h]
    simp

/-! ### Clasp forms -/

/-- If a clasp form exists, the contraction `f ↦ (f ⊗ id)(c)` with the clasp element is
bijective: the clasp element is non-degenerate. -/
theorem IsClaspForm.bijective {R : A ⊗[k] A} {L : A →ₗ[k] A →ₗ[k] k} (hL : IsClaspForm k R L) :
    Function.Bijective (fun f : Module.Dual k A =>
      TensorProduct.lid k A (f.rTensor A (claspElement k R))) := by
  have h : ∀ (p : Module.Dual k A) (x : A) (Z : A ⊗[k] A),
      p (TensorProduct.rid k A ((L.flip x).lTensor A Z)) =
        L (TensorProduct.lid k A (p.rTensor A Z)) x := by
    intro p x Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  constructor
  · intro p q hpq
    ext x
    have hp := h p x (claspElement k R)
    have hq := h q x (claspElement k R)
    rw [(hL x).2] at hp hq
    rw [hp, hq]
    exact congrArg (fun y => L y x) hpq
  · intro x
    exact ⟨L x, (hL x).1⟩

/-- A clasp form is unique. -/
theorem IsClaspForm.unique {R : A ⊗[k] A} {L L' : A →ₗ[k] A →ₗ[k] k} (hL : IsClaspForm k R L)
    (hL' : IsClaspForm k R L') : L = L' := by
  ext x : 1
  apply hL.bijective.1
  show TensorProduct.lid k A ((L x).rTensor A (claspElement k R)) =
    TensorProduct.lid k A ((L' x).rTensor A (claspElement k R))
  rw [(hL x).1, (hL' x).1]

/-- On the ground ring with `R = 1 ⊗ 1`, multiplication is a clasp form. -/
theorem isClaspForm_self : IsClaspForm k (1 : k ⊗[k] k) (LinearMap.mul k k) := by
  intro x
  rw [claspElement_one, Algebra.TensorProduct.one_def]
  constructor <;> simp

/-! ### Ad-invariant bilinear forms -/

/-- The form `(a, b) ↦ ε(a) f(b)` evaluated on the diagonal action of a two-tensor. -/
theorem lift_counit_mul_map_adjoint (f : A →ₗ[k] k) (a b : A) (Q : A ⊗[k] A) :
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) f)
        (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) Q) =
      counit (R := k) a * f (adjoint k (counitLeft k A Q) b) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', counitLeft_tmul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, isAdInvariant_counit p a]
    ring
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]

/-- The form `(a, b) ↦ ε(a) f(b)` is ad-invariant exactly when the linear form `f` is. -/
theorem isAdInvariant₂_counit_mul_iff (f : A →ₗ[k] k) :
    IsAdInvariant₂ k ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) f) ↔
      IsAdInvariant k f := by
  constructor
  · intro h x b
    have h1 := h x 1 b
    rw [lift_counit_mul_map_adjoint, counitLeft_comul] at h1
    simpa using h1
  · intro h x a b
    rw [lift_counit_mul_map_adjoint, counitLeft_comul, h x b]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    ring

/-- On a commutative Hopf algebra every bilinear form is ad-invariant. -/
theorem isAdInvariant₂_of_commutative {B : Type*} [CommRing B] [HopfAlgebra k B]
    (L : B →ₗ[k] B →ₗ[k] k) : IsAdInvariant₂ k L := by
  intro x a b
  have h : ∀ Q : B ⊗[k] B,
      TensorProduct.lift L (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) Q) =
        counit (R := k) (counitLeft k B Q) * L a b := by
    intro Q
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        adjoint_of_commutative, map_smul, LinearMap.smul_apply, smul_eq_mul, counitLeft_tmul]
      ring
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  rw [h, counitLeft_comul]

/-- An ad-invariant bilinear form `L` gives the ad-invariant linear form `L(·, 1)`. -/
theorem IsAdInvariant₂.isAdInvariant_flip_one {L : A →ₗ[k] A →ₗ[k] k} (hL : IsAdInvariant₂ k L) :
    IsAdInvariant k (L.flip 1) := by
  intro x a
  have h : ∀ Q : A ⊗[k] A,
      TensorProduct.lift L (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip 1) Q) =
        L (adjoint k (counitRight k A Q) a) 1 := by
    intro Q
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        adjoint_one_right, Algebra.algebraMap_eq_smul_one, map_smul, counitRight_tmul,
        LinearMap.smul_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have h1 := hL x a 1
  rw [h, counitRight_comul] at h1
  exact h1

end Hopf
