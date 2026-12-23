import Canon.Lemmas.Links2.AlgebraicConcordance.Admissible
import Canon.Lemmas.Links2.AlgebraicConcordance.Signature
import Canon.Published2.AlgebraicConcordance.Signature
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Milnor signatures of admissible forms

Isometric admissible forms have the same Milnor signatures; the signatures are additive, and those
of a metabolic form vanish.
-/

open Polynomial TensorProduct Module

noncomputable section

namespace Published2.AlgebraicConcordance

section Ring

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {B : LinearMap.BilinForm R M} {B' : LinearMap.BilinForm R N}

/-- The equation of the isometric structure. -/
theorem apply_isometricStructure (hB : (B - B.flip).IsPerfPair) (u v : M) :
    (B - B.flip) (isometricStructure B hB u) v = B u v := by
  exact LinearMap.congr_fun ((B - B.flip).apply_symm_toPerfPair_self (B u)) v

/-- The operator `2 s - 1` takes the skew part to the symmetric part. -/
theorem apply_two_mul_isometricStructure_sub_one (hB : (B - B.flip).IsPerfPair) (u v : M) :
    (B - B.flip) ((2 * isometricStructure B hB - 1) u) v = (B + B.flip) u v := by
  have h : (2 * isometricStructure B hB - 1) u =
      isometricStructure B hB u + isometricStructure B hB u - u := by
    rw [two_mul]
    rfl
  rw [h, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, apply_isometricStructure]
  change B u v + B u v - (B u v - B v u) = B u v + B v u
  ring

/-- The operator is determined by this equation. -/
theorem eq_two_mul_isometricStructure_sub_one (hB : (B - B.flip).IsPerfPair) {x : End R M}
    (h : ∀ u v, (B - B.flip) (x u) v = (B + B.flip) u v) : x = 2 * isometricStructure B hB - 1 := by
  refine LinearMap.ext fun u => (B - B.flip).toPerfPair.injective (LinearMap.ext fun v => ?_)
  exact (h u v).trans (apply_two_mul_isometricStructure_sub_one hB u v).symm

/-- The operator `2 s - 1` is skew for the symmetric part. -/
theorem apply_skew (hB : (B - B.flip).IsPerfPair) (u v : M) :
    (B + B.flip) ((2 * isometricStructure B hB - 1) u) v =
      (B + B.flip) u ((-(2 * isometricStructure B hB - 1)) v) := by
  set x := 2 * isometricStructure B hB - 1
  have h1 := apply_two_mul_isometricStructure_sub_one hB v (x u)
  have h2 := apply_two_mul_isometricStructure_sub_one hB u (x v)
  change B (x v) (x u) - B (x u) (x v) = B v (x u) + B (x u) v at h1
  change B (x u) (x v) - B (x v) (x u) = B u (x v) + B (x v) u at h2
  rw [LinearMap.neg_apply, map_neg]
  change B (x u) v + B v (x u) = -(B u (x v) + B (x v) u)
  rw [← h2, add_comm, ← h1, neg_sub]

end Ring

variable {F U W : Type*} [Field F] [Algebra F ℝ] [AddCommGroup U] [Module F U] [AddCommGroup W]
  [Module F W] {B : LinearMap.BilinForm F U} {B' : LinearMap.BilinForm F W}

/-- The Milnor signature is the signature on a primary component over the real numbers. -/
theorem milnorSignature_eq {F U : Type*} [Field F] [Algebra F ℝ] [AddCommGroup U] [Module F U]
    (B : LinearMap.BilinForm F U) (hB : IsAdmissible B) (z : ℂ) :
    milnorSignature B hB z = componentSignature (B.baseChange ℝ)
      ((2 * isometricStructure B hB.1 - 1).baseChange ℝ) z :=
  rfl

/-- The base change of the transposed form. -/
theorem baseChange_add_flip (B : LinearMap.BilinForm F U) :
    B.baseChange ℝ + (B.baseChange ℝ).flip = (B + B.flip).baseChange ℝ := by
  ext u v
  simp [add_smul]

/-- The operator stays skew over the real numbers. -/
theorem baseChange_skew (hB : IsAdmissible B) (u v : ℝ ⊗[F] U) :
    (B.baseChange ℝ + (B.baseChange ℝ).flip)
      ((2 * isometricStructure B hB.1 - 1).baseChange ℝ u) v =
    (B.baseChange ℝ + (B.baseChange ℝ).flip) u
      ((-(2 * isometricStructure B hB.1 - 1).baseChange ℝ) v) := by
  rw [baseChange_add_flip]
  induction u with
  | zero => simp
  | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a u =>
    induction v with
    | zero => simp
    | add v v' h h' => simp only [map_add, h, h']
    | tmul b v =>
      rw [LinearMap.neg_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, map_neg, LinearMap.BilinForm.baseChange_tmul,
        apply_skew hB.1, LinearMap.neg_apply, map_neg, neg_smul]

/-- A nondegenerate form stays nondegenerate over the real numbers. -/
theorem nondegenerate_baseChange [FiniteDimensional F U] {S : LinearMap.BilinForm F U}
    (hS : S.Nondegenerate) : (S.baseChange ℝ).Nondegenerate := by
  classical
  let b := finBasis F U
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b] at hS
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Algebra.TensorProduct.basis ℝ b)]
  have h : LinearMap.BilinForm.toMatrix (Algebra.TensorProduct.basis ℝ b) (S.baseChange ℝ) =
      (algebraMap F ℝ).mapMatrix (LinearMap.BilinForm.toMatrix b S) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Algebra.smul_def]
  rw [h, ← RingHom.map_det]
  exact (_root_.map_ne_zero _).2 hS

/-- **Isometric forms** have the same Milnor signatures. -/
theorem milnorSignature_congr (hB : IsAdmissible B) (hB' : IsAdmissible B') (e : U ≃ₗ[F] W)
    (h : ∀ u v, B' (e u) (e v) = B u v) (z : ℂ) :
    milnorSignature B' hB' z = milnorSignature B hB z := by
  have hx : 2 * isometricStructure B' hB'.1 - 1 = e.conj (2 * isometricStructure B hB.1 - 1) := by
    refine (eq_two_mul_isometricStructure_sub_one hB'.1 fun u v => ?_).symm
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    have := apply_two_mul_isometricStructure_sub_one hB.1 u v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change B' (e _) (e v) - B' (e v) (e _) = B' (e u) (e v) + B' (e v) (e u)
    rw [h, h, h, h]
    exact this
  rw [milnorSignature_eq, milnorSignature_eq]
  refine componentSignature_congr (e.baseChange F ℝ U W) (fun u => ?_) (fun u => ?_) z
  · have (u v : ℝ ⊗[F] U) : B'.baseChange ℝ (e.baseChange F ℝ U W u) (e.baseChange F ℝ U W v) =
        B.baseChange ℝ u v := by
      induction u with
      | zero => simp
      | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | tmul a u =>
        induction v with
        | zero => simp
        | add v v' h h' => simp only [map_add, h, h']
        | tmul b v =>
          rw [LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
            LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h]
    exact this u u
  · rw [hx]
    induction u with
    | zero => simp
    | add u u' h h' => simp only [map_add, h, h']
    | tmul a u => simp

/-- The Milnor signatures of the negative of a form. -/
theorem milnorSignature_neg (hB : IsAdmissible B) (hB' : IsAdmissible (-B)) (z : ℂ) :
    milnorSignature (-B) hB' z = -milnorSignature B hB z := by
  have hx : 2 * isometricStructure (-B) hB'.1 - 1 = 2 * isometricStructure B hB.1 - 1 := by
    refine (eq_two_mul_isometricStructure_sub_one hB'.1 fun u v => ?_).symm
    have := apply_two_mul_isometricStructure_sub_one hB.1 u v
    change -B _ v - -B v _ = -B u v + -B v u
    change B _ v - B v _ = B u v + B v u at this
    rw [← neg_add, ← this]
    ring
  have hb : (-B).baseChange ℝ = -B.baseChange ℝ := by
    ext u v
    simp
  rw [milnorSignature_eq, milnorSignature_eq, hx, hb, componentSignature_neg]

/-- The Milnor signatures of an orthogonal sum. -/
theorem milnorSignature_orthogonalSum (hB : IsAdmissible B) (hB' : IsAdmissible B')
    (h : IsAdmissible (B.orthogonalSum B')) (z : ℂ) :
    milnorSignature (B.orthogonalSum B') h z =
      milnorSignature B hB z + milnorSignature B' hB' z := by
  have := hB.finiteDimensional
  have := hB'.finiteDimensional
  have hx : 2 * isometricStructure (B.orthogonalSum B') h.1 - 1 =
      (2 * isometricStructure B hB.1 - 1).prodMap (2 * isometricStructure B' hB'.1 - 1) := by
    refine (eq_two_mul_isometricStructure_sub_one h.1 fun u v => ?_).symm
    have h1 := apply_two_mul_isometricStructure_sub_one hB.1 u.1 v.1
    have h2 := apply_two_mul_isometricStructure_sub_one hB'.1 u.2 v.2
    change B _ v.1 - B v.1 _ = B u.1 v.1 + B v.1 u.1 at h1
    change B' _ v.2 - B' v.2 _ = B' u.2 v.2 + B' v.2 u.2 at h2
    change B _ v.1 + B' _ v.2 - (B v.1 _ + B' v.2 _) =
      B u.1 v.1 + B' u.2 v.2 + (B v.1 u.1 + B' v.2 u.2)
    rw [add_sub_add_comm, add_add_add_comm, ← h1, ← h2]
    rfl
  rw [milnorSignature_eq, milnorSignature_eq, milnorSignature_eq,
    ← componentSignature_orthogonalSum]
  refine (componentSignature_congr (TensorProduct.prodRight F ℝ ℝ U W) (fun u => ?_) (fun u => ?_)
    z).symm
  · have (u v : ℝ ⊗[F] (U × W)) : ((B.baseChange ℝ).orthogonalSum (B'.baseChange ℝ))
        (TensorProduct.prodRight F ℝ ℝ U W u) (TensorProduct.prodRight F ℝ ℝ U W v) =
        (B.orthogonalSum B').baseChange ℝ u v := by
      induction u with
      | zero => simp
      | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | tmul a u =>
        induction v with
        | zero => simp
        | add v v' h h' => simp only [map_add, h, h']
        | tmul b v => simp [add_smul]
    exact this u u
  · rw [hx]
    generalize 2 * isometricStructure B hB.1 - 1 = x, 2 * isometricStructure B' hB'.1 - 1 = x'
    induction u with
    | zero => simp
    | add u u' h h' => simp only [map_add, h, h']
    | tmul a u => simp

omit [Algebra F ℝ] in
/-- A subspace of half the dimension on which the form vanishes is invariant. -/
theorem apply_mem_of_isotropic (hB : IsAdmissible B) {P : Submodule F U}
    (h0 : ∀ u ∈ P, ∀ v ∈ P, B u v = 0) (hd : 2 * finrank F P = finrank F U) {u : U} (hu : u ∈ P) :
    (2 * isometricStructure B hB.1 - 1) u ∈ P := by
  have := hB.finiteDimensional
  have hA := nondegenerate_of_isPerfPair hB.1
  have h1 : P = LinearMap.BilinForm.orthogonal (B - B.flip) P := by
    refine Submodule.eq_of_le_of_finrank_eq (fun u hu v hv => ?_) ?_
    · exact (congrArg₂ (· - ·) (h0 v hv u hu) (h0 u hu v hv)).trans (sub_zero 0)
    · rw [LinearMap.BilinForm.finrank_orthogonal hA]
      omega
  rw [h1]
  intro v hv
  have h2 := apply_two_mul_isometricStructure_sub_one hB.1 u v
  set x := 2 * isometricStructure B hB.1 - 1
  change B (x u) v - B v (x u) = B u v + B v u at h2
  change B v (x u) - B (x u) v = 0
  rw [← neg_sub, h2, h0 u hu v hv, h0 v hv u hu, add_zero, neg_zero]

/-- **Metabolic forms** have vanishing Milnor signatures. -/
theorem milnorSignature_eq_zero_of_isotropic (hB : IsAdmissible B) {P : Submodule F U}
    (h0 : ∀ u ∈ P, ∀ v ∈ P, B u v = 0) (hd : 2 * finrank F P = finrank F U) (z : ℂ) :
    milnorSignature B hB z = 0 := by
  have := hB.finiteDimensional
  have hi : Function.Injective (P.subtype.baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ P.injective_subtype
  rw [milnorSignature_eq]
  refine componentSignature_eq_zero_of_isotropic (P := LinearMap.range (P.subtype.baseChange ℝ))
    ?_ (baseChange_skew hB) ?_ ?_ ?_ z
  · rw [baseChange_add_flip]
    exact nondegenerate_baseChange (nondegenerate_of_isPerfPair hB.2)
  · rintro _ ⟨u, rfl⟩
    induction u with
    | zero => simp
    | add u u' h h' =>
      rw [map_add, map_add]
      exact add_mem h h'
    | tmul a u => exact ⟨a ⊗ₜ ⟨_, apply_mem_of_isotropic hB h0 hd u.2⟩, rfl⟩
  · have (u v : ℝ ⊗[F] P) : B.baseChange ℝ (P.subtype.baseChange ℝ u) (P.subtype.baseChange ℝ v) =
        0 := by
      induction u with
      | zero => simp
      | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h', add_zero]
      | tmul a u =>
        induction v with
        | zero => simp
        | add v v' h h' => simp only [map_add, h, h', add_zero]
        | tmul b v => simp [h0 _ u.2 _ v.2]
    rintro _ ⟨u, rfl⟩
    exact this u u
  · rw [LinearMap.finrank_range_of_inj hi, finrank_baseChange, finrank_baseChange, hd]

end Published2.AlgebraicConcordance
