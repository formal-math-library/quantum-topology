import Canon.Lemmas.Lie.ClassicalRMatrix.Operator
import Canon.Lemmas.Lie.YangBaxterTriple
import Canon.Lie.Casimir
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The operator of a tensor for a bilinear form

A bilinear form `B` turns `a ⊗ b` into the operator `x ↦ B a x • b`. For a nondegenerate invariant
symmetric form this identifies the solutions `r` of the classical Yang-Baxter equation whose
symmetric part is the Casimir tensor with the operators satisfying the Cayley equations.

## Main results

* `LieAlgebra.BelavinDrinfeld.isClassicalYangBaxter_and_iff`: the translation.
-/

noncomputable section

open TensorProduct Module

namespace LinearMap.BilinForm

section Module

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (B : LinearMap.BilinForm K M)

/-- The operator `x ↦ B a x • b` of the tensor `a ⊗ b`. -/
def tensorOperator : M ⊗[K] M →ₗ[K] Module.End K M :=
  dualTensorHom K M M ∘ₗ LinearMap.rTensor M B

@[simp]
theorem tensorOperator_tmul (a b x : M) : B.tensorOperator (a ⊗ₜ b) x = B a x • b := by
  simp [tensorOperator]

variable {B}

/-- The transpose is the operator of the flipped tensor. -/
theorem apply_tensorOperator_comm (hs : B.IsSymm) (t : M ⊗[K] M) (x y : M) :
    B (B.tensorOperator (TensorProduct.comm K M M t) x) y = B x (B.tensorOperator t y) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, tensorOperator_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hs.eq b x]
    ring
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]

variable [FiniteDimensional K M]

/-- A nondegenerate form identifies tensors with operators. -/
theorem tensorOperator_bijective (hB : Function.Bijective B) :
    Function.Bijective B.tensorOperator := by
  have h : B.tensorOperator =
      ((LinearEquiv.rTensor M (LinearEquiv.ofBijective B hB)).trans
        (dualTensorHomEquiv K M M)).toLinearMap := by
    ext a b x
    simp
  rw [h]
  exact LinearEquiv.bijective _

open LieAlgebra in
/-- The Casimir tensor is the tensor of the identity. -/
theorem tensorOperator_casimirTensor (hB : Function.Bijective B) :
    B.tensorOperator (casimirTensor B) = 1 := by
  rw [casimirTensor, dif_pos hB, tensorOperator, LinearMap.comp_apply,
    ← LinearMap.rTensor_comp_apply]
  have h : B ∘ₗ (LinearEquiv.ofBijective B hB).symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun φ ↦ (LinearEquiv.ofBijective B hB).apply_symm_apply φ
  rw [h, LinearMap.rTensor_id, LinearMap.id_apply]
  exact (dualTensorHomEquiv K M M).apply_symm_apply LinearMap.id

open LieAlgebra in
/-- The symmetrisation is the Casimir tensor when the operator and its transpose add up to one. -/
theorem add_comm_eq_casimirTensor_iff (hB : Function.Bijective B) (hs : B.IsSymm)
    (t : M ⊗[K] M) :
    t + TensorProduct.comm K M M t = casimirTensor B ↔
      ∀ x y, B (B.tensorOperator t x) y + B x (B.tensorOperator t y) = B x y := by
  rw [← (tensorOperator_bijective hB).injective.eq_iff, tensorOperator_casimirTensor hB, map_add]
  constructor
  · intro h x y
    rw [← apply_tensorOperator_comm hs, ← LinearMap.add_apply, ← map_add, ← LinearMap.add_apply, h,
      Module.End.one_apply]
  · intro h
    refine LinearMap.ext fun x ↦ hB.injective (LinearMap.ext fun y ↦ ?_)
    rw [LinearMap.add_apply, map_add, LinearMap.add_apply, apply_tensorOperator_comm hs,
      Module.End.one_apply]
    exact h x y

end Module

end LinearMap.BilinForm

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g] {B : LinearMap.BilinForm K g}

/-- The pairing of triple tensors with three vectors. -/
def pairTriple (B : LinearMap.BilinForm K g) (x y z : g) : g ⊗[K] (g ⊗[K] g) →ₗ[K] K :=
  LinearMap.mul' K K ∘ₗ TensorProduct.map (B.flip x)
    (LinearMap.mul' K K ∘ₗ TensorProduct.map (B.flip y) (B.flip z))

@[simp]
theorem pairTriple_tmul (x y z a b d : g) :
    pairTriple B x y z (a ⊗ₜ (b ⊗ₜ d)) = B a x * (B b y * B d z) := by
  simp [pairTriple]

variable [FiniteDimensional K g]

/-- A triple tensor pairing to zero with all vectors is zero. -/
theorem eq_zero_of_pairTriple (hB : B.Nondegenerate) {t : g ⊗[K] (g ⊗[K] g)}
    (h : ∀ x y z, pairTriple B x y z t = 0) : t = 0 := by
  classical
  let p := Module.finBasis K g
  let q := LinearMap.BilinForm.dualBasis (LinearMap.BilinForm.flip B)
    ((LinearMap.BilinForm.nondegenerate_flip_iff).2 hB) p
  have hq : ∀ i j, B (p j) (q i) = if j = i then 1 else 0 := fun i j ↦ by
    have := LinearMap.BilinForm.apply_dualBasis_left (B := LinearMap.BilinForm.flip B)
      ((LinearMap.BilinForm.nondegenerate_flip_iff).2 hB) p i j
    rwa [LinearMap.BilinForm.flip_apply] at this
  refine (p.tensorProduct (p.tensorProduct p)).ext_elem fun i ↦ ?_
  rw [map_zero, Finsupp.zero_apply, ← h (q i.1) (q i.2.1) (q i.2.2)]
  have key : (p.tensorProduct (p.tensorProduct p)).coord i =
      pairTriple B (q i.1) (q i.2.1) (q i.2.2) := by
    refine (p.tensorProduct (p.tensorProduct p)).ext fun ⟨a, b, d⟩ ↦ ?_
    rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply', pairTriple_tmul,
      hq, hq, hq, Module.Basis.coord_apply]
    obtain ⟨i₁, i₂, i₃⟩ := i
    rw [show p a ⊗ₜ[K] (p b ⊗ₜ[K] p d) = (p.tensorProduct (p.tensorProduct p)) (a, b, d) by simp,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Prod.mk.injEq, ← ite_and, ite_mul, one_mul, zero_mul]
  exact LinearMap.congr_fun key t

omit [FiniteDimensional K g] in
/-- The contractions of the three brackets. -/
theorem pairTriple_legBracketOne (hs : B.IsSymm) (x y z : g) (s t : g ⊗[K] g) :
    pairTriple B x y z (legBracketOne K s t) =
      B ⁅B.tensorOperator (TensorProduct.comm K g g s) y,
        B.tensorOperator (TensorProduct.comm K g g t) z⁆ x := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_lie]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, lie_add]
    | tmul e f =>
      simp only [legBracketOne_tmul, pairTriple_tmul, TensorProduct.comm_tmul,
        LinearMap.BilinForm.tensorOperator_tmul, smul_lie, lie_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hs.eq b y, hs.eq f z]
      ring

omit [FiniteDimensional K g] in
theorem pairTriple_legBracketTwo (hs : B.IsSymm) (x y z : g) (s t : g ⊗[K] g) :
    pairTriple B x y z (legBracketTwo K s t) =
      B ⁅B.tensorOperator s x, B.tensorOperator (TensorProduct.comm K g g t) z⁆ y := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_lie]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, lie_add]
    | tmul e f =>
      simp only [legBracketTwo_tmul, pairTriple_tmul, TensorProduct.comm_tmul,
        LinearMap.BilinForm.tensorOperator_tmul, smul_lie, lie_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, hs.eq f z]
      ring

omit [FiniteDimensional K g] in
theorem pairTriple_legBracketThree (x y z : g) (s t : g ⊗[K] g) :
    pairTriple B x y z (legBracketThree K s t) =
      B ⁅B.tensorOperator s x, B.tensorOperator t y⁆ z := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_lie]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, lie_add]
    | tmul e f =>
      simp only [legBracketThree_tmul, pairTriple_tmul,
        LinearMap.BilinForm.tensorOperator_tmul, smul_lie, lie_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      ring

/-- A solution of the classical Yang-Baxter equation with symmetric part the Casimir tensor is
the same as an operator with the Cayley equations. -/
theorem isClassicalYangBaxter_and_iff (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hinv : B.lieInvariant g) (r : g ⊗[K] g) :
    (IsClassicalYangBaxter K r ∧ r + TensorProduct.comm K g g r = casimirTensor B) ↔
      IsCayley B (B.tensorOperator r) := by
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  set F := B.tensorOperator r
  set G := B.tensorOperator (TensorProduct.comm K g g r)
  have hassoc : ∀ a b c : g, B ⁅a, b⁆ c = B a ⁅b, c⁆ := fun a b c ↦ by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, neg_neg]
  have htr : ∀ a b, B (G a) b = B a (F b) := LinearMap.BilinForm.apply_tensorOperator_comm hs r
  -- the contraction of the equation, given the symmetric part
  have key : (∀ a b, B (F a) b + B a (F b) = B a b) → ∀ x y z,
      pairTriple B x y z (classicalYangBaxter K r) =
        B (⁅F x, F y⁆ - F (⁅F x, y⁆ + ⁅x, F y⁆ - ⁅x, y⁆)) z := by
    intro hsym x y z
    have hG : ∀ a, G a = a - F a := fun a ↦ hbij.injective <| LinearMap.ext fun b ↦ by
      rw [htr, map_sub, LinearMap.sub_apply, ← hsym a b]; ring
    rw [classicalYangBaxter_eq_triple, yangBaxterTriple, map_add, map_add,
      pairTriple_legBracketOne hs, pairTriple_legBracketTwo hs, pairTriple_legBracketThree]
    change B ⁅G y, G z⁆ x + B ⁅F x, G z⁆ y + B ⁅F x, F y⁆ z = _
    have h1 : B ⁅G y, G z⁆ x = B (F ⁅x, G y⁆) z := by
      rw [hs.eq, ← hassoc, hs.eq, htr, hs.eq]
    have h2 : B ⁅F x, G z⁆ y = B (F ⁅y, F x⁆) z := by
      rw [hs.eq, ← hassoc, hs.eq, htr, hs.eq]
    rw [h1, h2, hG y, ← lie_skew (F x) y]
    simp only [lie_sub, map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.neg_apply]
    ring
  constructor
  · rintro ⟨hr, hsym⟩
    have hsym' := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).1 hsym
    refine ⟨fun x y ↦ ?_, hsym'⟩
    rw [← sub_eq_zero]
    refine hbij.injective (LinearMap.ext fun z ↦ ?_)
    rw [map_zero, LinearMap.zero_apply, ← key hsym' x y z, hr, map_zero]
  · intro hF
    refine ⟨eq_zero_of_pairTriple hB fun x y z ↦ ?_,
      (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).2 hF.form_map⟩
    rw [key hF.form_map, hF.lie_map, sub_self, map_zero, LinearMap.zero_apply]

omit [FiniteDimensional K g] in
/-- An automorphism keeping the form conjugates the operator. -/
theorem tensorOperator_map (φ : g ≃ₗ⁅K⁆ g) (hφ : ∀ x y, B (φ x) (φ y) = B x y)
    (r : g ⊗[K] g) :
    B.tensorOperator (TensorProduct.map (φ : g →ₗ[K] g) (φ : g →ₗ[K] g) r) =
      φ.toLinearEquiv.conj (B.tensorOperator r) := by
  refine LinearMap.ext fun x ↦ ?_
  change _ = φ (B.tensorOperator r (φ.symm x))
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.BilinForm.tensorOperator_tmul,
      LinearMap.BilinForm.tensorOperator_tmul, map_smul]
    congr 1
    conv_lhs => rw [← φ.apply_symm_apply x]
    exact hφ a _

end LieAlgebra.BelavinDrinfeld
