/-
The dual of a comodule over a Hopf algebra, and the dual representation of the dual Hopf algebra.
-/
import Canon.Hopf.Representation
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Comodule.FunctionalAction

/-!
# Duals of comodules and dual representations

Let `A` be a Hopf algebra over a field `k` with antipode `S`.  A finite-dimensional right
comodule `X` with matrix of coefficients `c` in a basis has a dual comodule: the dual space with
the matrix of coefficients `(S (c j i))`, the transpose of `c` with the antipode applied to its
entries (`FDComod.IsComatrix.transpose_antipode`, `FDComod.nonempty_hasRightDual`).  A linear
form `φ` on `A` acts on every comodule by `x ↦ (id ⊗ φ) (coact x)` (`FDComod.act`).

* `FDComod.act_ofMatrix_single`: on the comodule of a matrix `c`, the form `φ` acts by the
  matrix `(φ (c i j))`.
* `FDComod.toDual_act_transpose_antipode`: the coaction of the dual comodule is determined by
  `⟨φ • f, x⟩ = ⟨f, (φ ∘ S) • x⟩` for `f` in the dual, `x` in `X` and `φ` a form on `A`.
* `FDComod.dualAlgRep M`: a comodule `M` as a representation of the convolution algebra
  `Hopf.Dual k A` of the forms on `A`.
* `FDComod.isRepHom_toDual_dualRep`: for a finite-dimensional Hopf algebra, whose dual is a Hopf
  algebra with antipode `φ ↦ φ ∘ S`, the representation of the dual Hopf algebra on the dual
  comodule is the dual, in the sense of `Hopf.dualRep`, of its representation on the comodule;
  `FDComod.bijective_toDual` is the bijectivity of the comparison map.
-/

open scoped TensorProduct

universe u v

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A] {d : ℕ}

/-- On the comodule of a matrix of coefficients `c`, a linear form `φ` acts by the matrix
`(φ (c i j))`: the `j`-th basis vector goes to the vector with coordinates `φ (c i j)`. -/
theorem act_ofMatrix_single (φ : A →ₗ[k] k) (c : Fin d → Fin d → A)
    (hc : IsComatrix (k := k) c) (j i : Fin d) :
    act φ (ofMatrix c hc) (Pi.single j (1 : k)) i = φ (c i j) := by
  rw [act_apply, ofMatrix_coact_single]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The action of a linear form on the comodule of a matrix, in coordinates. -/
theorem act_ofMatrix_apply (φ : A →ₗ[k] k) (c : Fin d → Fin d → A)
    (hc : IsComatrix (k := k) c) (x : Fin d → k) (i : Fin d) :
    act φ (ofMatrix c hc) x i = ∑ j, φ (c i j) * x j := by
  have hx : x = ∑ j, x j • (Pi.single j (1 : k) : Fin d → k) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, act_ofMatrix_single, smul_eq_mul, mul_comm]

/-- A scalar multiple of a linear form acts by the scalar multiple. -/
theorem act_smul (a : k) (φ : A →ₗ[k] k) (M : FDComod k A) : act (a • φ) M = a • act φ M := by
  ext m
  rw [act_apply, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    act_apply]

/-- A finite-dimensional right comodule as a representation of the convolution algebra of the
linear forms on the coalgebra: the form `φ` acts by `x ↦ (id ⊗ φ) (coact x)`. -/
noncomputable def dualAlgRep (M : FDComod k A) : Hopf.Dual k A →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap
    { toFun := fun f => act (Hopf.Dual.linearEquiv k A f) M
      map_add' := fun f g => by rw [map_add, act_add]
      map_smul' := fun a f => by rw [map_smul, act_smul, RingHom.id_apply] }
    (act_counit M)
    (fun f g => (act_comp_act (Hopf.Dual.linearEquiv k A f) (Hopf.Dual.linearEquiv k A g) M).symm)

/-- The identification of `kᵈ` with its dual space by the standard basis is the dot product:
`⟨f, x⟩ = ∑ i, f i * x i`. -/
theorem toDual_basisFun_apply (k : Type u) [Field k] {d : ℕ} (f x : Fin d → k) :
    (Pi.basisFun k (Fin d)).toDual f x = ∑ i, f i * x i := by
  have hx : x = ∑ i, x i • (Pi.basisFun k (Fin d)) i := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Module.Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, mul_comm]

/-- The identification of `kᵈ` with its dual space by the standard basis is bijective. -/
theorem bijective_toDual (k : Type u) [Field k] (d : ℕ) :
    Function.Bijective (Pi.basisFun k (Fin d)).toDual :=
  (Pi.basisFun k (Fin d)).toDualEquiv.bijective

end Coalgebra

section Hopf

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A] {d : ℕ}
  {c : Fin d → Fin d → A}

/-- The dual comodule of the comodule `X` of a matrix of coefficients `c` over a Hopf algebra
with antipode `S`: on the comodule of the matrix `(S (c j i))`, read as the dual space of `X`
through the standard basis, a linear form `φ` on the Hopf algebra acts by
`⟨φ • f, x⟩ = ⟨f, (φ ∘ S) • x⟩`. -/
theorem toDual_act_transpose_antipode (hc : IsComatrix (k := k) c) (φ : A →ₗ[k] k)
    (f x : Fin d → k) :
    (Pi.basisFun k (Fin d)).toDual
        (act φ (ofMatrix (fun i j => HopfAlgebra.antipode k (c j i)) hc.transpose_antipode) f) x =
      (Pi.basisFun k (Fin d)).toDual f
        (act (φ ∘ₗ HopfAlgebra.antipode k) (ofMatrix c hc) x) := by
  rw [toDual_basisFun_apply, toDual_basisFun_apply]
  have h₁ : ∀ i, act φ (ofMatrix (fun i j => HopfAlgebra.antipode k (c j i))
      hc.transpose_antipode) f i * x i = ∑ j, φ (HopfAlgebra.antipode k (c j i)) * f j * x i := by
    intro i
    rw [act_ofMatrix_apply, Finset.sum_mul]
  have h₂ : ∀ j, f j * act (φ ∘ₗ HopfAlgebra.antipode k) (ofMatrix c hc) x j =
      ∑ i, φ (HopfAlgebra.antipode k (c j i)) * f j * x i := by
    intro j
    rw [act_ofMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply]
    ring
  rw [Finset.sum_congr rfl fun i _ => h₁ i, Finset.sum_congr rfl fun j _ => h₂ j,
    Finset.sum_comm]

end Hopf

section FiniteHopf

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {d : ℕ} {c : Fin d → Fin d → A}

/-- **The dual comodule and the dual representation** (the remark after the construction of the
dual representation in Etingof, Gelaki, Nikshych and Ostrik).  Let `A` be a finite-dimensional
Hopf algebra, so that the forms on `A` are a Hopf algebra with antipode `φ ↦ φ ∘ S`, and let `X`
be the comodule of a matrix of coefficients `c`.  The identification of `kᵈ` with the dual space
of `X` by the standard basis intertwines the representation of the dual Hopf algebra on the dual
comodule, the comodule of the matrix `(S (c j i))`, with the dual `Hopf.dualRep` of its
representation on `X`. -/
theorem isRepHom_toDual_dualRep (hc : IsComatrix (k := k) c) :
    Hopf.IsRepHom
      (dualAlgRep (ofMatrix (fun i j => HopfAlgebra.antipode k (c j i)) hc.transpose_antipode))
      (Hopf.dualRep (R := k) (A := Hopf.Dual k A) (dualAlgRep (ofMatrix c hc)))
      (Pi.basisFun k (Fin d)).toDual := by
  intro φ
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  exact toDual_act_transpose_antipode hc (Hopf.Dual.linearEquiv k A φ) f x

end FiniteHopf

end FDComod
