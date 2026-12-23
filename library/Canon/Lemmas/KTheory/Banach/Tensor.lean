/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RelativeClass
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The product on equivariant `K_0` of two commuting maps

Let two equivariant algebra maps `f : A → R` and `g : B → R` have commuting images.  For
idempotent matrices `e` over `A` and `d` over `B` the matrix with the entries `f(e) g(d)` is an
idempotent over `R` for the tensor product of the representations.  This gives a biadditive map
of equivariant `K_0`, natural in the three algebras and symmetric.

## Main results

* `KTheory.k0Product`: the product.
* `KTheory.k0Product_idemClass`: its value on the classes of idempotents.
* `KTheory.map_k0Product`, `KTheory.k0Product_map`: its naturality.
* `KTheory.k0Product_comm`: its symmetry.
-/

open Matrix
open scoped Kronecker

namespace KTheory

variable {G : Type*} [Group G] {A B R : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
  [Algebra ℂ B] [Semiring R] [Algebra ℂ R]
  {ι κ μ ι' κ' μ' : Type*}

section Matrix

variable (f : A →ₐ[ℂ] R) (g : B →ₐ[ℂ] R)

/-- The matrix with the entries `f(a_{ij}) g(b_{kl})`. -/
def tensorMatrix (a : Matrix κ ι A) (b : Matrix κ' ι' B) : Matrix (κ × κ') (ι × ι') R :=
  Matrix.of fun p q => f (a p.1 q.1) * g (b p.2 q.2)

/-- The entries of a tensor product of matrices. -/
@[simp]
theorem tensorMatrix_apply (a : Matrix κ ι A) (b : Matrix κ' ι' B) (p : κ × κ') (q : ι × ι') :
    tensorMatrix f g a b p q = f (a p.1 q.1) * g (b p.2 q.2) := rfl

variable {f g}

/-- For commuting images the product of tensor products is the tensor product of the products. -/
theorem tensorMatrix_mul [Fintype ι] [Fintype ι'] (hfg : ∀ a b, Commute (f a) (g b))
    (a : Matrix κ ι A) (a' : Matrix ι μ A) (b : Matrix κ' ι' B) (b' : Matrix ι' μ' B) :
    tensorMatrix f g a b * tensorMatrix f g a' b' = tensorMatrix f g (a * a') (b * b') := by
  ext p q
  simp only [Matrix.mul_apply, tensorMatrix_apply, Fintype.sum_prod_type, map_sum, map_mul,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact (hfg (a' j q.1) (b p.2 k)).symm.mul_mul_mul_comm _ _

/-- The tensor product of scalar matrices is the Kronecker product. -/
theorem tensorMatrix_map_algebraMap (u : Matrix κ ι ℂ) (v : Matrix κ' ι' ℂ) :
    tensorMatrix f g (u.map (algebraMap ℂ A)) (v.map (algebraMap ℂ B)) =
      (u ⊗ₖ v).map (algebraMap ℂ R) := by
  ext p q
  simp

end Matrix

section Rep

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The tensor product of two representations. -/
def tensorRep (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ) :
    G →* Matrix (ι × κ) (ι × κ) ℂ where
  toFun g := ρ g ⊗ₖ π g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, mul_kronecker_mul]

/-- The values of a tensor product of representations. -/
@[simp]
theorem tensorRep_apply (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ) (g : G) :
    tensorRep ρ π g = ρ g ⊗ₖ π g := rfl

/-- The tensor product of continuous representations is continuous. -/
theorem continuous_tensorRep [TopologicalSpace G] {ρ : G →* Matrix ι ι ℂ}
    {π : G →* Matrix κ κ ℂ} (hρ : Continuous ρ) (hπ : Continuous π) :
    Continuous (tensorRep ρ π) :=
  continuous_matrix fun p q =>
    (hρ.matrix_elem p.1 q.1).mul (hπ.matrix_elem p.2 q.2)

end Rep

variable {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)} {σR : G →* (R →ₐ[ℂ] R)}
  {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

/-- The hypotheses of the product: two equivariant maps with commuting images. -/
structure IsCommutingPair (σA : G →* (A →ₐ[ℂ] A)) (σB : G →* (B →ₐ[ℂ] B))
    (σR : G →* (R →ₐ[ℂ] R)) (f : A →ₐ[ℂ] R) (g : B →ₐ[ℂ] R) : Prop where
  /-- The images commute. -/
  commute : ∀ a b, Commute (f a) (g b)
  /-- The first map is equivariant. -/
  equivariant_left : ∀ x a, f (σA x a) = σR x (f a)
  /-- The second map is equivariant. -/
  equivariant_right : ∀ x b, g (σB x b) = σR x (g b)

variable (h : IsCommutingPair σA σB σR f g)

include h in
/-- The tensor product of intertwiners is an intertwiner. -/
theorem Intertwines.tensor {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ} {u : Matrix κ ι A} {v : Matrix κ' ι' B}
    (hu : Intertwines σA π ρ u) (hv : Intertwines σB π' ρ' v) :
    Intertwines σR (tensorRep π π') (tensorRep ρ ρ') (tensorMatrix f g u v) := fun x => by
  have hmap : (tensorMatrix f g u v).map (σR x) =
      tensorMatrix f g (u.map (σA x)) (v.map (σB x)) := by
    ext p q
    simp [h.equivariant_left, h.equivariant_right]
  rw [hmap, tensorRep_apply, tensorRep_apply,
    ← tensorMatrix_map_algebraMap (f := f) (g := g) (π x) (π' x),
    ← tensorMatrix_map_algebraMap (f := f) (g := g) (ρ x) (ρ' x), tensorMatrix_mul h.commute,
    tensorMatrix_mul h.commute, hu x, hv x]

include h in
omit [DecidableEq ι] [DecidableEq ι'] in
/-- The tensor product of idempotents is idempotent. -/
theorem isIdempotentElem_tensorMatrix {e : Matrix ι ι A} {d : Matrix ι' ι' B}
    (he : IsIdempotentElem e) (hd : IsIdempotentElem d) :
    IsIdempotentElem (tensorMatrix f g e d) := by
  rw [IsIdempotentElem, tensorMatrix_mul h.commute, he.eq, hd.eq]

include h in
/-- Tensor products of equivalent idempotents are equivalent. -/
theorem IdemEquiv.tensor {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ} {e : Matrix ι ι A} {e' : Matrix κ κ A}
    {d : Matrix ι' ι' B} {d' : Matrix κ' κ' B} (he : IdemEquiv σA ρ e π e')
    (hd : IdemEquiv σB ρ' d π' d') :
    IdemEquiv σR (tensorRep ρ ρ') (tensorMatrix f g e d) (tensorRep π π')
      (tensorMatrix f g e' d') := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := he
  obtain ⟨u', v', h₁', h₂', h₃', h₄'⟩ := hd
  exact ⟨tensorMatrix f g u u', tensorMatrix f g v v',
    by rw [tensorMatrix_mul h.commute, h₁, h₁'], by rw [tensorMatrix_mul h.commute, h₂, h₂'],
    h₃.tensor h h₃', h₄.tensor h h₄'⟩

variable [TopologicalSpace G]

/-- The class of the tensor product of two idempotent matrices. -/
noncomputable def tensorClass (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) {e : Matrix ι ι A}
    (he : IsIdempotentElem e) (heq : Intertwines σA ρ ρ e) (π : G →* Matrix κ κ ℂ)
    (hπ : Continuous π) {d : Matrix κ κ B} (hd : IsIdempotentElem d)
    (hdq : Intertwines σB π π d) : equivariantK0 σR :=
  idemClass σR (tensorRep ρ π) (continuous_tensorRep hρ hπ) (tensorMatrix f g e d)
    (isIdempotentElem_tensorMatrix h he hd) (heq.tensor h hdq)

/-- Equivalent factors give the same class. -/
theorem tensorClass_congr {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι A}
    (he : IsIdempotentElem e) (heq : Intertwines σA ρ ρ e) {π : G →* Matrix κ κ ℂ}
    (hπ : Continuous π) {d : Matrix κ κ B} (hd : IsIdempotentElem d)
    (hdq : Intertwines σB π π d) {ρ' : G →* Matrix ι' ι' ℂ} (hρ' : Continuous ρ')
    {e' : Matrix ι' ι' A} (he' : IsIdempotentElem e') (heq' : Intertwines σA ρ' ρ' e')
    {π' : G →* Matrix κ' κ' ℂ} (hπ' : Continuous π') {d' : Matrix κ' κ' B}
    (hd' : IsIdempotentElem d') (hdq' : Intertwines σB π' π' d')
    (h₁ : IdemEquiv σA ρ e ρ' e') (h₂ : IdemEquiv σB π d π' d') :
    tensorClass h ρ hρ he heq π hπ hd hdq = tensorClass h ρ' hρ' he' heq' π' hπ' hd' hdq' :=
  idemClass_congr _ _ _ _ _ _ (h₁.tensor h h₂)

/-- The class is additive in the first factor. -/
theorem tensorClass_fromBlocks {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι A}
    (he : IsIdempotentElem e) (heq : Intertwines σA ρ ρ e) {ρ' : G →* Matrix ι' ι' ℂ}
    (hρ' : Continuous ρ') {e' : Matrix ι' ι' A} (he' : IsIdempotentElem e')
    (heq' : Intertwines σA ρ' ρ' e') {π : G →* Matrix κ κ ℂ} (hπ : Continuous π)
    {d : Matrix κ κ B} (hd : IsIdempotentElem d) (hdq : Intertwines σB π π d) :
    tensorClass h (blockRep ρ ρ') (continuous_blockRep hρ hρ') (isIdempotentElem_fromBlocks he he')
        (heq.fromBlocks intertwines_zero intertwines_zero heq') π hπ hd hdq =
      tensorClass h ρ hρ he heq π hπ hd hdq + tensorClass h ρ' hρ' he' heq' π hπ hd hdq := by
  rw [tensorClass, tensorClass, tensorClass,
    ← idemClass_fromBlocks _ _ _ _ (Intertwines.tensor h heq hdq) (Intertwines.tensor h heq' hdq)]
  refine idemClass_congr _ _ _ _ _ _ ?_
  let a := (Equiv.sumProdDistrib ι ι' κ).symm
  have hM : fromBlocks (tensorMatrix f g e d) 0 0 (tensorMatrix f g e' d) =
      (tensorMatrix f g (fromBlocks e 0 0 e') d).submatrix a a := by
    ext (p | p) (q | q) <;> simp [a]
  have hrep : ∀ x, blockRep (tensorRep ρ π) (tensorRep ρ' π) x =
      (tensorRep (blockRep ρ ρ') π x).submatrix a a := by
    intro x
    ext (p | p) (q | q) <;> simp [a]
  rw [hM, funext hrep]
  exact idemEquiv_submatrix a
    (isIdempotentElem_tensorMatrix h (isIdempotentElem_fromBlocks he he') hd)
    ((heq.fromBlocks intertwines_zero intertwines_zero heq').tensor h hdq)

/-- The class is additive in the second factor. -/
theorem tensorClass_fromBlocks_right {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι A} (he : IsIdempotentElem e) (heq : Intertwines σA ρ ρ e)
    {π : G →* Matrix κ κ ℂ} (hπ : Continuous π) {d : Matrix κ κ B} (hd : IsIdempotentElem d)
    (hdq : Intertwines σB π π d) {π' : G →* Matrix κ' κ' ℂ} (hπ' : Continuous π')
    {d' : Matrix κ' κ' B} (hd' : IsIdempotentElem d') (hdq' : Intertwines σB π' π' d') :
    tensorClass h ρ hρ he heq (blockRep π π') (continuous_blockRep hπ hπ')
        (isIdempotentElem_fromBlocks hd hd')
        (hdq.fromBlocks intertwines_zero intertwines_zero hdq') =
      tensorClass h ρ hρ he heq π hπ hd hdq + tensorClass h ρ hρ he heq π' hπ' hd' hdq' := by
  rw [tensorClass, tensorClass, tensorClass,
    ← idemClass_fromBlocks _ _ _ _ (Intertwines.tensor h heq hdq) (Intertwines.tensor h heq hdq')]
  refine idemClass_congr _ _ _ _ _ _ ?_
  let a := (Equiv.prodSumDistrib ι κ κ').symm
  have hM : fromBlocks (tensorMatrix f g e d) 0 0 (tensorMatrix f g e d') =
      (tensorMatrix f g e (fromBlocks d 0 0 d')).submatrix a a := by
    ext (p | p) (q | q) <;> simp [a]
  have hrep : ∀ x, blockRep (tensorRep ρ π) (tensorRep ρ π') x =
      (tensorRep ρ (blockRep π π') x).submatrix a a := by
    intro x
    ext (p | p) (q | q) <;> simp [a]
  rw [hM, funext hrep]
  exact idemEquiv_submatrix a
    (isIdempotentElem_tensorMatrix h he (isIdempotentElem_fromBlocks hd hd'))
    (heq.tensor h (hdq.fromBlocks intertwines_zero intertwines_zero hdq'))

omit [Fintype ι] [DecidableEq ι] in
/-- The matrix of a sum is equivalent to the block diagonal matrix. -/
theorem idemEquiv_sum_blocks {T : Type*} [Semiring T] [Algebra ℂ T] {σ : G →* (T →ₐ[ℂ] T)}
    (P Q : EquivariantIdempotent σ) :
    IdemEquiv σ (P.sum Q).rep (P.sum Q).matrix (blockRep P.rep Q.rep)
      (fromBlocks P.matrix 0 0 Q.matrix) :=
  (idemEquiv_submatrix finSumFinEquiv.symm
    (isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem)
    (Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero Q.equivariant)).symm

/-- The product with one idempotent. -/
noncomputable def productRight (P : EquivariantIdempotent σA) :
    equivariantK0 σB →+ equivariantK0 σR :=
  equivariantK0.lift
    (fun Q => tensorClass h P.rep P.continuous_rep P.isIdempotentElem P.equivariant Q.rep
      Q.continuous_rep Q.isIdempotentElem Q.equivariant)
    (fun _ _ hQ => tensorClass_congr h _ _ _ _ _ _ _ _ _ _ _ _
      (IdemEquiv.refl P.isIdempotentElem P.equivariant) hQ)
    (fun Q Q' => (tensorClass_congr h _ _ _ _ _ _ _ _ _ _ _ _
      (IdemEquiv.refl P.isIdempotentElem P.equivariant) (idemEquiv_sum_blocks Q Q')).trans
      (tensorClass_fromBlocks_right h _ _ _ _ _ _ _ _ _))

/-- The biadditive product on equivariant `K_0` of two equivariant maps with commuting images. -/
noncomputable def k0Product : equivariantK0 σA →+ equivariantK0 σB →+ equivariantK0 σR :=
  equivariantK0.lift (productRight h)
    (fun P P' hP => AlgAction.k0_hom_ext fun Q => by
      simp only [productRight, equivariantK0.lift_of]
      exact tensorClass_congr h _ _ _ _ _ _ _ _ _ _ _ _ hP
        (IdemEquiv.refl Q.isIdempotentElem Q.equivariant))
    (fun P P' => AlgAction.k0_hom_ext fun Q => by
      simp only [productRight, equivariantK0.lift_of, AddMonoidHom.add_apply]
      exact (tensorClass_congr h _ _ _ _ _ _ _ _ _ _ _ _ (idemEquiv_sum_blocks P P')
        (IdemEquiv.refl Q.isIdempotentElem Q.equivariant)).trans
        (tensorClass_fromBlocks h _ _ _ _ _ _ _ _ _))

/-- The product of the classes of two equivariant idempotents. -/
theorem k0Product_of (P : EquivariantIdempotent σA) (Q : EquivariantIdempotent σB) :
    k0Product h (equivariantK0.of P) (equivariantK0.of Q) =
      tensorClass h P.rep P.continuous_rep P.isIdempotentElem P.equivariant Q.rep
        Q.continuous_rep Q.isIdempotentElem Q.equivariant := by
  simp [k0Product, productRight]

/-- The product of the classes of idempotent matrices on finite index types. -/
theorem k0Product_idemClass {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {e : Matrix ι ι A}
    (he : IsIdempotentElem e) (heq : Intertwines σA ρ ρ e) {π : G →* Matrix κ κ ℂ}
    (hπ : Continuous π) {d : Matrix κ κ B} (hd : IsIdempotentElem d)
    (hdq : Intertwines σB π π d) :
    k0Product h (idemClass σA ρ hρ e he heq) (idemClass σB π hπ d hd hdq) =
      idemClass σR (tensorRep ρ π) (continuous_tensorRep hρ hπ) (tensorMatrix f g e d)
        (isIdempotentElem_tensorMatrix h he hd) (heq.tensor h hdq) :=
  (k0Product_of h _ _).trans (tensorClass_congr h _ _ _ _ _ _ hρ he heq hπ hd hdq
    (idemEquiv_numbered σA hρ he heq).symm (idemEquiv_numbered σB hπ hd hdq).symm)

/-- The product is natural in the target. -/
theorem map_k0Product {S : Type*} [Semiring S] [Algebra ℂ S] {σS : G →* (S →ₐ[ℂ] S)}
    (q : R →ₐ[ℂ] S) (hq : ∀ x r, q (σR x r) = σS x (q r))
    (h' : IsCommutingPair σA σB σS (q.comp f) (q.comp g)) (a : equivariantK0 σA)
    (b : equivariantK0 σB) :
    equivariantK0.map q hq (k0Product h a b) = k0Product h' a b := by
  revert b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map q hq).comp (k0Product h a)) (ψ := k0Product h' a) fun Q => ?_)
  revert a
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map q hq).comp ((k0Product h).flip (equivariantK0.of Q)))
    (ψ := (k0Product h').flip (equivariantK0.of Q)) fun P => ?_)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, k0Product_of, tensorClass,
    map_idemClass]
  exact idemClass_of_eq _ _ _ _ _ (by ext; simp)

/-- The product is natural in the factors. -/
theorem k0Product_map {A' B' : Type*} [Semiring A'] [Algebra ℂ A'] [Semiring B'] [Algebra ℂ B']
    {σA' : G →* (A' →ₐ[ℂ] A')} {σB' : G →* (B' →ₐ[ℂ] B')} (p : A' →ₐ[ℂ] A)
    (hp : ∀ x a, p (σA' x a) = σA x (p a)) (q : B' →ₐ[ℂ] B)
    (hq : ∀ x b, q (σB' x b) = σB x (q b))
    (h' : IsCommutingPair σA' σB' σR (f.comp p) (g.comp q)) (a : equivariantK0 σA')
    (b : equivariantK0 σB') :
    k0Product h (equivariantK0.map p hp a) (equivariantK0.map q hq b) = k0Product h' a b := by
  revert b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product h (equivariantK0.map p hp a)).comp (equivariantK0.map q hq))
    (ψ := k0Product h' a) fun Q => ?_)
  revert a
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := ((k0Product h).flip (equivariantK0.map q hq (equivariantK0.of Q))).comp
      (equivariantK0.map p hp))
    (ψ := (k0Product h').flip (equivariantK0.of Q)) fun P => ?_)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, equivariantK0.map,
    equivariantK0.lift_of, k0Product_of]
  exact idemClass_of_eq _ _ _ _ _ (by ext; rfl)

/-- The product is symmetric. -/
theorem k0Product_comm (h' : IsCommutingPair σB σA σR g f) (a : equivariantK0 σA)
    (b : equivariantK0 σB) : k0Product h' b a = k0Product h a b := by
  revert b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (k0Product h').flip a)
    (ψ := k0Product h a) fun Q => ?_)
  revert a
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := k0Product h' (equivariantK0.of Q))
    (ψ := (k0Product h).flip (equivariantK0.of Q)) fun P => ?_)
  simp only [AddMonoidHom.flip_apply, k0Product_of, tensorClass]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  let a := Equiv.prodComm (Fin Q.rank) (Fin P.rank)
  have hM : tensorMatrix g f Q.matrix P.matrix =
      (tensorMatrix f g P.matrix Q.matrix).submatrix a a := by
    ext p q
    simp [a, (h.commute _ _).eq]
  have hrep : ∀ x, tensorRep Q.rep P.rep x = (tensorRep P.rep Q.rep x).submatrix a a := by
    intro x
    ext p q
    simp [a, mul_comm]
  rw [hM, funext hrep]
  exact idemEquiv_submatrix a (isIdempotentElem_tensorMatrix h P.isIdempotentElem Q.isIdempotentElem)
    (Intertwines.tensor h P.equivariant Q.equivariant)

end KTheory
