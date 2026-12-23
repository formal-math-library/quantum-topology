/-
The polynomial of an open Jacobi diagram and the weight system with values in the symmetric algebra.
-/
import Canon.Lemmas.Links2.LieWeight.Labelling
import Canon.Lemmas.Links2.Proofs.ChordDiagram.TensorWeight
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Polynomial
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# The polynomial of an open Jacobi diagram

The proofs give each Jacobi diagram with free legs a polynomial over the universal ring of structure
constants of Lie algebras with an orthonormal basis: the legs of one colour become variables, those
of the other colours stay coefficients.  The official weight system has one colour of legs and
values in the symmetric algebra of a Lie algebra.  On the diagrams without closed components whose
legs all become variables it is the polynomial, up to a sign for every trivalent vertex.

## Main statements

* `Published2.Links.LieWeight.evalPoly_eq`: the polynomial is the value in the symmetric algebra.
* `Published2.Links.LieWeight.exists_lieAlgebra`: the Lie algebra with the universal structure
  constants.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.JacobiDiagram Canon.FiniteType.UniversalWeight Jacobi
open Published2.Links.Jacobi

namespace Published2.Links.LieWeight

section General

variable {S : Type*} [CommRing S] {β : Type*} [Fintype β] [DecidableEq β]
  {L : Type*} [LieRing L] [LieAlgebra S L] {B : LinearMap.BilinForm S L} {b : Module.Basis β S L}
  {T : TangleDiagram Unit} {D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) Unit}

/-- The product over the legs of an official open diagram as one over the numbered legs. -/
theorem prod_legs {M : Type*} [CommMonoid M]
    (m : Matching (T.embedSites (isPartialInv_equiv openSites)) D) (u : T.L → M) :
    ((T.legs ()).map u).prod = ∏ j, u (m.leg.symm (.inr j)) := by
  classical
  have : IsEmpty (Σ x, Fin (D.numPoints x)) :=
    ⟨fun x => by rcases x with ⟨x | x, -⟩ <;> exact x.elim0⟩
  have h : (T.legs ()).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun l => List.mem_toFinset.2 (T.mem_legs_unit l)
  rw [← List.prod_toFinset u (T.legs_nodup ()), h]
  refine (Equiv.prod_comp m.leg.symm u).symm.trans ?_
  rw [Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, one_mul]

/-- The value of an open diagram in the symmetric algebra of a Lie algebra with an orthonormal
basis, as a polynomial: the sum, over the labellings of the edges by the basis, of the products of
the structure constants and of the variables at the legs.  Every trivalent vertex gives a sign. -/
theorem equivMvPolynomial_symmetric (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (hD : D.HasNoClosedComponent) :
    SymmetricAlgebra.equivMvPolynomial b (Published2.LieWeight.symmetric B hs hi b hb
        (openSpaceEquiv S (JacobiModule.mk D hD))) =
      (-1) ^ D.numVertices * ∑ ℓ : Labelling D β,
        MvPolynomial.C (∏ w, B ⁅b (ℓ.1 (vertexEnd w 0)), b (ℓ.1 (vertexEnd w 1))⁆
          (b (ℓ.1 (vertexEnd w 2)))) * ∏ j, MvPolynomial.X (ℓ.1 (legEnd j)) := by
  classical
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites openSites D hD
  have hm := Published2.LieWeight.isMetrized_ofLieAlgebra hs hi hb
  let E : HalfEdge T.V T.L ≃ D.Ends := TangleDiagram.halfEdgeEquiv m.vertex m.leg
  have hE : ∀ x, D.mate (E x) = E (T.graph.pair x) := m.mate_apply
  have hterm : ∀ l : HalfEdge T.V T.L → β, SymmetricAlgebra.equivMvPolynomial b
      (Published2.LieWeight.labellingWeight B b T l • ((T.legs ()).map fun x =>
        SymmetricAlgebra.algHom S L (TensorAlgebra.ι _ (b (l (.inr x))))).prod) =
      if T.graph.IsColoring l then (-1) ^ D.numVertices *
        (MvPolynomial.C (∏ w, B ⁅b (l (E.symm (vertexEnd w 0))), b (l (E.symm (vertexEnd w 1)))⁆
          (b (l (E.symm (vertexEnd w 2))))) * ∏ j, MvPolynomial.X (l (E.symm (legEnd j))))
      else 0 := by
    intro l
    rw [Published2.LieWeight.labellingWeight_of_orthonormal hB]
    split_ifs with h
    · rw [prod_legs m, map_smul, map_prod, MvPolynomial.smul_eq_C_mul, ← mul_assoc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine (congrArg MvPolynomial.C (Equiv.prod_comp m.vertex.symm _).symm).trans ?_
        rw [Finset.prod_neg, Finset.card_fin, map_mul, map_pow, map_neg, map_one]
        rfl
      · exact Finset.prod_congr rfl fun j _ => SymmetricAlgebra.equivMvPolynomial_ι_apply b _
    · rw [zero_smul, map_zero]
  rw [openSpaceEquiv_mk _ m hD, Published2.LieWeight.symmetric_of,
    Published2.LieWeight.map_tensor_eq_sum _ hm hb, map_sum,
    Finset.sum_congr rfl fun l _ => hterm l, ← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_subtype _ fun l => Finset.mem_filter_univ l]
  refine congrArg _ (Fintype.sum_equiv ((E.arrowCongr (Equiv.refl β)).subtypeEquiv fun l => ?_) _ _
    fun l => rfl)
  refine ⟨fun h a => ?_, fun h x => ?_⟩
  · obtain ⟨x, rfl⟩ := E.surjective a
    simpa [hE] using h x
  · simpa [hE] using h (E x)

end General

section Universal

universe u v w

variable {R : Type u} [CommRing R] {C : Type} {C' : Type v} {β : Type w} [Fintype β] [DecidableEq β]
  {L : Type*} [LieRing L] [LieAlgebra (Coeff R C' β) L]
  {B : LinearMap.BilinForm (Coeff R C' β) L} {b : Module.Basis β (Coeff R C' β) L}

omit [DecidableEq β] in
/-- If all legs become variables, then the polynomial does not depend on the colours. -/
theorem evalPoly_mapColour (e : C → Option C')
    (D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) C)
    (he : ∀ j, e (D.colour j) = none) :
    evalPoly R β (fun _ => none) (D.mapColour fun _ => ()) = evalPoly R β e D := by
  have h : ∀ ℓ : Labelling D β, polyTerm R e D ℓ.1 =
      polyTerm R (fun _ => none) (D.mapColour fun _ => ()) ℓ.1 := fun ℓ => by
    unfold polyTerm
    simp only [he]
    rfl
  exact (Finset.sum_congr rfl fun ℓ _ => h ℓ).symm

/-- **The polynomials agree**: if all legs of an open diagram become variables, then its polynomial
is, up to a sign for every trivalent vertex, its official value in the symmetric algebra of a Lie
algebra with an orthonormal basis and the universal structure constants. -/
theorem evalPoly_eq (hs : B.IsSymm) (hi : B.lieInvariant L)
    (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)
    (hB : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hf : ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R C' β).f i j k) (e : C → Option C')
    (D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) C)
    (hD : (D.mapColour fun _ => ()).HasNoClosedComponent) (he : ∀ j, e (D.colour j) = none) :
    SymmetricAlgebra.equivMvPolynomial b
        (Published2.LieWeight.symmetric B hs hi b hb (openSpaceEquiv _ (JacobiModule.mk _ hD))) =
      (-1) ^ D.numVertices * evalPoly R β e D := by
  rw [equivMvPolynomial_symmetric hs hi hb hB, ← evalPoly_mapColour e D he]
  simp only [hf]
  refine congrArg (fun p => (-1) ^ D.numVertices * p) ?_
  unfold evalPoly polyTerm vertexTerm legPoly
  exact Finset.sum_congr (Finset.ext fun ℓ => by simp) fun ℓ _ => rfl

omit [DecidableEq β] in
/-- The universal structure constants are alternating and satisfy the Jacobi identity. -/
theorem isStructureTensor_constants :
    IsStructureTensor fun i j k => (constants R C' β).f k j i where
  swap12 i j k := (constants R C' β).swap_right k j i
  swap23 i j k := (constants R C' β).swap_left k j i
  jacobi i j k l := by
    have h := (constants R C' β).jacobi i j k l
    have hr : ∀ a b c, (constants R C' β).f a b c = (constants R C' β).f b c a := fun a b c => by
      rw [(constants R C' β).swap_right b a c, (constants R C' β).swap_left a b c, neg_neg]
    have hl := (constants R C' β).swap_left
    rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hr x k l, hr x i l, hr x j l, hl i j, hl k l, hl j l, hl i l]
    ring

/-- Over the rational numbers there is such a Lie algebra: the vectors with coordinates in the
universal ring, with the bracket given by the universal structure constants. -/
theorem exists_lieAlgebra [Algebra ℚ R] : ∃ (L : Type max u v w) (_ : LieRing L)
    (_ : LieAlgebra (Coeff R C' β) L) (B : LinearMap.BilinForm (Coeff R C' β) L)
    (b : Module.Basis β (Coeff R C' β) L),
    B.IsSymm ∧ B.lieInvariant L ∧ IsUnit (LinearMap.BilinForm.toMatrix b B).det ∧
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧
        ∀ i j k, B ⁅b i, b j⁆ (b k) = (constants R C' β).f i j k := by
  obtain ⟨L, i₁, i₂, B, hi, b, hB, -, h, -⟩ := TensorWeight.exists_lieWeightSystem_eq
    (isStructureTensor_constants (R := R) (C' := C') (β := β))
    (fun i j => (constants R C' β).f_self j i) (N := Fin 0) (Y := 0) (fun _ i j => by simp) 0
  have h1 : LinearMap.BilinForm.toMatrix b B = 1 := Matrix.ext fun i j => by
    rw [LinearMap.BilinForm.toMatrix_apply, hB, Matrix.one_apply]
  exact ⟨L, i₁, i₂, B, b, ⟨TensorWeight.form_symm hB⟩, hi, by simp [h1], hB, fun i j k => h k j i⟩

end Universal

end Published2.Links.LieWeight

end
