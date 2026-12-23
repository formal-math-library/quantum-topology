import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple

/-!
# The product and the intersection of the ideals of the graphs

The ideal of the graphs of a tuple is the product of the ideals of the graphs.  It lies in their
intersection, the ideal of the scheme-theoretic union, and contains a power of that intersection,
so the two have cofinal powers: the same support, the same formal completion and the same open
stages.  The same holds on the disc and on its punctured parts.

## Main results

* `LanglandsTheory.GraphUnion.graphsIdeal_le_iInf`, `iInf_pow_le_graphsIdeal`: on `X × S`.
* `LanglandsTheory.GraphUnion.discKer_zero_le_iInf`, `iInf_pow_le_discKer_zero`: on the disc.
* `LanglandsTheory.GraphUnion.graphsSumIdeal_le`, `exists_graphsUnionIdeal_pow_le`: on the disc around
  some labels of a chain point.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
open Scheme (IdealSheafData)

noncomputable section

namespace LanglandsTheory.GraphUnion

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]

/-- A product of finitely many ideals contains the power of their intersection of as many
factors. -/
theorem iInf_pow_le_prod {A : Type*} [CommRing A] (I : ι → Ideal A) :
    (⨅ i, I i) ^ Fintype.card ι ≤ ∏ i, I i := by
  rw [← Finset.card_univ, ← Finset.prod_const (⨅ i, I i)]
  exact Finset.prod_le_prod' fun i _ => iInf_le I i

/-- The ideal of the graphs lies in that of their scheme-theoretic union. -/
theorem graphsIdeal_le_iInf (x : ι → (S ⟶ X)) :
    graphsIdeal x ≤ ⨅ i, (pullback.lift (x i).left (𝟙 S.left) (by simp) :
      S.left ⟶ pullback X.hom S.hom).ker :=
  le_iInf fun i => graphsIdeal_le_ker x i

/-- A power of the ideal of the scheme-theoretic union of the graphs lies in the ideal of the
graphs. -/
theorem iInf_pow_le_graphsIdeal (x : ι → (S ⟶ X)) :
    (⨅ i, (pullback.lift (x i).left (𝟙 S.left) (by simp) :
      S.left ⟶ pullback X.hom S.hom).ker) ^ Fintype.card ι ≤ graphsIdeal x := by
  classical
  set K : ι → (pullback X.hom S.hom).IdealSheafData := fun i =>
    (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).ker
  suffices h : ∀ s : Finset ι, (⨅ i, K i) ^ s.card ≤ ∏ i ∈ s, K i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ']
    intro U
    simp only [IdealSheafData.ideal_mul, IdealSheafData.ideal_pow, Pi.mul_apply, Pi.pow_apply]
    exact Ideal.mul_mono ((iInf_le K j) U) (by simpa using ih U)

variable [IsProper X.hom] [IsAffine S.left]

/-- On the disc the ideal of the graphs lies in that of their union. -/
theorem discKer_zero_le_iInf (x : ι → (S ⟶ X)) : discKer x 0 ≤ ⨅ i, pointDiscIdeal x i := by
  refine le_iInf fun i r hr => ?_
  rw [pointDiscIdeal, Ideal.mem_comap, (mem_discKer x).1 hr]
  exact zero_mem _

/-- On the disc a power of the ideal of the union of the graphs lies in the ideal of the graphs. -/
theorem iInf_pow_le_discKer_zero (x : ι → (S ⟶ X)) :
    (⨅ i, pointDiscIdeal x i) ^ Fintype.card ι ≤ discKer x 0 :=
  (iInf_pow_le_prod _).trans (prod_pointDiscIdeal_le x)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))} [IsProper Y.hom]

/-- The ideal of the graphs of the points of some labels added as divisors, on the disc around
them. -/
abbrev _root_.LanglandsStatement.ChainPoint.graphsSumIdeal (A : ChainPoint.{u, w} Y (hopfGroup k H))
    (L : Set (FactorisationOperation.Label A.operation)) :
    Ideal (PuncturedDiscData.functionsFunctor.obj (A.discOn L) : Type u) :=
  (RingHom.ker (discRestrict (A.discOn L).tuple 0)).map
    (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom

/-- The ideal of the sum of the graphs lies in that of their union. -/
theorem graphsSumIdeal_le (A : ChainPoint.{u, w} Y (hopfGroup k H))
    (L : Set (FactorisationOperation.Label A.operation)) :
    A.graphsSumIdeal L ≤ A.graphsUnionIdeal L :=
  Ideal.map_mono (discKer_zero_le_iInf _)

/-- A power of the ideal of the union of the graphs lies in that of their sum, so their powers are
cofinal. -/
theorem exists_graphsUnionIdeal_pow_le (A : ChainPoint.{u, w} Y (hopfGroup k H))
    (L : Set (FactorisationOperation.Label A.operation)) :
    ∃ n : ℕ, A.graphsUnionIdeal L ^ n ≤ A.graphsSumIdeal L :=
  ⟨_, ((Ideal.map_pow _ _ _).symm.le).trans (Ideal.map_mono (iInf_pow_le_discKer_zero _))⟩

end LanglandsTheory.GraphUnion
