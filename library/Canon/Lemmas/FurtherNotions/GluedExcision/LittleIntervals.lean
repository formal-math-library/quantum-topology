import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.FurtherNotions.GluedExcision.CoconeExtension
import Canon.Lemmas.SSet.CofilteredNerve

/-!
# Colimits over the ∞-category of little intervals

The ∞-category of disks in `[-1, 1]`, in which the embeddings of disks form spaces, is the
localization of the ordered set of disc-like open subsets at the isotopy equivalences.  An algebra
on `[-1, 1]` inverts these, and its colimits over the two indices agree.

## Main definitions

* `FurtherNotions.GluedExcision.IsIsotopyEdge`: the inclusions that are isotopy equivalences.

## Main results

* `FurtherNotions.GluedExcision.isColimitCocone_iff_of_isLocalizationAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Set Opposite Limits InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

namespace FurtherNotions.GluedExcision

/-- An edge of the nerve of the ordered set of disc-like open subsets of `[-1, 1]` is an *isotopy
edge* when the inclusion that it stands for is an isotopy equivalence. -/
def IsIsotopyEdge (e : (nerve (Disc.{u} (Icc (-1 : ℝ) 1))) _⦋1⦌) : Prop :=
  IsIsotopyEquivalence (Icc (-1) 1) (ComposableArrows.left e).down.1
    (ComposableArrows.right e).down.1

/-- Constant diagrams on the disc-like subsets have constant colimits. -/
theorem isColimitCocone_const_disc {E : SSet.{u + 1}} [Quasicategory E] (x : E _⦋0⦌) :
    IsColimitCocone (SSet.const x : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ E) x := by
  let o : Disc.{u} (Icc (-1 : ℝ) 1) := ⟨∅, isDiscLike_empty _⟩
  have ho : IsInitial o := IsInitial.ofUniqueHom (fun U => ⟨⟨empty_subset _⟩⟩) fun _ _ => rfl
  have : IsCofiltered (Disc.{u} (Icc (-1 : ℝ) 1)) := IsCofiltered.of_isInitial _ ho
  exact isColimitCocone_const_of_isContractible (isContractible_nerve_of_isCofiltered.{u, u + 1}
    (I := Disc.{u} (Icc (-1 : ℝ) 1))) (nerveEquiv.symm o) x

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- The values of an algebra on `[-1, 1]` send isotopy edges to invertible edges of the underlying
∞-category. -/
theorem isInvertibleEdge_of_isIsotopyEdge (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {d : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⟶ (underlying q : SSet.{u + 1})}
    (hd : d ≫ (underlying q).ι = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    {e : (nerve (Disc.{u} (Icc (-1 : ℝ) 1))) _⦋1⦌} (he : IsIsotopyEdge e) :
    (underlying q : SSet.{u + 1}).IsInvertibleEdge (d.app _ e) := by
  have := hT.1
  obtain ⟨U, U', a, rfl⟩ := ComposableArrows.mk₁_surjective e
  replace he : IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1 := he
  have h : (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).1 =
      ((inclEdge.{u} he.isDiscLike_left he.isDiscLike_right he.subset).map T).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋1⦌)) (ComposableArrows.mk₁ a)).trans
      (congrArg (T.app (op ⦋1⦌)) (nerveMap_app_mk₁ (Disc.single (Icc (-1 : ℝ) 1)) a))
  obtain ⟨f, hf, hinv⟩ := exists_invertible_fibre_edge (q := q) (s := NFin.pt 1)
    (hT.2.2 _ _ he) (by
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
        (d.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).2
      obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
      rw [← h]
      exact hf.symm)
  obtain rfl : f = d.app (op ⦋1⦌) (ComposableArrows.mk₁ a) := Subtype.ext (hf.trans h.symm)
  exact (isInvertibleEdge_iff_edge _).1 hinv

/-- **Colimits over the ∞-category of little intervals.**  Let `L` be a localization of the ordered
set of disc-like open subsets of `[-1, 1]` at the isotopy equivalences.  A cocone under the values
of an algebra on `[-1, 1]` at these subsets is a colimit cocone exactly when it extends along `L`,
up to natural equivalence, to a colimit cocone. -/
theorem isColimitCocone_iff_of_isLocalizationAt {D : SSet.{u + 1}} [Quasicategory D]
    {L : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⟶ D} (hL : IsLocalizationAt IsIsotopyEdge L)
    (hT : IsAlgebra (Icc (-1 : ℝ) 1) q T)
    {c : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}
    {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (h₀ : ι₀ ≫ c ≫ (underlying q).ι = nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T)
    (h₁ : ι₁ ≫ c = SSet.const x) :
    IsColimitCocone c x ↔ ∃ (b : D ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (y : (underlying q : SSet.{u + 1}) _⦋0⦌),
        IsColimitCocone b y ∧ AreNaturallyEquivalent c (L ▷ Δ[1] ≫ b) := by
  have := hT.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_isColimitCocone_of_isLocalizationAt hL isColimitCocone_const_disc h
      fun e he => isInvertibleEdge_of_isIsotopyEdge hT ((Category.assoc _ _ _).trans h₀) he
    exact ⟨b, x, hb⟩
  rintro ⟨b, y, hb, h⟩
  exact isColimitCocone_of_areNaturallyEquivalent isColimitCocone_const_disc h₁
    ((isColimitCocone_whiskerRight_iff_of_isLocalizationAt hL hb.1).2 hb) h

end FurtherNotions.GluedExcision
