import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Recognition
import Canon.Lemmas.FurtherNotions.AccessibleNerve.Representable
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalFunctors

/-!
# Filtered cocompletions in infinity-categories of functors to spaces

The recognition of `Ind_κ` among presheaves, for covariant functors to spaces in place of presheaves
and with universal points in place of representability.

## Main results

* `FurtherNotions.AccessibleNerve.exists_isEquivalence_indCategory_op`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SatakeTheory SatakeTheory.IndCompletion

noncomputable section

namespace FurtherNotions.AccessibleNerve

/-- A functor to spaces has a universal point: a point of one of its values that represents it. -/
def HasUniversalPoint {B : SSet.{w + 1}} (G : B ⟶ kanComplexNerve.{w}) : Prop :=
  ∃ (b : B _⦋0⦌) (e : Edge kanComplexNerve.point (G.app _ b)), IsUniversalArrow G e

/-- Universal points are kept by isomorphisms of the source. -/
theorem HasUniversalPoint.iso_comp {B B' : SSet.{w + 1}} [Quasicategory B] [Quasicategory B']
    {G : B ⟶ kanComplexNerve.{w}} (h : HasUniversalPoint G) (i : B' ≅ B) :
    HasUniversalPoint (i.hom ≫ G) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨b, e, he⟩ := h
  have hb : i.hom.app _ (i.inv.app _ b) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id (op ⦋0⦌)) b
  let e' : Edge kanComplexNerve.point ((i.hom ≫ G).app _ (i.inv.app _ b)) :=
    Edge.mk e.edge e.src_eq (e.tgt_eq.trans (congrArg (G.app _) hb.symm))
  exact ⟨i.inv.app _ b, e', he.of_isos i.symm (Iso.refl _) (by simp) e' rfl⟩

/-- Functors to spaces are presheaves on the opposite. -/
def toPresheaves (B : SSet.{w + 1}) :
    (ihom B).obj infinityCategoryOfSpaces.{w} ≅ presheaves.{w} B.op :=
  (MonoidalClosed.internalHom.mapIso (opFunctorCompOpFunctorIso.app B).op).app _

/-- The functor of a presheaf of a functor to spaces. -/
theorem toHom_toPresheaves {B : SSet.{w + 1}}
    (G : ((ihom B).obj infinityCategoryOfSpaces.{w}) _⦋0⦌) :
    presheaves.toHom ((toPresheaves B).hom.app _ G) =
      (opFunctorCompOpFunctorIso.app B).hom ≫ homOfVertex G :=
  homOfVertex_pre _ _

/-- **Recognition of a filtered cocompletion among functors to spaces.**  Let `Ψ` be a full
embedding of `N` into the functors from `B` to spaces that preserves small `κ`-filtered colimits,
such that `N` is generated under them by objects whose functors have a universal point and every
functor with a universal point is a value of `Ψ`.  Then `N` is `Ind_κ` of the opposite of `B`. -/
theorem exists_isEquivalence_indCategory_op {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {N B : SSet.{w + 1}} [Quasicategory B] {Ψ : N ⟶ (ihom B).obj infinityCategoryOfSpaces.{w}}
    (hΨ : IsFullEmbedding Ψ) (hN : HasCardinalFilteredColimits κ N)
    (hc : IsCardinalContinuous κ Ψ) {S : Set (N _⦋0⦌)}
    (hS : GeneratesUnderCardinalFilteredColimits κ S)
    (hSr : ∀ s ∈ S, HasUniversalPoint (homOfVertex (Ψ.app _ s)))
    (hr : ∀ G : ((ihom B).obj infinityCategoryOfSpaces.{w}) _⦋0⦌,
      HasUniversalPoint (homOfVertex G) → G ∈ imageClosure Ψ) :
    ∃ F : N ⟶ (indCategory B.op κ hκ : SSet.{w + 1}), IsEquivalence F := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory B.op := JoyalHorn.quasicategory_op
  have : Quasicategory B.op.op := JoyalHorn.quasicategory_op
  have : Quasicategory N := hΨ.1
  have hq : Quasicategory ((ihom B).obj infinityCategoryOfSpaces.{w}) := inferInstance
  have : Quasicategory (presheaves.{w} B.op) :=
    inferInstanceAs (Quasicategory ((ihom B.op.op).obj infinityCategoryOfSpaces.{w}))
  let i : B.op.op ≅ B := opFunctorCompOpFunctorIso.app B
  have hi : IsEquivalence (toPresheaves B).hom := isEquivalence_of_isIso _
  refine exists_isEquivalence_indCategory hκ (hΨ.comp hi.isFullEmbedding.1) hN ?_ hS
    (fun s hs ↦ isRepresentable_iff.2 ?_) fun F hF ↦ ?_
  · refine isCardinalContinuous_iff.2 fun K hK hf h x hx ↦ ?_
    have hx' := isCardinalContinuous_iff.1 hc K hK hf h x hx
    exact (IsEquivalence.isColimitCocone_comp_iff hi hx'.1).2 hx'
  · have h := (hSr s hs).iso_comp i
    rw [← toHom_toPresheaves] at h
    exact h
  · obtain ⟨G, rfl⟩ : ∃ G, (toPresheaves B).hom.app _ G = F :=
      ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app (toPresheaves B).inv_hom_id (op ⦋0⦌)) F⟩
    have h : HasUniversalPoint (i.hom ≫ homOfVertex G) := by
      rw [← toHom_toPresheaves]
      exact isRepresentable_iff.1 hF
    obtain ⟨a, m⟩ := hr G (by
      have h' := h.iso_comp i.symm
      rwa [Iso.symm_hom, i.inv_hom_id_assoc] at h')
    exact ⟨a, nonempty_hoIso_map (toPresheaves B).hom m⟩

end FurtherNotions.AccessibleNerve

end
