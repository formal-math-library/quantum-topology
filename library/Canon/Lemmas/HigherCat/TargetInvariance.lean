import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.Checks.FunctorSpace.TargetLifts
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Homotopy invariance of coherent transformations in their target

Composition with a levelwise weak homotopy equivalence between diagrams of Kan complexes is a weak
homotopy equivalence of homotopy coherent natural transformations.  The levelwise mapping path
object factors the map into a section of a trivial fibration and a trivial fibration, and
composition with a levelwise trivial fibration is one.

## Main results

* `HigherCat.coherentNat.isWeakEquivalence_postcomp`
-/

open CategoryTheory HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace HigherCat.coherentNat

variable {D : Type} [SmallCategory D] {G G' : D ⥤ SSet.{u}}

/-- Composition with a levelwise trivial fibration of targets is a weak homotopy equivalence. -/
theorem isWeakEquivalence_postcomp_of_fibration (F : D ⥤ SSet.{u}) (p : G ⟶ G')
    (hp : ∀ d, IsWeakEquivalence (p.app d)) (hf : ∀ d, Fibration (p.app d)) :
    IsWeakEquivalence (postcomp F p) :=
  CobordismLow.isWeakEquivalence_of_rlp fun j _ =>
    Checks.FunctorSpace.rlp_monomorphisms_postcomp F (fun d =>
      have := hf d
      TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (hp d)) j
      (MorphismProperty.monomorphisms.infer_property _)

/-- **Invariance in the target**: composition with a levelwise weak homotopy equivalence between
diagrams of Kan complexes is a weak homotopy equivalence of coherent transformations. -/
theorem isWeakEquivalence_postcomp (F : D ⥤ SSet.{u}) (β : G ⟶ G')
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) : IsWeakEquivalence (postcomp F β) := by
  let a : hoPullbackFunctor β (𝟙 G') ⟶ G := hoPullbackFunctor.fst β (𝟙 G')
  let b : hoPullbackFunctor β (𝟙 G') ⟶ G' :=
    { app := fun d => hoPullback.snd (β.app d) ((𝟙 G' : G' ⟶ G').app d)
      naturality := fun _ _ φ => hoPullback.map_snd _ _ _ (β.naturality φ).symm
        ((𝟙 G' : G' ⟶ G').naturality φ).symm }
  have w : 𝟙 G ≫ β = β ≫ 𝟙 G' := by rw [Category.id_comp, Category.comp_id]
  let s : G ⟶ hoPullbackFunctor β (𝟙 G') := hoPullbackFunctor.lift w
  have hsa : s ≫ a = 𝟙 G :=
    NatTrans.ext (funext fun d => hoPullback.lift_fst (NatTrans.congr_app w d))
  have hsb : s ≫ b = β :=
    NatTrans.ext (funext fun d => hoPullback.lift_snd (NatTrans.congr_app w d))
  have ha : IsWeakEquivalence (postcomp F a) := isWeakEquivalence_postcomp_of_fibration F a
    (fun d => isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
      (isWeakEquivalence_id (G'.obj d)))
    (fun d => fibration_hoPullback_fst _ _)
  have hb : IsWeakEquivalence (postcomp F b) := isWeakEquivalence_postcomp_of_fibration F b
    (fun d => isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hβ d) _)
    (fun d => fibration_hoPullback_snd _ _)
  have hs : IsWeakEquivalence (postcomp F s) := ha.of_comp_right (by
    rw [← postcomp_comp, hsa, postcomp_id]
    exact isWeakEquivalence_id _)
  rw [← hsb, postcomp_comp]
  exact hs.comp hb

end HigherCat.coherentNat
