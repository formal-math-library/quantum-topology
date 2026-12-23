import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.SpacesColimits.Proofs.Criterion
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# Classified fibrations and colimits, and extensions from a full part

A functor to spaces carries a cocone on a small filtered diagram to a colimit exactly when, in the
left fibration that it classifies, the points over the diagram are weakly equivalent to those over
the cocone.  A functor is, at the cone point of a cocone with values in a full part, the left Kan
extension of its restriction to this part exactly when it carries the cocone to a colimit, if the
functors corepresented by the objects of the part do.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.6 and Lemma 5.3.5.8.

## Main results

* `InfinityCat.isColimitCocone_comp_iff_of_isClassifiedBySpaces`
* `InfinityCat.isExtendedAt_iff_isColimitCocone`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityFoundations (pointedSpacesProjection classifiedFibration IsClassifiedBySpaces)
open InfinityCat.KanExtensions (IsExtendedAt)

noncomputable section

namespace InfinityCat

/-- **Classified fibrations and filtered colimits.** A functor to spaces carries a cocone on a small
filtered diagram to a colimit exactly when the points of its left fibration over the diagram are
weakly equivalent to those over the cocone. -/
theorem isColimitCocone_comp_iff_of_isClassifiedBySpaces {B E K : SSet.{u + 1}} [Quasicategory B]
    {p : E ⟶ B} {F : B ⟶ kanComplexNerve.{u}} (hF : IsClassifiedBySpaces p F)
    [∀ n, Small.{u} (K.obj n)] (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K)
    {h : K ⊗ Δ[1] ⟶ B} {x : B _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone (h ≫ F) (F.app _ x) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h) ι₀) := by
  refine (isColimitCocone_spaces_iff hK (by rw [reassoc_of% hx, SSet.const_comp])).trans ?_
  have := kanComplexNerve_isQuasicategory.{u}
  obtain ⟨hp, χ, hχ⟩ := hF
  have hq := SatakeTheory.ClassifiedFibration.leftFibrations_proj F
  have sq := (IsPullback.of_hasPullback F pointedSpacesProjection.{u}).flip
  refine ((isWeakEquivalence_fst_iff_of_isPullback
    ((IsPullback.of_hasPullback _ h).paste_horiz sq) ι₀).symm).trans ⟨fun hw => ?_, fun hw => ?_⟩
  · exact Eventual.isWeakEquivalence_start_of_fibrewise hp hq χ hχ.1
      (fun b => hχ.isWeakEquivalence_onFibre _) hw
  · obtain ⟨g, hg, -⟩ := hχ.exists_inverse (leftFibrations.isCoCartesianFibration hp)
    exact Eventual.isWeakEquivalence_start_of_fibrewise hq hp g hg.1
      (fun b => hg.isWeakEquivalence_onFibre _) hw

/-- **Extensions from a full part and colimits.** Let a functor be extended from the part on `P` at
the values of a cocone on a weakly contractible diagram, and let the functors corepresented by the
objects of the part carry the cocone to a colimit of spaces.  Then the functor is extended at the
cone point exactly when it carries the cocone to a colimit. -/
theorem isExtendedAt_iff_isColimitCocone {C E K : SSet.{u}} [Quasicategory C] [Quasicategory E]
    {P : C _⦋0⦌ → Prop} (G : C ⟶ E) (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k₀ : K _⦋0⦌)
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hG : ∀ v, IsExtendedAt P G ((ι₀ ≫ h).app _ v))
    (hc : ∀ s, P s → HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)) h) ι₀)) :
    IsExtendedAt P G x ↔ IsColimitCocone (h ≫ G) (G.app _ x) := by
  have hcyl (y : C _⦋0⦌) : IsExtendedAt P G y ↔ IsColimitCylinder (arrowsInto.cyl
      (C.fullSubcomplex_o P).ι (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) ≫ G) (G.app _ y) := by
    obtain ⟨v, -, hv, hcof⟩ := FullPart.exists_isCofinal_sliceToArrows P y
    rw [← hcof.isColimitCylinder_precomp_iff (by
      rw [← Category.assoc, arrowsInto.ι₁_cyl, SSet.comp_const, SSet.const_comp]),
      reassoc_of% hv]
    rfl
  rw [isColimitCocone_iff_isColimitCylinder, hcyl]
  refine (isColimitCylinder_comp_iff_of_pointwise _ G hx (fun v => (hcyl _).1 (hG v))
    fun c => ?_).symm
  obtain ⟨c, rfl⟩ : ∃ c₀, c = SSet.const c₀ :=
    ⟨SSet.yonedaEquiv c, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  have hcP : c.1 ∈ (fullSubcomplex C {v | P v}).obj _ := FullPart.fullSubcomplex_o_eq P ▸ c.2
  exact isWeakEquivalence_vertexFibreMap_of_start _ _ hK k₀ c
    (hc _ ((vertex_mem_fullSubcomplex_iff _).1 hcP))

end InfinityCat

end
