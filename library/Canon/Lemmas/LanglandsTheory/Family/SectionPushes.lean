import Canon.Lemmas.LanglandsTheory.Family.AdjointPush
import Canon.Lemmas.LanglandsTheory.Family.UniversalEdge
import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso

/-!
# Universal pushes from models of a transport

When a map of spaces over the base is isomorphic to the map of one transport along the push of an
output and tuples of sections have universal arrows to pullback along it, they have universal
arrows to pullback along every transport along that push, as any two are joined by a cylinder.

## Main results

* `LanglandsTheory.exists_universalPush`
* `LanglandsTheory.toFinPtd_endPart`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {B E K K' : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 1}
  {W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}

/-- The part of an output at the end has one position. -/
theorem toFinPtd_endPart (c : Fin (π.obj (σ.obj 1)).card) :
    (SubOperation.toFinPtd σ).obj (endPart c) = FinPtd.of 1 := by
  refine congrArg FinPtd.of (Finset.card_eq_one.2 ⟨c, Finset.ext fun i => ?_⟩)
  rw [SubOperation.mem_leaves, Finset.mem_singleton, positionMap_map_self, Option.some_inj]

variable [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
  (hW : leftFibrations (lift ω β))

include hp hW in
/-- **Universal pushes along every transport** from universal arrows along a map isomorphic to one
of them. -/
theorem exists_universalPush {c : Fin (π.obj (σ.obj 1)).card}
    (T T' : PartTransport ω β (pushHom c)) (i : K ≅ partSpace ω (startPart c))
    (hi : i.hom ≫ partSpace.base ω β (startPart c) = a) (j : K' ≅ partSpace ω (endPart c))
    (hj : j.hom ≫ partSpace.base ω β (endPart c) = a') (t : K ⟶ K') (ht : t ≫ a' = a)
    (hT : i.hom ≫ T.target = t ≫ j.hom)
    (hpush : ∀ z : SectionsHo p a,
      (sectionsIndex p a).obj z = (SubOperation.toFinPtd σ).obj (startPart c) →
      ∃ (y : SectionsHo p a') (θ : z ⟶ (sectionsFunctor p t ht).obj y),
        (sectionsIndex p a').obj y = (SubOperation.toFinPtd σ).obj (endPart c) ∧
        (sectionsIndex p a).IsHomLift ((SubOperation.toFinPtd σ).map (pushHom c)) θ ∧
        ∀ ⦃m : FinPtd.{w}⦄ (ψ : (SubOperation.toFinPtd σ).obj (endPart c) ⟶ m),
          (∀ i, ∃ j, ψ j = some i) → IsUniversalOver (sectionsIndex p a) (sectionsIndex p a')
            (sectionsFunctor p t ht) ((SubOperation.toFinPtd σ).map (pushHom c)) ψ θ)
    (x : (sectionsOn p (partSpace.base ω β (startPart c))) _⦋0⦌)
    (hx : pointedSetAt p _ x = positionsVertex (startPart c)) :
    ∃ (y : (sectionsOn p (partSpace.base ω β (endPart c))) _⦋0⦌)
      (θ : HomotopyCategory.mk x ⟶ (T'.pullFunctor p).obj (HomotopyCategory.mk y)),
      pointedSetAt p _ y = positionsVertex (endPart c) ∧
      (PartSections.index ω β p (startPart c)).IsHomLift
        ((SubOperation.toFinPtd σ).map (pushHom c)) θ ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : (SubOperation.toFinPtd σ).obj (endPart c) ⟶ m),
        (∀ i, ∃ j, ψ j = some i) → IsUniversalOver (PartSections.index ω β p (startPart c))
          (PartSections.index ω β p (endPart c)) (T'.pullFunctor p)
          ((SubOperation.toFinPtd σ).map (pushHom c)) ψ θ := by
  let EI := sectionsFunctor p i.hom hi
  let EJ := sectionsFunctor p j.hom hj
  have : EI.IsEquivalence := Hecke.isEquivalence_sectionsFunctor_of_iso p i hi
  have : EJ.IsEquivalence := Hecke.isEquivalence_sectionsFunctor_of_iso p j hj
  have hx₀ : (PartSections.index ω β p (startPart c)).obj (HomotopyCategory.mk x) =
      (SubOperation.toFinPtd σ).obj (startPart c) :=
    (congrArg nerveEquiv (hx.trans (positionsVertex_eq _))).trans (Equiv.apply_symm_apply _ _)
  have hsq : T.pullFunctor p ⋙ EI = EJ ⋙ sectionsFunctor p t ht :=
    (sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p hT _ _).trans
      (sectionsFunctor_comp p _ _ _ _).symm)
  obtain ⟨r, hc⟩ := PartTransport.exists_cylinder hW T T'
  obtain ⟨y, θ, hy, hθ, hu⟩ := exists_isUniversalOver_of_square EI EJ
    (P := PartSections.index ω β p (startPart c)) (P' := PartSections.index ω β p (endPart c))
    (sectionsFunctor_index p _ _) (sectionsFunctor_index p _ _) hsq (Hecke.surjective_sectionsFunctor_of_iso p j hj)
    (hc.pullIso hp) (hc.index_map_pullIso hp)
    (hpush _ ((Functor.congr_obj (sectionsFunctor_index p _ _) _).trans hx₀))
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  exact ⟨y, θ, (nerveEquiv.symm_apply_apply _).symm.trans
    ((congrArg nerveEquiv.symm hy).trans (positionsVertex_eq _).symm), hθ, hu⟩

end LanglandsTheory
