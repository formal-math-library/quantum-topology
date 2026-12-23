import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SiftedTransports
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.Proofs.CofinalShapes

/-!
# Geometric realisations in the fibres of a symmetric monoidal infinity-category

Let `q` be a symmetric monoidal infinity-category compatible with colimits of simplicial
objects.  As their shape is sifted, all fibres of `q` have these colimits and all functors
associated to edges of the base preserve them (Lurie, *Higher algebra*, Proposition 3.2.3.1).
The same holds for every shape with a cofinal map from that of simplicial objects.

## Main results

* `InfinityCat.isSifted_o_nDelta_one`
* `InfinityCat.hasColimitsOfShape_fibre_of_isCompatible`
* `InfinityCat.preservesColimitsOfShape_associatedFunctor_of_isCompatible`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat.Bridge (downFunctor)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-- The shape of simplicial objects, in any universe, comes from the lowest one. -/
def nerveNDeltaOneIso : SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 1 → SimplexCategory)ᵒᵖ) ≅
    NDelta.{u} 1 :=
  NatIso.ofComponents fun _ =>
    { hom := ↾fun x => (x.down ⋙ (DeltaN.lift.{u} 1).op : ComposableArrows (DeltaN.{u} 1)ᵒᵖ _)
      inv := ↾fun c => ⟨c ⋙ (downFunctor.{u} 1).op⟩ }

/-- The shape of simplicial objects is sifted, in any universe. -/
theorem isSifted_o_nDelta_one : SSet.IsSifted_o (NDelta.{u} 1) := by
  have : Nonempty (Fin 1 → SimplexCategory)ᵒᵖ := ⟨op fun _ => ⦋0⦌⟩
  have h := SSet.isSifted_uliftFunctor_nerve.{u} _ (isWeakEquivalence_nerve_diag_simplexPi (n := 1))
  have h' : IsSifted (NDelta.{u} 1) :=
    .of_iso nerveNDeltaOneIso ⟨h.1, (Export.isCofinal_iff_o _).2 h.2⟩
  exact ⟨h'.1, (Export.isCofinal_iff_o _).1 h'.2⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hsm : IsSymmetricMonoidal q] {K : SSet.{u}}
  {φ : NDelta.{u} 1 ⟶ K} (hφ : IsCofinal φ)
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

include hq hφ

/-- **All fibres have geometric realisations**, and the colimits of all shapes with a cofinal map
from that of simplicial objects. -/
theorem hasColimitsOfShape_fibre_of_isCompatible (s : NFin.{u} _⦋0⦌) :
    HasColimitsOfShape K (fibre q s : SSet.{u}) := by
  have := hsm.isCoCartesianFibration.1
  have : SSet.Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre q s
  refine hφ.hasColimitsOfShape ?_
  obtain ⟨m, rfl⟩ : ∃ m, s = NFin.pt m :=
    ⟨(nerveEquiv s).down, (nerveEquiv.symm_apply_apply s).symm⟩
  exact SymmetricMonoidalInfinityCategory.hasColimitsOfShape_fibre ⟨C, q, hsm⟩
    (hq.1 (NFin.pt 1) rfl) m

/-- **Transports preserve geometric realisations**, and the colimits of all shapes with a cofinal
map from that of simplicial objects. -/
theorem preservesColimitsOfShape_associatedFunctor_of_isCompatible {s t : NFin.{u} _⦋0⦌}
    (f : Edge s t) {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) : PreservesColimitsOfShape K F := by
  have := hsm.isCoCartesianFibration.1
  have : ∀ v, SSet.Quasicategory (fibre q v : SSet.{u}) := fun v => quasicategory_fibre q v
  refine hφ.preservesColimitsOfShape ?_
  obtain ⟨G, hG, -, -, s', hs', hs''⟩ := hsm.segal 2
  obtain ⟨F₂, hF₂⟩ := hsm.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.fold.{u} 2)
  let U : SSet.{u} := (underlying q : SSet.{u})
  let π : Fin 2 → (U ⊗ U ⟶ U) := ![fst U U, snd U U]
  have hπ : lift (G 0) (G 1) ≫ Pi.lift π = Pi.lift G := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  have hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨C, q, hsm⟩
      (Pi.lift π ≫ s' ≫ F₂) := by
    refine ⟨F₂, G, hF₂, hG, ?_⟩
    have h := hs'.comp_right F₂
    rw [Category.id_comp, ← hπ, Category.assoc, Category.assoc] at h
    exact h
  -- each variable of this tensor product is one of the functors of the hypothesis
  have slot : ∀ (i : Fin 2) (y : U _⦋0⦌) (L : U ⟶ U ⊗ U), L ≫ π i = 𝟙 _ →
      (∀ j, j ≠ i → L ≫ π j = SSet.const y) →
        PreservesColimitsOfShape (NDelta.{u} 1) (L ≫ Pi.lift π ≫ s' ≫ F₂) := by
    intro i y L hi hj
    have e : ∀ j, AreNaturallyEquivalent ((L ≫ Pi.lift π ≫ s') ≫ G j) (L ≫ π j) := fun j => by
      have h := (hs''.comp_right (Pi.π _ j)).comp_left (L ≫ Pi.lift π)
      simpa using h
    refine hq.2 2 (NFin.pt 2) (NFin.pt 1) (fun _ => NFin.pt 1) (NFin.rho 2) (NFin.fold 2)
      (fun _ => ⟨rfl, isCoCartesianEdge_id _⟩) rfl i (fun _ => y) _
      ⟨G, F₂, L ≫ Pi.lift π ≫ s', hG, hF₂, by simp, ?_, fun j => ?_⟩
    · simpa [hi] using e i
    · simpa [hj j.1 j.2] using e j.1
  exact SymmetricMonoidalInfinityCategory.preservesColimitsOfShape_of_isAssociatedFunctor
    ⟨C, q, hsm⟩ isSifted_o_nDelta_one hT
    (fun y => slot 0 y (lift (𝟙 _) (SSet.const y)) (lift_fst _ _) fun j hj => by
      obtain rfl : j = 1 := by omega
      exact lift_snd _ _)
    (fun x => slot 1 x (lift (SSet.const x) (𝟙 _)) (lift_snd _ _) fun j hj => by
      obtain rfl : j = 0 := by omega
      exact lift_fst _ _)
    f hF

end InfinityCat
