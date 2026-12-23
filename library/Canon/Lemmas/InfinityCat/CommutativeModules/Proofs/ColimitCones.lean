import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Bridge.Proofs.InfinityCat.NerveCone.JoinToCocone
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.FibreColimits

/-!
# Colimit cones over a symmetric monoidal infinity-category

Let `q` be a symmetric monoidal infinity-category compatible with colimits of simplicial objects
and `K` a category with a cofinal map from their shape.  A cone in a fibre whose cocone is a
colimit cocone is a colimit cone over `q`, and a diagram over the base of a cone in pointed finite
sets has a colimit cone over that cone (Lurie, *Higher topos theory*, Propositions 4.3.1.10 and
4.3.1.11).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_isColimitCocone_of_isCompatible`
* `InfinityCat.NerveCone.isColimitOver_of_isColimitOver_fibre_of_isCompatible`
* `InfinityCat.NerveCone.exists_isColimitOver_of_isCompatible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.NerveCone

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hsm : IsSymmetricMonoidal q]
  {K : Type u} [Category.{0} K] {φ : NDelta.{u} 1 ⟶ nerve K} (hφ : IsCofinal φ)
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

include hφ hq

/-- A cone in a fibre whose cocone is a colimit cocone is a colimit cone over `q`. -/
theorem isColimitOver_of_isColimitCocone_of_isCompatible {s : FinPtd.{u}}
    {F : nerve (Join K (Fin 1)) ⟶ (fibre q (nerveEquiv.symm s) : SSet.{u})}
    (hF : IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0))) :
    IsColimitOver q (F ≫ (fibre q _).ι) :=
  isColimitOver_of_isColimitCocone_fibre hsm.isCoCartesianFibration
    (fun f _ hG ↦ preservesColimitsOfShape_associatedFunctor_of_isCompatible hφ hq
      (nerve.edgeMk f) hG) hF

/-- A colimit cone in a fibre is a colimit cone over `q`. -/
theorem isColimitOver_of_isColimitOver_fibre_of_isCompatible {s : FinPtd.{u}}
    {F : nerve (Join K (Fin 1)) ⟶ (fibre q (nerveEquiv.symm s) : SSet.{u})}
    (hF : IsColimitOver (Limits.terminal.from (fibre q (nerveEquiv.symm s) : SSet.{u})) F) :
    IsColimitOver q (F ≫ (fibre q _).ι) := by
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (fibre q (nerveEquiv.symm s) : SSet.{u}) := quasicategory_fibre q _
  exact isColimitOver_of_isColimitCocone_of_isCompatible hφ hq
    (isColimitCocone_of_isColimitOver Limits.terminalIsTerminal _ hF)

/-- **Colimit cones over `q` exist** over every cone in pointed finite sets. -/
theorem exists_isColimitOver_of_isCompatible (γ : Join K (Fin 1) ⥤ FinPtd.{u})
    (d : nerve K ⟶ C) (hd : d ≫ q = nerveMap (Join.inclLeft K (Fin 1) ⋙ γ)) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ C, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = d ∧
      F ≫ q = nerveMap γ ∧ IsColimitOver q F :=
  exists_isColimitOver hsm.isCoCartesianFibration γ d hd fun d₁ hd₁ ↦
    exists_isColimitOver_fibre hsm.isCoCartesianFibration
      (fun f _ hG ↦ preservesColimitsOfShape_associatedFunctor_of_isCompatible hφ hq
        (nerve.edgeMk f) hG)
      (hasColimitsOfShape_fibre_of_isCompatible hφ hq _) d₁ hd₁

end InfinityCat.NerveCone
