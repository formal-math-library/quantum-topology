import Canon.Lemmas.CobordismLow.Equivariant.PathAction
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Equivariant maps of homotopy fibre products

A map of cospans of equivariant maps induces an equivariant map of homotopy fibre products.

## Main results

* `FusionFieldTheory.Rotation.isModHom_hoPullback_path`: paths move with their points.
* `FusionFieldTheory.Rotation.isModHom_hoPullback_map`: the induced map is equivariant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat

namespace FusionFieldTheory.Rotation

variable {G X Y Z X' Y' Z' : SSet.{u}} [GrpObj G] [ModObj G X] [ModObj G Y] [ModObj G Z]
  [ModObj G X'] [ModObj G Y'] [ModObj G Z']

/-- Applying an equivariant map to paths is equivariant. -/
theorem isModHom_pathSpace_map (γ : Z ⟶ Z') [IsModHom G γ] :
    letI := CobordismLow.pathModObj G Z
    letI := CobordismLow.pathModObj G Z'
    IsModHom G ((ihom Δ[1]).map γ : pathSpace Z ⟶ pathSpace Z') := by
  let _ := CobordismLow.pathModObj G Z
  let _ := CobordismLow.pathModObj G Z'
  refine (isModHom_iff_smulApp G _ _ _).2 fun c g x ↦
    Functor.HomObj.ext (funext fun c' ↦ funext fun b ↦ ?_)
  ext t
  exact (isModHom_iff_smulApp G _ _ γ).1 inferInstance c' (G.map b g) (x.app c' b t)

/-- The path of a point of a homotopy fibre product moves with it. -/
theorem isModHom_hoPullback_path (f : X ⟶ Z) (g : Y ⟶ Z) [IsModHom G f] [IsModHom G g] :
    letI := CobordismLow.pathModObj G Z
    letI := CobordismLow.hoPullbackModObj (G := G) f g
    IsModHom G (hoPullback.path f g) := by
  let _ := tensorModObj G X Y
  let _ := tensorModObj G Z Z
  let _ := CobordismLow.pathModObj G Z
  have := CobordismLow.isModHom_cospan (G := G) f g
  have := CobordismLow.isModHom_ends (G := G) (Z := Z)
  let _ := CobordismLow.hoPullbackModObj (G := G) f g
  exact (isModHom_iff_smulApp G _ _ _).2 fun n a z ↦
    CobordismLow.snd_pullbackSmul_app _ _ a z

variable {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- **A map of cospans of equivariant maps induces an equivariant map** of homotopy fibre
products. -/
theorem isModHom_hoPullback_map [IsModHom G f] [IsModHom G g] [IsModHom G f'] [IsModHom G g']
    (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') [IsModHom G α] [IsModHom G β] [IsModHom G γ]
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    letI := CobordismLow.hoPullbackModObj (G := G) f g
    letI := CobordismLow.hoPullbackModObj (G := G) f' g'
    IsModHom G (hoPullback.map α β γ hf hg) := by
  let _ := CobordismLow.pathModObj G Z
  let _ := CobordismLow.pathModObj G Z'
  let _ := CobordismLow.hoPullbackModObj (G := G) f g
  let _ := CobordismLow.hoPullbackModObj (G := G) f' g'
  have := isModHom_hoPullback_path (G := G) f g
  have hp' := isModHom_hoPullback_path (G := G) f' g'
  have := isModHom_pathSpace_map (G := G) γ
  have := CobordismLow.isModHom_hoPullback_fst (G := G) f g
  have := CobordismLow.isModHom_hoPullback_snd (G := G) f g
  have hfst := CobordismLow.isModHom_hoPullback_fst (G := G) f' g'
  have hsnd := CobordismLow.isModHom_hoPullback_snd (G := G) f' g'
  refine (isModHom_iff_smulApp G _ _ _).2 fun c a z ↦ ?_
  have comp : ∀ {T : SSet.{u}} [ModObj G T] (π : hoPullback f' g' ⟶ T) [IsModHom G π]
      (ρ : hoPullback f g ⟶ T) [IsModHom G ρ], hoPullback.map α β γ hf hg ≫ π = ρ →
      π.app c ((hoPullback.map α β γ hf hg).app c (smulApp G (hoPullback f g) a z)) =
        π.app c (smulApp G (hoPullback f' g') a ((hoPullback.map α β γ hf hg).app c z)) := by
    intro T _ π _ ρ _ h
    refine Eq.trans ?_ ((isModHom_iff_smulApp G _ _ π).1 inferInstance c a _).symm
    refine (congrArg (fun ψ : hoPullback f g ⟶ T ↦ ψ.app c _) h).trans
      (((isModHom_iff_smulApp G _ _ ρ).1 inferInstance c a z).trans ?_)
    exact congrArg (smulApp G T a) (congrArg (fun ψ : hoPullback f g ⟶ T ↦ ψ.app c z) h).symm
  refine CobordismLow.pullback_app_ext _ _ (n := c.unop) (Prod.ext ?_ ?_) ?_
  · exact comp (hoPullback.fst f' g') _ (hoPullback.map_fst _ _ _ _ _)
  · exact comp (hoPullback.snd f' g') _ (hoPullback.map_snd _ _ _ _ _)
  · exact comp (hoPullback.path f' g') _ (hoPullback.map_path _ _ _ _ _)

end FusionFieldTheory.Rotation
