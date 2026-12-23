/-
Gluing a decorated curve of the boundary torus to the empty link is the inclusion of its
neighbourhood.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# Decorated boundary curves as tubes in the solid torus

The neighbourhood of a curve of the boundary torus is embedded in the solid torus through the
collar of the boundary.  Gluing the decorated curve to the empty link is the map of skeins which
this embedding induces.

## Main results

* `FurtherTheory.preserves_outer_slopeEmbedding`: the embedding preserves the orientations.
* `FurtherTheory.boundaryAction_decorate_one_eq_map`: gluing is the induced map.
-/

noncomputable section

namespace FurtherTheory

open scoped Manifold ContDiff
open Skein Homfly Homfly.FramedAnnulus Homfly.TorusPlacement

variable {K : Type*} [Field K] (v s : Kˣ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)

/-- The embedding of the neighbourhood of a boundary curve in the solid torus is smooth. -/
theorem contMDiff_outer_slopeEmbedding :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (Collar.outer Lens.shell ∘ slopeEmbedding γ) :=
  (Collar.contMDiff_level Lens.isCollarOfEnd_shell.1.contMDiff Collar.contDiff_lift).comp
    (contMDiff_slopeEmbedding γ)

/-- The embedding of the neighbourhood of a boundary curve in the solid torus is injective. -/
theorem injective_outer_slopeEmbedding :
    Function.Injective (Collar.outer Lens.shell ∘ slopeEmbedding γ) :=
  (Collar.injective_level Lens.isCollarOfEnd_shell.2.1 Collar.deriv_lift_pos).comp
    (injective_slopeEmbedding γ)

/-- The embedding of the neighbourhood of a boundary curve preserves the orientations. -/
theorem preserves_outer_slopeEmbedding :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      (Collar.outer Lens.shell ∘ slopeEmbedding γ) := fun x =>
  Manifold.Orientation.PreservesAt.comp
    (Collar.preserves_level Lens.isCollarOfEnd_shell.1.contMDiff Lens.isCollarOfEnd_shell.2.2.1
      Collar.contDiff_lift Collar.deriv_lift_pos (slopeEmbedding γ x))
    (preserves_slopeEmbedding γ x)
    ((Collar.contMDiff_level Lens.isCollarOfEnd_shell.1.contMDiff
      Collar.contDiff_lift).mdifferentiableAt (by simp))
    ((contMDiff_slopeEmbedding γ).mdifferentiableAt (by simp))

/-- The map of skeins induced by a composite is the composite of the induced maps, for an
embedding of the solid torus in the thickened torus. -/
theorem map_map_eq_map_comp {a z δ : K} {f : (Circle × ℝ) × ℝ → (Circle × Circle) × ℝ}
    {g : (Circle × Circle) × ℝ → (Circle × ℝ) × ℝ} (hf hfi hfo hg hgi hgo hgf hgfi hgfo)
    (x : FramedSkein (thickenedOrientation annulusOrientation) a z δ) :
    FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
        (o' := thickenedOrientation annulusOrientation) (j := g) a z δ hg hgi hgo
      (FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation Surface.torusOrientation) (j := f) a z δ hf hfi hfo x) =
      FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation annulusOrientation) (j := g ∘ f) a z δ hgf hgfi hgfo x := by
  refine LinearMap.congr_fun (f := (FramedSkein.map a z δ hg hgi hgo).comp
    (FramedSkein.map a z δ hf hfi hfo)) (FramedSkein.hom_ext fun n b hb => ?_) x
  rw [LinearMap.comp_apply, FramedSkein.map_mk, FramedSkein.map_mk, FramedSkein.map_mk]
  rfl

/-- A link of the torus glued to the empty link is its image in the collar. -/
theorem boundaryAction_one_eq_map (y : TorusAlgebra v s) :
    boundaryAction v s y 1 =
      FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
        (o' := thickenedOrientation annulusOrientation) (j := Collar.outer Lens.shell) _ _ _
        (Collar.contMDiff_level Lens.isCollarOfEnd_shell.1.contMDiff Collar.contDiff_lift)
        (Collar.injective_level Lens.isCollarOfEnd_shell.2.1 Collar.deriv_lift_pos)
        (Collar.preserves_level Lens.isCollarOfEnd_shell.1.contMDiff
          Lens.isCollarOfEnd_shell.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos) y := by
  rw [boundaryAction_eq_collarAction]
  revert y
  refine LinearMap.congr_fun
    (f := (FramedSkein.collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Lens.isCollarOfEnd_shell).flip 1)
    (FramedSkein.hom_ext fun n b hb => ?_)
  erw [LinearMap.flip_apply, FramedSkein.map_mk]
  rw [show (1 : AnnulusAlgebra v s) =
      FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) from rfl,
    FramedSkein.collarAction]
  erw [FramedSkein.pushUnion_mk]
  refine FramedSkein.mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _
    (finCongr (Nat.add_zero n)) fun i => ?_)
  induction i using Fin.addCases with
  | left i =>
    funext p
    erw [Fin.append_left]
    rfl
  | right i => exact i.elim0

/-- A decorated boundary curve glued to the empty link is the image of the decoration under the
embedding of the neighbourhood of the curve in the solid torus. -/
theorem boundaryAction_decorate_one_eq_map (x : AnnulusAlgebra v s) :
    boundaryAction v s (TorusAlgebra.decorate _ _ _ γ x) 1 =
      FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation annulusOrientation) _ _ _
        (contMDiff_outer_slopeEmbedding γ) (injective_outer_slopeEmbedding γ)
        (preserves_outer_slopeEmbedding γ) x := by
  rw [boundaryAction_one_eq_map]
  exact map_map_eq_map_comp _ _ _ _ _ _ _ _ _ x

end FurtherTheory

end
