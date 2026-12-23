/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Slopes
import Canon.Lemmas.Homfly.FramedSkein.CollarModule
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ShellRetract
import Canon.Lemmas.Skein.LensSpace.ShellCollar

/-!
# The boundary torus acting on the solid torus

On the empty link the torus acts through the shell, the decorations of the longitude act by
stacking, and the negative of a slope gives the flipped link.

## Main results

* `Homfly.Cables.collarAction_shell_one`: the action on the empty link.
* `Homfly.Cables.collarAction_decorate_one`: the decorations of the longitude multiply.
* `Homfly.Cables.map_shell_decorate_neg`, `Homfly.Cables.map_flipAcross_mul`: the flip.
-/

open Skein Function Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

open TorusPlacement TorusAlgebra

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The map of skeins induced by the shell. -/
abbrev shellMap : FramedSkeinAlgebra Surface.torusOrientation a z δ →ₗ[R]
    FramedSkeinAlgebra annulusOrientation a z δ :=
  FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
    (o' := thickenedOrientation annulusOrientation) (j := Lens.shell) a z δ
    Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell

/-- The flip of the skein of the solid torus. -/
abbrev flip : FramedSkeinAlgebra annulusOrientation a z δ →ₗ[R]
    FramedSkeinAlgebra annulusOrientation a z δ :=
  FramedSkein.map a z δ contMDiff_flipAcross injective_flipAcross preserves_flipAcross

/-- On the empty link the boundary acts through the shell. -/
theorem collarAction_shell_one (y : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell y 1 = shellMap a z δ y :=
  LinearMap.congr_fun (FramedSkein.hom_ext
    (f := LinearMap.applyₗ (1 : FramedSkeinAlgebra annulusOrientation a z δ) ∘ₗ
      FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell)
    fun _ b hb => FramedSkein.collarAction_apply_one_mk a z δ Lens.isCollarOfEnd_shell b hb
      Fin.elim0 (IsBandFamily.of_fin_zero _)) y

/-- The decorations of the longitude act by stacking. -/
theorem collarAction_decorate_one (y c : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell (decorate a z δ 1 y) c = y * c := by
  rw [← map_shell_decorate_one a z δ c, ← collarAction_shell_one, ← Module.End.mul_apply,
    ← FramedSkein.collarAction_map_mul, ← decorate_stack, collarAction_shell_one,
    map_shell_decorate_one, collarAction_shell_one, map_shell_decorate_one]

/-- The second flip is the shell of the action of `-1` on the torus. -/
theorem map_flipUp_shellMap (y : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    FramedSkein.map a z δ contMDiff_flipUp injective_flipUp preserves_flipUp (shellMap a z δ y) =
      shellMap a z δ (mappingClassMap a z δ (-1) y) := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (f := (FramedSkein.map a z δ contMDiff_flipUp injective_flipUp preserves_flipUp).comp
      (shellMap a z δ)) (g :=
          (shellMap a z δ).comp (mappingClassMap a z δ (-1))) fun n b hb => ?_) y
  simp only [LinearMap.comp_apply, shellMap, map_thickMatrix_mk, FramedSkein.map_mk]
  congr 1
  funext i p
  obtain ⟨⟨l, m⟩, t⟩ := b i p
  simp [flipUp, Lens.shell, thickMatrix]

/-- The flips give the same map of the skein. -/
theorem map_flipUp_eq (y : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.map a z δ contMDiff_flipUp injective_flipUp preserves_flipUp y = flip a z δ y := by
  have h := map_flipUp_shellMap a z δ (decorate a z δ 1 y)
  rwa [map_shell_decorate_one, mappingClassMap_decorate, mul_one, decorate_neg,
    map_shell_decorate_one] at h

/-- The negative of a slope gives the flipped link of the solid torus. -/
theorem map_shell_decorate_neg (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra annulusOrientation a z δ) :
    shellMap a z δ (decorate a z δ (-γ) x) = flip a z δ (shellMap a z δ (decorate a z δ γ x)) := by
  rw [← map_flipUp_eq, map_flipUp_shellMap, mappingClassMap_decorate, neg_one_mul]

/-- The flip keeps stacks. -/
theorem map_flipAcross_mul (x y : FramedSkeinAlgebra annulusOrientation a z δ) :
    flip a z δ (x * y) = flip a z δ x * flip a z δ y := by
  apply decorate_one_injective a z δ
  rw [decorate_stack, ← decorate_neg, ← decorate_neg, ← decorate_neg, decorate_stack]

/-- The flip fixes the empty link. -/
theorem map_flipAcross_one : flip a z δ 1 = 1 :=
  (FramedSkein.map_mk a z δ contMDiff_flipAcross injective_flipAcross preserves_flipAcross
      Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
    (FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

end Homfly.Cables
