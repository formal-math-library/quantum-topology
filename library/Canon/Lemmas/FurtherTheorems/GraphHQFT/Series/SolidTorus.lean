/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Surface.Circle

/-!
# Extension of homeomorphisms of a torus over the solid torus

A homeomorphism of the torus `S¹ × S¹` extends over the solid torus `D² × S¹` if it moves a meridian
off some meridian: the image is then isotopic to a meridian.

## Main results

* `FurtherTheorems.GraphHQFT.exists_homeomorph_solidTorus`: the extension.
-/

open Set Metric SolidTorusExtension

namespace FurtherTheorems.GraphHQFT

/-- A homeomorphism of the torus that keeps the meridian `S¹ × {1}` extends over the solid torus. -/
theorem exists_homeomorph_of_image_meridian (F : Circle × Circle ≃ₜ Circle × Circle)
    (hF : ∀ u, (F (u, 1)).2 = 1) (hF' : ∀ u, (F.symm (u, 1)).2 = 1) :
    ∃ Φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      Φ (circleToDisc u, v) = (circleToDisc (F (u, v)).1, (F (u, v)).2) := by
  have h₁ : ∀ u, F (u, 1) = ((F (u, 1)).1, 1) := fun u => Prod.ext rfl (hF u)
  have h₂ : ∀ u, F.symm (u, 1) = ((F.symm (u, 1)).1, 1) := fun u => Prod.ext rfl (hF' u)
  let g : Circle ≃ₜ Circle :=
    { toFun u := (F (u, 1)).1
      invFun u := (F.symm (u, 1)).1
      left_inv u := by
        show (F.symm ((F (u, 1)).1, 1)).1 = u
        rw [← h₁, F.symm_apply_apply]
      right_inv u := by
        show (F ((F.symm (u, 1)).1, 1)).1 = u
        rw [← h₂, F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨g', -, hg'⟩ := Manifold3.exists_homeomorph_disc_of_circle g
  obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_extension
    (F.trans (g.symm.prodCongr (Homeomorph.refl Circle))) fun u =>
      Prod.ext (g.symm_apply_apply u) (hF u)
  refine ⟨Ψ.trans (g'.prodCongr (Homeomorph.refl Circle)), fun u v => ?_⟩
  show (g' (Ψ (circleToDisc u, v)).1, (Ψ (circleToDisc u, v)).2) = _
  rw [hΨ]
  exact Prod.ext ((hg' _).trans (congrArg circleToDisc (g.apply_symm_apply _))) rfl

/-- **Extension over the solid torus**: a homeomorphism of the torus that moves the meridian
`S¹ × {1}` off some meridian extends over the solid torus. -/
theorem exists_homeomorph_solidTorus (F : Circle × Circle ≃ₜ Circle × Circle) (b : Circle)
    (hF : ∀ u, (F (u, 1)).2 ≠ b) :
    ∃ Φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ u v : Circle,
      Φ (circleToDisc u, v) = (circleToDisc (F (u, v)).1, (F (u, v)).2) := by
  have hγ : Continuous fun u : Circle => F (u, 1) := by fun_prop
  obtain ⟨h, hh, h₀, h₁⟩ := Jordan.exists_isotopy_of_disjoint_meridian hγ
    (fun u u' e => (Prod.ext_iff.1 (F.injective e)).1) b hF fun hn => by
      have h := hn.comp_right
        ((ContinuousMap.fst : C(Circle × Circle, Circle)).comp (F.symm : C(_, _)))
      refine Circle.not_nullhomotopic_id ?_
      convert h using 1
      exact ContinuousMap.ext fun u => (congrArg Prod.fst (F.symm_apply_apply (u, 1))).symm
  -- the isotopy and a turn extend
  obtain ⟨σ, -, hσ⟩ := exists_homeomorph_of_isotopy (fun p => h p.1 p.2) hh
    (fun t => (h t).bijective) fun x => by
      show h 0 x = x
      rw [h₀]
      rfl
  let R : Circle ≃ₜ Circle := Homeomorph.mulRight b⁻¹
  let T := (Homeomorph.refl Circle).prodCongr R
  have hT : ∀ y, y ∈ range (fun u => F (u, 1)) ↔ (T (h 1 y)).2 = 1 := fun y => by
    have : h 1 y ∈ h 1 '' range (fun u => F (u, 1)) ↔ y ∈ range fun u => F (u, 1) :=
      (h 1).injective.mem_set_image
    rw [← this, h₁]
    exact mul_inv_eq_one.symm
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_of_image_meridian ((F.trans (h 1)).trans T)
    (fun u => (hT _).1 (mem_range_self u)) fun u => by
      obtain ⟨u', hu'⟩ := (hT (F (((F.trans (h 1)).trans T).symm (u, 1)))).2
        (congrArg Prod.snd (((F.trans (h 1)).trans T).apply_symm_apply (u, 1)))
      rw [← F.injective hu']
  refine ⟨(Ψ.trans ((Homeomorph.refl _).prodCongr R.symm)).trans σ.symm, fun u v => ?_⟩
  refine σ.symm_apply_eq.2 ?_
  rw [hσ]
  show ((Ψ (circleToDisc u, v)).1, R.symm (Ψ (circleToDisc u, v)).2) = _
  rw [hΨ]
  exact Prod.ext rfl (R.symm_apply_apply _)

end FurtherTheorems.GraphHQFT
