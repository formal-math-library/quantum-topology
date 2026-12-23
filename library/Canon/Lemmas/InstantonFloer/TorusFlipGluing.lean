/-
Gluing the cylinder over the flat three-torus with the cylinder whose outgoing end is flipped.
-/
import Canon.Lemmas.InstantonFloer.TorusFlipCylinder
import Canon.Lemmas.InstantonFloer.TorusGluing

/-!
# Gluing the cylinder over the flat three-torus with the flipped cylinder

* `InstantonFloer.TorusAxis.isGluing_flipCylinder`: the flipped cylinder is glued from the
  cylinder, onto the lower half, and the flipped cylinder, onto the upper half.
* `InstantonFloer.TorusAxis.not_isGluing_cylinder_cylinder_flipCylinder`: the flipped cylinder is
  not glued from two copies of the cylinder, by any two maps.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open InstantonFloer.OrientedCylinder

/-- **The cylinder followed by the flipped cylinder is the flipped cylinder**: the flipped
cylinder is glued from the cylinder, carried onto the lower half by `(t, y) ↦ (t / 2, y)`, and
the flipped cylinder, carried onto the upper half by `(t, y) ↦ ((1 + t) / 2, y)`. -/
theorem isGluing_flipCylinder :
    OrientedCobordism.IsGluing cylinder flipCylinder flipCylinder
      (lowerHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3))
      (upperHalf : Space 3 (FlatTorus 3) → Space 3 (FlatTorus 3)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -⟩ := isGluing_cylinder
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · exact (congrArg (lowerHalf (m := 3) (Y := FlatTorus 3)) (cylinder_incl_inr y)).trans
      ((lowerHalf_top y).trans
        (congrArg (upperHalf (m := 3) (Y := FlatTorus 3)) (flipCylinder_incl_inl y).symm))
  · exact (congrArg (lowerHalf (m := 3) (Y := FlatTorus 3)) (cylinder_incl_inl y)).trans
      ((lowerHalf_bot y).trans (flipCylinder_incl_inl y).symm)
  · exact (congrArg (upperHalf (m := 3) (Y := FlatTorus 3)) (flipCylinder_incl_inr y)).trans
      ((upperHalf_top (flip y)).trans (flipCylinder_incl_inr y).symm)

/-- **Two cylinders do not glue to the flipped cylinder**: the cylinder over the flat
three-torus with the flipped outgoing end is not glued from two copies of the cylinder, by any
two maps.  The torus coordinates of the two maps along the segment, one after the other, would
be a homotopy from the identity to the flip. -/
theorem not_isGluing_cylinder_cylinder_flipCylinder (j₁ : cylinder.W → flipCylinder.W)
    (j₂ : cylinder.W → flipCylinder.W) :
    ¬ OrientedCobordism.IsGluing cylinder cylinder flipCylinder j₁ j₂ := by
  rintro ⟨h1, -, -, -, h5, -, -, -, -, -, hmid, hbot, htop⟩
  -- the torus coordinates of the two maps along the segment
  set pr : Space 3 (FlatTorus 3) → FlatTorus 3 := fun p => (toProd p).2 with hpr
  set A : FlatTorus 3 × Icc (0 : ℝ) 1 → FlatTorus 3 := fun z =>
    pr (j₁ (ofProd (z.2, z.1) : Space 3 (FlatTorus 3))) with hA
  set B : FlatTorus 3 × Icc (0 : ℝ) 1 → FlatTorus 3 := fun z =>
    pr (j₂ (ofProd (z.2, z.1) : Space 3 (FlatTorus 3))) with hB
  have hAc : Continuous A :=
    continuous_toProd_snd.comp (h1.continuous.comp continuous_ofProd_swap)
  have hBc : Continuous B :=
    continuous_toProd_snd.comp (h5.continuous.comp continuous_ofProd_swap)
  have hA0 : ∀ q, A (q, ⊥) = q := fun q => by
    have e := hbot q
    rw [cylinder_incl_inl, flipCylinder_incl_inl] at e
    exact congrArg pr e
  have hAB : ∀ q, A (q, ⊤) = B (q, ⊥) := fun q => by
    have e := hmid q
    rw [cylinder_incl_inr, cylinder_incl_inl] at e
    exact congrArg pr e
  have hB1 : ∀ q, B (q, ⊤) = flip q := fun q => by
    have e := htop q
    rw [cylinder_incl_inr, flipCylinder_incl_inr] at e
    exact congrArg pr e
  -- one after the other
  have hproj : ∀ c : ℝ → ℝ, Continuous c →
      Continuous fun z : FlatTorus 3 × Icc (0 : ℝ) 1 =>
        (z.1, projIcc (0 : ℝ) 1 zero_le_one (c (z.2 : ℝ))) := fun c hc =>
    continuous_fst.prodMk
      (continuous_projIcc.comp (hc.comp (continuous_subtype_val.comp continuous_snd)))
  refine not_exists_homotopy_flip
    ⟨fun z => if (z.2 : ℝ) ≤ 1 / 2 then A (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * z.2))
      else B (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * z.2 - 1)), ?_, fun q => ?_, fun q => ?_⟩
  · refine Continuous.if_le (hAc.comp (hproj (fun t => 2 * t) (by fun_prop)))
      (hBc.comp (hproj (fun t => 2 * t - 1) (by fun_prop)))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun z hz => ?_
    have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ)) = ⊤ := by
      rw [hz]
      exact Subtype.ext (by norm_num [projIcc])
    have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ) - 1) = ⊥ := by
      rw [hz]
      exact Subtype.ext (by norm_num [projIcc])
    change A (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ))) =
      B (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * (z.2 : ℝ) - 1))
    rw [e1, e2, hAB]
  · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ((⊥ : Icc (0 : ℝ) 1) : ℝ)) = ⊥ :=
      Subtype.ext (by norm_num [projIcc])
    have h : (((⊥ : Icc (0 : ℝ) 1) : ℝ)) ≤ 1 / 2 := by norm_num
    change (if (((⊥ : Icc (0 : ℝ) 1) : ℝ)) ≤ 1 / 2 then
      A (q, projIcc (0 : ℝ) 1 zero_le_one (2 * ((⊥ : Icc (0 : ℝ) 1) : ℝ))) else _) = q
    rw [if_pos h, e, hA0]
  · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ((⊤ : Icc (0 : ℝ) 1) : ℝ) - 1) = ⊤ :=
      Subtype.ext (by norm_num [projIcc])
    have h : ¬ (((⊤ : Icc (0 : ℝ) 1) : ℝ)) ≤ 1 / 2 := by norm_num
    change (if (((⊤ : Icc (0 : ℝ) 1) : ℝ)) ≤ 1 / 2 then _ else
      B (q, projIcc (0 : ℝ) 1 zero_le_one (2 * ((⊤ : Icc (0 : ℝ) 1) : ℝ) - 1))) = flip q
    rw [if_neg h, e, hB1]

end InstantonFloer.TorusAxis
