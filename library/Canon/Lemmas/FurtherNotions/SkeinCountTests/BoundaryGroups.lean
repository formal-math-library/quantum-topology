/-
The first homology of the cylinder branes and of the flat brane.
-/
import Canon.Lemmas.FurtherNotions.SkeinCountTests.PuncturedPlane
import Canon.Lemmas.FurtherNotions.SkeinCountTests.TimeSlices
import Canon.Lemmas.SkeinCount.CylinderBrane
import Canon.Lemmas.SkeinCount.FlatBrane

/-!
# The boundary groups of two branes

The cylinders `{|z₁| = ρ s}` of `ℂ³` have infinite cyclic first homology, and the flat brane `ℝ³`
has none.

## Main results

* `FurtherNotions.SkeinCountTests.exists_homotopyEquiv_cylinder`: the track of the cylinders is homotopy
  equivalent to the punctured plane, by the first coordinate.
* `FurtherNotions.SkeinCountTests.exists_boundaryGroup_cylinder_equiv`: the boundary group of the
  cylinders is `ℤ`, by the number of turns of the first coordinate.
* `FurtherNotions.SkeinCountTests.subsingleton_boundaryGroup_flat`: that of the flat brane is zero.
-/

noncomputable section

open Set AlgebraicTopology CategoryTheory SkeinsOnBranes
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

open Cylinder

/-- The track of the cylinders. -/
theorem mem_track_cylinder {ρ : ℝ → ℝ} (hpos : ∀ s, 0 < ρ s) {q : (Fin 3 → ℂ) × ℝ} :
    q ∈ track (fun s => cylinderMap (ρ s)) ↔
      ‖q.1 0‖ = ρ q.2 ∧ (q.1 1).im = 0 ∧ (q.1 2).im = 0 :=
  iff_of_eq (congrArg (q.1 ∈ ·) (range_cylinderMap (hpos q.2)))

/-- The first coordinate is a homotopy equivalence from the track of the cylinders to the punctured
plane. -/
theorem exists_homotopyEquiv_cylinder {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hpos : ∀ s, 0 < ρ s) :
    ∃ e : ContinuousMap.HomotopyEquiv (track fun s => cylinderMap (ρ s)) ({0}ᶜ : Set ℂ),
      ∀ x, e x = restrictPair firstCoord (mapsTo_firstCoord ρ hpos) x := by
  have hn : ∀ w : ({0}ᶜ : Set ℂ), 0 < ‖(w : ℂ)‖ := fun w => norm_pos_iff.2 w.2
  have hw : Continuous fun w : ({0}ᶜ : Set ℂ) => ρ 0 / ‖(w : ℂ)‖ :=
    continuous_const.div (by fun_prop) fun w => (hn w).ne'
  let j : C(({0}ᶜ : Set ℂ), track fun s => cylinderMap (ρ s)) :=
    ⟨fun w => ⟨(![((ρ 0 / ‖(w : ℂ)‖ : ℝ) : ℂ) * w, 0, 0], 0), (mem_track_cylinder hpos).2 ⟨by
      simp [abs_of_pos (hpos 0), (hn w).ne'], by simp, by simp⟩⟩,
      Continuous.subtype_mk (.prodMk (continuous_pi fun k => by
        fin_cases k
        · exact (Complex.continuous_ofReal.comp hw).mul continuous_subtype_val
        · exact continuous_const
        · exact continuous_const) continuous_const) _⟩
  let H : unitInterval × (track fun s => cylinderMap (ρ s)) → (Fin 3 → ℂ) × ℝ := fun p =>
    (![((ρ (p.1 * p.2.1.2) / ρ p.2.1.2 : ℝ) : ℂ) * p.2.1.1 0, ((p.1 : ℝ) : ℂ) * p.2.1.1 1,
      ((p.1 : ℝ) : ℂ) * p.2.1.1 2], p.1 * p.2.1.2)
  have hH : Continuous H := .prodMk (continuous_pi fun k => by
    fin_cases k
    · exact (Complex.continuous_ofReal.comp ((hρ.comp (by fun_prop)).div (hρ.comp (by fun_prop))
        fun _ => (hpos _).ne')).mul (by fun_prop)
    · exact (by fun_prop : Continuous fun p : unitInterval × (track fun s => cylinderMap (ρ s)) =>
        ((p.1 : ℝ) : ℂ) * p.2.1.1 1)
    · exact (by fun_prop : Continuous fun p : unitInterval × (track fun s => cylinderMap (ρ s)) =>
        ((p.1 : ℝ) : ℂ) * p.2.1.1 2)) (by fun_prop)
  have hm : ∀ p, H p ∈ track fun s => cylinderMap (ρ s) := fun p => by
    obtain ⟨h0, h1, h2⟩ := (mem_track_cylinder hpos).1 p.2.2
    refine (mem_track_cylinder hpos).2 ⟨?_, by simp [H, h1], by simp [H, h2]⟩
    simp [H, h0, abs_of_pos (hpos _), (hpos _).ne']
  let G : unitInterval × ({0}ᶜ : Set ℂ) → ℂ := fun p =>
    (((1 - (p.1 : ℝ)) * (ρ 0 / ‖(p.2 : ℂ)‖) + p.1 : ℝ) : ℂ) * p.2
  have hG : Continuous G := (Complex.continuous_ofReal.comp (((by fun_prop : Continuous
    fun p : unitInterval × ({0}ᶜ : Set ℂ) => 1 - (p.1 : ℝ)).mul (hw.comp continuous_snd)).add
      (by fun_prop))).mul (by fun_prop)
  have hg : ∀ p, G p ∈ ({0}ᶜ : Set ℂ) := fun p => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) p.2.2
    have h := div_pos (hpos 0) (hn p.2)
    rcases p.1.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using ⟨(hpos 0).ne', p.2.2⟩
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 p.1.2.2) h.le) h0).ne'
  refine ⟨⟨restrictPair firstCoord (mapsTo_firstCoord ρ hpos), j,
    ⟨⟨⟨fun p => ⟨H p, hm p⟩, hH.subtype_mk _⟩, fun q => Subtype.ext ?_, fun q => Subtype.ext ?_⟩⟩,
    ⟨⟨⟨fun p => ⟨G p, hg p⟩, hG.subtype_mk _⟩, fun w => Subtype.ext ?_, fun w => Subtype.ext ?_⟩⟩⟩,
    fun _ => rfl⟩
  · have h0 := ((mem_track_cylinder hpos).1 q.2).1
    show H (0, q) = (![((ρ 0 / ‖q.1.1 0‖ : ℝ) : ℂ) * q.1.1 0, 0, 0], 0)
    simp [H, h0]
  · refine Prod.ext (funext fun k => ?_) (by simp [H])
    fin_cases k <;> simp [H, (hpos _).ne']
  · show G (0, w) = ((ρ 0 / ‖(w : ℂ)‖ : ℝ) : ℂ) * w
    simp [G]
  · simp [G]

/-- **The first homology of the cylinders is `ℤ`**: a class is the number of turns of the first
coordinate about the origin. -/
theorem exists_boundaryGroup_cylinder_equiv {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ s, 0 < ρ s) : ∃ ψ : (brane ρ hρ hpos).BoundaryGroup ≃ₗ[ℤ] ℤ, ∀ x,
      turn (direction.comp (restrictPair firstCoord (mapsTo_firstCoord ρ hpos))) x =
        2 * Real.pi * ψ x := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_cylinder hρ.continuous hpos
  obtain ⟨χ, -, hχ⟩ := exists_puncturedPlane_equiv
  have := quasiIso_singularChainMap_of_homotopyEquiv ℤ _ e he
  have hb := ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    (singularChainMap ℤ (restrictPair firstCoord (mapsTo_firstCoord ρ hpos))) 1)
  exact ⟨(LinearEquiv.ofBijective _ hb).trans χ, fun x => (turn_map _ _ _).symm.trans (hχ _)⟩

/-- The map `z ↦ (zⁿ, 0, 0)` is smooth. -/
theorem contDiff_power (n : ℕ) : ContDiff ℝ ∞ fun z : ℂ => (![z ^ n, 0, 0] : Fin 3 → ℂ) :=
  contDiff_pi.2 fun k => by
    fin_cases k
    exacts [contDiff_id.pow n, contDiff_const, contDiff_const]

/-- **The flat brane has no first homology.** -/
theorem subsingleton_boundaryGroup_flat : Subsingleton Flat.brane.BoundaryGroup := by
  obtain ⟨h, -⟩ := exists_trackHomeomorph Flat.brane.toBraneFamily
  have := h.symm.contractibleSpace
  exact subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
    one_ne_zero (track Flat.brane.map)

end FurtherNotions.SkeinCountTests

end
