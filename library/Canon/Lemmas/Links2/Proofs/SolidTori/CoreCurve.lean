/-
The core curve of the solid torus in the proofs about patterns is the official core.
-/
import Canon.Lemmas.Knot.SolidTorusPattern
import Canon.Manifold3.SolidTorusCore
import Canon.Published2.SolidTori.Core
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The core curve of the solid torus

The proofs about patterns and satellites use the core curve `z ↦ (z, 0)` of the closed solid torus
`S¹ × D²`.  Three official notions speak of this circle, and the curve agrees with each of them.

## Main results

* `Published2.Links.SolidTori.core_eq_range_comp_coreCurve`: the official core circle of a
  parametrised solid torus is the image of the curve.
* `Published2.Links.SolidTori.isSolidTorusCore_univ_iff`: the official cores of `S¹ × D²` are the
  images of the curve under the self-homeomorphisms of `S¹ × D²`.
* `Published2.Links.SolidTori.ribbonMap_core` and
  `Published2.Links.SolidTori.exists_isotopy_core`: in the open solid torus `S¹ × ℝ²`, which
  contains `S¹ × D²`, the curve is an edge of the band of the official framed core
  `SolidTorus.core`, and it is ambient isotopic to the middle circle of this band.
-/

open Metric Set

noncomputable section

namespace Published2.Links.SolidTori

open Knot.Pattern (coreCurve)

/-- The official core circle of a solid torus parametrised by `f` is the image under `f` of the core
curve of the proofs, for every `f`. -/
theorem core_eq_range_comp_coreCurve {X : Type*} (f : Circle × closedBall (0 : ℂ) 1 → X) :
    Published2.SolidTori.core f = range (f ∘ coreCurve) :=
  rfl

/-- A subset of the solid torus `S¹ × D²` is one of its official cores exactly when a homeomorphism
of the solid torus onto itself carries the core curve of the proofs onto it. -/
theorem isSolidTorusCore_univ_iff (c : Set (Circle × closedBall (0 : ℂ) 1)) :
    Manifold3.IsSolidTorusCore univ c ↔
      ∃ e : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
        e '' range coreCurve = c := by
  have key : ∀ e : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
      Subtype.val '' (((Homeomorph.Set.univ _).trans (e.symm.trans (Homeomorph.prodComm _ _))) ⁻¹'
        {x | (x.1 : ℂ) = 0}) = e '' range coreCurve := by
    intro e
    rw [Knot.Pattern.range_coreCurve]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e.symm q, hq, e.apply_symm_apply _⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨e q, mem_univ _⟩, ?_, rfl⟩
      change ((e.symm (e q)).2 : ℂ) = 0
      rw [e.symm_apply_apply]
      exact hq
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨((Homeomorph.Set.univ _).symm.trans (e.trans (Homeomorph.prodComm _ _))).symm, ?_⟩
    rw [← key]
    congr 2
  · rintro ⟨e, rfl⟩
    exact ⟨_, (key e).symm⟩

/-- The closed solid torus `S¹ × D²` as a subspace of the open solid torus `S¹ × ℝ²`. -/
def inclusion (p : Circle × closedBall (0 : ℂ) 1) : SolidTorus :=
  (p.1, (p.2 : ℂ).re, (p.2 : ℂ).im)

/-- The core curve of the proofs is an edge of the band of the official framed core of the open
solid torus, with the same parametrisation. -/
theorem ribbonMap_core (z : Circle) :
    SolidTorus.core.ribbonMap ((), z, 0) = inclusion (coreCurve z) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (1 + 2 * (0 : ℝ)) / 4 - 1 / 4 = (0 : ℂ).re
    norm_num
  · change ((1 / 2 : ℝ) - 1 / 2) / 4 = (0 : ℂ).im
    norm_num

/-- The core curve of the proofs is ambient isotopic, as a parametrised curve in the open solid
torus, to the middle circle of the band of the official framed core. -/
theorem exists_isotopy_core :
    ∃ h : unitInterval → SolidTorus ≃ₜ SolidTorus,
      Continuous (fun p : unitInterval × SolidTorus => h p.1 p.2) ∧ h 0 = Homeomorph.refl _ ∧
        ∀ z, h 1 (inclusion (coreCurve z)) = SolidTorus.core.core () z := by
  refine ⟨fun t => (Homeomorph.refl _).prodCongr
    ((Homeomorph.addRight ((t : ℝ) / 4)).prodCongr (Homeomorph.refl _)), ?_, ?_, fun z => ?_⟩
  · change Continuous fun p : unitInterval × SolidTorus =>
      (p.2.1, p.2.2.1 + (p.1 : ℝ) / 4, p.2.2.2)
    fun_prop
  · refine Homeomorph.ext fun p => Prod.ext rfl (Prod.ext ?_ rfl)
    change p.2.1 + ((0 : unitInterval) : ℝ) / 4 = p.2.1
    simp
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (0 : ℂ).re + ((1 : unitInterval) : ℝ) / 4 = (1 / 2 : ℝ) - 1 / 4
      norm_num
    · change (0 : ℂ).im = ((1 / 2 : ℝ) - 1 / 2) / 4
      norm_num

end Published2.Links.SolidTori
