/-
Holomorphic parametrisations of a cell.
-/
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.Proofs.HolomorphicCell
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.Reparametrisation

/-!
# Holomorphic parametrisations

A cell with the corners of a positive domain has a holomorphic parametrisation, in which the first
corner can be put at the angle zero.

## Main results

* `FurtherProofs.BorderedCells.exists_isHolomorphic_of_isPositiveDomain`: a cell with the corners
  of a positive domain has a holomorphic one between the same generators.
* `FurtherProofs.BorderedCells.exists_isDiscParam_corner_zero`: a holomorphic parametrisation with
  the first corner at the angle zero.
-/

open Set Metric HeegaardFloer BorderedFloer
open scoped Real Manifold

noncomputable section

open FloerTheory.BorderedNice FloerTheory.BorderedNice.Cell

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- **A cell with the corners of a positive domain has a holomorphic one** between the same
generators. -/
theorem exists_isHolomorphic_of_isPositiveDomain (C : Cell H x y ρs n)
    (hn : Boundedness.IsPositiveDomain H x y n) : ∃ C' : Cell H x y ρs n, IsHolomorphic C' := by
  refine (exists_isHolomorphic C).resolve_right fun ⟨C', hC'⟩ => ?_
  -- the curve in the other direction would give the domain the opposite corners
  obtain ⟨J, hJ⟩ := nonempty_structuresSplitOver H univ
  obtain ⟨g, hg⟩ := EdgeCover.exists_isEdgeCover C'.sides_eq C'.corner_lt C'.corner_last
  obtain ⟨hcurve, hdom⟩ := exists_isCurve_of_isHolomorphic C' hg hC' hn.eq_on_regions
    fun s hs a v => (hJ.2 s hs).2 a (mem_univ a) v
  obtain ⟨hax, hay⟩ := C.bot_mem (Nat.zero_le _)
  set a := C.param (circlePoint (C.corner (2 * 0)))
  have hab : a ∈ H.alphaSet ∩ H.betaSet := ⟨(x.2.1 hax).1.1, (x.2.1 hax).2⟩
  obtain ⟨Ψ, hΨ, haxΨ, he⟩ := hn.corners a hab
  obtain ⟨Ψ', hΨ', haxΨ', he'⟩ :=
    (Boundedness.isPositiveDomain_of_isCurve hcurve hJ hdom).corners a hab
  rw [← FloerAnalysis.CornerChart.alternatingSum_eq_of_isStraightening hn.eq_on_regions
    one_ne_zero one_ne_zero hΨ hΨ' haxΨ haxΨ', he] at he'
  simp [hax, hay] at he'

/-- **A cell with the corners of a positive domain** has a holomorphic parametrisation with the
first corner at the angle zero. -/
theorem exists_isDiscParam_corner_zero (C : Cell H x y ρs n)
    (hn : Boundedness.IsPositiveDomain H x y n) :
    ∃ C' : Cell H x y ρs n, C'.IsDiscParam C'.param ∧ C'.corner 0 = 0 := by
  obtain ⟨C₁, hC₁⟩ := exists_isHolomorphic_of_isPositiveDomain C hn
  set c := circlePoint (C₁.corner 0)
  have hc : ‖c‖ = 1 := norm_circlePoint _
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have hmul : ∀ t, c * circlePoint (t - C₁.corner 0) = circlePoint t := fun t => by
    simp only [c, circlePoint, ← Complex.exp_add]
    push_cast
    ring_nf
  have hball : (fun z => c * z) '' ball 0 1 = ball 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [hc] using hw
    · exact fun hz => ⟨c⁻¹ * z, by simpa [hc] using hz, mul_inv_cancel_left₀ hc0 z⟩
  have hclosed : (fun z => c * z) '' closedBall 0 1 = closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [hc] using hw
    · exact fun hz => ⟨c⁻¹ * z, by simpa [hc] using hz, mul_inv_cancel_left₀ hc0 z⟩
  have hm : MapsTo (fun z => c * z) (closedBall 0 1) (closedBall 0 1) :=
    mapsTo_iff_image_subset.2 hclosed.subset
  have h : IsReparametrisation C₁ (fun z => C₁.param (c * z)) fun t => t - C₁.corner 0 :=
    { continuousOn := C₁.continuousOn.comp (continuousOn_const.mul continuousOn_id) hm
      injOn := fun z hz w hw e => mul_left_cancel₀ hc0 (C₁.injOn (hm hz) (hm hw) e)
      image_ball := by rw [← image_image C₁.param (fun z => c * z), hball]
      image_closedBall := by rw [← image_image C₁.param (fun z => c * z), hclosed]
      strictMonoOn := fun a _ b _ hab => sub_lt_sub_right hab _
      last := by rw [C₁.corner_last]; ring
      surjOn := fun s hs => ⟨s + C₁.corner 0, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
      apply_circlePoint := fun t _ => congrArg C₁.param (hmul t) }
  refine ⟨h.cell, ⟨h.continuousOn, h.injOn.bijOn_image,
    (h.injOn.mono ball_subset_closedBall).bijOn_image, ?_⟩, sub_self _⟩
  exact hC₁.1.comp ((differentiable_id.const_mul c).differentiableOn.mdifferentiableOn)
    fun z hz => hball.subset (mem_image_of_mem _ hz)

end FurtherProofs.BorderedCells
