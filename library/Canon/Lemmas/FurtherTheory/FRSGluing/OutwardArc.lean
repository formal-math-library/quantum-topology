/-
The ball with one arc directed outwards.
-/
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball
import Canon.Lemmas.DGGPR.Operations.Basic

/-!
# A ball with an arc directed outwards

The bands and the coupon of the arc ball of `DefectTQFT.ArcBall`, with both bands directed away from
the coupon and ending at positive points.

## Main definitions

* `FurtherTheory.FRSGluing.outwardSphere c`: the sphere with two positive points.
* `FurtherTheory.FRSGluing.outwardInBall B c e`: the graph in the ball.

## Main results

* `FurtherTheory.FRSGluing.ribbons_outwardInBall`, `FurtherTheory.FRSGluing.coupon_outwardInBall`:
  its figure.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT.FRS CGP.UnitBall DefectTQFT DefectTQFT.ArcBall
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- The graph of two bands that start at one coupon: the first at its bottom and the second at its
top base, both directed away from it. -/
abbrev outwardGraph : RibbonGraphB where
  __ := arcGraph
  dir _ := true

variable {C : Type u}

/-- The end of an outward ribbon on the top face. -/
def outwardPoint (c : Fin 2 → C) (r : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2 - ribbonSign r / 4, 1 / 2), (0, 1), c r, true)

/-- The two ends on the top face. -/
def outwardPoints (c : Fin 2 → C) : Boundary C where
  pts := range (outwardPoint c)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨r, rfl⟩
    exact (topPoints c).mem_openSquare (topPoint c r) (mem_range_self r)
  framing_ne_zero := by
    rintro _ ⟨r, rfl⟩
    simp [outwardPoint]
  position_injective := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    simp [outwardPoint] at h
    rw [ribbonSign_injective (a₁ := r) (a₂ := r') (by linarith)]

/-- The positive point at an end, framed by the second axis. -/
def outwardMark (c : Fin 2 → C) (r : Fin 2) : MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  __ := endMark c r
  positive := true

/-- The sphere with two positive points at the ends of a diameter. -/
def outwardSphere (c : Fin 2 → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := range (outwardMark c)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [endPoint_injective h]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing: the bands coloured by `c 0` and `c 1`, the coupon by `e`.  The bands and the square
are those of the arc directed inwards. -/
def outwardDiagram (c : Fin 2 → C) (e : (c 0)ᘁ ⟶ c 1) :
    Diagram (Boundary.empty : Boundary C) (outwardPoints c) :=
  let D := arcDiagram (C := DiscreteGroupCat Unit) (fun _ => 𝟙_ _)
    (DiscreteGroupCat.homOfEq (Subsingleton.elim _ _))
  { graph := outwardGraph
    colouring := ⟨c, fun _ => e⟩
    strand := band
    framing _ _ := (0, 1, 0)
    plaque _ := square
    boundary_covered := fun top a ha => by
      cases top
      · simp [Boundary.empty] at ha
      · obtain ⟨r, rfl⟩ := ha
        exact ⟨(r, true), (isFree_arcGraph _).2 rfl, band_one r⟩
    plaque_upward := D.plaque_upward
    strand_contDiff := D.strand_contDiff
    framing_contDiff := D.framing_contDiff
    plaque_contDiff := D.plaque_contDiff
    framing_independent := D.framing_independent
    plaque_immersion := D.plaque_immersion
    annular_periodic := D.annular_periodic
    strand_injective := D.strand_injective
    plaque_injective := D.plaque_injective
    strand_plaque := D.strand_plaque
    legs_attached := D.legs_attached
    strand_mem_openCube := D.strand_mem_openCube
    plaque_mem_openCube := D.plaque_mem_openCube
    free_end := fun b hb => by
      obtain ⟨r, e'⟩ := b
      obtain rfl : e' = true := (isFree_arcGraph _).1 hb
      refine ⟨true, outwardPoint c r, mem_range_self (f := outwardPoint c) r, rfl, rfl,
        band_one r, rfl, ?_⟩
      have h1 : Ioi (4 / 5 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [h1, self_mem_nhdsWithin] with s hs hs'
      rw [band_of_ge r (le_of_lt hs) hs'.2]
      exact ⟨rfl, rfl, rfl⟩ }

variable (B : CGP.UnitBall.Model)

/-- The ball with the arc directed outwards. -/
def outwardInBall (c : Fin 2 → C) (e : (c 0)ᘁ ⟶ c 1) :
    DGGPR.CobordismGraph (S := DecoratedSurface.empty) (S' := outwardSphere c) B.W where
  bottom := Boundary.empty
  top := outwardPoints c
  diagram := outwardDiagram c e
  nhd := tubeNhd
  chart _ := ballChart B
  isOpen_nhd := isOpen_tubeNhd
  support_subset_nhd := (arcInBall (C := DiscreteGroupCat Unit) B (fun _ => 𝟙_ _)
    (DiscreteGroupCat.homOfEq (Subsingleton.elim _ _))).support_subset_nhd
  contMDiffOn_chart _ := contMDiffOn_ballChart B
  injOn_chart _ := injOn_ballChart B
  preservesAt_chart _ _ hp := preservesAt_ballChart B hp
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨r, rfl⟩
    exact ⟨outwardMark c r, mem_range_self r, ⟨_, band_mem_tubeNhd r ⟨le_rfl, one_pos⟩⟩,
      rfl, rfl, (isProductEnd_endMark B c r).2.2⟩
  marks_top := by
    rintro _ ⟨r, rfl⟩
    exact ⟨outwardPoint c r, mem_range_self r, ⟨_, band_mem_tubeNhd r ⟨le_rfl, one_pos⟩⟩,
      rfl, rfl, (isProductEnd_endMark B c r).2.2⟩

/-- The ribbons of the graph, read in space. -/
theorem ribbons_outwardInBall (c : Bool → C) (e : (c true)ᘁ ⟶ c false) :
    (outwardInBall B ![c true, c false] e).figure.1 =
      {z | ∃ b : Bool, ∃ r ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
        ballPoint B z.1 = (0, 0, side b * r) ∧ z.2.2.2 = c b ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) z.1 z.2.1 =
            ((0 : ℝ), (0 : ℝ), a * side b) ∧
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) z.1 z.2.2.1 = ((0 : ℝ), d, x)} := by
  have hcol : ∀ r : Fin 2, (![c true, c false] : Fin 2 → C) r = c (decide (r = 0)) := fun r => by
    fin_cases r <;> rfl
  ext z
  refine (CobordismGraph.mem_figure_fst_iff (outwardInBall B ![c true, c false] e) z).trans
    ⟨?_, ?_⟩
  · rintro ⟨-, _, ⟨r, s, hs, a, ha, b, hb, x, rfl⟩, hin, rfl⟩
    change Fin 2 at r
    have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 fun h => by
      have h1 : (band r s).2.2 < 1 := hin.2.2
      rw [h, band_one] at h1
      exact lt_irrefl _ h1⟩
    have h1 := mfderiv_ballPoint_band B r hs' (a * outward true) 0
    have h2 := mfderiv_ballPoint_band B r hs' x b
    rw [zero_smul, add_zero] at h1
    rw [add_comm (x • deriv (band r) s)] at h2
    refine ⟨decide (r = 0), 1 / 4 + 3 / 4 * s, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩,
      a * (3 / 4), by positivity, b * (3 * ballScale (param r s / 3)),
      mul_pos hb (mul_pos three_pos (ballScale_pos _)), x * (ribbonSign r * (3 / 4)),
      (ballPoint_band B r hs').trans (by rw [side_decide, param]), hcol r, h1.trans ?_, h2⟩
    rw [side_decide]
    exact Prod.ext rfl (Prod.ext (zero_mul _) (by simp [outward]; ring))
  · obtain ⟨w, τ, n, X⟩ := z
    rintro ⟨t, ρ, hρ, a, ha, d, hd, x, hpos, hX, hτ, hn⟩
    dsimp only at hpos hX hτ hn
    obtain ⟨r, rfl⟩ : ∃ r : Fin 2, decide (r = 0) = t := by
      cases t
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    subst hX
    rw [side_decide] at hτ
    set s := (ρ - 1 / 4) * (4 / 3) with hsdef
    have hs : s ∈ Ico (0 : ℝ) 1 := ⟨by rw [hsdef]; linarith [hρ.1], by rw [hsdef]; linarith [hρ.2]⟩
    obtain rfl : ballChart B (band r s) = w := by
      refine ballPoint_injective B ((ballPoint_band B r hs).trans (Eq.trans ?_ hpos.symm))
      rw [side_decide, param, hsdef]
      ring_nf
    have hB := mul_pos three_pos (ballScale_pos (param r s / 3))
    have h1 := mfderiv_ballPoint_band B r hs (a * (4 / 3) * outward true) 0
    have h2 := mfderiv_ballPoint_band B r hs (x * (ribbonSign r * (4 / 3)))
      (d / (3 * ballScale (param r s / 3)))
    rw [zero_smul, add_zero] at h1
    rw [add_comm (_ • deriv (band r) s)] at h2
    refine ⟨⟨_, band_mem_tubeNhd r hs⟩, (band r s, (a * (4 / 3) * outward true) • deriv (band r) s,
      (d / (3 * ballScale (param r s / 3))) • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        (x * (ribbonSign r * (4 / 3))) • deriv (band r) s, c (decide (r = 0))),
      ⟨r, s, ⟨hs.1, hs.2.le⟩, a * (4 / 3), by positivity, d / (3 * ballScale (param r s / 3)),
        div_pos hd hB, x * (ribbonSign r * (4 / 3)),
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hcol r).symm))⟩, band_mem_openCube r hs, ?_⟩
    refine figurePoint_ext rfl (mfderiv_ballPoint_injective B _ (h1.trans (Eq.trans ?_ hτ.symm)))
      (mfderiv_ballPoint_injective B _ (h2.trans (Eq.trans ?_ hn.symm))) _
    · exact Prod.ext rfl (Prod.ext (zero_mul _) (by simp [outward]; ring))
    · refine Prod.ext rfl (Prod.ext (div_mul_cancel₀ _ hB.ne') ?_)
      rcases ribbonSign_cases r with h | h <;> simp [h] <;> ring

/-- The coupon of the graph, read in space. -/
theorem coupon_outwardInBall (c : Fin 2 → C) (e : (c 0)ᘁ ⟶ c 1) :
    (outwardInBall B c e).figure.2 = {w | w.2 = Arrow.mk e ∧ IsSameCoupon
        (fun q : unitSquare => ((1 / 16 : ℝ) * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ),
          (1 / 4 : ℝ) * (1 - 2 * (q : ℝ × ℝ).2))) (ballPoint B ∘ w.1)} := by
  have hsq : ballPoint B ∘ (ballChart B ∘ unitSquare.domRestrict square) =
      fun q : unitSquare => ((1 / 16 : ℝ) * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ),
        (1 / 4 : ℝ) * (1 - 2 * (q : ℝ × ℝ).2)) := funext fun q => ballPoint_square B q.2
  ext w
  refine (CobordismGraph.mem_figure_snd_iff (outwardInBall B c e) w).trans ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨c', rfl⟩, hw, hs⟩
    exact ⟨hw, hsq ▸ hs.comp_left _⟩
  · rintro ⟨hw, ρ, hρ, h⟩
    exact ⟨⟨_, band_mem_tubeNhd 0 ⟨le_rfl, one_pos⟩⟩, _, ⟨(0 : Fin 1), rfl⟩, hw, ρ,
      fun q => ballPoint_injective B ((hρ q).trans (congrFun hsq (ρ q)).symm), h⟩

end FurtherTheory.FRSGluing

end
