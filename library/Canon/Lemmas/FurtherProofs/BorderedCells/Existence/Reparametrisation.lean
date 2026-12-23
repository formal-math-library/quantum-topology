/-
Other parametrisations of a cell.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Edges
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.DiscMaps
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.EquationCurve

/-!
# Reparametrisations

Another parametrisation of the closed disc of a cell, which runs round the boundary in the same
direction, gives a cell between the same generators.  If the first corner is at the angle zero, then
a homeomorphism of the closed disc that fixes three points of the circle in their order gives
another parametrisation.

## Main definitions

* `FurtherProofs.BorderedCells.IsReparametrisation`: the other parametrisations.
* `FurtherProofs.BorderedCells.IsReparametrisation.cell`: the cell of one of them.
* `FurtherProofs.BorderedCells.turnAngle`: the angle of a point of the circle.

## Main results

* `FurtherProofs.BorderedCells.exists_isReparametrisation`: the parametrisation of a
  homeomorphism.
-/

open Set Metric HeegaardFloer BorderedFloer
open scoped Real Manifold

noncomputable section

open FloerTheory.BorderedNice FloerTheory.BorderedNice.Cell

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- The map `G` parametrises the closed disc of the cell, and has at the angle `ψ t` the value that
the cell has at `t`. -/
structure IsReparametrisation (C : Cell H x y ρs n) (G : ℂ → H.Surface) (ψ : ℝ → ℝ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn G (closedBall 0 1)
  /-- It is injective. -/
  injOn : InjOn G (closedBall 0 1)
  /-- It covers the same open disc. -/
  image_ball : G '' ball 0 1 = C.param '' ball 0 1
  /-- It covers the same closed disc. -/
  image_closedBall : G '' closedBall 0 1 = C.param '' closedBall 0 1
  /-- The angles increase. -/
  strictMonoOn : StrictMonoOn ψ (Icc (C.corner 0) (C.corner (2 * C.sides)))
  /-- They go once round. -/
  last : ψ (C.corner (2 * C.sides)) = ψ (C.corner 0) + 2 * π
  /-- Every angle is one of them. -/
  surjOn : SurjOn ψ (Icc (C.corner 0) (C.corner (2 * C.sides)))
    (Icc (ψ (C.corner 0)) (ψ (C.corner (2 * C.sides))))
  /-- The values on the circle. -/
  apply_circlePoint : ∀ t ∈ Icc (C.corner 0) (C.corner (2 * C.sides)),
    G (circlePoint (ψ t)) = C.param (circlePoint t)

namespace IsReparametrisation

variable {C : Cell H x y ρs n} {G : ℂ → H.Surface} {ψ : ℝ → ℝ}

/-- The corners are among the angles. -/
theorem corner_mem (C : Cell H x y ρs n) {i : ℕ} (hi : i ≤ 2 * C.sides) :
    C.corner i ∈ Icc (C.corner 0) (C.corner (2 * C.sides)) :=
  ⟨C.corner_mono (Nat.zero_le i) hi, C.corner_mono hi le_rfl⟩

variable (h : IsReparametrisation C G ψ)
include h

/-- Each edge goes to the same edge. -/
theorem exists_between {i : ℕ} (hi : i < 2 * C.sides) {s : ℝ}
    (hs : s ∈ Icc (ψ (C.corner i)) (ψ (C.corner (i + 1)))) :
    ∃ t ∈ Icc (C.corner i) (C.corner (i + 1)), G (circlePoint s) = C.param (circlePoint t) := by
  have h0 := corner_mem C (Nat.zero_le _)
  have h1 := corner_mem C hi.le
  have h2 := corner_mem C (show i + 1 ≤ 2 * C.sides from hi)
  obtain ⟨t, ht, rfl⟩ := h.surjOn ⟨(h.strictMonoOn.monotoneOn h0 h1 h1.1).trans hs.1,
    hs.2.trans (h.strictMonoOn.monotoneOn h2 (corner_mem C le_rfl) h2.2)⟩
  exact ⟨t, ⟨(h.strictMonoOn.le_iff_le h1 ht).1 hs.1, (h.strictMonoOn.le_iff_le ht h2).1 hs.2⟩,
    h.apply_circlePoint t ht⟩

/-- **The cell with the other parametrisation.** -/
def cell : Cell H x y ρs n where
  sides := C.sides
  sides_eq := C.sides_eq
  param := G
  continuousOn := h.continuousOn
  injOn := h.injOn
  isOpen_image := h.image_ball ▸ C.isOpen_image
  domain_eq := h.image_ball ▸ C.domain_eq
  corner i := ψ (C.corner i)
  corner_lt i hi := h.strictMonoOn (corner_mem C hi.le) (corner_mem C hi) (C.corner_lt i hi)
  corner_last := h.last
  bot_eq := (image_congr fun i hi => h.apply_circlePoint _
    (corner_mem C (by rw [mem_Iio] at hi; omega))).trans C.bot_eq
  top_eq := (image_congr fun i hi => h.apply_circlePoint _
    (corner_mem C (by rw [mem_Iio] at hi; omega))).trans C.top_eq
  alpha_arc i hi s hs := by
    obtain ⟨t, ht, e⟩ := h.exists_between (show 2 * i < 2 * C.sides by omega) hs
    exact e ▸ C.alpha_arc i hi t ht
  beta_arc i hi s hs := by
    obtain ⟨t, ht, e⟩ := h.exists_between (show 2 * i + 1 < 2 * C.sides by omega) hs
    exact e ▸ C.beta_arc i hi t ht
  convex := C.convex
  common := h.image_closedBall ▸ C.common
  baseRay := C.baseRay
  east := by
    have hsp := C.sides_pos
    rcases C.east with ⟨h1, h2⟩ | ⟨c, h1, h2, h3, ⟨t, ht, he⟩, hr⟩
    · exact .inl ⟨h1, h.image_closedBall ▸ h2⟩
    · have ht' : t ∈ Icc (C.corner 0) (C.corner (2 * C.sides)) :=
        ⟨ht.1.le, ht.2.le.trans (corner_mem C (by omega)).2⟩
      exact .inr ⟨c, h1, h2, h3, ⟨ψ t, ⟨h.strictMonoOn (corner_mem C (Nat.zero_le _)) ht' ht.1,
        h.strictMonoOn ht' (corner_mem C (by omega)) ht.2⟩, (h.apply_circlePoint t ht').trans he⟩,
        h.image_ball ▸ hr⟩
  index_eq := C.index_eq

end IsReparametrisation

/-! ### Homeomorphisms of the disc -/

/-- The angle between zero and a turn of a point of the circle. -/
def turnAngle (z : ℂ) : ℝ :=
  π + Complex.arg (-z)

/-- The angle of a point of the circle given by an angle. -/
theorem turnAngle_circlePoint {t : ℝ} (ht : t ∈ Ioc 0 (2 * π)) : turnAngle (circlePoint t) = t := by
  have h : -circlePoint t = Complex.exp (((t - π : ℝ) : ℂ) * Complex.I) := by
    rw [circlePoint]
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [turnAngle, h, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring

/-- A homeomorphism of the circle that fixes three points in order has an increasing angle. -/
theorem exists_turn_angles {h : ℂ → ℂ} (hc : ContinuousOn h (sphere 0 1))
    (hm : MapsTo h (sphere 0 1) (sphere 0 1)) (hi : InjOn h (sphere 0 1)) (h1 : h 1 = 1)
    (hI : h Complex.I = Complex.I) (hn : h (-1) = -1) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc 0 (2 * π)) ∧ ψ 0 = 0 ∧ ψ (2 * π) = 2 * π ∧
      ∀ t ∈ Icc 0 (2 * π), circlePoint (ψ t) = h (circlePoint t) := by
  obtain ⟨ψ, hψ', hcase⟩ := FloerAnalysis.NICE.exists_circle_angles hc hm hi 0
  rw [zero_add] at hψ' hcase
  have hψ : ∀ t ∈ Icc 0 (2 * π), circlePoint (ψ t) = h (circlePoint t) := hψ'
  have hπ := Real.pi_pos
  have c0 : circlePoint 0 = 1 := by simp [circlePoint]
  have cI : circlePoint (π / 2) = Complex.I := by
    rw [circlePoint]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have cn : circlePoint π = -1 := Complex.exp_pi_mul_I
  have hψ0 : circlePoint (ψ 0) = 1 := by rw [hψ 0 ⟨le_rfl, by positivity⟩, c0, h1]
  have hback : ∀ t ∈ Icc 0 (2 * π), circlePoint (ψ t - ψ 0) = h (circlePoint t) := fun t ht => by
    rw [← hψ t ht, circlePoint, circlePoint, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      show Complex.exp (ψ 0 * Complex.I) = 1 from hψ0, div_one]
  obtain ⟨hmono, hl⟩ := hcase.resolve_right fun ⟨hanti, hl⟩ => by
    -- in the other direction the angles of the three points would be in the wrong order
    have hval : ∀ t ∈ Ioo 0 (2 * π), h (circlePoint t) = circlePoint t → ψ t - ψ 0 = t - 2 * π :=
      fun t ht he => by
        have h0 := hanti (left_mem_Icc.2 (by positivity)) (Ioo_subset_Icc_self ht) ht.1
        have h2 := hanti (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by positivity)) ht.2
        have h3 := hback t (Ioo_subset_Icc_self ht)
        rw [he, ← circlePoint_add_two_pi (ψ t - ψ 0)] at h3
        have h4 := congrArg turnAngle h3
        rw [turnAngle_circlePoint ⟨by linarith, by linarith⟩,
          turnAngle_circlePoint (Ioo_subset_Ioc_self ht)] at h4
        linarith
    have e1 := hval (π / 2) ⟨by positivity, by linarith⟩ (by rw [cI, hI])
    have e2 := hval π ⟨hπ, by linarith⟩ (by rw [cn, hn])
    have := hanti (a := π / 2) (b := π) ⟨by positivity, by linarith⟩ ⟨hπ.le, by linarith⟩
      (by linarith)
    linarith
  exact ⟨fun t => ψ t - ψ 0, fun a ha b hb hab => sub_lt_sub_right (hmono ha hb hab) _,
    sub_self _, by simp only [hl]; ring, hback⟩

/-- **A homeomorphism of the closed disc** that fixes three points in order gives another
parametrisation of a cell whose first corner is at the angle zero. -/
theorem exists_isReparametrisation {C : Cell H x y ρs n} (h0 : C.corner 0 = 0) {θ η : ℂ → ℂ}
    (hθ : IsDiscHomeo θ η) (h1 : θ 1 = 1) (hI : θ Complex.I = Complex.I) (hn : θ (-1) = -1) :
    ∃ ψ : ℝ → ℝ, IsReparametrisation C (fun z => C.param (η z)) ψ ∧ ψ 0 = 0 ∧
      ∀ t ∈ Ioo 0 (2 * π), ψ t = turnAngle (θ (circlePoint t)) := by
  have hπ := Real.pi_pos
  have hS : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 ∧ z ∉ ball (0 : ℂ) 1 := by
    intro z
    simp only [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have hinj : InjOn θ (closedBall 0 1) := fun z hz w hw e => by
    rw [← hθ.invOn.1 hz, ← hθ.invOn.1 hw, e]
  have hm : MapsTo θ (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [hS] at hz ⊢
    exact ⟨hθ.mapsTo hz.1, fun h => hz.2 ((hθ.mem_ball_iff z hz.1).1 h)⟩
  obtain ⟨ψ, hmono, hψ0, hψ1, hψ⟩ := exists_turn_angles
    (hθ.continuousOn.mono sphere_subset_closedBall) hm (hinj.mono sphere_subset_closedBall) h1 hI hn
  have hlast : C.corner (2 * C.sides) = 2 * π := by rw [C.corner_last, h0, zero_add]
  have hball : η '' ball 0 1 = ball 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← hθ.mem_ball_iff _ (hθ.mapsTo_inv (ball_subset_closedBall hw)),
        hθ.invOn.2 (ball_subset_closedBall hw)]
      exact hw
    · exact fun hz => ⟨θ z, (hθ.mem_ball_iff z (ball_subset_closedBall hz)).2 hz,
        hθ.invOn.1 (ball_subset_closedBall hz)⟩
  have hclosed : η '' closedBall 0 1 = closedBall 0 1 :=
    hθ.mapsTo_inv.image_subset.antisymm fun z hz => ⟨θ z, hθ.mapsTo hz, hθ.invOn.1 hz⟩
  have hval : ∀ t ∈ Ioo 0 (2 * π), ψ t = turnAngle (θ (circlePoint t)) := fun t ht => by
    have e0 := hmono (left_mem_Icc.2 (by positivity)) (Ioo_subset_Icc_self ht) ht.1
    have e1 := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (by positivity)) ht.2
    rw [← hψ t (Ioo_subset_Icc_self ht), turnAngle_circlePoint ⟨by linarith, by linarith⟩]
  refine ⟨ψ, ⟨C.continuousOn.comp hθ.continuousOn_inv hθ.mapsTo_inv, fun z hz w hw e => ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, hψ0, hval⟩
  · rw [← hθ.invOn.2 hz, ← hθ.invOn.2 hw,
      C.injOn (hθ.mapsTo_inv hz) (hθ.mapsTo_inv hw) e]
  · rw [← image_image C.param η, hball]
  · rw [← image_image C.param η, hclosed]
  · rwa [h0, hlast]
  · rw [hlast, h0, hψ0, hψ1, zero_add]
  · rw [hlast, h0, hψ0, hψ1]
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · exact ⟨0, ⟨le_rfl, by positivity⟩, hψ0⟩
    -- the angle of the inverse image
    have hcp : circlePoint s ∈ closedBall (0 : ℂ) 1 := circlePoint_mem s
    have hηs : η (circlePoint s) ∈ sphere (0 : ℂ) 1 := by
      rw [hS]
      refine ⟨hθ.mapsTo_inv hcp, fun hb => ?_⟩
      have := (hθ.mem_ball_iff _ (hθ.mapsTo_inv hcp)).2 hb
      rw [hθ.invOn.2 hcp, mem_ball_zero_iff, norm_circlePoint] at this
      exact lt_irrefl _ this
    obtain ⟨t, ht, e⟩ := exists_circlePoint_eq (mem_sphere_zero_iff_norm.1 hηs) 0
    rw [zero_add] at ht
    have e2 : circlePoint (ψ t) = circlePoint s := by
      rw [hψ t (Ico_subset_Icc_self ht), e, hθ.invOn.2 hcp]
    rcases eq_or_lt_of_le ht.1 with rfl | h'
    · rw [hψ0, ← circlePoint_add_two_pi, zero_add] at e2
      have e3 := congrArg turnAngle e2
      rw [turnAngle_circlePoint ⟨by positivity, le_rfl⟩, turnAngle_circlePoint ⟨h, hs.2⟩] at e3
      exact ⟨2 * π, ⟨by positivity, le_rfl⟩, hψ1.trans e3⟩
    · have e3 := congrArg turnAngle e2
      rw [hψ t (Ico_subset_Icc_self ht), ← hval t ⟨h', ht.2⟩, turnAngle_circlePoint ⟨h, hs.2⟩] at e3
      exact ⟨t, Ico_subset_Icc_self ht, e3⟩
  · intro t ht
    rw [h0, hlast] at ht
    show C.param (η (circlePoint (ψ t))) = _
    rw [hψ t ht, hθ.invOn.1 (circlePoint_mem t)]

end FurtherProofs.BorderedCells
