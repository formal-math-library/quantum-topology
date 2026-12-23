/-
Reidemeister's theorem for links over an open subset of the plane.
-/
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Homfly.DiagramSkein.RegionIsotopy
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Reidemeister's theorem in an open subset of the plane

A smooth family of links over an open subset `U` of the plane joins two links with diagrams in `U`.
The two diagrams are related by isotopies in `U` and Reidemeister moves that change a diagram only
in a round disc in `U`.

## Main results

* `Homfly.exists_isReidemeisterMove_of_isEventTimeAt`: the move at an event.
* `Homfly.eq_of_linkFamily`: a function of the diagrams in `U` that does not see isotopies and moves
  in `U` has one value on the diagrams of the two links.
-/

open Diagram Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {U : Set R2} {n : ℕ} {F : ℝ → Knot.Link (𝓡 3) R3 n}

/-- **The move at an event.** The link that is the later one near the event and the earlier one away
from it has a diagram that comes from the earlier diagram by one Reidemeister move. -/
theorem exists_isReidemeisterMove_of_isEventTimeAt
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {e : ℝ} {x : R2}
    (he : IsEventTimeAt (fun u i t => vertProj (F u i t)) e x) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ x ρ → ∃ δ > 0, ∀ s t,
      e - δ < s → s < e → e < t → t < e + δ →
      ∀ (G : Knot.Link (𝓡 3) R3 n) (D H : PlaneDiagram n),
        (∀ j τ, G j τ = F (s + (t - s) * χ (vertProj (F e j τ))) j τ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        (∀ j τ, vertProj (F e j τ) ∉ Metric.ball x ρ → (H.IsOver j τ ↔ D.IsOver j τ)) →
        D.IsReidemeisterMove H := by
  obtain ⟨i, t₀, h, rfl⟩ | ⟨i, j, s₀, t₀, h, rfl⟩ | ⟨i, j, k, s₀, t₀, r₀, h, rfl⟩ := he
  · obtain ⟨ρ₀, hρ₀, h⟩ := h.exists_isOmega1 F hF
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    exact ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH ho =>
      Or.inl (h s t h1 h2 h3 h4 G D H hG hD hH ho)⟩
  · obtain ⟨ρ₀, hρ₀, h⟩ := h.exists_isOmega2 F hF
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    exact ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH ho =>
      Or.inr (Or.inl (h s t h1 h2 h3 h4 G D H hG hD hH ho))⟩
  · obtain ⟨i', j', k', s', t', r', h', h12, h23, hx⟩ := h.exists_height_lt
    simp only [← hx]
    obtain ⟨ρ₀, hρ₀, h⟩ := h'.exists_isForwardMove F hF h12 h23
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' χ hχ => ?_⟩
    obtain ⟨δ, hδ, h⟩ := h ρ hρ hρ' χ hχ
    refine ⟨δ, hδ, fun s t h1 h2 h3 h4 G D H hG hD hH ho => ?_⟩
    obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', p, q, w, p', q', w', hmove, -⟩ :=
      h s t h1 h2 h3 h4 G D H hG hD hH ho
    exact Or.inr (Or.inr ⟨c, r, i, j, k, a, b, a', b', a'', b'', p, q, w, p', q', w', hmove⟩)

/-- Links near a family of links over an open set are over it. -/
theorem exists_pos_forall_mem_of_dist_le (hU : IsOpen U)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, vertProj (F u i t) ∈ U) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∀ p : R2, dist p (vertProj (F u i t)) ≤ ε → p ∈ U := by
  let K : Set R2 := ⋃ i, (fun p : ℝ × ℝ => vertProj (F p.1 i p.2)) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (vertProjL.continuous.comp (hF i).continuous)
  have hKU : K ⊆ U := iUnion_subset fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact hin p.1 hp.1 i p.2
  obtain ⟨ε, hε, h⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨ε, hε, fun u hu i t p hp => h ?_⟩
  obtain ⟨t', ht', e⟩ := ((F u).periodic i).exists_mem_Ico₀ Real.two_pi_pos t
  refine Metric.mem_cthickening_of_dist_le p (vertProj (F u i t)) ε K ?_ hp
  exact mem_iUnion.2 ⟨i, (u, t'), ⟨hu, ht'.1, ht'.2.le⟩, by rw [e]⟩

variable {X : Type*} {φ : {D : PlaneDiagram n // ∀ i t, D i t ∈ U} → X}

/-- **One event.** The diagrams shortly before and shortly after an event differ by a move in a
round disc in `U` and an isotopy in `U`. -/
theorem exists_forall_eq_of_isEventTimeAt (hU : IsOpen U)
    (hi : ∀ D D', IsotopicIn U D.1 D'.1 → φ D = φ D')
    (hm : ∀ D D', D.1.IsReidemeisterMove D'.1 → DifferInDisc U D.1 D'.1 → φ D = φ D')
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, vertProj (F u i t) ∈ U) {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1)
    {x : R2} (hx : IsEventTimeAt (fun u i t => vertProj (F u i t)) e x) :
    ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ → ∀ D D',
      D.1.IsProjectionOf (F s) → D'.1.IsProjectionOf (F t) → φ D = φ D' := by
  have hxU : x ∈ U := by
    obtain ⟨i, t₀, -, rfl⟩ | ⟨i, j, s₀, t₀, -, rfl⟩ | ⟨i, j, k, s₀, t₀, r₀, -, rfl⟩ := hx <;>
      exact hin e ⟨he.1.le, he.2.le⟩ _ _
  have hper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi) := fun u i => (F u).periodic i
  have hperc : ∀ i, Function.Periodic (fun t => vertProj (F e i t)) (2 * Real.pi) := fun i t =>
    congrArg vertProj (hper e i t)
  obtain ⟨ρ₁, hρ₁, hmove⟩ := exists_isReidemeisterMove_of_isEventTimeAt hF hx
  obtain ⟨ρ₂, hρ₂, hhyb⟩ := exists_hybrid_numberedIsotopic F hF hx
  obtain ⟨ρ₃, hρ₃, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  obtain ⟨ρ, hρ, h1, h2, h3⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ 2 * ρ < ρ₃ :=
    ⟨min (min ρ₁ ρ₂) (ρ₃ / 3), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), by
        linarith [min_le_right (min ρ₁ ρ₂) (ρ₃ / 3)]⟩
  obtain ⟨χ, hχ⟩ := exists_isBumpAt x hρ
  obtain ⟨δ₁, hδ₁, hmove⟩ := hmove ρ hρ h1 χ hχ
  obtain ⟨δ₂, hδ₂, hhyb⟩ := hhyb ρ hρ h2 χ hχ
  obtain ⟨δ₃, hδ₃, hclose⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
      (vertProjL.continuous.comp (hF i).continuous) (fun u t => congrArg vertProj (hper u i t))
      e hρ)
  obtain ⟨δ₄, hδ₄, hfreeze⟩ := Metric.eventually_nhds_iff.1 (eventually_exists_freeze_family
    (F := fun u i τ => F u i τ) (e := e) hF hper (half_pos hρ) hχ.contDiff
    (fun y hy => hχ.eq_one y (Metric.ball_subset_closedBall hy))
    (fun i τ => (F e).deriv_ne_zero i τ) (fun i j σ τ h => (F e).injective h)
    (hx.isGenericOn hperc))
  obtain ⟨δ, hδ, k1, k2, k3, k4, k5, k6⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ e ∧
      δ ≤ 1 - e :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
      ((((eventually_le_nhds hδ₁).and ((eventually_le_nhds hδ₂).and ((eventually_le_nhds hδ₃).and
        ((eventually_le_nhds hδ₄).and ((eventually_le_nhds he.1).and
          (eventually_le_nhds (sub_pos.2 he.2))))))).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨δ, hδ, fun s t hs1 hs2 ht1 ht2 D D' hD hD' => ?_⟩
  obtain ⟨G, hG, hGD⟩ := hhyb s t (by linarith) hs2 ht1 (by linarith)
  obtain ⟨H, hH, -, ho⟩ := hGD D.1 D'.1 hD hD'
  obtain ⟨C, E, hC, hE, hCf, hC0, hC1⟩ := hfreeze (y := (s, t)) (by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩))
    (isGenericOn_of_isProjectionOf hD' fun _ _ => rfl)
  -- the times at which the curves are read
  have htime : ∀ a ∈ Icc (0 : ℝ) 1, s + (t - s) * a ∈ Icc s t := fun a ha =>
    ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) ha.1), by nlinarith [ha.2]⟩
  have h01 : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) (by linarith)
  have hHU : ∀ i τ, H i τ ∈ U := fun i τ => by
    rw [hH.1, hG]
    exact hin _ (h01 (htime _ (hχ.mem_Icc _))) i τ
  have hE0 : E 0 = H := (hE 0).diagram_eq (by
    rwa [show C 0 = G from Knot.Link.ext fun i τ => (hC0 i τ).trans (hG i τ).symm])
  have hE1 : E 1 = D'.1 := (hE 1).diagram_eq (by
    rwa [show C 1 = F t from Knot.Link.ext hC1])
  have hiso : IsotopicIn U H D'.1 := by
    rw [← hE0, ← hE1]
    refine isotopicIn_of_family hU C hC zero_le_one E (fun w _ => hE w) fun w _ i τ => ?_
    rw [(hE w).1, hCf]
    have hv : Real.smoothTransition w ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w⟩
    refine hin _ (h01 (htime _ ?_)) i τ
    have hb := hχ.mem_Icc (vertProj (F e i τ))
    exact ⟨add_nonneg hb.1 (mul_nonneg hv.1 (sub_nonneg.2 hb.2)), by
      nlinarith [mul_nonneg (sub_nonneg.2 hb.2) (sub_nonneg.2 hv.2)]⟩
  refine (hm D ⟨H, hHU⟩ (hmove s t (by linarith) hs2 ht1 (by linarith) G D.1 H hG hD hH ho)
    ⟨x, 2 * ρ, (Metric.closedBall_subset_ball h3).trans hball, fun i τ => ?_⟩).trans
    (hi ⟨H, hHU⟩ D' hiso)
  by_cases hτ : vertProj (F e i τ) ∈ Metric.ball x ρ
  · refine Or.inr ?_
    have key : ∀ u ∈ Icc s t, vertProj (F u i τ) ∈ Metric.closedBall x (2 * ρ) := fun u hu => by
      have h1 := hclose (y := u) (by
        rw [Real.dist_eq]
        exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) i τ
      have h2 := dist_triangle (vertProj (F u i τ)) (vertProj (F e i τ)) x
      rw [Metric.mem_ball] at hτ
      rw [Metric.mem_closedBall]
      exact (h2.trans (add_le_add h1.le hτ.le)).trans_eq (two_mul ρ).symm
    refine ⟨?_, ?_⟩
    · rw [hD.1]
      exact key s ⟨le_rfl, by linarith⟩
    · show H i τ ∈ _
      rw [hH.1, hG]
      exact key _ (htime _ (hχ.mem_Icc _))
  · refine Or.inl ?_
    show D.1 i τ = H i τ
    rw [hD.1, hH.1, hG, hχ.eq_zero _ hτ, mul_zero, add_zero]

/-- **Reidemeister's theorem over an open set.** A function of the diagrams in `U` that does not see
isotopies in `U` and Reidemeister moves in round discs in `U` has one value on the diagrams of two
links that are joined by a family of links over `U`. -/
theorem eq_of_linkFamily (hU : IsOpen U)
    (hi : ∀ D D', IsotopicIn U D.1 D'.1 → φ D = φ D')
    (hm : ∀ D D', D.1.IsReidemeisterMove D'.1 → DifferInDisc U D.1 D'.1 → φ D = φ D')
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, vertProj (F u i t) ∈ U)
    {D D' : {D : PlaneDiagram n // ∀ i t, D i t ∈ U}} (hD : D.1.IsProjectionOf (F 0))
    (hD' : D'.1.IsProjectionOf (F 1)) : φ D = φ D' := by
  obtain ⟨ε, hε, hnear⟩ := exists_pos_forall_mem_of_dist_le hU hF hin
  obtain ⟨G, hG, hG0, hG1, hclose, T, hT, hTsub, hgen, hev⟩ := exists_generic_isotopy F hF
    (Reidemeister.isGeneric_of_isProjectionOf hD) (Reidemeister.isGeneric_of_isProjectionOf hD') hε
  have hGin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, vertProj (G u i t) ∈ U := fun u hu i t => by
    refine hnear u hu i t _ ?_
    rw [dist_eq_norm, ← vertProjL_apply, ← vertProjL_apply, ← map_sub, vertProjL_apply]
    exact (Reidemeister.norm_vertProj_le _).trans (hclose u hu i t).1
  have hex : ∀ u, 0 ≤ u → u ≤ 1 → u ∉ T →
      ∃ E : {D : PlaneDiagram n // ∀ i t, D i t ∈ U}, E.1.IsProjectionOf (G u) := by
    intro u h0 h1 hu
    obtain ⟨E, hE⟩ := exists_isProjectionOf_of_isGeneric (G u) (hgen u ⟨h0, h1⟩ hu)
    exact ⟨⟨E, fun i t => (hE.1 i t).symm ▸ hGin u ⟨h0, h1⟩ i t⟩, hE⟩
  rw [← hG0] at hD
  rw [← hG1] at hD'
  refine Reidemeister.rel_of_finite_events (r := fun D D' => φ D = φ D')
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun u E => E.1.IsProjectionOf (G u)) hT
    hex (fun s t h0 hst h1 hfree E E' hE hE' => ?_)
    (fun e he _ _ => ?_) zero_le_one (fun h => lt_irrefl _ (hTsub h).1)
    (fun h => lt_irrefl _ (hTsub h).2) D D' hD hD'
  · refine hi E E' ?_
    have hE'' : ∀ u, ∃ K : PlaneDiagram n, u ∈ Icc s t → K.IsProjectionOf (G u) := fun u => by
      by_cases hu : u ∈ Icc s t
      · obtain ⟨K, hK⟩ := hex u (h0.trans hu.1) (hu.2.trans h1) (hfree u hu.1 hu.2)
        exact ⟨K.1, fun _ => hK⟩
      · exact ⟨E.1, fun h => absurd h hu⟩
    choose K hK using hE''
    rw [← (hK s (left_mem_Icc.2 hst)).diagram_eq hE, ← (hK t (right_mem_Icc.2 hst)).diagram_eq hE']
    refine isotopicIn_of_family hU G hG hst K hK fun u hu i τ => ?_
    rw [(hK u hu).1]
    exact hGin u ⟨h0.trans hu.1, hu.2.trans h1⟩ i τ
  · obtain ⟨x, hx⟩ := hev e he
    exact exists_forall_eq_of_isEventTimeAt hU hi hm hG hGin (hTsub he) hx

end Homfly
