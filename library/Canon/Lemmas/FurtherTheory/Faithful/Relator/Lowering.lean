import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.UnitInterval

/-!
# Lowering squares below a level of a function

A push of a space `X` along a function `f` moves every point in a way that depends on three
parameters, so that `f` decreases for a suitable choice of the parameters.  Since a map of a square
to a space of dimension three can be moved off the origin, a square in a compact space can be
lowered below every level above which there are pushes.

## Main definitions

* `FurtherTheory.Faithful.Relator.Push`: pushes.

## Main results

* `FurtherTheory.Faithful.Relator.exists_lowered_square`: lowering a square.
-/

open Set Topology
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace FurtherTheory.Faithful.Relator

/-- The space of the parameters of a push. -/
abbrev Parameters : Type := EuclideanSpace ℝ (Fin 3)

/-- For every continuous map of a square to the space of parameters there is a continuous choice of
vectors of a given length whose products with its values are almost nonpositive. -/
theorem exists_direction (G : C(I × I, Parameters)) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ v : C(I × I, Parameters), (∀ p, ‖v p‖ = r) ∧ ∀ p, ⟪G p, v p⟫ ≤ ε := by
  have hδ : 0 < ε / (2 * r) := by positivity
  let q : ℝ × ℝ → I × I := fun p =>
    (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)
  have hq : Continuous q := by fun_prop
  obtain ⟨h, hh, hhG, -⟩ := (G.continuous.comp hq).exists_contDiff_approx 1
    (continuous_const (y := ε / (2 * r))) fun _ => hδ
  obtain ⟨w, hw, hwδ⟩ := (hh.dense_compl_range_of_finrank_lt_finrank
    (by simp)).exists_dist_lt (0 : Parameters) hδ
  let u : I × I → Parameters := fun p => h (p.1, p.2) - w
  have hu : Continuous u := (hh.continuous.comp (by fun_prop)).sub continuous_const
  have hu0 : ∀ p, u p ≠ 0 := fun p h0 => hw ⟨_, sub_eq_zero.1 h0⟩
  have huG : ∀ p, ‖G p - u p‖ ≤ ε / r := fun p => by
    have h1 : dist (h (p.1, p.2)) (G p) < ε / (2 * r) := by
      simpa [q] using hhG (p.1, p.2)
    have h2 : G p - u p = (G p - h (p.1, p.2)) + w := by simp only [u]; abel
    have h3 : ε / (2 * r) + ε / (2 * r) = ε / r := by field_simp; ring
    rw [h2, ← h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm, dist_comm]
      exact h1.le
    · rw [← dist_zero_left]
      exact hwδ.le
  refine ⟨⟨fun p => (-(r / ‖u p‖)) • u p, ((continuous_const.div hu.norm fun p =>
    norm_ne_zero_iff.2 (hu0 p)).neg).smul hu⟩, fun p => ?_, fun p => ?_⟩
  · have := norm_pos_iff.2 (hu0 p)
    rw [ContinuousMap.coe_mk, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ this.ne']
  · have hp := norm_pos_iff.2 (hu0 p)
    have h1 : ⟪u p, (-(r / ‖u p‖)) • u p⟫ = -(r * ‖u p‖) := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have h2 : ‖(-(r / ‖u p‖)) • u p‖ = r := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
    have h3 : ⟪G p - u p, (-(r / ‖u p‖)) • u p⟫ ≤ ε / r * r :=
      (real_inner_le_norm _ _).trans (by rw [h2]; exact mul_le_mul_of_nonneg_right (huG p) hr.le)
    rw [div_mul_cancel₀ _ hr.ne', inner_sub_left, h1] at h3
    show ⟪G p, (-(r / ‖u p‖)) • u p⟫ ≤ ε
    have := mul_pos hr hp
    linarith

variable {X : Type*} [TopologicalSpace X]

/-- A push of a space along a function `f` relative to a set `K`. It moves every point in a way that
depends on three parameters. For parameters of length `radius` the function increases at most by a
linear function of the parameters minus `drop`. Points where `drop` vanishes stay in place, among
them the points of `K`. -/
structure Push (f : X → ℝ) (K : Set X) where
  /-- The motion of the points. -/
  move : Parameters × X → X
  /-- The linear part of the increase of the function. -/
  slope : X → Parameters
  /-- The decrease of the function beyond the linear part. -/
  drop : X → ℝ
  /-- The length of the parameters. -/
  radius : ℝ
  continuous_move : Continuous move
  continuous_slope : Continuous slope
  continuous_drop : Continuous drop
  radius_pos : 0 < radius
  drop_nonneg : ∀ x, 0 ≤ drop x
  move_eq : ∀ v x, drop x = 0 → move (v, x) = x
  drop_eq_zero : ∀ x ∈ K, drop x = 0
  le : ∀ v x, ‖v‖ = radius → f (move (v, x)) ≤ f x + ⟪slope x, v⟫ - drop x

variable {f : X → ℝ} {K : Set X}

/-- Pushes one after the other lower the function along a square by a positive amount where one of
them does. -/
theorem exists_total_drop (L : List (Push f K)) : ∃ t : X → ℝ, Continuous t ∧ (∀ x, 0 ≤ t x) ∧
    (∀ x, (∃ P ∈ L, 0 < P.drop x) → 0 < t x) ∧
    ∀ H : C(I × I, X), ∀ ε > 0, ∃ H' : C(I × I, X),
      (∀ p, f (H' p) ≤ f (H p) - t (H p) + ε) ∧ ∀ p, H p ∈ K → H' p = H p := by
  induction L with
  | nil => exact ⟨fun _ => 0, continuous_const, fun _ => le_rfl, by simp, fun H ε hε =>
      ⟨H, fun p => by linarith, fun _ _ => rfl⟩⟩
  | cons P L ih =>
    obtain ⟨t, ht, ht0, htL, htH⟩ := ih
    have hS : IsCompact (Metric.sphere (0 : Parameters) P.radius) := isCompact_sphere _ _
    have hSn : (Metric.sphere (0 : Parameters) P.radius).Nonempty :=
      NormedSpace.sphere_nonempty.2 P.radius_pos.le
    let m : X → ℝ := fun x => sInf ((fun v => t (P.move (v, x))) '' Metric.sphere 0 P.radius)
    have hm0 : ∀ x, 0 ≤ m x := fun x => Real.sInf_nonneg (by
      rintro _ ⟨v, -, rfl⟩
      exact ht0 _)
    have hm : ∀ v x, ‖v‖ = P.radius → m x ≤ t (P.move (v, x)) := fun v x hv =>
      csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact ht0 _⟩ ⟨v, by simpa using hv, rfl⟩
    refine ⟨fun x => P.drop x + m x, P.continuous_drop.add (hS.continuous_sInf
      (f := fun x v => t (P.move (v, x))) (ht.comp (P.continuous_move.comp continuous_swap))),
      fun x => add_nonneg (P.drop_nonneg x) (hm0 x), fun x hx => ?_, fun H ε hε => ?_⟩
    · rcases (P.drop_nonneg x).eq_or_lt with h0 | h0
      · obtain ⟨Q, hQ, hQx⟩ := hx
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact absurd h0 hQx.ne
        · have h1 : m x = t x := by
            have : (fun v => t (P.move (v, x))) = fun _ => t x :=
              funext fun v => by rw [P.move_eq v x h0.symm]
            simp only [m, this, hSn.image_const, csInf_singleton]
          show 0 < P.drop x + m x
          rw [← h0, zero_add, h1]
          exact htL x ⟨Q, hQ, hQx⟩
      · exact add_pos_of_pos_of_nonneg h0 (hm0 x)
    · obtain ⟨v, hv, hvs⟩ := exists_direction ⟨fun p => P.slope (H p),
        P.continuous_slope.comp H.continuous⟩ P.radius_pos (half_pos hε)
      let H₁ : C(I × I, X) := ⟨fun p => P.move (v p, H p),
        P.continuous_move.comp (v.continuous.prodMk H.continuous)⟩
      obtain ⟨H₂, h₂, h₂K⟩ := htH H₁ (ε / 2) (half_pos hε)
      have hK : ∀ p, H p ∈ K → H₁ p = H p := fun p hp => P.move_eq _ _ (P.drop_eq_zero _ hp)
      refine ⟨H₂, fun p => ?_, fun p hp => ?_⟩
      · have h3 := h₂ p
        have h4 : f (H₁ p) ≤ f (H p) + ⟪P.slope (H p), v p⟫ - P.drop (H p) := P.le _ _ (hv p)
        have h5 : ⟪P.slope (H p), v p⟫ ≤ ε / 2 := hvs p
        have h6 : m (H p) ≤ t (H₁ p) := hm _ _ (hv p)
        linarith
      · rw [h₂K p (by rwa [hK p hp]), hK p hp]

/-- **Lowering a square.** In a compact space with a push at every point above a level, every square
can be moved below any higher level without moving its points in `K`. -/
theorem exists_lowered_square [CompactSpace X] (hf : Continuous f) {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hP : ∀ x, c₀ ≤ f x → ∃ P : Push f K, 0 < P.drop x) (H : C(I × I, X)) :
    ∃ H' : C(I × I, X), (∀ p, f (H' p) < c₁) ∧ ∀ p, H p ∈ K → H' p = H p := by
  -- finitely many pushes suffice
  have hA : IsCompact {x | c₀ ≤ f x} := (isClosed_le continuous_const hf).isCompact
  obtain ⟨L, hL⟩ : ∃ L : List (Push f K), ∀ x, c₀ ≤ f x → ∃ P ∈ L, 0 < P.drop x := by
    obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun P : Push f K => {x | 0 < P.drop x})
      (fun P => isOpen_lt continuous_const P.continuous_drop)
      fun x hx => mem_iUnion.2 (hP x hx)
    refine ⟨s.toList, fun x hx => ?_⟩
    obtain ⟨P, hP, hPx⟩ := mem_iUnion₂.1 (hs hx)
    exact ⟨P, Finset.mem_toList.2 hP, hPx⟩
  obtain ⟨t, ht, ht0, htL, htH⟩ := exists_total_drop L
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ x, c₀ ≤ f x → δ ≤ t x := by
    rcases {x | c₀ ≤ f x}.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd (show x ∈ {x | c₀ ≤ f x} from hx) (by simp [h])⟩
    · obtain ⟨x, hx, hxm⟩ := hA.exists_isMinOn h ht.continuousOn
      exact ⟨t x, htL x (hL x hx), fun y hy => hxm hy⟩
  -- every round of pushes lowers the square by a fixed amount
  set ε := min (δ / 2) ((c₁ - c₀) / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.2 hc))
  have key : ∀ k : ℕ, ∀ H : C(I × I, X), (∀ p, f (H p) < c₁ + k * ε) →
      ∃ H' : C(I × I, X), (∀ p, f (H' p) < c₁) ∧ ∀ p, H p ∈ K → H' p = H p := by
    intro k
    induction k with
    | zero => exact fun H hH => ⟨H, by simpa using hH, fun _ _ => rfl⟩
    | succ k ih =>
      intro H hH
      obtain ⟨H₁, h₁, h₁K⟩ := htH H ε hε0
      obtain ⟨H₂, h₂, h₂K⟩ := ih H₁ fun p => by
        have h3 := h₁ p
        have h4 := hH p
        have hk : 0 ≤ k * ε := by positivity
        rcases le_or_gt c₀ (f (H p)) with h5 | h5
        · have h6 := hδt _ h5
          have h7 : ε ≤ δ / 2 := min_le_left _ _
          push_cast at h4
          linarith
        · have h6 := ht0 (H p)
          have h7 : ε ≤ (c₁ - c₀) / 2 := min_le_right _ _
          linarith
      exact ⟨H₂, h₂, fun p hp => by rw [h₂K p (by rwa [h₁K p hp]), h₁K p hp]⟩
  obtain ⟨C, hC⟩ := (isCompact_range (hf.comp H.continuous)).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - c₁) / ε)
  refine key k H fun p => ?_
  have h1 : f (H p) ≤ C := hC ⟨p, rfl⟩
  rw [div_lt_iff₀ hε0] at hk
  linarith

end FurtherTheory.Faithful.Relator
