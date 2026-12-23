/-
Charts of glued spaces from doubles.
-/
import Canon.Lemmas.Geometry.Metric.GluedDistance
import Canon.Lemmas.Hyperbolic.WedgeDoubling

/-!
# Charts from doubles

If near a point a glued space is parametrised by layers of a part of hyperbolic space, glued along
some faces, and these layers double to a model space, then the point has a chart to that space.

## Main results

* `Hyperbolic.IsDoubling.exists_chart`.
-/

open Set Metric

noncomputable section

namespace Hyperbolic

variable {ι : Type*} {P : ι → Type*} [∀ i, MetricSpace (P i)] {M : Type*} {κ : ∀ i, P i → M}
  {x : M} {C : Type*} [MetricSpace C] {side face : Set UpperHalfSpace} {L : Set Bool}
  {F : UpperHalfSpace → Bool → C}

/-- **A parametrisation by a double gives a chart.** -/
theorem IsDoubling.exists_chart (hF : IsDoubling side face L F)
    (Φ : UpperHalfSpace → Bool → M) (X : UpperHalfSpace) (b₀ : Bool) (hb₀ : b₀ ∈ L)
    {r : ℝ} (hr : 0 < r) (hX : X ∈ side) (hΦX : ∀ b ∈ L, Φ X b = x)
    (hpiece : ∀ i p₀, κ i p₀ = x → ∃ h : P i → UpperHalfSpace, ∃ b ∈ L, h p₀ = X ∧
      (∀ p q, dist (h p) (h q) = dist p q) ∧
      ∀ p, dist p p₀ < r → h p ∈ side ∧ Φ (h p) b = κ i p)
    (hnear : ∀ Y ∈ side, dist Y X < r → ∀ b ∈ L, Φ Y b ∈ Metric.Glued.near κ x r ∧
      ∀ i p, κ i p = Φ Y b → ∃ p₀, κ i p₀ = x ∧ dist p p₀ < r)
    (heq : ∀ Y ∈ side, dist Y X < r → ∀ Y' ∈ side, dist Y' X < r → ∀ b ∈ L, ∀ b' ∈ L,
      (Φ Y b = Φ Y' b' ↔ Y = Y' ∧ (b = b' ∨ Y ∈ face))) :
    ∃ c : Metric.Glued.Chart κ x C, c.radius = r ∧
      (∀ y ∈ Metric.Glued.near κ x r, ∃ Y ∈ side, dist Y X < r ∧ ∃ b ∈ L, y = Φ Y b) ∧
      ∀ Y ∈ side, dist Y X < r → ∀ b ∈ L, c.toFun (Φ Y b) = F Y b := by
  classical
  have hrep : ∀ y ∈ Metric.Glued.near κ x r,
      ∃ Y ∈ side, dist Y X < r ∧ ∃ b ∈ L, y = Φ Y b := by
    rintro y ⟨i, p₀, p, hp₀, hp, rfl⟩
    obtain ⟨h, b, hb, h0, hd, hh⟩ := hpiece i p₀ hp₀
    exact ⟨h p, (hh p hp).1, by rw [← h0, hd]; exact hp, b, hb, (hh p hp).2.symm⟩
  set f : M → C := fun y => if h : ∃ Y ∈ side, dist Y X < r ∧ ∃ b ∈ L, y = Φ Y b then
    F h.choose h.choose_spec.2.2.choose else F X b₀ with hf
  have hfΦ : ∀ Y ∈ side, dist Y X < r → ∀ b ∈ L, f (Φ Y b) = F Y b := by
    intro Y hY hd b hb
    have h : ∃ Y' ∈ side, dist Y' X < r ∧ ∃ b' ∈ L, Φ Y b = Φ Y' b' := ⟨Y, hY, hd, b, hb, rfl⟩
    obtain ⟨hY', hd', h3⟩ := h.choose_spec
    obtain ⟨hb', he⟩ := h.choose_spec.2.2.choose_spec
    simp only [hf, dif_pos h]
    exact ((hF.eq_iff Y hY _ hY' b hb _ hb').2 ((heq Y hY hd _ hY' hd' b hb _ hb').1 he)).symm
  have hXr : dist X X < r := by simpa using hr
  have hfx : ∀ b ∈ L, f x = F X b := fun b hb => by rw [← hΦX b hb, hfΦ X hX hXr b hb]
  have hball : ∀ Y ∈ side, ∀ b ∈ L, dist (F Y b) (f x) = dist Y X := fun Y hY b hb => by
    rw [hfx b hb, hF.dist_eq b hb Y hY X hX]
  refine ⟨⟨r, hr, f, ?_, ?_, ?_, ?_, fun a _ b _ => hF.segment a b⟩, rfl, hrep, hfΦ⟩
  · intro i p₀ hp₀ p q hp hq
    obtain ⟨h, b, hb, h0, hd, hh⟩ := hpiece i p₀ hp₀
    obtain ⟨hps, hpe⟩ := hh p hp
    obtain ⟨hqs, hqe⟩ := hh q hq
    rw [← hpe, ← hqe, hfΦ _ hps (by rw [← h0, hd]; exact hp) b hb,
      hfΦ _ hqs (by rw [← h0, hd]; exact hq) b hb, hF.dist_eq b hb _ hps _ hqs, hd]
  · intro i p hp
    obtain ⟨Y, hY, hd, b, hb, he⟩ := hrep _ hp
    exact (hnear Y hY hd b hb).2 i p he
  · intro y hy y' hy' he
    obtain ⟨Y, hY, hd, b, hb, rfl⟩ := hrep _ hy
    obtain ⟨Y', hY', hd', b', hb', rfl⟩ := hrep _ hy'
    rw [hfΦ Y hY hd b hb, hfΦ Y' hY' hd' b' hb'] at he
    exact (heq Y hY hd Y' hY' hd' b hb b' hb').2 ((hF.eq_iff Y hY Y' hY' b hb b' hb').1 he)
  · ext c
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨Y, hY, hd, b, hb, rfl⟩ := hrep _ hy
      rw [hfΦ Y hY hd b hb, mem_ball, hball Y hY b hb]
      exact hd
    · intro hc
      obtain ⟨Y, hY, b, hb, rfl⟩ := hF.surj c
      rw [mem_ball, hball Y hY b hb] at hc
      exact ⟨Φ Y b, (hnear Y hY hc b hb).1, hfΦ Y hY hc b hb⟩

end Hyperbolic
