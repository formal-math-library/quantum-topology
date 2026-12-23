/-
Pairs of opposite sheets of a piece whose filling is a product.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BandCopies

/-!
# Opposite sheets of large Euler characteristic

Two sheets of opposite classes with taut children, the first being the conjugate of the second with
copies of `R₊` added, whose Euler characteristics add up to at least that of these copies and the
number of points on the sutures of one of them.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsCountSheet`
* `FurtherTheorems.ZeroSurgery.IsCountPair`
-/

noncomputable section

open Set Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A sheet with a normal rim, banded with one curve in each part of the edge off the bands, whose
children are taut and have sutures. -/
structure IsCountSheet (P : Piece N) (δ : ℝ) (o : N → ℝ) (e : N × ℝ → N) (φ : N → ℂ) : Prop where
  isSheet : P.IsSheet φ
  meetsEdge : P.MeetsEdge φ
  sphereFree : SphereFree (P.sheet φ)
  isBanded : P.IsBanded δ o e φ
  hasOneCurve : HasOneCurve P (δ / 4) φ
  not_hasTrivialCircle : ¬ P.HasTrivialCircle (P.rim φ)
  isNormal : P.IsNormal φ
  hasNormalRim : P.HasNormalRim φ
  isTaut_child : ∀ P', P.IsChild φ P' → P'.IsTaut
  nonempty_sutures_child : ∀ P', P.IsChild φ P' → P'.sutures.Nonempty

/-- Two such sheets, the first being the conjugate of the second with `k + l` copies of `R₊` added.
They meet the sutures in the same points, an even number, and their Euler characteristics add up to
at least that of the copies and this number.  Away from each suture along the smooth fibres of the
band first the one climbs `k` times and then the other `l` times. -/
structure IsCountPair (P : Piece N) (δ : ℝ) (o : N → ℝ) (e : N × ℝ → N) (k l : ℕ)
    (φ ψ : N → ℂ) : Prop where
  left : IsCountSheet P δ o e φ
  right : IsCountSheet P δ o e ψ
  isSideChoice : P.IsSideChoice δ o
  sidesAway : P.SidesAway o
  not_hasFilledSphere : ¬ P.HasFilledSphere
  left_pos : 0 < k
  right_pos : 0 < l
  exists_shift : ∃ u : N → ℝ, ContinuousOn u P.side ∧
    (∀ x ∈ P.side, φ x = starRingEnd ℂ (ψ x) * (Circle.exp (2 * π * u x) : ℂ)) ∧
    ∀ x ∈ P.edge, u x =
      k * bandClimb δ (o x) (P.sign x) + l * bandClimb (2 * δ) (o x) (P.sign x)
  contMDiff_fibre : ∀ y ∈ P.sutures, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => e (y, t)
  band_left : ∀ y ∈ P.sutures, ∀ t ∈ Icc (-δ) δ,
    φ (e (y, t)) = φ y * (Circle.exp (2 * π * (k * (bandClimb δ (o y) t - o y))) : ℂ)
  band_right : ∀ y ∈ P.sutures, ∀ t ∈ Icc (-δ) δ,
    ψ (e (y, t)) = ψ y * (Circle.exp (2 * π * (l * (bandClimb (2 * δ) (o y) t - o y))) : ℂ)
  even_ncard : Even (P.rim φ ∩ P.sutures).ncard
  count : (k + l) * eulerCharacteristic P.rPlus + (P.rim φ ∩ P.sutures).ncard ≤
    eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ)

/-- Where the climb is flat it changes nothing. -/
private theorem exp_bandClimb_eq_one {ρ o t : ℝ} (hρ : 0 < ρ) (ho : o = 0 ∨ o = 1)
    (ht : |t| ≤ ρ / 16 ∨ ρ / 8 ≤ |t|) (k : ℕ) :
    Circle.exp (2 * π * (k * (bandClimb ρ o t - o))) = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, bandClimb ρ o t - o = m := by
    rcases ht with ht | ht
    · exact ⟨0, by rw [bandClimb_eq_self hρ o ht]; simp⟩
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, o = i :=
      ho.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
    rcases le_abs'.1 ht with ht | ht
    · exact ⟨-i, by rw [bandClimb_eq_zero hρ _ (by linarith)]; push_cast; ring⟩
    · exact ⟨1 - i, by rw [bandClimb_eq_one hρ _ ht]; push_cast; ring⟩
  exact Circle.exp_eq_one.2 ⟨k * m, by rw [hm]; push_cast; ring⟩

variable {P : Piece N} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {φ ψ : N → ℂ}

theorem IsCountPair.pos (h : IsCountPair P δ o e k l φ ψ) : 0 < k + l :=
  Nat.add_pos_left h.left_pos l

/-- The first sheet climbs on the inner half of the bands. -/
theorem IsCountPair.straight_left (h : IsCountPair P δ o e k l φ ψ) {y : N} (hy : y ∈ P.sutures)
    {t : ℝ} (ht : t ∈ Icc (-δ) δ) (h' : |t| ≤ δ / 16 ∨ δ / 8 ≤ |t|) : φ (e (y, t)) = φ y := by
  have hδ := h.left.isBanded.pos
  rw [h.band_left y hy t ht, exp_bandClimb_eq_one hδ
    (h.isSideChoice.eq_zero_or_one hy.1 (by rw [hy.2, abs_zero]; exact hδ.le)) h', Circle.coe_one,
    mul_one]

/-- The second sheet climbs on the outer half of the bands. -/
theorem IsCountPair.straight_right (h : IsCountPair P δ o e k l φ ψ) {y : N} (hy : y ∈ P.sutures)
    {t : ℝ} (ht : t ∈ Icc (-δ) δ) (h' : |t| ≤ δ / 8 ∨ δ / 4 ≤ |t|) : ψ (e (y, t)) = ψ y := by
  have hδ := h.left.isBanded.pos
  rw [h.band_right y hy t ht, exp_bandClimb_eq_one (by linarith)
    (h.isSideChoice.eq_zero_or_one hy.1 (by rw [hy.2, abs_zero]; exact hδ.le))
    (h'.imp (fun h => by linarith) fun h => by linarith), Circle.coe_one, mul_one]

end FurtherTheorems.ZeroSurgery
