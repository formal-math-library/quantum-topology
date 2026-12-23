/-
Knots drawn in slices have Morse drawings.
-/
import Canon.Lemmas.Links3.LinkProjection.MorseDrawings
import Canon.Lemmas.Links3.Proofs.Knot.CrossedParameter

/-!
# Knots drawn in slices

The proof that knots of two bridges are plats first brings the shadow of a knot of period one into a
position in which it can be cut into slices. These positions are the official Morse drawings in
which the height has two maxima above two minima.

## Main results

* `Published3.Links.MorseDrawing.isSlicedPosition_toPeriodOneKnot_iff`: the positions agree.
* `Published3.Links.MorseDrawing.exists_isSlicedPosition_iff`: every knot of period one is covered.
-/

open Canon.BridgePlat Real
open scoped Manifold

namespace Published3.Links.MorseDrawing

open LinkProjection

/-- **Sliced positions.** A knot of period one is in sliced position exactly when the same knot of
period `2π` has a Morse drawing and the height has two maxima above two minima. -/
theorem isSlicedPosition_toPeriodOneKnot_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℤ → ℝ)
    (c : ℝ) : IsSlicedPosition K.toPeriodOneKnot t c ↔
      IsMorseDrawing K ∧ IsTwoPeaked (fun s => drawnHeight K 0 (2 * π * s)) t c := by
  have hd : ∀ s, deriv (fun u => K.toPeriodOneKnot.curve u 1) s =
      2 * π * deriv (drawnHeight K 0) (2 * π * s) := fun s =>
    deriv_comp_mul_left (2 * π) (drawnHeight K 0) s
  have hd₀ : ∀ s, deriv (fun u => K.toPeriodOneKnot.curve u 1) s = 0 ↔
      deriv (drawnHeight K 0) (2 * π * s) = 0 := fun s => by
    rw [hd, mul_eq_zero, or_iff_right two_pi_pos.ne']
  have hdd : ∀ s, deriv (deriv fun u => K.toPeriodOneKnot.curve u 1) s =
      2 * π * (2 * π * deriv (deriv (drawnHeight K 0)) (2 * π * s)) := fun s => by
    rw [funext hd, deriv_const_mul_field, deriv_comp_mul_left]
    rfl
  have hx : ∀ s, IsCrossed K.toPeriodOneKnot s ↔ shadow K 0 (2 * π * s) ∈ multiplePoints K :=
    CrossedParameter.isCrossed_toPeriodOneKnot_iff K
  have hs : ∀ s u, shadowAt K.toPeriodOneKnot s = shadowAt K.toPeriodOneKnot u ↔
      shadow K 0 (2 * π * s) = shadow K 0 (2 * π * u) := fun s u =>
    ⟨fun h => PiLp.ext (Fin.forall_fin_two.2 (Prod.ext_iff.1 h)), fun h =>
      Prod.ext (congrArg (· 0) h) (congrArg (· 1) h)⟩
  rw [isMorseDrawing_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hsurj : ∀ u : ℝ, ∃ s, 2 * π * s = u := fun u =>
      ⟨u / (2 * π), mul_div_cancel₀ u two_pi_pos.ne'⟩
    refine ⟨⟨(RegularProjection.isGeneric_toPeriodOne_iff K).1 h₁, fun i u hu => ?_,
      fun i u hu => ?_, fun i j u v hu hv h => ?_⟩, h₂⟩
    · obtain ⟨s, rfl⟩ := hsurj u
      obtain rfl := Subsingleton.elim 0 i
      have := h₂.hasSimpleCriticalPoints s ((hd₀ s).2 hu)
      rw [hdd] at this
      exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
    · obtain ⟨s, rfl⟩ := hsurj u
      obtain rfl := Subsingleton.elim 0 i
      exact mt (hd₀ s).2 (h₃ s ((hx s).2 hu))
    · obtain ⟨s, rfl⟩ := hsurj u
      obtain ⟨r, rfl⟩ := hsurj v
      obtain rfl := Subsingleton.elim 0 i
      obtain rfl := Subsingleton.elim 0 j
      exact (hs s r).1 (h₄ s r (hu.imp (hx s).2 (hd₀ s).2) (hv.imp (hx r).2 (hd₀ r).2) h)
  · rintro ⟨⟨h₁, -, h₃, h₄⟩, h₂⟩
    exact ⟨(RegularProjection.isGeneric_toPeriodOne_iff K).2 h₁, h₂,
      fun s h => mt (hd₀ s).1 (h₃ 0 _ ((hx s).1 h)), fun s r h h' he =>
        (hs s r).2 (h₄ 0 0 _ _ (h.imp (hx s).1 (hd₀ s).1) (h'.imp (hx r).1 (hd₀ r).1) he)⟩

/-- Every knot `K` of period one is the same curve as a knot `L` of period `2π`, and its sliced
positions are the Morse drawings of `L` with two maxima above two minima. -/
theorem exists_isSlicedPosition_iff (K : Canon.Knot) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot = K ∧ ∀ t c, IsSlicedPosition K t c ↔
        IsMorseDrawing L ∧ IsTwoPeaked (fun s => drawnHeight L 0 (2 * π * s)) t c := by
  obtain ⟨L, rfl, -⟩ := CrossedParameter.exists_forall_isCrossed_iff K
  exact ⟨L, rfl, isSlicedPosition_toPeriodOneKnot_iff L⟩

end Published3.Links.MorseDrawing
