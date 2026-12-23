import Canon.Lemmas.Links2.Knot.HeightMaxima
import Canon.Lemmas.QuiverSeries.Bridge.TwoCapWord

/-!
# Maxima of the height of a link

The proof on diagrams of rational links counts the maxima of the height of a closed tangle by their
parameters. For a tangle in Morse position these are the official maxima of the height on the link
of the tangle.

## Main result

* `Published2.Links.Knot.bijOn_tangleMaxima`
-/

open Set
open scoped ContDiff Manifold

namespace Published2.Links.Knot

variable {k : ℕ}

/-- At a local maximum the second derivative is not positive. -/
theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ} (h : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! h2
  have h1 := isLocalMin_of_deriv_deriv_pos h2 h.deriv_eq_zero hc
  have h3 : f =ᶠ[nhds x] fun _ => f x := by
    filter_upwards [h, h1] with y hy hy'
    exact le_antisymm hy hy'
  rw [h3.deriv.deriv_eq] at h2
  simp at h2

/-- **Maxima agree.** Let `T` be a closed tangle on whose link the height has only non-degenerate
critical points. The parameters `QuiverSeries.tangleMaxima T` correspond to the points of the link
at which the height has a local maximum. Without the assumption the proofs leave out the degenerate
maxima. -/
theorem bijOn_tangleMaxima {T : TangleB 0 k} (hT : (Kontsevich.circleLink3 T).IsMorse) :
    BijOn (fun p => Kontsevich.circleLink3 T p.1 (2 * Real.pi * p.2)) (QuiverSeries.tangleMaxima T)
      (HeightMaxima.maxima (Kontsevich.circleLink3 T).carrier) := by
  rw [HeightMaxima.maxima_carrier]
  set L := Kontsevich.circleLink3 T with hL
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the height along the link and the height along the tangle
  have hz : ∀ j, (fun t => (T.circle j t).2.2) = fun t => L.height j (2 * Real.pi * t) :=
    fun j => funext fun t => by
      show _ = (Kontsevich.ofBoxSpace (T.circle j (2 * Real.pi * t / (2 * Real.pi)))) 2
      rw [mul_div_cancel_left₀ _ hpi.ne', Kontsevich.ofBoxSpace_apply]
      rfl
  have hd1 : ∀ j t, deriv (fun t => (T.circle j t).2.2) t =
      2 * Real.pi * deriv (L.height j) (2 * Real.pi * t) := fun j t => by
    rw [hz, deriv_comp_mul_left, smul_eq_mul]
  have hd2 : ∀ j t, deriv (deriv fun t => (T.circle j t).2.2) t =
      2 * Real.pi * (2 * Real.pi * deriv (deriv (L.height j)) (2 * Real.pi * t)) := fun j t => by
    rw [funext (hd1 j), deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have hc : ∀ j, Continuous (L.height j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (L.contDiff j).continuous
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun x hx => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hp
    dsimp only at h1 h2
    rw [hd1] at h1
    rw [hd2] at h2
    refine mem_iUnion.2 ⟨p.1, 2 * Real.pi * p.2, rfl, ?_⟩
    refine isLocalMax_of_deriv_deriv_neg ?_ ((mul_eq_zero.1 h1).resolve_left hpi.ne')
      (hc p.1).continuousAt
    exact neg_of_mul_neg_right (neg_of_mul_neg_right h2 hpi.le) hpi.le
  · obtain ⟨hj, n, hn⟩ := L.injective h
    have e := congrArg Int.fract
      (mul_left_cancel₀ hpi.ne' (by linarith) : p.2 = q.2 + n)
    rw [Int.fract_add_intCast, Int.fract_eq_self.2 hp.1, Int.fract_eq_self.2 hq.1] at e
    exact Prod.ext hj e
  · obtain ⟨i, t, rfl, ht⟩ := mem_iUnion.1 hx
    have hper : Function.Periodic (L.height i) (2 * Real.pi) := fun t =>
      congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) (L.periodic i t)
    have hu : 2 * Real.pi * Int.fract (t / (2 * Real.pi)) =
        t - (⌊t / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ hpi.ne', mul_comm (2 * Real.pi) (⌊_⌋ : ℝ)]
    have h1 : deriv (L.height i) t = 0 := ht.deriv_eq_zero
    have h2 := lt_of_le_of_ne (deriv_deriv_nonpos_of_isLocalMax ht (hc i).continuousAt) (hT i t h1)
    refine ⟨(i, Int.fract (t / (2 * Real.pi))), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩,
      ?_⟩
    · dsimp only
      rw [hd1, hu]
      exact mul_eq_zero_of_right _
        (((QuiverSeries.periodic_deriv hper).sub_int_mul_eq _).trans h1)
    · dsimp only
      rw [hd2, hu]
      have h3 := (QuiverSeries.periodic_deriv (QuiverSeries.periodic_deriv hper)).sub_int_mul_eq
        (x := t) ⌊t / (2 * Real.pi)⌋
      exact mul_neg_of_pos_of_neg hpi (mul_neg_of_pos_of_neg hpi (h3.trans_lt h2))
    · dsimp only
      rw [hu]
      exact (L.periodic i).sub_int_mul_eq _

end Published2.Links.Knot
