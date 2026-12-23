/-
CAT(0) spaces with a radial structure and no short loop.
-/
import Canon.Lemmas.Geometry.CATZero.LocalToGlobal
import Canon.Lemmas.Geometry.CATZero.ShortLoopExists

/-!
# CAT(0) spaces with radial structures

A proper geodesic space with a radial structure that is locally CAT(0) away from the origin is
CAT(0) when there is no short loop at the origin: geodesics that miss the origin are then the
only short local geodesics between their ends, and elsewhere the inequality holds anyway.

## Main results

* `Metric.RadialStructure.isCATZeroSet_univ_of_forall_not_isShortLoop`: the criterion.
-/

open Set

namespace Metric.RadialStructure

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X] {R : RadialStructure X}

/-- **No short loop, locally CAT(0) away from the origin: then CAT(0).** -/
theorem isCATZeroSet_univ_of_forall_not_isShortLoop (hG : HasGeodesics X)
    (hdist : ∀ x y : X, dist x y = 0 → x = y)
    (hloc : ∀ y, 0 < dist R.origin y → ∃ r > 0, IsCATZeroSet (ball y r))
    (h : ∀ θ ζ, ¬ R.IsShortLoop θ ζ) : IsCATZeroSet (univ : Set X) := by
  refine R.isCATZeroSet_univ hG fun x γ L hγ t ht hlt => ?_
  set a := dist R.origin x
  set b := dist R.origin (γ t)
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := hG x (γ t)
  have ha : 0 < a := by
    by_contra hc
    linarith [dist_triangle R.origin x (γ t), dist_nonneg (x := R.origin) (y := x)]
  have hb : 0 < b := by
    by_contra hc
    linarith [dist_triangle_right R.origin x (γ t), dist_nonneg (x := R.origin) (y := γ t)]
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < dist R.origin (σ u) := fun u hu => by
    have e := R.sq_norm_localGeodesic dist_nonneg (isLocalGeodesicOn_of_forall hσ) hu
    rw [hσ0, hσ1] at e
    refine dist_nonneg.lt_of_ne fun h0 => ?_
    rw [← h0, zero_pow two_ne_zero] at e
    rcases hu.1.eq_or_lt with rfl | hu0
    · nlinarith [sq_pos_of_pos ha]
    rcases hu.2.eq_or_lt with rfl | hu1
    · nlinarith [sq_pos_of_pos hb]
    nlinarith [sq_nonneg ((1 - u) * a - u * b), mul_pos hu0 (sub_pos.2 hu1),
      pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero]
  refine eventually_sq_dist_le (I := Icc 0 1) hG (isLocalGeodesicOn_of_forall hγ)
    (Icc_mem_nhds ht.1 ht.2) hσ0 hσ1 hσ (fun u hu => hloc _ (hpos u hu))
    (B := (dist x (γ t) + (a + b)) / 2) (η := (a + b - dist x (γ t)) / 2) (by linarith)
    (by linarith) fun {c c'} {v v'} hc hc' hv hv' h0 h0' h1 hnear u hu => ?_
  have hend : (dist x (γ t) + (a + b)) / 2 < dist R.origin (c 0) + dist R.origin (c 1) := by
    rw [h0]
    linarith [dist_triangle R.origin (c 1) (γ t)]
  by_contra hne
  obtain ⟨θ, ζ, hζ⟩ := R.exists_isShortLoop hG hdist hloc hc hc' (h0.trans h0'.symm) h1
    (hv.trans hend) (hv'.trans hend) fun heq => hne (by rw [heq hu, dist_self])
  exact h θ ζ hζ

end Metric.RadialStructure
