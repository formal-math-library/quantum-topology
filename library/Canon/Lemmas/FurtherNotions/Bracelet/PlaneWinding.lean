/-
The winding number of a loop of a curve diagram in the plane round a marked point.
-/
import Canon.Lemmas.CurveDiagram.PlaneLoop
import Canon.Lemmas.FurtherNotions.Bracelet.CircleFamily
import Canon.Lemmas.Surface.SimpleLoopDegree

/-!
# The winding number of a loop round a marked point

A loop of a curve diagram in the plane winds round each marked point a number of times, which does
not change in a homotopy of the diagram.

* `FurtherNotions.Bracelet.natAbs_degree_le_one_of_homotopic`: a loop that is homotopic to a loop
  without crossings winds at most once round a marked point.
* `FurtherNotions.Bracelet.not_isTrivialComponent_of_degree_ne_zero`: a loop that winds round a marked
  point is not trivial.
* `FurtherNotions.Bracelet.degree_directionFrom_eq`: the winding number of `z ↦ p + z ^ n * g z`, where
  `g z` has positive real part.
-/

open Set Function Surface
open scoped Manifold unitInterval

namespace FurtherNotions.Bracelet

/-- In a family of closed curves that avoid the point `p`, the first and the last curve wind round
`p` equally often. -/
theorem degree_directionFrom_eq_of_family {p : ℂ} {K : C(I × Circle, ℂ)} (hp : ∀ q, K q ≠ p)
    {κ : C(Circle, ℂ)} (hκ : ∀ z, K (0, z) = κ z) (h0 : ∀ z, κ z ≠ p) :
    Circle.degree (Disc.directionFrom p κ h0) =
      Circle.degree (Disc.directionFrom p ⟨fun z => K (1, z), by fun_prop⟩ fun z => hp (1, z)) := by
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => Disc.direction ⟨K q - p, sub_ne_zero.2 (hp q)⟩,
    Disc.continuous_direction.comp ((K.continuous.sub continuous_const).subtype_mk _)⟩,
      fun z => Circle.ext ?_, fun z => rfl⟩⟩
  rw [Disc.coe_directionFrom, ← hκ]
  rfl

variable {P : Finset ℂ} {D D' : CurveDiagram 𝓘(ℝ, ℂ) ℂ P} {j : Fin D.nL} {p : ℂ} {κ : C(Circle, ℂ)}

/-- A loop in the plane that is homotopic to a diagram without crossings winds at most once round
each marked point. -/
theorem natAbs_degree_le_one_of_homotopic (h : D.Homotopic D') (h' : D'.cross = ∅) (hp : p ∈ P)
    (hκ : ∀ s, κ (Circle.exp (2 * Real.pi * s)) = D.path (.inr j) s) (h0 : ∀ z, κ z ≠ p) :
    (Circle.degree (Disc.directionFrom p κ h0)).natAbs ≤ 1 := by
  obtain ⟨K, hK, hKP, hinj⟩ := exists_circleFamily_of_homotopic (j := j) h h'
  rw [degree_directionFrom_eq_of_family (K := K) (fun q h => hKP q (h ▸ hp)) fun z => by
    obtain ⟨s, rfl⟩ := exists_exp_eq z
    rw [hK, hκ]]
  exact SimpleLoop.natAbs_degree_directionFrom_le_one _ hinj p _

/-- A loop in the plane that winds round a marked point is not trivial. -/
theorem not_isTrivialComponent_of_degree_ne_zero (hp : p ∈ P)
    (hκ : ∀ s, κ (Circle.exp (2 * Real.pi * s)) = D.path (.inr j) s) (h0 : ∀ z, κ z ≠ p)
    (h : Circle.degree (Disc.directionFrom p κ h0) ≠ 0) : ¬ D.IsTrivialComponent (.inr j) := by
  intro ht
  obtain ⟨K, x, hK, hKP, hx⟩ := exists_circleFamily_of_isTrivialComponent ht
  have hKp : ∀ q, K q ≠ p := fun q h => hKP q (h ▸ hp)
  rw [degree_directionFrom_eq_of_family (K := K) hKp fun z => by
    obtain ⟨s, rfl⟩ := exists_exp_eq z
    rw [hK, hκ]] at h
  refine h (Eq.trans (congrArg Circle.degree ?_) (Circle.degree_const (Disc.direction ⟨x - p,
    sub_ne_zero.2 (hx 1 ▸ hKp (1, 1))⟩)))
  exact ContinuousMap.ext fun z => congrArg Disc.direction (Subtype.ext (congrArg (· - p) (hx z)))

/-- The closed curve `z ↦ p + z ^ n * g z` winds `n` times round `p`, if all values of `g` have
positive real part. -/
theorem degree_directionFrom_eq {n : ℕ} {g : C(Circle, ℂ)} (hg : ∀ z, 0 < (g z).re)
    (hκ : ∀ z : Circle, κ z = p + (z : ℂ) ^ n * g z) (h0 : ∀ z, κ z ≠ p) :
    Circle.degree (Disc.directionFrom p κ h0) = n := by
  refine Circle.degree_eq_of_lift (F := fun θ => n * θ + Complex.arg (g (Circle.exp θ))) ?_
    (fun θ => Circle.ext ?_) (t := 0) ?_
  · have hc : Continuous fun θ => g (Circle.exp θ) := by fun_prop
    exact (continuous_const.mul continuous_id).add (continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (f := fun θ => g (Circle.exp θ)) (Complex.continuousAt_arg (Or.inl (hg _)))
        hc.continuousAt)
  · have h1 : g (Circle.exp θ) ≠ 0 := fun h => by simpa [h] using hg (Circle.exp θ)
    rw [Disc.coe_directionFrom, hκ, add_sub_cancel_left, norm_mul, norm_pow, Circle.norm_coe,
      one_pow, one_mul, Circle.coe_exp, Circle.coe_exp, eq_div_iff (by simpa using h1)]
    nth_rewrite 3 [← Complex.norm_mul_exp_arg_mul_I (g (Circle.exp θ))]
    push_cast
    rw [add_mul, Complex.exp_add, ← Complex.exp_nat_mul]
    ring_nf
  · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
    push_cast
    ring

end FurtherNotions.Bracelet
