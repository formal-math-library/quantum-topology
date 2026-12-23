/-
The jump of the Gauss linking integral of closed curves in Euclidean 3-space.
-/
import Canon.Knot.TripleProduct
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula

/-!
# The Gauss linking integral when one curve passes through another

For families `g₁ u`, `g₂ u` of closed curves of period `2π` in Euclidean 3-space:

* `Knot.linkingIntegral_eq_of_disjoint_on_uIcc`: the Gauss linking integral takes the same value at
  two parameters if the two curves are disjoint for all parameters in between;
* `Knot.linkingIntegral_sub_eq_of_crossing`: if for `u ∈ [a, b]` the curves meet only at `u = 0`,
  in one point, where the two velocities and the velocity of separation have non-zero triple
  product, the integral at `b` exceeds the integral at `a` by `4π` times the sign of this triple
  product;
* `Knot.linkingIntegral_sub_eq_of_crossings`: the same for finitely many simultaneous points of
  intersection, with the sum of the signs.

These are `GaussLinking.gaussLinking_eq_of_disjoint_on_uIcc`, `GaussLinking.gaussLinking_jump` and
`GaussLinking.gaussLinking_jump_finset` read in the coordinates `Knot.coords3`.
-/

open Set

noncomputable section

namespace Knot

/-- The determinant of the coordinates of three vectors is their triple product. -/
theorem det3_coords3 (x y z : EuclideanSpace ℝ (Fin 3)) :
    GaussLinking.det3 (coords3 x) (coords3 y) (coords3 z) = tripleProduct x y z := by
  rw [tripleProduct, Matrix.det_fin_three]
  simp only [GaussLinking.det3, coords3_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The coordinates of the velocity of a curve are the velocity of its coordinates. -/
theorem deriv_coords3_comp {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : DifferentiableAt ℝ c t) : deriv (fun s => coords3 (c s)) t = coords3 (deriv c t) :=
  (coords3.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

section Family

variable {g₁ g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The curves of a differentiable family are differentiable. -/
theorem differentiableAt_family_curve {g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => g p.1 p.2)) (u s : ℝ) : DifferentiableAt ℝ (g u) s :=
  ((h.differentiable (by norm_num)).comp
    (differentiable_const u |>.prodMk differentiable_id)) s

/-- The points of a differentiable family of curves move differentiably. -/
theorem differentiableAt_family_param {g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => g p.1 p.2)) (u s : ℝ) :
    DifferentiableAt ℝ (fun v => g v s) u :=
  ((h.differentiable (by norm_num)).comp
    (differentiable_id.prodMk (differentiable_const s))) u

/-- The determinant, in coordinates, of the two velocities and the velocity of separation of two
families of curves at a pair of parameters is their triple product. -/
theorem det3_coords3_family (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2)) (s t : ℝ) :
    GaussLinking.det3 (deriv (fun x => coords3 (g₁ 0 x)) s) (deriv (fun x => coords3 (g₂ 0 x)) t)
        (deriv (fun v => coords3 (g₁ v s)) 0 - deriv (fun v => coords3 (g₂ v t)) 0)
      = tripleProduct (deriv (g₁ 0) s) (deriv (g₂ 0) t)
          (deriv (fun v => g₁ v s) 0 - deriv (fun v => g₂ v t) 0) := by
  rw [deriv_coords3_comp (differentiableAt_family_curve h₁ 0 s),
    deriv_coords3_comp (differentiableAt_family_curve h₂ 0 t),
    deriv_coords3_comp (c := fun v => g₁ v s) (differentiableAt_family_param h₁ 0 s),
    deriv_coords3_comp (c := fun v => g₂ v t) (differentiableAt_family_param h₂ 0 t),
    ← map_sub, det3_coords3]

/-- Along a twice continuously differentiable family of pairs of closed curves of period `2π` the
Gauss linking integral takes the same value at two parameters, provided the two curves are
disjoint for all parameters in between. -/
theorem linkingIntegral_eq_of_disjoint_on_uIcc
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2))
    (hp₁ : ∀ u s, g₁ u (s + 2 * Real.pi) = g₁ u s) (hp₂ : ∀ u t, g₂ u (t + 2 * Real.pi) = g₂ u t)
    {u u' : ℝ} (hne : ∀ v ∈ uIcc u u', ∀ s t, g₁ v s ≠ g₂ v t) :
    linkingIntegral (g₁ u) (g₂ u) = linkingIntegral (g₁ u') (g₂ u') :=
  GaussLinking.gaussLinking_eq_of_disjoint_on_uIcc
    (c₁ := fun u s => coords3 (g₁ u s)) (c₂ := fun u t => coords3 (g₂ u t))
    (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂)
    (fun u s => congrArg coords3 (hp₁ u s)) (fun u t => congrArg coords3 (hp₂ u t))
    (fun v hv s t h => hne v hv s t (coords3_injective h))

/-- **The jump of the Gauss linking integral across finitely many crossings.**  Let `g₁ u`, `g₂ u`
be two families of closed curves of period `2π` in Euclidean 3-space, twice continuously
differentiable in both parameters.  Suppose that for `u ∈ [a, b]`, where `a < 0 < b`, the two
curves meet only for `u = 0`, and then only at the points `g₁ 0 p.1 = g₂ 0 p.2` for the pairs of
parameters `p` of a finite set `S` contained in an open period square, and that at each of these
points the two velocities and the difference of the velocities of the two moving points have
non-zero triple product.  Then the Gauss linking integral at `u = b` exceeds that at `u = a` by
`4π` times the sum over `S` of the signs of these triple products. -/
theorem linkingIntegral_sub_eq_of_crossings {a b x₀ y₀ : ℝ} (ha : a < 0) (hb : 0 < b)
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2))
    (hp₁ : ∀ u s, g₁ u (s + 2 * Real.pi) = g₁ u s) (hp₂ : ∀ u t, g₂ u (t + 2 * Real.pi) = g₂ u t)
    (S : Finset (ℝ × ℝ))
    (hSq : ∀ p ∈ S, p.1 ∈ Ioo x₀ (x₀ + 2 * Real.pi) ∧ p.2 ∈ Ioo y₀ (y₀ + 2 * Real.pi))
    (hS : ∀ p ∈ S, g₁ 0 p.1 = g₂ 0 p.2)
    (honly : ∀ u ∈ Icc a b, ∀ s t, g₁ u s = g₂ u t → u = 0 ∧
      ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * (2 * Real.pi)) ∧ (∃ n : ℤ, t = p.2 + n * (2 * Real.pi)))
    (hD : ∀ p ∈ S, tripleProduct (deriv (g₁ 0) p.1) (deriv (g₂ 0) p.2)
      (deriv (fun v => g₁ v p.1) 0 - deriv (fun v => g₂ v p.2) 0) ≠ 0) :
    linkingIntegral (g₁ b) (g₂ b) - linkingIntegral (g₁ a) (g₂ a)
      = 4 * Real.pi * ∑ p ∈ S, Real.sign (tripleProduct (deriv (g₁ 0) p.1) (deriv (g₂ 0) p.2)
          (deriv (fun v => g₁ v p.1) 0 - deriv (fun v => g₂ v p.2) 0)) := by
  have key := GaussLinking.gaussLinking_jump_finset
    (c₁ := fun u s => coords3 (g₁ u s)) (c₂ := fun u t => coords3 (g₂ u t))
    (x₀ := x₀) (y₀ := y₀) Real.two_pi_pos ha hb
    (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂)
    (fun u s => congrArg coords3 (hp₁ u s)) (fun u t => congrArg coords3 (hp₂ u t)) S hSq
    (fun p hp => congrArg coords3 (hS p hp))
    (fun u hu s t h => honly u hu s t (coords3_injective h))
    (fun p hp => by rw [det3_coords3_family h₁ h₂]; exact hD p hp)
  simp only [det3_coords3_family h₁ h₂] at key
  exact key

/-- **The jump of the Gauss linking integral across a crossing.**  Let `g₁ u`, `g₂ u` be two
families of closed curves of period `2π` in Euclidean 3-space, twice continuously differentiable
in both parameters.  Suppose that for `u ∈ [a, b]`, where `a < 0 < b`, the two curves meet only
for `u = 0`, and then only at the point `g₁ 0 s₀ = g₂ 0 t₀`, and that there the two velocities and
the difference of the velocities of the two moving points have non-zero triple product.  Then the
Gauss linking integral at `u = b` exceeds that at `u = a` by `4π` times the sign of this triple
product: the linking number changes by `± 1` when one curve passes through the other. -/
theorem linkingIntegral_sub_eq_of_crossing {a b s₀ t₀ : ℝ} (ha : a < 0) (hb : 0 < b)
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2))
    (hp₁ : ∀ u s, g₁ u (s + 2 * Real.pi) = g₁ u s) (hp₂ : ∀ u t, g₂ u (t + 2 * Real.pi) = g₂ u t)
    (h0 : g₁ 0 s₀ = g₂ 0 t₀)
    (honly : ∀ u ∈ Icc a b, ∀ s t, g₁ u s = g₂ u t → u = 0 ∧
      (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ (∃ n : ℤ, t = t₀ + n * (2 * Real.pi)))
    (hD : tripleProduct (deriv (g₁ 0) s₀) (deriv (g₂ 0) t₀)
      (deriv (fun v => g₁ v s₀) 0 - deriv (fun v => g₂ v t₀) 0) ≠ 0) :
    linkingIntegral (g₁ b) (g₂ b) - linkingIntegral (g₁ a) (g₂ a)
      = 4 * Real.pi * Real.sign (tripleProduct (deriv (g₁ 0) s₀) (deriv (g₂ 0) t₀)
          (deriv (fun v => g₁ v s₀) 0 - deriv (fun v => g₂ v t₀) 0)) := by
  have key := GaussLinking.gaussLinking_jump
    (c₁ := fun u s => coords3 (g₁ u s)) (c₂ := fun u t => coords3 (g₂ u t))
    Real.two_pi_pos ha hb (coords3.contDiff.comp h₁) (coords3.contDiff.comp h₂)
    (fun u s => congrArg coords3 (hp₁ u s)) (fun u t => congrArg coords3 (hp₂ u t))
    (congrArg coords3 h0) (fun u hu s t h => honly u hu s t (coords3_injective h))
    (by rw [det3_coords3_family h₁ h₂]; exact hD)
  rw [det3_coords3_family h₁ h₂] at key
  exact key

end Family

end Knot
