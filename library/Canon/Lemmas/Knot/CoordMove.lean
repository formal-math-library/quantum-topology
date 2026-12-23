import Canon.Lemmas.Knot.OneBridge.Family

/-!
# Moving one coordinate of a knot

* `Knot.Link.exists_isotopic_update_coord`: one coordinate of a knot of `ℝ³` can be replaced by
  any smooth periodic function that keeps the order, in this coordinate, of the points of the
  knot that agree in the two other coordinates; the new knot is isotopic to the old one.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

/-- **Moving one coordinate.**  Let `f` be a smooth periodic function.  Suppose that any two
points of the knot `K` with the same two other coordinates are in the same strict order in the
coordinate `i` as the values of `f` at their parameters, and that where the two other coordinates
are stationary the coordinate `i` and `f` move in the same direction.  Then `K` is isotopic to
the knot with the coordinate `i` replaced by `f`: the coordinate `i` moves to `f` along a
segment. -/
theorem Link.exists_isotopic_update_coord
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 3)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f (2 * Real.pi))
    (hsep : ∀ s t, (∀ j, j ≠ i → K 0 s j = K 0 t j) → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      0 < (K 0 s i - K 0 t i) * (f s - f t))
    (hreg : ∀ t, (∀ j, j ≠ i → deriv (fun τ => K 0 τ j) t = 0) →
      0 < deriv (fun τ => K 0 τ i) t * deriv f t) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ ∀ t, K' 0 t = K 0 t + (f t - K 0 t i) • EuclideanSpace.single i (1 : ℝ) := by
  -- a point of the segment between two numbers of the same sign is not zero
  have key : ∀ {x y u : ℝ}, 0 < x * y → 0 ≤ u → u ≤ 1 → (1 - u) * x + u * y ≠ 0 := by
    intro x y u hxy hu0 hu1 h
    have hx : x ≠ 0 := fun h0 => by simp [h0] at hxy
    have h1 : (1 - u) * x ^ 2 + u * (x * y) = 0 := by linear_combination x * h
    have h2 : 0 < x ^ 2 := by positivity
    nlinarith [mul_nonneg hu0 hxy.le, mul_nonneg (sub_nonneg.2 hu1) h2.le]
  -- the segment from the coordinate `i` to `f`
  set C : ℝ → ℝ → ℝ := fun u t => (1 - u) * K 0 t i + u * f t with hCdef
  have hg : ContDiff ℝ ∞ fun t => K 0 t i := OneBridge.contDiff_coord K i
  have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hg.comp contDiff_snd)).add
      (contDiff_fst.mul (hf.comp contDiff_snd))
  have hCp : ∀ u, Function.Periodic (C u) (2 * Real.pi) := by
    intro u t
    simp only [hCdef]
    rw [hper t, K.periodic 0 t]
  have hCderiv : ∀ u t,
      deriv (C u) t = (1 - u) * deriv (fun τ => K 0 τ i) t + u * deriv f t := by
    intro u t
    have h1 : HasDerivAt (fun τ => K 0 τ i) (deriv (fun τ => K 0 τ i) t) t :=
      (hg.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
    exact ((h1.const_mul (1 - u)).add (h2.const_mul u)).deriv
  have hCreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      (∀ j, j ≠ i → deriv (fun τ => K 0 τ j) t = 0) → deriv (C u) t ≠ 0 := by
    intro u hu t h
    rw [hCderiv]
    exact key (hreg t h) hu.1 hu.2
  have hCinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, (∀ j, j ≠ i → K 0 s j = K 0 t j) →
      C u s = C u t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu s t h hst
    by_contra hk
    refine key (hsep s t h hk) hu.1 hu.2 ?_
    simp only [hCdef] at hst
    linear_combination hst
  -- the coordinates that do not move
  have hconst : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => K 0 p.2 j :=
    fun j => (OneBridge.contDiff_coord K j).comp contDiff_snd
  fin_cases i
  · obtain ⟨K', hK', h1⟩ := OneBridge.exists_isotopic_of_coordFamily K C
      (fun _ t => K 0 t 1) (fun _ t => K 0 t 2) hC (hconst 1) (hconst 2) (fun u _ => hCp u)
      (fun _ _ => OneBridge.periodic_coord K 1) (fun _ _ => OneBridge.periodic_coord K 2)
      (fun u hu t hx hy hz => hCreg u hu t
        (fun j hj => by fin_cases j; exacts [absurd rfl hj, hy, hz]) hx)
      (fun u hu s t hx hy hz => hCinj u hu s t
        (fun j hj => by fin_cases j; exacts [absurd rfl hj, hy, hz]) hx)
      (fun t => by ext j; fin_cases j <;> simp [hCdef])
    refine ⟨K', hK', fun t => ?_⟩
    rw [h1 t]
    ext j
    fin_cases j <;> simp [hCdef]
  · obtain ⟨K', hK', h1⟩ := OneBridge.exists_isotopic_of_coordFamily K
      (fun _ t => K 0 t 0) C (fun _ t => K 0 t 2) (hconst 0) hC (hconst 2)
      (fun _ _ => OneBridge.periodic_coord K 0) (fun u _ => hCp u)
      (fun _ _ => OneBridge.periodic_coord K 2)
      (fun u hu t hx hy hz => hCreg u hu t
        (fun j hj => by fin_cases j; exacts [hx, absurd rfl hj, hz]) hy)
      (fun u hu s t hx hy hz => hCinj u hu s t
        (fun j hj => by fin_cases j; exacts [hx, absurd rfl hj, hz]) hy)
      (fun t => by ext j; fin_cases j <;> simp [hCdef])
    refine ⟨K', hK', fun t => ?_⟩
    rw [h1 t]
    ext j
    fin_cases j <;> simp [hCdef]
  · obtain ⟨K', hK', h1⟩ := OneBridge.exists_isotopic_of_coordFamily K
      (fun _ t => K 0 t 0) (fun _ t => K 0 t 1) C (hconst 0) (hconst 1) hC
      (fun _ _ => OneBridge.periodic_coord K 0) (fun _ _ => OneBridge.periodic_coord K 1)
      (fun u _ => hCp u)
      (fun u hu t hx hy => hCreg u hu t
        (fun j hj => by fin_cases j; exacts [hx, hy, absurd rfl hj]))
      (fun u hu s t hx hy hz => hCinj u hu s t
        (fun j hj => by fin_cases j; exacts [hx, hy, absurd rfl hj]) hz)
      (fun t => by ext j; fin_cases j <;> simp [hCdef])
    refine ⟨K', hK', fun t => ?_⟩
    rw [h1 t]
    ext j
    fin_cases j <;> simp [hCdef]

end Knot
