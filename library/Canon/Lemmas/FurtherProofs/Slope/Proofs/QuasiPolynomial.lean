import Canon.Bridge.Proofs.KnotPolynomial.KnotJones
import Canon.Bridge.Proofs.Slope.CableAssembly
import Canon.Lemmas.ColoredJones.RecurrenceIdeal
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.FurtherProofs.QDifference.Degree

/-!
# The degrees of the coloured Jones polynomials of a knot are quasi-polynomials

The coloured Jones polynomials of a knot satisfy a linear recursion, so the theorem of Garoufalidis
on `q`-holonomic sequences applies: for large colours their highest and their lowest degrees are
quadratic quasi-polynomials.  This is the first clause of the strong slope conjecture, and what is
left of the conjecture is the existence of the surfaces.

## Main results

* `FurtherProofs.exists_maxQDegree_coloredJones_eq_eval`,
  `FurtherProofs.exists_minQDegree_coloredJones_eq_eval`: the degrees are quasi-polynomials.
* `FurtherProofs.finite_jonesSlopes`, `FurtherProofs.finite_lowerJonesSlopes`: a knot has
  finitely many Jones slopes, and they are rational.
* `FurtherProofs.strong_slope_conjecture_iff`: the strong slope conjecture is the existence of its
  surfaces.
-/

noncomputable section

open scoped Manifold
open Filter Diagram LaurentPolynomial

namespace FurtherProofs

/-- A rational sequence that is, late on every residue class modulo `N`, a quadratic polynomial is a
quadratic quasi-polynomial for large arguments. -/
theorem exists_quadraticQuasiPolynomial {δ : ℕ → ℚ} {N : ℕ} (hN : 0 < N)
    (h : ∀ r, ∃ A B C : ℚ, ∀ᶠ m : ℕ in atTop, δ (r + N * m) = A * m ^ 2 + B * m + C) :
    ∃ P : QuadraticQuasiPolynomial, ∀ᶠ n in atTop, δ n = P.eval n := by
  choose A B C h using h
  refine ⟨⟨fun n => A (n % N) / N ^ 2, fun n => B (n % N) / N - 2 * A (n % N) * (n % N : ℕ) / N ^ 2,
    fun n => C (n % N) - B (n % N) * (n % N : ℕ) / N + A (n % N) * (n % N : ℕ) ^ 2 / N ^ 2, N, hN,
    fun n => by simp, fun n => by simp, fun n => by simp⟩, ?_⟩
  have h1 : ∀ᶠ m : ℕ in atTop, ∀ r ∈ Finset.range N,
      δ (r + N * m) = A r * m ^ 2 + B r * m + C r :=
    (Filter.eventually_all_finset _).2 fun r _ => h r
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  filter_upwards [(Nat.tendsto_div_const_atTop hN.ne').eventually h1] with n hn
  have h2 := hn _ (Finset.mem_range.2 (Nat.mod_lt n hN))
  have h3 : (n : ℚ) = (n % N : ℕ) + N * (n / N : ℕ) := by exact_mod_cast (Nat.mod_add_div n N).symm
  rw [Nat.mod_add_div] at h2
  rw [h2, QuadraticQuasiPolynomial.eval]
  dsimp only
  rw [h3]
  field_simp
  ring

/-- Extending the coefficients does not change the degree of an integral Laurent polynomial. -/
theorem degree_eval₂_intCast {t : ℚ[T;T⁻¹]ˣ} (ht : (t : ℚ[T;T⁻¹]) = T 1) (F : ℤ[T;T⁻¹]) :
    (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t F).degree = F.degree ∧
      (invert (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t F)).degree = (invert F).degree := by
  have h1 : ∀ k, (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t F).coeff k = F.coeff k := fun k => by
    induction F using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | C_mul_T n a =>
      have h1 : (Int.castRingHom ℚ[T;T⁻¹]) a = C (a : ℚ) := by simp
      rw [eval₂_C_mul_T, QHolonomic.laurent_val_zpow t ht, h1, ← single_eq_C_mul_T,
        ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
  have h2 : ∀ {F : ℤ[T;T⁻¹]} {G : ℚ[T;T⁻¹]}, (∀ k, G.coeff k = F.coeff k) →
      G.degree = F.degree := fun {F G} h => by
    rw [degree, degree]
    congr 1
    ext k
    simp [h]
  exact ⟨h2 h1, h2 fun k => by rw [invert_apply, invert_apply, h1]⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : PD}
  {o : D.Orientation}

/-- Let `d` be a degree function on rational Laurent polynomials for which the degrees of every
sequence with a nonzero recurrence ideal are eventually quadratic on the residue classes modulo some
number.  Then the degrees of the coloured Jones polynomials of a diagram of a knot are a quadratic
quasi-polynomial for large colours. -/
theorem exists_eventually_eq_eval_of_forall (hD : D.IsDiagramOfSphere o K) {t : ℚ[T;T⁻¹]ˣ}
    (ht : (t : ℚ[T;T⁻¹]) = T 1) {d : ℚ[T;T⁻¹] → ℤ}
    (hd : ∀ J : ℤ → ℚ[T;T⁻¹], QHolonomic.recurrenceIdeal t J ≠ ⊥ →
      ∃ N, 0 < N ∧ ∀ r, (∀ᶠ m in atTop, J (r + N * m : ℕ) = 0) ∨
        ∃ A B C : ℚ, ∀ᶠ m in atTop, J (r + N * m : ℕ) ≠ 0 ∧
          (d (J (r + N * m : ℕ)) : ℚ) = A * m ^ 2 + B * m + C) (c : ℚ) :
    ∃ P : QuadraticQuasiPolynomial, ∀ᶠ n : ℕ in atTop,
      (d (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t (LinkPoly.coloredJones D o n)) : ℚ) * c =
        P.eval n := by
  obtain ⟨L, hL, hrep⟩ := PD.isDiagramOfSphere_iff_represents.1 hD
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk L
  have hJ : ∀ n : ℕ, ColoredJones.wordFunction ℚ m w n =
      eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t (LinkPoly.coloredJones D o n) := fun n => by
    rw [(ColoredJones.isJonesFunction_wordFunction hL hw).apply_eq_coloredJones hL hrep t ht,
      hD.coloredJones_eq hL hrep]
  obtain ⟨N, hN, h⟩ := hd _ (ColoredJones.recurrenceIdeal_wordFunction_ne_bot t ht m w)
  refine exists_quadraticQuasiPolynomial hN fun r => ?_
  obtain h0 | ⟨A, B, C, hr⟩ := h r
  · obtain ⟨k, hk, hk1⟩ := (h0.and (eventually_ge_atTop 1)).exists
    refine absurd ?_ (LinkPoly.coloredJones_ne_zero_of_knot D o hD.card_component
      (n := r + N * k) (le_add_left (Nat.mul_pos hN hk1)))
    rw [← degree_eq_bot_iff, ← (degree_eval₂_intCast ht _).1, ← hJ, hk, degree_zero]
  · refine ⟨A * c, B * c, C * c, hr.mono fun m hm => ?_⟩
    rw [← hJ, hm.2]
    ring

/-- **The highest degrees of the coloured Jones polynomials.**  For every diagram of a knot of the
3-sphere, the highest power of `q` in the coloured Jones polynomial of a large colour `n` is
`a(n) * n ^ 2 + b(n) * n + c(n)` for a quadratic quasi-polynomial. -/
theorem exists_maxQDegree_coloredJones_eq_eval (hD : D.IsDiagramOfSphere o K) :
    ∃ P : QuadraticQuasiPolynomial, ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n := by
  obtain ⟨t, ht⟩ := isUnit_T (R := ℚ) 1
  obtain ⟨P, hP⟩ := exists_eventually_eq_eval_of_forall hD ht
    (d := fun F => (invert F).degree.unbotD 0)
    (fun _ => QDifference.exists_forall_degree_invert_eq_quadratic ht) (1 / 4)
  refine ⟨P, hP.mono fun n hn => ?_⟩
  rw [← hn, (degree_eval₂_intCast ht _).2, LinkPoly.maxQDegree_toRatFunc_eq, Canon.maxQDegree]
  ring

/-- **The lowest degrees of the coloured Jones polynomials.**  For every diagram of a knot of the
3-sphere, the lowest power of `q` in the coloured Jones polynomial of a large colour `n` is
`a(n) * n ^ 2 + b(n) * n + c(n)` for a quadratic quasi-polynomial. -/
theorem exists_minQDegree_coloredJones_eq_eval (hD : D.IsDiagramOfSphere o K) :
    ∃ P : QuadraticQuasiPolynomial, ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n := by
  obtain ⟨t, ht⟩ := isUnit_T (R := ℚ) 1
  obtain ⟨P, hP⟩ := exists_eventually_eq_eval_of_forall hD ht (d := fun F => F.degree.unbotD 0)
    (fun _ => QDifference.exists_forall_degree_eq_quadratic ht) (-1 / 4)
  refine ⟨P, hP.mono fun n hn => ?_⟩
  rw [← hn, (degree_eval₂_intCast ht _).1, LinkPoly.minQDegree_toRatFunc_eq, Canon.minQDegree]
  ring

/-- The upper Jones slopes of a knot are finitely many rational numbers. -/
theorem finite_jonesSlopes (hD : D.IsDiagramOfSphere o K) :
    (Slope.jonesSlopes D o).Finite ∧ ∀ x ∈ Slope.jonesSlopes D o, ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨P, hP⟩ := exists_maxQDegree_coloredJones_eq_eval hD
  rw [hD.jonesSlopes_eq_range hP]
  refine ⟨?_, by rintro - ⟨n, rfl⟩; exact ⟨_, rfl⟩⟩
  rw [← Slope.clusterSlopes_eval]
  exact Slope.finite_clusterSlopes_eval P

/-- The lower Jones slopes of a knot are finitely many rational numbers. -/
theorem finite_lowerJonesSlopes (hD : D.IsDiagramOfSphere o K) :
    (Slope.lowerJonesSlopes D o).Finite ∧
      ∀ x ∈ Slope.lowerJonesSlopes D o, ∃ q : ℚ, (q : ℝ) = x := by
  obtain ⟨P, hP⟩ := exists_minQDegree_coloredJones_eq_eval hD
  rw [hD.lowerJonesSlopes_eq_range hP]
  refine ⟨?_, by rintro - ⟨n, rfl⟩; exact ⟨_, rfl⟩⟩
  rw [← Slope.clusterSlopes_eval]
  exact Slope.finite_clusterSlopes_eval P

/-- **What the strong slope conjecture comes down to.**  The strong slope conjecture for a knot
holds if and only if the surfaces that it asks for exist, for every diagram of the knot and every
quadratic quasi-polynomial that gives the highest degrees of its coloured Jones polynomials. -/
theorem strong_slope_conjecture_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ((∃ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
      ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∃ P : QuadraticQuasiPolynomial,
      (∀ᶠ n : ℕ in atTop,
        LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
      ∀ (n : ℕ) (p s : ℤ), IsCoprime p s → 0 < s → 4 * P.a n = p / s →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S p s ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * s) = 2 * P.b m) ↔
    ∀ (D : PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
      ∀ P : QuadraticQuasiPolynomial,
      (∀ᶠ n : ℕ in atTop,
        LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) →
      ∀ (n : ℕ) (p s : ℤ), IsCoprime p s → 0 < s → 4 * P.a n = p / s →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S p s ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * s) = 2 * P.b m := by
  constructor
  · rintro ⟨-, h⟩ D o hD P hP n p s hps hs h4
    obtain ⟨Q, hQ, h⟩ := h D o hD
    have hPQ := QuadraticQuasiPolynomial.coeff_eq_of_eventually_eval_eq
      ((hP.and hQ).mono fun n hn => hn.1.symm.trans hn.2)
    obtain ⟨T, S, h1, h2, h3, m, h5⟩ := h n p s hps hs ((hPQ n).1 ▸ h4)
    exact ⟨T, S, h1, h2, h3, m, (hPQ m).2 ▸ h5⟩
  · intro h
    refine ⟨PD.exists_isDiagramOfSphere_link K, fun D o hD => ?_⟩
    obtain ⟨P, hP⟩ := exists_maxQDegree_coloredJones_eq_eval hD
    exact ⟨P, hP, h D o hD P hP⟩

end FurtherProofs

end
