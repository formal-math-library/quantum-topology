/-
Lieb–Robinson bounds for finite-range interactions and the locality of averaged evolutions.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.LatticeDynamics.LiebRobinson
import Canon.Lemmas.LatticeDynamics.StretchedExp

/-!
# Locality of evolutions of finite-range Hamiltonians

On a space with a distance with values in `ℕ` and polynomially growing balls, a Hamiltonian with
bounded terms of bounded range, boundedly many at each site, has a Lieb–Robinson bound that is
exponential in the distance and uniform in the number of terms, so that an averaged evolution
`∫ W t e^{itH} a e^{-itH}` almost commutes with observables far from the support of `a`.

* `LatticeDynamics.exists_norm_commutator_heisenberg_le`: the exponential bound.
* `LatticeDynamics.norm_commutator_smearedEvolution_le`: the averaged evolution.
-/

open MeasureTheory Real Finset

namespace LatticeDynamics

/-- A distance with values in `ℕ` on a space of sites, with finite balls of polynomial growth. -/
structure SiteGeometry (V : Type*) where
  /-- The distance. -/
  dist : V → V → ℕ
  /-- The balls. -/
  ball : V → ℕ → Finset V
  /-- The growth constant. -/
  growth : ℝ
  /-- The dimension. -/
  dim : ℕ
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_triangle : ∀ x y z, dist x y ≤ dist x z + dist z y
  mem_ball : ∀ x n z, z ∈ ball x n ↔ dist x z ≤ n
  growth_nonneg : 0 ≤ growth
  card_ball_le : ∀ x n, ((ball x n).card : ℝ) ≤ growth * (1 + n : ℝ) ^ dim

namespace SiteGeometry

variable {V : Type*} (G : SiteGeometry V)

/-- Balls grow with the radius. -/
theorem ball_mono (x : V) : Monotone (G.ball x) := fun m n h z hz =>
  (G.mem_ball x n z).2 (((G.mem_ball x m z).1 hz).trans h)

/-- A set within a radius of a point is at most as large as the ball. -/
theorem card_le (x : V) (n : ℕ) (s : Finset V) (hs : ∀ z ∈ s, G.dist x z ≤ n) :
    (s.card : ℝ) ≤ G.growth * (1 + n : ℝ) ^ G.dim :=
  le_trans (by exact_mod_cast card_le_card fun z hz => (G.mem_ball x n z).2 (hs z hz))
    (G.card_ball_le x n)

/-- Every finite set is in a ball around any point. -/
theorem exists_subset_ball (s : Finset V) (x : V) : ∃ n, s ⊆ G.ball x n :=
  ⟨s.sup (G.dist x), fun _ hz => (G.mem_ball x _ _).2 (le_sup (f := G.dist x) hz)⟩

end SiteGeometry

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- **Lieb–Robinson bound of a finite-range Hamiltonian.**  The constants depend only on the
geometry, the range `R`, the number `Q` of terms at one site and the bound `M` of a term. -/
theorem exists_norm_commutator_heisenberg_le (R Q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A},
      IsLocalNet P → ∀ {ι : Type*} [Fintype ι] (S : ι → Finset V) (anchor : ι → V) (h : ι → A),
      (∀ i, S i ⊆ G.ball (anchor i) R) → (∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i, h i ∈ P (S i)) → (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) →
      ∀ (x₀ : V) (n : ℕ) (X Y : Finset V), X ⊆ G.ball x₀ R → (∀ y ∈ Y, n < G.dist x₀ y) →
      R ≤ n → ∀ a ∈ P X, ∀ B ∈ P Y, ∀ t : ℝ,
        ‖heisenberg (∑ i, h i) t a * B - B * heisenberg (∑ i, h i) t a‖ ≤
          C * ‖a‖ * ‖B‖ * exp (v * |t| - n) := by
  classical
  obtain ⟨Cv, hCv, hconv⟩ := exists_sum_weight_mul_weight_le G.growth_nonneg
    (G.card_le) (le_refl (G.dim + 2)) le_rfl G.dist_comm G.dist_triangle
  obtain ⟨Cs, hCs, hsum⟩ := exists_sum_inv_one_add_pow_le G.growth_nonneg G.card_le
    (le_refl (G.dim + 2))
  set p := G.dim + 2
  set F : V → V → ℝ := fun x y => exp (-(G.dist x y : ℝ)) / (1 + G.dist x y : ℝ) ^ p with hF
  have hF0 : ∀ x y, 0 ≤ F x y := fun x y => by positivity
  have hFconv : ∀ (x y : V) (W : Finset V), ∑ z ∈ W, F x z * F z y ≤ Cv * F x y := by
    intro x y W
    have h := hconv x y W
    simp only [zero_mul, neg_zero, exp_zero] at h
    calc ∑ z ∈ W, F x z * F z y
        ≤ ∑ z ∈ W, exp (-(G.dist x y : ℝ)) *
            (1 / (1 + G.dist x z : ℝ) ^ p * (1 / (1 + G.dist z y : ℝ) ^ p)) := by
          refine sum_le_sum fun z _ => ?_
          have ht : (G.dist x y : ℝ) ≤ G.dist x z + G.dist z y := by
            exact_mod_cast G.dist_triangle x y z
          calc F x z * F z y = exp (-(G.dist x z : ℝ) + -(G.dist z y : ℝ)) *
                (1 / (1 + G.dist x z : ℝ) ^ p * (1 / (1 + G.dist z y : ℝ) ^ p)) := by
                rw [hF, exp_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (by positivity)
      _ ≤ exp (-(G.dist x y : ℝ)) * (Cv * (1 / (1 + G.dist x y : ℝ) ^ p)) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = Cv * F x y := by rw [hF]; ring
  set N : ℝ := G.growth * (1 + R : ℝ) ^ G.dim
  have hN : 0 ≤ N := mul_nonneg G.growth_nonneg (by positivity)
  set K : ℝ := M * Q * N * (exp (2 * R) * (1 + 2 * R : ℝ) ^ p) + 1
  have hK : 0 < K := by positivity
  refine ⟨2 * K * Cv, 2 * (N + 1) * exp R * Cs / Cv + 1, by positivity, by positivity, ?_⟩
  intro A _ P hP ι _ S anchor h hS hQ hmem hsa hnorm x₀ n X Y hX hY hn a ha B hB t
  have hpair : ∀ x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), M ≤ K * F x y := by
    intro x y
    rw [sum_const, nsmul_eq_mul]
    rcases eq_empty_or_nonempty (univ.filter fun i => x ∈ S i ∧ y ∈ S i) with he | ⟨i₀, hi₀⟩
    · rw [he]; simp only [card_empty, Nat.cast_zero, zero_mul]; exact mul_nonneg hK.le (hF0 x y)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    have hd : ∀ i, ∀ z ∈ S i, G.dist (anchor i) z ≤ R := fun i z hz =>
      (G.mem_ball _ _ _).1 (hS i hz)
    have hxy : G.dist x y ≤ 2 * R := by
      have := G.dist_triangle x y (anchor i₀)
      have := G.dist_comm x (anchor i₀)
      have := hd i₀ x hi₀.1
      have := hd i₀ y hi₀.2
      omega
    have hcard : ((univ.filter fun i => x ∈ S i ∧ y ∈ S i).card : ℝ) ≤ Q * N := by
      have h1 : (univ.filter fun i => x ∈ S i ∧ y ∈ S i).card ≤ Q * (G.ball x R).card := by
        refine card_le_mul_card_image_of_maps_to (f := anchor) (fun i hi => ?_) Q fun z _ =>
          (card_le_card fun i hi => ?_).trans (hQ z)
        · rw [G.mem_ball, G.dist_comm]
          exact hd i x (Finset.mem_filter.1 hi).2.1
        · simpa using (Finset.mem_filter.1 hi).2
      exact (Nat.cast_le.2 h1).trans (by
        push_cast; exact mul_le_mul_of_nonneg_left (G.card_ball_le x R) (Nat.cast_nonneg Q))
    have hF2 : 1 ≤ exp (2 * R) * (1 + 2 * R : ℝ) ^ p * F x y := by
      have h2 : (G.dist x y : ℝ) ≤ 2 * R := by exact_mod_cast hxy
      rw [hF, mul_div_assoc', le_div_iff₀ (by positivity), one_mul, mul_right_comm, ← exp_add]
      calc (1 + G.dist x y : ℝ) ^ p = 1 * (1 + G.dist x y : ℝ) ^ p := (one_mul _).symm
        _ ≤ _ := mul_le_mul (one_le_exp (by linarith))
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (exp_pos _).le
    calc _ ≤ (Q * N : ℝ) * M * (exp (2 * R) * (1 + 2 * R : ℝ) ^ p * F x y) :=
          (mul_le_mul_of_nonneg_right hcard hM).trans (le_mul_of_one_le_right (by positivity) hF2)
      _ ≤ K * F x y := by
          have := hF0 x y
          simp only [K]
          nlinarith
  have hHsa : IsSelfAdjoint (∑ i, h i) := by simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hXY : Disjoint X Y := disjoint_left.2 fun z hzX hzY => by
    have := (G.mem_ball _ _ _).1 (hX hzX); have := hY z hzY; omega
  have hlr := norm_commutator_evolution_le hP.commute (S := S) (Φ := fun i _ => h i) (fun i _ => hmem i)
    (fun i _ => hsa i) (fun i => continuous_const) (b := fun _ => M) (fun i _ => hnorm i)
    (U := expPropagator (∑ i, h i)) (s := 0) (expPropagator_zero _)
    (fun r => expPropagator_mem_unitary hHsa r) (fun r => hasDerivAt_expPropagator _ r)
    hF0 hCv hFconv hK.le hpair hXY ha hB t
  rw [← heisenberg_eq_conj hHsa, sub_zero] at hlr
  refine hlr.trans ?_
  have hsumF : ∑ x ∈ X, ∑ y ∈ Y, F x y ≤ (N + 1) * (exp R * exp (-(n : ℝ)) * Cs) := by
    calc ∑ x ∈ X, ∑ y ∈ Y, F x y ≤ ∑ _x ∈ X, exp R * exp (-(n : ℝ)) * Cs := by
          refine sum_le_sum fun x hx => ?_
          refine (sum_le_sum (g := fun y =>
            exp R * exp (-(n : ℝ)) * ((1 + G.dist x y : ℝ) ^ p)⁻¹) fun y hy => ?_).trans ?_
          · simp only [hF]
            rw [div_eq_mul_inv, ← exp_add]
            refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
            have h1 : n < R + G.dist x y := (hY y hy).trans_le ((G.dist_triangle x₀ y x).trans
              (Nat.add_le_add_right ((G.mem_ball _ _ _).1 (hX hx)) _))
            have h2 : (n : ℝ) ≤ R + G.dist x y := by exact_mod_cast h1.le
            linarith
          · rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hsum x Y) (by positivity)
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact le_add_of_le_of_nonneg
            ((Nat.cast_le.2 (card_le_card hX)).trans (G.card_ball_le x₀ R)) zero_le_one
  have hF' : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, F x y := sum_nonneg fun x _ => sum_nonneg fun y _ => hF0 x y
  calc 2 * ‖a‖ * ‖B‖ * ((exp (2 * K * Cv * |t|) - 1) / Cv * ∑ x ∈ X, ∑ y ∈ Y, F x y)
      ≤ 2 * ‖a‖ * ‖B‖ * (exp (2 * K * Cv * |t|) / Cv * ((N + 1) * (exp R * exp (-(n : ℝ)) * Cs))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hCv.le) hsumF hF' (by positivity))
          (by positivity)
    _ = 2 * (N + 1) * exp R * Cs / Cv * ‖a‖ * ‖B‖ * exp (2 * K * Cv * |t| - n) := by
        rw [sub_eq_add_neg, exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg a)) (norm_nonneg B)) (exp_pos _).le

/-- An element averaged against a weight almost commutes with a unitary with which its evolution
almost commutes for short times. -/
theorem norm_commutator_smearedEvolution_le {A : Type*} [CStarAlgebra A] {W : ℝ → ℝ}
    (hW : Integrable W) {H : A} (hH : IsSelfAdjoint H) {a u : A} {c v : ℝ} (hc : 0 ≤ c)
    (hv : 0 ≤ v) (hu : ‖u‖ ≤ 1)
    (h : ∀ t, ‖heisenberg H t a * u - u * heisenberg H t a‖ ≤ c * exp (v * |t|)) (T : ℝ) :
    ‖smearedEvolution W H a * u - u * smearedEvolution W H a‖ ≤
      2 * ‖a‖ * (∫ t in {t | T < |t|}, |W t|) + c * exp (v * T) * ∫ t, |W t| := by
  have hint := integrable_heisenberg hW hH a
  have hms : MeasurableSet {t : ℝ | T < |t|} := measurableSet_lt measurable_const measurable_norm
  have hWabs : Integrable fun t => |W t| := hW.abs
  rw [smearedEvolution, ← integral_mul_const_of_integrable hint,
    ← integral_const_mul_of_integrable hint, ← integral_sub (hint.mul_const u) (hint.const_mul u),
    ← integral_indicator hms, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hWabs.indicator hms).const_mul _) (hWabs.const_mul _)]
  refine norm_integral_le_of_norm_le
    (((hWabs.indicator hms).const_mul _).add (hWabs.const_mul _)) (.of_forall fun t => ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  by_cases ht : T < |t|
  · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | T < |t|} from ht)]
    have h1 : ‖heisenberg H t a * u - u * heisenberg H t a‖ ≤ 2 * ‖a‖ := by
      refine (norm_commutator_le _ _).trans ?_
      calc 2 * ‖heisenberg H t a‖ * ‖u‖ ≤ 2 * ‖a‖ * 1 := by
            gcongr; exact norm_heisenberg_le hH t a
        _ = _ := mul_one _
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (W t)),
      mul_nonneg (mul_nonneg hc (exp_pos (v * T)).le) (abs_nonneg (W t))]
  · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | T < |t|} from ht)]
    have h1 : exp (v * |t|) ≤ exp (v * T) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (not_lt.1 ht) hv)
    nlinarith [mul_le_mul_of_nonneg_left (h t) (abs_nonneg (W t)),
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (W t)) hc)]

end LatticeDynamics
