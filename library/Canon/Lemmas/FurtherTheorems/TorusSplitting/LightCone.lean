/-
The exponential light cone of decaying interactions.
-/
import Canon.Lemmas.LatticeDynamics.FlowDecomposition

/-!
# The exponential light cone of decaying interactions

For a sum of projections of a fixed range and terms decaying exponentially with their radii, the
commutator of an evolved observable with a distant one is exponentially small in the distance, up to
a time proportional to it. In particular the terms that leave a ball do not reach the observables
deep inside it for such times.

* `FurtherTheorems.TorusSplitting.exists_lightCone`: the bound.
* `FurtherTheorems.TorusSplitting.exists_norm_commutator_far_le`: the terms that leave a ball.
-/

open LatticeDynamics Finset Real

namespace FurtherTheorems.TorusSplitting

/-- The evolutions of a sum of projections of range `r` and exponentially decaying terms have an
exponential light cone, uniformly. -/
theorem exists_lightCone (growth : ℝ) (hgr : 0 ≤ growth) (dim r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C v α : ℝ, 0 ≤ C ∧ 0 ≤ v ∧ 0 < α ∧ ∀ {A : Type} [CStarAlgebra A] {X : Type} [Fintype X]
      [DecidableEq X] (G : SiteGeometry X), G.growth = growth → G.dim = dim →
      ∀ {P : Finset X → StarSubalgebra ℂ A}, IsLocalNet P →
      ∀ {q : X → A}, (∀ x, IsStarProjection (q x)) → (∀ x, q x ∈ P (G.ball x r)) →
      ∀ (N : ℕ) (w : X → ℕ → A),
      (∀ x, ∀ n < N, IsSelfAdjoint (w x n) ∧ w x n ∈ P (G.ball x n) ∧
        ‖w x n‖ ≤ exp (-(μ * n))) →
      ∀ {S T : Finset X} {l : ℕ}, Disjoint S T → (∀ x ∈ S, ∀ y ∈ T, l ≤ G.dist x y) →
      ∀ {a b : A}, a ∈ P S → b ∈ P T → ∀ t : ℝ,
        ‖heisenberg ((∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n) t a * b -
          b * heisenberg ((∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n) t a‖ ≤
          C * (S.card * T.card) * exp (v * |t| - α * l) * ‖a‖ * ‖b‖ := by
  set deg : ℕ := dim + 2 + dim + 2 with hdeg
  obtain ⟨b₀, hb₀, hbd⟩ := exists_one_add_pow_mul_exp_neg_le deg (half_pos hμ)
  have hdecay : ∀ n : ℕ, (1 + n : ℝ) ^ deg * exp (-(μ / 2 * n)) ≤ b₀ := fun n =>
    le_trans (by gcongr; exact logDampedExponent_le_self (Nat.cast_nonneg n))
      (hbd n (Nat.cast_nonneg n))
  set α := μ / 4 with hα
  have hα0 : 0 < α := by positivity
  set M : ℝ := exp (2 * α * r) * (1 + r : ℝ) ^ deg + b₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hI0 := inverseSquareSum_nonneg
  set K : ℝ := 2 * growth * 2 ^ (dim + 2) * inverseSquareSum * M with hK
  have hK0 : 0 ≤ K := by positivity
  set Cv := convConst growth (dim + 2) with hCv
  have hCv0 : 0 < Cv := convConst_pos hgr _
  refine ⟨2 / Cv, 2 * K * Cv, α, by positivity, by positivity, hα0, ?_⟩
  intro A _ X _ _ G hG1 hG2 P hP q hq hqmem N w hw S T l hST hl a b ha hb t
  subst hG1 hG2
  set rad : X ⊕ X × Fin N → ℕ := Sum.elim (fun _ => r) fun x => (x.2 : ℕ) with hrad
  set ctr : X ⊕ X × Fin N → X := Sum.elim id Prod.fst with hctr
  set h : X ⊕ X × Fin N → A := Sum.elim q fun x => w x.1 x.2 with hh
  have hsum : ∑ i, h i = (∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n := by
    simp only [hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    exact congrArg _ (sum_congr rfl fun x _ => Fin.sum_univ_eq_sum_range (fun n => w x n) N)
  rw [← hsum]
  have hmem : ∀ i, h i ∈ P (G.ball (ctr i) (rad i)) := by
    rintro (x | x)
    exacts [hqmem x, (hw x.1 x.2 x.2.2).2.1]
  have hsa : ∀ i, IsSelfAdjoint (h i) := by
    rintro (x | x)
    exacts [(hq x).isSelfAdjoint, (hw x.1 x.2 x.2.2).1]
  have hn : ∀ i, ‖h i‖ ≤ M * exp (-(2 * α * rad i)) / (1 + rad i : ℝ) ^ deg := by
    intro i
    rw [le_div_iff₀ (by positivity), hM, add_mul]
    rcases i with x | x
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      simp only [hh, hrad, Sum.elim_inl]
      rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_projection_le_one (hq x))
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      simp only [hh, hrad, Sum.elim_inr]
      calc ‖w x.1 x.2‖ * (1 + (x.2 : ℕ) : ℝ) ^ deg
          ≤ exp (-(μ * (x.2 : ℕ))) * (1 + (x.2 : ℕ) : ℝ) ^ deg := by
            gcongr
            exact (hw x.1 x.2 x.2.2).2.2
        _ = (1 + (x.2 : ℕ) : ℝ) ^ deg * exp (-(μ / 2 * (x.2 : ℕ))) *
            exp (-(2 * α * (x.2 : ℕ))) := by
          rw [mul_assoc ((1 + (x.2 : ℕ) : ℝ) ^ deg), ← exp_add, hα]
          ring_nf
        _ ≤ _ := by gcongr; exact hdecay x.2
  have hpair : ∀ x y, ∑ i ∈ univ.filter (fun i => x ∈ G.ball (ctr i) (rad i) ∧
      y ∈ G.ball (ctr i) (rad i)), M * exp (-(2 * α * rad i)) / (1 + rad i : ℝ) ^ deg ≤
      K * decayWeight G α (G.dim + 2) x y := fun x y => by
    refine le_trans (pairSum_le_decayWeight G hα0.le (G.dim + 2) (Q := 2) hM0
      (anchor := ctr) (rad := rad) (fun i => Finset.Subset.rfl) (fun x n => ?_) (fun i => le_rfl)
      x y) (le_of_eq (by simp only [hK]; push_cast; ring))
    refine le_trans (Finset.card_le_card_of_injOn Sum.isLeft
      (fun i _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_) (le_of_eq Fintype.card_bool)
    rintro (a | a) ha (b | b) hb hab <;>
      simp only [hctr, hrad, Finset.coe_filter, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr,
        id_eq, Finset.mem_univ, true_and] at ha hb <;> simp at hab
    · rw [ha.1, hb.1]
    · rw [Prod.ext (ha.1.trans hb.1.symm) (Fin.ext (ha.2.trans hb.2.symm))]
  have hH : IsSelfAdjoint (∑ i, h i) := isSelfAdjoint_sum _ fun i _ => hsa i
  have hlr := norm_commutator_evolution_le hP.commute (S := fun i => G.ball (ctr i) (rad i))
    (Φ := fun i _ => h i) (fun i _ => hmem i) (fun i _ => hsa i) (fun i => continuous_const)
    (fun i _ => hn i) (U := expPropagator (∑ i, h i)) (s := 0) (expPropagator_zero _)
    (fun q => expPropagator_mem_unitary hH q) (fun q => hasDerivAt_expPropagator _ q)
    (fun z y => decayWeight_nonneg G α (G.dim + 2) z y) hCv0
    (sum_decayWeight_mul_le G hα0.le le_rfl) hK0 hpair hST ha hb t
  rw [← heisenberg_eq_conj hH, sub_zero] at hlr
  refine hlr.trans ?_
  have hF : ∑ x ∈ S, ∑ y ∈ T, decayWeight G α (G.dim + 2) x y ≤
      S.card * T.card * exp (-(α * l)) := by
    refine (sum_le_sum (g := fun _ => ∑ _y ∈ T, exp (-(α * l))) fun x hx =>
      sum_le_sum fun y hy => ?_).trans_eq
        (by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc])
    refine (div_le_self (exp_pos _).le (one_le_pow₀ (by simp))).trans (exp_le_exp.2 ?_)
    have : (l : ℝ) ≤ G.dist x y := by exact_mod_cast hl x hx y hy
    nlinarith
  have hF0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ T, decayWeight G α (G.dim + 2) x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => decayWeight_nonneg G α _ x y
  calc 2 * ‖a‖ * ‖b‖ * ((exp (2 * K * Cv * |t|) - 1) / Cv *
        ∑ x ∈ S, ∑ y ∈ T, decayWeight G α (G.dim + 2) x y)
      ≤ 2 * ‖a‖ * ‖b‖ * (exp (2 * K * Cv * |t|) / Cv * (S.card * T.card * exp (-(α * l)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hF hF0 (by positivity)) (by positivity)
        exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hCv0.le
    _ = _ := by
        rw [sub_eq_add_neg (2 * K * Cv * |t|), exp_add]
        ring

/-- Decaying terms that leave a ball barely reach an observable deep inside it under the
evolution up to a time proportional to the depth. -/
theorem exists_norm_commutator_far_le (growth : ℝ) (hgr : 0 ≤ growth) (dim r : ℕ) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ C v α : ℝ, 0 ≤ C ∧ 0 ≤ v ∧ 0 < α ∧ ∀ {A : Type} [CStarAlgebra A] {X : Type} [Fintype X]
      [DecidableEq X] (G : SiteGeometry X), G.growth = growth → G.dim = dim →
      ∀ {P : Finset X → StarSubalgebra ℂ A}, IsLocalNet P →
      ∀ {q : X → A}, (∀ x, IsStarProjection (q x)) → (∀ x, q x ∈ P (G.ball x r)) →
      ∀ (N : ℕ) (w : X → ℕ → A),
      (∀ x, ∀ n < N, IsSelfAdjoint (w x n) ∧ w x n ∈ P (G.ball x n) ∧
        ‖w x n‖ ≤ exp (-(μ * n))) →
      ∀ f : X → ℕ → A, (∀ x, ∀ n < N, f x n ∈ P (G.ball x n) ∧ ‖f x n‖ ≤ exp (-(μ * n))) →
      ∀ (x₀ : X) (m l : ℕ), (∀ x, ∀ n < N, G.ball x n ⊆ G.ball x₀ (m + 2 * l) → f x n = 0) →
      ∀ {O : A}, O ∈ P (G.ball x₀ m) → ∀ t : ℝ,
        ‖heisenberg ((∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n) t (∑ x, ∑ n ∈ range N, f x n) * O -
          O * heisenberg ((∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n) t
            (∑ x, ∑ n ∈ range N, f x n)‖ ≤
          C * (Fintype.card X ^ 3 * N) * exp (v * |t| - α * l) * ‖O‖ := by
  obtain ⟨C, v, α, hC, hv, hα, hlr⟩ := exists_lightCone growth hgr dim r hμ
  refine ⟨C + 2, v, min α (μ / 2), by positivity, hv, by positivity, ?_⟩
  intro A _ X _ _ G hG1 hG2 P hP q hq hqmem N w hw f hf x₀ m l hfar O hO t
  set H := (∑ x, q x) + ∑ x, ∑ n ∈ range N, w x n with hH
  have hHsa : IsSelfAdjoint H := (isSelfAdjoint_sum _ fun x _ => (hq x).isSelfAdjoint).add
    (isSelfAdjoint_sum _ fun x _ => isSelfAdjoint_sum _ fun n hn => (hw x n (mem_range.1 hn)).1)
  set β := min α (μ / 2) with hβ
  set e := exp (v * |t| - β * l) with he
  have hsplit : heisenberg H t (∑ x, ∑ n ∈ range N, f x n) * O -
      O * heisenberg H t (∑ x, ∑ n ∈ range N, f x n) =
      ∑ x, ∑ n ∈ range N, (heisenberg H t (f x n) * O - O * heisenberg H t (f x n)) := by
    simp only [heisenberg, mul_sum, sum_mul, sum_sub_distrib]
  have hterm : ∀ x, ∀ n ∈ range N,
      ‖heisenberg H t (f x n) * O - O * heisenberg H t (f x n)‖ ≤
        (C + 2) * (Fintype.card X : ℝ) ^ 2 * e * ‖O‖ := by
    intro x n hn
    obtain ⟨hfP, hfn⟩ := hf x n (mem_range.1 hn)
    have hX : (1 : ℝ) ≤ Fintype.card X := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
    have hX2 : (1 : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := one_le_pow₀ hX
    by_cases hsub : G.ball x n ⊆ G.ball x₀ (m + 2 * l)
    · rw [hfar x n (mem_range.1 hn) hsub]
      simp only [heisenberg, mul_zero, zero_mul, sub_zero, norm_zero]
      positivity
    rcases le_or_gt (2 * n) l with hnl | hnl
    · obtain ⟨z, hz, hz'⟩ := not_subset.1 hsub
      rw [G.mem_ball] at hz hz'
      have hdist : ∀ z' ∈ G.ball x n, ∀ y ∈ G.ball x₀ m, l + 1 ≤ G.dist z' y := by
        intro z' hz₁ y hy
        rw [G.mem_ball] at hz₁ hy
        have h1 := G.dist_triangle x₀ z y
        have h2 := G.dist_triangle y z z'
        have h3 := G.dist_triangle z' z x
        rw [G.dist_comm y z'] at h2
        rw [G.dist_comm z' x] at h3
        omega
      have hdisj : Disjoint (G.ball x n) (G.ball x₀ m) := Finset.disjoint_left.2 fun y hy hy' => by
        have := hdist y hy y hy'
        rw [G.dist_self] at this
        omega
      refine (hlr G hG1 hG2 hP hq hqmem N w hw hdisj
        (fun z' hz' y hy => (Nat.le_succ l).trans (hdist z' hz' y hy)) hfP hO t).trans ?_
      have hf1 : ‖f x n‖ ≤ 1 := hfn.trans (exp_le_one_iff.2 (by simp; positivity))
      have he' : exp (v * |t| - α * l) ≤ e := exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_right (min_le_left α (μ / 2)) (Nat.cast_nonneg (α := ℝ) l)
        linarith)
      have hcard : ((G.ball x n).card * (G.ball x₀ m).card : ℝ) ≤ (Fintype.card X : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul (by exact_mod_cast Finset.card_le_univ _)
          (by exact_mod_cast Finset.card_le_univ _) (by positivity) (by positivity)
      calc C * ((G.ball x n).card * (G.ball x₀ m).card) * exp (v * |t| - α * l) * ‖f x n‖ * ‖O‖
          ≤ (C + 2) * (Fintype.card X : ℝ) ^ 2 * e * 1 * ‖O‖ := by
            gcongr
            linarith
        _ = _ := by ring
    · refine (norm_commutator_le _ _).trans ?_
      have h1 : ‖heisenberg H t (f x n)‖ ≤ e := by
        refine (norm_heisenberg_le hHsa t _).trans (hfn.trans (exp_le_exp.2 ?_))
        have h2 : (l : ℝ) ≤ 2 * n := by exact_mod_cast hnl.le
        have h3 := mul_le_mul_of_nonneg_right (min_le_right α (μ / 2)) (Nat.cast_nonneg (α := ℝ) l)
        have h4 := mul_nonneg hv (abs_nonneg t)
        nlinarith
      have h5 : 0 ≤ e * ‖O‖ := by positivity
      calc 2 * ‖heisenberg H t (f x n)‖ * ‖O‖ ≤ 2 * e * ‖O‖ := by gcongr
        _ = 2 * 1 * (e * ‖O‖) := by ring
        _ ≤ (C + 2) * (Fintype.card X : ℝ) ^ 2 * (e * ‖O‖) := by gcongr; linarith
        _ = _ := by ring
  rw [hsplit]
  refine (norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ (hterm x)).trans_eq ?_
  simp only [sum_const, card_range, nsmul_eq_mul, Finset.card_univ]
  ring

end FurtherTheorems.TorusSplitting
