/-
Elements with stretched exponentially good approximants in balls.
-/
import Canon.Lemmas.LatticeDynamics.FiniteRange
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rapidly approximated elements

An element of an algebra with a net of local algebras is rapidly approximated around a site when
the algebra of the ball of radius `n` has an element at a distance at most
`K exp (-c n / log (e + n) ^ 2)` from it, for every `n`.  These elements form a star algebra, the
sum of their commutators with the terms of a finite-range family is again one and is small when
all terms are far away, and their approximation beats every `exp (-n ^ η)`, `η < 1`.

* `LatticeDynamics.HasRapidApprox`: the approximation property, with its constants.
* `LatticeDynamics.exists_sum_anchor_exp_le`: sums over distant anchors.
* `LatticeDynamics.HasRapidApprox.of_commutator`: from commutators with far unitaries.
* `LatticeDynamics.HasRapidApprox.exists_sum_commutator`: commutators with a family of terms.
* `LatticeDynamics.HasRapidApprox.exists_pos_norm_apply_le`: functionals bounded by the norm of
  approximation by `exp (-n ^ η)` are small on those of small norm, uniformly.
-/

open Real Finset Filter
open scoped Topology

namespace LatticeDynamics

/-- For `η < 1` the stretched exponential falls faster than `exp (-r ^ η)`. -/
theorem tendsto_mul_logDampedExponent_sub_rpow {c η : ℝ} (hc : 0 < c) (hη₀ : 0 ≤ η) (hη : η < 1) :
    Tendsto (fun r : ℝ => c * logDampedExponent r - r ^ η) atTop atTop := by
  set δ := (1 - η) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set k := c * (δ ^ 2 / (2 : ℝ) ^ (2 * δ))
  have hk : 0 < k := by positivity
  have hlim : Tendsto (fun r : ℝ => k * r ^ ((1 - η) / 2) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_rpow_atTop (by linarith : 0 < (1 - η) / 2)).const_mul_atTop hk)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop (exp 1), hlim.eventually (eventually_ge_atTop 0)]
    with r hr hpos
  have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr
  have hr0 : 0 < r := by linarith
  have hlog : log (exp 1 + r) ^ 2 ≤ (2 : ℝ) ^ (2 * δ) * r ^ (2 * δ) / δ ^ 2 := by
    have h1 : log (exp 1 + r) ≤ (2 * r) ^ δ / δ := by
      refine (log_le_rpow_div (by positivity) hδ).trans ?_
      gcongr
      linarith
    refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_log_exp_one_add hr0.le)) h1 2).trans_eq ?_
    rw [div_pow, ← rpow_natCast, ← rpow_mul (by positivity), mul_rpow two_pos.le hr0.le]
    push_cast
    ring_nf
  have hL : k * r ^ ((1 - η) / 2) * r ^ η ≤ c * logDampedExponent r := by
    rw [mul_assoc, ← rpow_add hr0, show (1 - η) / 2 + η = 1 - 2 * δ by rw [hδdef]; ring,
      rpow_sub hr0, rpow_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [logDampedExponent,
      le_div_iff₀ (pow_pos (zero_lt_one.trans_le (one_le_log_exp_one_add hr0.le)) 2)]
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq ?_
    field_simp
  calc k * r ^ ((1 - η) / 2) - 1 ≤ (k * r ^ ((1 - η) / 2) - 1) * r ^ η :=
        le_mul_of_one_le_right hpos (one_le_rpow hr1 hη₀)
    _ ≤ c * logDampedExponent r - r ^ η := by linarith

variable {V : Type*} {G : SiteGeometry V} {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} {x₀ : V} {a b : A} {K K' c c' : ℝ}

/-- The element `a` has norm at most `K` and is within `K exp (-c n / log (e + n) ^ 2)` of the
algebra of the ball of radius `n` around `x₀`, for every `n`. -/
def HasRapidApprox (P : Finset V → StarSubalgebra ℂ A) (G : SiteGeometry V) (x₀ : V) (a : A)
    (K c : ℝ) : Prop :=
  ‖a‖ ≤ K ∧ ∀ n : ℕ, ∃ b ∈ P (G.ball x₀ n), ‖a - b‖ ≤ K * exp (-(c * logDampedExponent n))

variable (G) in
/-- A stretched exponential of the distance, summed over anchors of bounded multiplicity beyond a
radius, is a stretched exponential of the radius. -/
theorem exists_sum_anchor_exp_le [DecidableEq V] (Q : ℕ) (hc : 0 < c) :
    ∃ C, 0 < C ∧ ∀ {ι : Type*} (F : Finset ι) (anchor : ι → V),
      (∀ x, (F.filter fun i => anchor i = x).card ≤ Q) → ∀ (x₀ : V) (ρ : ℕ),
      (∀ i ∈ F, ρ ≤ G.dist x₀ (anchor i)) →
      ∑ i ∈ F, exp (-(c * logDampedExponent (G.dist x₀ (anchor i)))) ≤
        C * exp (-(c / 2 * logDampedExponent ρ)) := by
  obtain ⟨S₁, hS₁, hsum⟩ := exists_sum_exp_neg_le (d := G.dist) G.growth_nonneg G.card_le
    (half_pos hc)
  refine ⟨(Q + 1) * S₁, mul_pos (by positivity) hS₁, fun F anchor hQ x₀ ρ hρ => ?_⟩
  set g : V → ℝ := fun x => exp (-(c / 2 * logDampedExponent (G.dist x₀ x)))
  calc _ ≤ ∑ i ∈ F, exp (-(c / 2 * logDampedExponent ρ)) * g (anchor i) := by
        refine sum_le_sum fun i hi => ?_
        rw [← exp_add, exp_le_exp]
        have := mul_le_mul_of_nonneg_left (logDampedExponent_le_logDampedExponent ρ.cast_nonneg
          (show (ρ : ℝ) ≤ G.dist x₀ (anchor i) by exact_mod_cast hρ i hi)) (half_pos hc).le
        linarith
    _ = exp (-(c / 2 * logDampedExponent ρ)) *
          ∑ x ∈ F.image anchor, ((F.filter fun i => anchor i = x).card : ℝ) * g x := by
        rw [← mul_sum, ← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem anchor hi)
          fun i => g (anchor i)]
        refine congrArg _ (sum_congr rfl fun x _ => ?_)
        rw [sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), sum_const, nsmul_eq_mul]
    _ ≤ exp (-(c / 2 * logDampedExponent ρ)) * ((Q + 1) * S₁) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
          (show ((F.filter fun i => anchor i = x).card : ℝ) ≤ Q + 1 from
            (Nat.cast_le.2 (hQ x)).trans (by linarith)) (exp_pos _).le).trans ?_) (exp_pos _).le
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum x₀ _) (by positivity)
    _ = _ := mul_comm _ _

namespace HasRapidApprox

/-- The constant is nonnegative. -/
theorem nonneg (h : HasRapidApprox P G x₀ a K c) : 0 ≤ K := (norm_nonneg a).trans h.1

/-- The constant can be increased and the rate decreased. -/
theorem mono (h : HasRapidApprox P G x₀ a K c) (hK : K ≤ K') (hc : c' ≤ c) :
    HasRapidApprox P G x₀ a K' c' := by
  refine ⟨h.1.trans hK, fun n => ?_⟩
  obtain ⟨b, hb, hab⟩ := h.2 n
  exact ⟨b, hb, hab.trans (mul_le_mul hK (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hc
    (logDampedExponent_nonneg n.cast_nonneg)))) (exp_pos _).le (h.nonneg.trans hK))⟩

/-- Sums. -/
theorem add (h : HasRapidApprox P G x₀ a K c) (h' : HasRapidApprox P G x₀ b K' c) :
    HasRapidApprox P G x₀ (a + b) (K + K') c := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 h'.1), fun n => ?_⟩
  obtain ⟨a', ha', haa⟩ := h.2 n
  obtain ⟨b', hb', hbb⟩ := h'.2 n
  refine ⟨a' + b', add_mem ha' hb', ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add haa hbb)

/-- Scalar multiples. -/
theorem smul (h : HasRapidApprox P G x₀ a K c) (z : ℂ) :
    HasRapidApprox P G x₀ (z • a) (‖z‖ * K) c := by
  refine ⟨(norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)), fun n => ?_⟩
  obtain ⟨b, hb, hab⟩ := h.2 n
  refine ⟨z • b, SMulMemClass.smul_mem z hb, ?_⟩
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hab (norm_nonneg _)

/-- Differences. -/
theorem sub (h : HasRapidApprox P G x₀ a K c) (h' : HasRapidApprox P G x₀ b K' c) :
    HasRapidApprox P G x₀ (a - b) (K + K') c := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

/-- Products. -/
theorem mul (h : HasRapidApprox P G x₀ a K c) (h' : HasRapidApprox P G x₀ b K' c) (hc : 0 ≤ c) :
    HasRapidApprox P G x₀ (a * b) (3 * (K * K')) c := by
  have hK := h.nonneg
  have hK' := h'.nonneg
  refine ⟨(norm_mul_le _ _).trans ((mul_le_mul h.1 h'.1 (norm_nonneg _) hK).trans ?_), fun n => ?_⟩
  · nlinarith [mul_nonneg hK hK']
  obtain ⟨a', ha', haa⟩ := h.2 n
  obtain ⟨b', hb', hbb⟩ := h'.2 n
  refine ⟨a' * b', mul_mem ha' hb', ?_⟩
  set e := exp (-(c * logDampedExponent n))
  have he : e ≤ 1 := exp_le_one_iff.2
    (neg_nonpos.2 (mul_nonneg hc (logDampedExponent_nonneg n.cast_nonneg)))
  have he0 : 0 < e := exp_pos _
  have ha'n : ‖a'‖ ≤ 2 * K := by
    calc ‖a'‖ ≤ ‖a‖ + ‖a - a'‖ := norm_le_norm_add_norm_sub a a'
      _ ≤ K + K * 1 := add_le_add h.1 (haa.trans (mul_le_mul_of_nonneg_left he hK))
      _ = 2 * K := by ring
  calc ‖a * b - a' * b'‖ = ‖(a - a') * b + a' * (b - b')‖ := by congr 1; noncomm_ring
    _ ≤ K * e * K' + 2 * K * (K' * e) := (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul haa h'.1 (norm_nonneg _) (by positivity)))
        ((norm_mul_le _ _).trans (mul_le_mul ha'n hbb (norm_nonneg _) (by positivity))))
    _ = 3 * (K * K') * e := by ring

/-- An element approximated by rapidly approximated elements with common constants. -/
theorem of_tendsto {f : ℕ → A} (hf : Tendsto f atTop (𝓝 a))
    (h : ∀ᶠ m in atTop, HasRapidApprox P G x₀ (f m) K c) :
    HasRapidApprox P G x₀ a (K + 1) c := by
  refine ⟨(le_of_tendsto hf.norm (h.mono fun m hm => hm.1)).trans (by linarith), fun n => ?_⟩
  obtain ⟨m, hm, hmd⟩ := (h.and ((tendsto_iff_norm_sub_tendsto_zero.1 hf).eventually
    (eventually_le_nhds (exp_pos (-(c * logDampedExponent n)))))).exists
  obtain ⟨b, hb, hfb⟩ := hm.2 n
  refine ⟨b, hb, (norm_sub_le_norm_sub_add_norm_sub a (f m) b).trans ?_⟩
  rw [norm_sub_rev] at hmd
  linarith

/-- A commutator with an element outside a ball is bounded by the approximation in it. -/
theorem norm_commutator_le_of_disjoint [DecidableEq V] (hP : IsLocalNet P)
    (h : HasRapidApprox P G x₀ a K c) {S : Finset V} {u : A} (hu : u ∈ P S) {n : ℕ}
    (hS : Disjoint S (G.ball x₀ n)) :
    ‖u * a - a * u‖ ≤ 2 * ‖u‖ * (K * exp (-(c * logDampedExponent n))) := by
  obtain ⟨b, hb, hab⟩ := h.2 n
  rw [show u * a - a * u = u * (a - b) - (a - b) * u by
    rw [mul_sub, sub_mul, (hP.commute hS u hu b hb).eq]; abel]
  exact (norm_commutator_le _ _).trans (by gcongr)

section

variable [DecidableEq V]

/-- An element of the algebra of a finite set is rapidly approximated at every rate. -/
theorem of_mem (hP : IsLocalNet P) {S : Finset V} (ha : a ∈ P S) {R₀ : ℕ}
    (hS : S ⊆ G.ball x₀ R₀) (hc : 0 ≤ c) :
    HasRapidApprox P G x₀ a (‖a‖ * exp (c * logDampedExponent R₀)) c := by
  refine ⟨le_mul_of_one_le_right (norm_nonneg _)
    (one_le_exp (mul_nonneg hc (logDampedExponent_nonneg R₀.cast_nonneg))), fun n => ?_⟩
  rcases le_or_gt R₀ n with hn | hn
  · exact ⟨a, hP.mono (hS.trans (G.ball_mono x₀ hn)) ha, by rw [sub_self, norm_zero]; positivity⟩
  · refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero, mul_assoc, ← exp_add]
    refine le_mul_of_one_le_right (norm_nonneg _) (one_le_exp ?_)
    have := mul_le_mul_of_nonneg_left
      (logDampedExponent_le_logDampedExponent n.cast_nonneg
        (show (n : ℝ) ≤ R₀ by exact_mod_cast hn.le)) hc
    linarith

/-- An element that almost commutes with the unitaries outside the balls is rapidly
approximated. -/
theorem of_commutator (hP : IsLocalNet P) {Λ : Finset V} (ha : a ∈ P Λ) (hK : ‖a‖ ≤ K)
    (h : ∀ n, ∀ u ∈ unitary A, u ∈ P (Λ \ G.ball x₀ n) →
      ‖a * u - u * a‖ ≤ K * exp (-(c * logDampedExponent n))) :
    HasRapidApprox P G x₀ a K c := by
  refine ⟨hK, fun n => ⟨hP.expect (Λ \ G.ball x₀ n) a, hP.mono ?_ (hP.expect_mem ha), ?_⟩⟩
  · rw [sdiff_sdiff_right_self]
    exact inter_subset_right
  · rw [norm_sub_rev]
    exact hP.norm_expect_sub_le (h n)

variable (G) in
/-- **Commutators with the terms of a finite-range family.** Their sum is rapidly approximated
and is small when all the terms are far from the site. -/
theorem exists_sum_commutator (R Q : ℕ) (hc : 0 < c) :
    ∃ C c', 0 < C ∧ 0 < c' ∧ ∀ {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A},
      IsLocalNet P → ∀ {ι : Type*} (F : Finset ι) (S : ι → Finset V) (anchor : ι → V) (h : ι → A)
      (M : ℝ) (x₀ : V) (a : A) (K : ℝ),
      (∀ i ∈ F, S i ⊆ G.ball (anchor i) R) → (∀ x, (F.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i ∈ F, h i ∈ P (S i)) → (∀ i ∈ F, ‖h i‖ ≤ M) → 0 ≤ M → HasRapidApprox P G x₀ a K c →
      HasRapidApprox P G x₀ (∑ i ∈ F, (h i * a - a * h i)) (C * M * K) c' ∧
        ∀ ρ : ℕ, (∀ i ∈ F, ρ ≤ G.dist x₀ (anchor i)) →
          ‖∑ i ∈ F, (h i * a - a * h i)‖ ≤ C * M * K * exp (-(c' * logDampedExponent ρ)) := by
  obtain ⟨S₁, hS₁, hsum⟩ := exists_sum_anchor_exp_le G Q hc
  obtain ⟨A₁, hA₁, hpow⟩ := exists_one_add_pow_mul_exp_neg_le G.dim (half_pos hc)
  set E := exp (c * logDampedExponent (R + 1 : ℕ))
  have hg := G.growth_nonneg
  set C := 2 * (E * S₁ * E + Q * G.growth * A₁) + 1
  refine ⟨C, c / 2, by positivity, half_pos hc, ?_⟩
  intro A _ P hP ι F S anchor h M x₀ a K hS hQ hmem hM hM0 ha
  have hK := ha.nonneg
  have hE : 1 ≤ E :=
    one_le_exp (mul_nonneg hc.le (logDampedExponent_nonneg (Nat.cast_nonneg _)))
  have hterm : ∀ i ∈ F, ‖h i * a - a * h i‖ ≤
      2 * M * K * E * exp (-(c * logDampedExponent (G.dist x₀ (anchor i)))) := by
    intro i hi
    set d := G.dist x₀ (anchor i)
    rcases le_or_gt d R with hd | hd
    · calc ‖h i * a - a * h i‖ ≤ 2 * M * K * 1 := by
            rw [mul_one]
            exact (norm_commutator_le _ _).trans (by gcongr <;> [exact hM i hi; exact ha.1])
        _ ≤ 2 * M * K * (E * exp (-(c * logDampedExponent d))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← exp_add]
            refine one_le_exp ?_
            have := mul_le_mul_of_nonneg_left (logDampedExponent_le_logDampedExponent
              d.cast_nonneg (show (d : ℝ) ≤ (R + 1 : ℕ) by exact_mod_cast hd.trans R.le_succ)) hc.le
            linarith
        _ = _ := by ring
    · have hdis : Disjoint (S i) (G.ball x₀ (d - (R + 1))) := disjoint_left.2 fun z hz hz' => by
        have h1 := (G.mem_ball _ _ _).1 (hS i hi hz)
        have h2 := (G.mem_ball _ _ _).1 hz'
        have h3 := G.dist_triangle x₀ (anchor i) z
        have h4 := G.dist_comm z (anchor i)
        omega
      refine (ha.norm_commutator_le_of_disjoint hP (hmem i hi) hdis).trans ?_
      calc 2 * ‖h i‖ * (K * exp (-(c * logDampedExponent (d - (R + 1) : ℕ))))
          ≤ 2 * M * (K * (E * exp (-(c * logDampedExponent d)))) := by
            gcongr
            · exact hM i hi
            · rw [← exp_add, exp_le_exp]
              have h1 := logDampedExponent_add_le (Nat.cast_nonneg (α := ℝ) (d - (R + 1)))
                (Nat.cast_nonneg (α := ℝ) (R + 1))
              rw [← Nat.cast_add, Nat.sub_add_cancel hd] at h1
              nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
        _ = _ := by ring
  have hfar : ∀ ρ : ℕ, ∀ F' ⊆ F, (∀ i ∈ F', ρ ≤ G.dist x₀ (anchor i)) →
      ∑ i ∈ F', ‖h i * a - a * h i‖ ≤
        2 * M * K * (E * S₁) * exp (-(c / 2 * logDampedExponent ρ)) := by
    intro ρ F' hF' hρ
    calc ∑ i ∈ F', ‖h i * a - a * h i‖
        ≤ 2 * M * K * E * ∑ i ∈ F', exp (-(c * logDampedExponent (G.dist x₀ (anchor i)))) := by
          rw [mul_sum]
          exact sum_le_sum fun i hi => hterm i (hF' hi)
      _ ≤ 2 * M * K * E * (S₁ * exp (-(c / 2 * logDampedExponent ρ))) :=
          mul_le_mul_of_nonneg_left (hsum F' anchor
            (fun x => (card_le_card (filter_subset_filter _ hF')).trans (hQ x)) x₀ ρ hρ)
            (by positivity)
      _ = _ := by ring
  have hC₁ : 2 * M * K * (E * S₁) ≤ C * M * K := by
    have h1 : E * S₁ ≤ E * S₁ * E := le_mul_of_one_le_right (by positivity) hE
    have h2 : 0 ≤ (Q : ℝ) * G.growth * A₁ := by positivity
    calc 2 * M * K * (E * S₁) = 2 * (E * S₁) * M * K := by ring
      _ ≤ C * M * K := by gcongr; linarith
  refine ⟨⟨?_, fun n => ?_⟩, fun ρ hρ => ?_⟩
  · have h0 := hfar 0 F subset_rfl fun i _ => Nat.zero_le _
    rw [Nat.cast_zero, show logDampedExponent 0 = 0 by simp [logDampedExponent], mul_zero,
      neg_zero, exp_zero, mul_one] at h0
    exact (norm_sum_le _ _).trans (h0.trans hC₁)
  · obtain ⟨b, hb, hab⟩ := ha.2 n
    set F₁ := F.filter fun i => G.dist x₀ (anchor i) + R ≤ n
    refine ⟨∑ i ∈ F₁, (h i * b - b * h i), sum_mem fun i hi => ?_, ?_⟩
    · obtain ⟨hiF, hin⟩ := mem_filter.1 hi
      have hi' : h i ∈ P (G.ball x₀ n) := hP.mono (fun z hz => (G.mem_ball _ _ _).2 (by
        have h1 := (G.mem_ball _ _ _).1 (hS i hiF hz)
        have h2 := G.dist_triangle x₀ z (anchor i)
        omega)) (hmem i hiF)
      exact sub_mem (mul_mem hi' hb) (mul_mem hb hi')
    set e := exp (-(c / 2 * logDampedExponent n))
    rw [← sum_filter_add_sum_filter_not F fun i => G.dist x₀ (anchor i) + R ≤ n,
      add_sub_right_comm, ← sum_sub_distrib]
    refine (norm_add_le _ _).trans ?_
    have hnear : ∑ i ∈ F₁, ‖h i * a - a * h i - (h i * b - b * h i)‖ ≤
        2 * M * K * (Q * G.growth * A₁) * e := by
      calc _ ≤ ∑ i ∈ F₁, 2 * M * (K * exp (-(c * logDampedExponent n))) := by
            refine sum_le_sum fun i hi => ?_
            rw [show h i * a - a * h i - (h i * b - b * h i) = h i * (a - b) - (a - b) * h i by
              noncomm_ring]
            exact (norm_commutator_le _ _).trans
              (by gcongr; exact hM i (mem_filter.1 hi).1)
        _ ≤ Q * (G.growth * (1 + n : ℝ) ^ G.dim) *
              (2 * M * (K * exp (-(c * logDampedExponent n)))) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (F₁.card : ℝ) ≤ ((Q * (F₁.image anchor).card : ℕ) : ℝ) := Nat.cast_le.2
                  (card_le_mul_card_image F₁ Q fun x _ =>
                    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hQ x))
              _ ≤ Q * (G.growth * (1 + n : ℝ) ^ G.dim) := by
                rw [Nat.cast_mul]
                refine mul_le_mul_of_nonneg_left (G.card_le x₀ n _ fun z hz => ?_)
                  (Nat.cast_nonneg _)
                obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
                exact le_of_add_le_left (mem_filter.1 hi).2
        _ = 2 * M * K * (Q * G.growth *
              ((1 + n : ℝ) ^ G.dim * exp (-(c / 2 * logDampedExponent n)))) * e := by
            simp only [e]
            rw [mul_assoc (2 * M * K), mul_assoc (Q * G.growth : ℝ),
              mul_assoc ((1 + n : ℝ) ^ G.dim), ← exp_add]
            ring_nf
        _ ≤ _ := by gcongr; exact hpow n n.cast_nonneg
    have hrest := hfar (n - R) (F.filter fun i => ¬ G.dist x₀ (anchor i) + R ≤ n)
      (filter_subset _ _) fun i hi => by have := (mem_filter.1 hi).2; omega
    have hshift : exp (-(c / 2 * logDampedExponent (n - R : ℕ))) ≤ E * e := by
      simp only [E, e]
      rw [← exp_add, exp_le_exp]
      have h1 := logDampedExponent_le_logDampedExponent n.cast_nonneg
        (show (n : ℝ) ≤ (n - R : ℕ) + (R + 1 : ℕ) by
          exact_mod_cast (show n ≤ n - R + (R + 1) by omega))
      have h2 := logDampedExponent_add_le (Nat.cast_nonneg (α := ℝ) (n - R))
        (Nat.cast_nonneg (α := ℝ) (R + 1))
      nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hc.le,
        logDampedExponent_nonneg (Nat.cast_nonneg (α := ℝ) (R + 1))]
    calc _ ≤ 2 * M * K * (Q * G.growth * A₁) * e + 2 * M * K * (E * S₁) * (E * e) :=
          add_le_add ((norm_sum_le _ _).trans hnear) ((norm_sum_le _ _).trans
            (hrest.trans (mul_le_mul_of_nonneg_left hshift (by positivity))))
      _ = 2 * (E * S₁ * E + Q * G.growth * A₁) * M * K * e := by ring
      _ ≤ _ := by gcongr; linarith
  · exact (norm_sum_le _ _).trans ((hfar ρ F subset_rfl hρ).trans
      (mul_le_mul_of_nonneg_right hC₁ (exp_pos _).le))

end

/-- Stretched exponentials are eventually below every multiple of `exp (-n ^ η)`, `η < 1`. -/
theorem eventually_mul_exp_le {η ε : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) (K : ℝ) (hc : 0 < c)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |K| * exp (-(c * logDampedExponent n)) ≤ ε * exp (-((n : ℝ) ^ η)) := by
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_mul_logDampedExponent_sub_rpow hc
    hη₀ hη).comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul |K|
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds hε)] with n hn
  calc |K| * exp (-(c * logDampedExponent n))
      = |K| * exp (-(c * logDampedExponent n - (n : ℝ) ^ η)) * exp (-((n : ℝ) ^ η)) := by
        rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (exp_pos _).le

/-- A rapidly approximated element is approximated to order `exp (-n ^ η)`. -/
theorem exists_approx_rpow (h : HasRapidApprox P G x₀ a K c) (hc : 0 < c) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < 1) :
    ∃ K', ∀ n : ℕ, ∃ b ∈ P (G.ball x₀ n), ‖a - b‖ ≤ K' * exp (-((n : ℝ) ^ η)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_mul_exp_le hη₀ hη K hc one_pos)
  refine ⟨1 + ‖a‖ * exp ((N₀ : ℝ) ^ η), fun n => ?_⟩
  rcases le_or_gt N₀ n with hn | hn
  · obtain ⟨b, hb, hab⟩ := h.2 n
    refine ⟨b, hb, hab.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (exp_pos _).le).trans
      ((hN₀ n hn).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) (exp_pos _).le)))⟩
    positivity
  · refine ⟨0, zero_mem _, ?_⟩
    rw [sub_zero, add_mul, one_mul, mul_assoc, ← exp_add]
    refine le_add_of_nonneg_of_le (exp_pos _).le (le_mul_of_one_le_right (norm_nonneg a)
      (one_le_exp ?_))
    have := rpow_le_rpow n.cast_nonneg (show (n : ℝ) ≤ N₀ by exact_mod_cast hn.le) hη₀
    linarith

/-- **Continuity of functionals.** A functional bounded by the norm plus the approximation by
`exp (-n ^ η)` is uniformly small on rapidly approximated elements of small norm. -/
theorem exists_pos_norm_apply_le {ℓ : A → ℂ} {η Cℓ : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1)
    (hℓ : ∀ (a : A) (K : ℝ),
      (∀ n : ℕ, ∃ b ∈ P (G.ball x₀ n), ‖a - b‖ ≤ K * exp (-((n : ℝ) ^ η))) →
      ‖ℓ a‖ ≤ Cℓ * (‖a‖ + K))
    (K : ℝ) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ a, HasRapidApprox P G x₀ a K c → ‖a‖ ≤ δ → ‖ℓ a‖ ≤ ε := by
  set ε' := ε / (2 * (|Cℓ| + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  have hev := eventually_mul_exp_le hη₀ hη K hc hε'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨ε' * exp (-((N₀ : ℝ) ^ η)), by positivity, fun a ha hnorm => ?_⟩
  have hδ : ε' * exp (-((N₀ : ℝ) ^ η)) ≤ ε' := mul_le_of_le_one_right hε'.le
    (exp_le_one_iff.2 (neg_nonpos.2 (rpow_nonneg N₀.cast_nonneg η)))
  refine (hℓ a ε' fun n => ?_).trans ?_
  · rcases le_or_gt N₀ n with hn | hn
    · obtain ⟨b, hb, hab⟩ := ha.2 n
      exact ⟨b, hb, hab.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (exp_pos _).le).trans
        (hN₀ n hn))⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero]
      refine hnorm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hε'.le)
      exact rpow_le_rpow n.cast_nonneg (by exact_mod_cast hn.le) hη₀
  · calc Cℓ * (‖a‖ + ε') ≤ |Cℓ| * (ε' + ε') :=
          mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
      _ ≤ (|Cℓ| + 1) * (ε' + ε') := by gcongr; linarith
      _ = ε := by rw [hε'def]; field_simp; ring

end HasRapidApprox

end LatticeDynamics
