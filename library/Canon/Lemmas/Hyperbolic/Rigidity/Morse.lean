/-
Quasi-geodesic sequences stay near the line through their ends.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Lines

/-!
# The Morse lemma in hyperbolic space

A finite sequence with bounded steps whose distances grow at least linearly in the index stays
within a bounded distance of the line through its two ends, with a bound that does not depend on
the length of the sequence.

* `Hyperbolic.HalfSpaceModel.exists_axisCosh_le_of_quasiGeodesic`: the ends are on the axis.
* `Hyperbolic.HalfSpaceModel.exists_near_line_of_quasiGeodesic`: any ends.
* `Hyperbolic.HalfSpaceModel.ends_of_coarse_line`: the two ends of a coarse line in `ℝ` differ.
-/

open Real Filter

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

theorem sq_div_two_le_cosh_sub_one (x : ℝ) : x ^ 2 / 2 ≤ cosh x - 1 := by
  have key : ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 ≤ cosh y - 1 := by
    intro y hy
    have h1 : y / 2 ≤ sinh (y / 2) := self_le_sinh_iff.2 (by linarith)
    have h2 : cosh y = cosh (y / 2) ^ 2 + sinh (y / 2) ^ 2 := by
      rw [← cosh_two_mul]
      ring_nf
    rw [h2, cosh_sq']
    nlinarith
  rw [← sq_abs, ← cosh_abs x]
  exact key _ (abs_nonneg x)

/-- A step of length at most `S` moves the foot on the axis by at most `√(2 (cosh S - 1))`,
divided by the hyperbolic cosine of the distance to the axis. -/
theorem abs_logNorm_sub_le {p q : HalfSpaceModel n} {S a : ℝ} (hd : dist p q ≤ S) (ha : 0 < a)
    (hp : a ≤ axisCosh p) (hq : a ≤ axisCosh q) :
    |logNorm p - logNorm q| ≤ √(2 * (cosh S - 1)) / a := by
  have h1 := cosh_logNorm_sub_le p q
  have h2 : cosh (dist p q) ≤ cosh S := by
    rw [cosh_le_cosh, abs_of_nonneg dist_nonneg]
    exact hd.trans (le_abs_self S)
  have hx := sq_div_two_le_cosh_sub_one (logNorm p - logNorm q)
  have hpq : a * a ≤ axisCosh p * axisCosh q := mul_le_mul hp hq ha.le (axisCosh_pos p).le
  have h0 : 0 ≤ cosh (logNorm p - logNorm q) - 1 := by linarith [one_le_cosh (logNorm p - logNorm q)]
  rw [le_div_iff₀ ha]
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hpq h0, mul_le_mul_of_nonneg_left hx (mul_self_nonneg a)]

theorem dist_le_of_steps {q : ℤ → HalfSpaceModel n} {S : ℝ} {a : ℤ} (N : ℕ)
    (h : ∀ i, a ≤ i → i < a + N → dist (q i) (q (i + 1)) ≤ S) :
    dist (q a) (q (a + N)) ≤ N * S := by
  induction N with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun i hi hi' => h i hi (by push_cast; omega)
    have h2 := h (a + j) (by omega) (by push_cast; omega)
    have h3 := dist_triangle (q a) (q (a + j)) (q (a + j + 1))
    push_cast
    rw [← add_assoc]
    linarith

theorem abs_sub_le_of_steps {x : ℤ → ℝ} {ε : ℝ} {a : ℤ} (N : ℕ)
    (h : ∀ i, a ≤ i → i < a + N → |x i - x (i + 1)| ≤ ε) :
    |x a - x (a + N)| ≤ N * ε := by
  induction N with
  | zero => simp
  | succ j ih =>
    have h1 := ih fun i hi hi' => h i hi (by push_cast; omega)
    have h2 := h (a + j) (by omega) (by push_cast; omega)
    have h3 := abs_sub_le (x a) (x (a + j)) (x (a + j + 1))
    push_cast
    rw [← add_assoc]
    linarith

/-- The Morse lemma, for a sequence whose ends are on the axis. -/
theorem exists_axisCosh_le_of_quasiGeodesic (S L C : ℝ) (hL : 0 < L) :
    ∃ D, 1 ≤ D ∧ ∀ (q : ℤ → HalfSpaceModel n) (a b : ℤ),
      (∀ i, a ≤ i → i < b → dist (q i) (q (i + 1)) ≤ S) →
      (∀ i j, a ≤ i → i ≤ j → j ≤ b → ((j - i : ℤ) : ℝ) / L - C ≤ dist (q i) (q j)) →
      axisCosh (q a) ≤ 1 → axisCosh (q b) ≤ 1 →
      ∀ k, a ≤ k → k ≤ b → axisCosh (q k) ≤ D := by
  set E := √(2 * (cosh S - 1)) with hE
  have hE0 : 0 ≤ E := sqrt_nonneg _
  set A := 2 * L * E + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  set N₀ := 2 * L * (|C| + 2 * A + 2 * E) with hN₀
  refine ⟨max (cosh A) (cosh (A + N₀ * |S|)), (one_le_cosh A).trans (le_max_left _ _),
    fun q a b hstep hlow ha hb k hak hkb => ?_⟩
  by_cases hk : axisCosh (q k) ≤ cosh A
  · exact hk.trans (le_max_left _ _)
  classical
  -- the last index before `k` and the first after it near the axis
  obtain ⟨a', ⟨⟨haa', ha'k⟩, ha'⟩, hamax⟩ := Int.exists_greatest_of_bdd
    (P := fun i => (a ≤ i ∧ i ≤ k) ∧ axisCosh (q i) ≤ cosh A) ⟨k, fun _ hi => hi.1.2⟩
    ⟨a, ⟨le_rfl, hak⟩, ha.trans (one_le_cosh A)⟩
  obtain ⟨b', ⟨⟨hkb', hb'b⟩, hb'⟩, hbmin⟩ := Int.exists_least_of_bdd
    (P := fun i => (k ≤ i ∧ i ≤ b) ∧ axisCosh (q i) ≤ cosh A) ⟨k, fun _ hi => hi.1.1⟩
    ⟨b, ⟨hkb, le_rfl⟩, hb.trans (one_le_cosh A)⟩
  have hak' : a' < k := lt_of_le_of_ne ha'k fun h => hk (h ▸ ha')
  have hkb'' : k < b' := lt_of_le_of_ne hkb' fun h => hk (h ▸ hb')
  have hfar : ∀ i, a' < i → i < b' → cosh A ≤ axisCosh (q i) := by
    intro i hi hi'
    by_contra hc
    rcases le_total i k with hik | hki
    · exact absurd (hamax i ⟨⟨by omega, hik⟩, (not_le.1 hc).le⟩) (by omega)
    · exact absurd (hbmin i ⟨⟨hki, by omega⟩, (not_le.1 hc).le⟩) (by omega)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, b' = a' + 1 + M + 1 := ⟨(b' - a' - 2).toNat, by omega⟩
  set ε := E / cosh A with hε
  have hεL : ε ≤ 1 / (2 * L) := by
    rw [hε, div_le_div_iff₀ (cosh_pos A) (by positivity)]
    have := sq_div_two_le_cosh_sub_one A
    nlinarith [sq_nonneg (A - 1)]
  have hmid : |logNorm (q (a' + 1)) - logNorm (q (a' + 1 + M))| ≤ M * ε :=
    abs_sub_le_of_steps (x := fun i => logNorm (q i)) M fun i hi hi' =>
      abs_logNorm_sub_le (hstep i (by omega) (by omega)) (cosh_pos A) (hfar i (by omega) (by omega))
        (hfar (i + 1) (by omega) (by omega))
  have hone : ∀ i, a ≤ i → i < b → |logNorm (q i) - logNorm (q (i + 1))| ≤ E := fun i hi hi' =>
    (abs_logNorm_sub_le (hstep i hi hi') one_pos (one_le_axisCosh _)
      (one_le_axisCosh _)).trans_eq (div_one _)
  have h1 := hone a' haa' (by omega)
  have h2 := hone (a' + 1 + M) (by omega) (by omega)
  rw [← hM] at h2
  have hfeet : |logNorm (q a') - logNorm (q b')| ≤ M * ε + 2 * E := by
    have h3 := abs_sub_le (logNorm (q a')) (logNorm (q (a' + 1))) (logNorm (q b'))
    have h4 := abs_sub_le (logNorm (q (a' + 1))) (logNorm (q (a' + 1 + M))) (logNorm (q b'))
    linarith
  have hup := dist_le_logNorm_add hA0 ha' hb'
  have hlo := hlow a' b' haa' (by omega) hb'b
  have hlen : ((b' - a' : ℤ) : ℝ) = (M : ℝ) + 2 := by
    rw [show b' - a' = (M : ℤ) + 2 by omega]
    push_cast
    rfl
  rw [hlen] at hlo
  have hMε : (M : ℝ) * ε ≤ ((M : ℝ) + 2) / (2 * L) := by
    refine (mul_le_mul_of_nonneg_left hεL (Nat.cast_nonneg _)).trans ?_
    rw [mul_one_div]
    gcongr
    linarith
  have hbound : (M : ℝ) + 2 ≤ N₀ := by
    have : ((M : ℝ) + 2) / (2 * L) ≤ |C| + 2 * A + 2 * E := by
      have e : ((M : ℝ) + 2) / L = 2 * (((M : ℝ) + 2) / (2 * L)) := by field_simp
      have := le_abs_self C
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [hN₀]
    linarith
  -- the point `q k` is within `(k - a') S` of `q a'`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, k = a' + J := ⟨(k - a').toNat, by omega⟩
  have hd : dist (q a') (q k) ≤ J * S := by
    rw [hJ]
    exact dist_le_of_steps J fun i hi hi' => hstep i (by omega) (by omega)
  have hJN : (J : ℝ) ≤ N₀ := by
    have : (J : ℤ) ≤ (M : ℤ) + 2 := by omega
    have h : (J : ℝ) ≤ (M : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hfoot := dist_foot_le hA0 ha'
  have hdk : dist (q k) (axisExp n (logNorm (q a'))) ≤ A + N₀ * |S| := by
    have h3 := dist_triangle (q k) (q a') (axisExp n (logNorm (q a')))
    have h4 : (J : ℝ) * S ≤ N₀ * |S| :=
      (mul_le_mul_of_nonneg_left (le_abs_self S) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hJN (abs_nonneg S))
    rw [dist_comm (q k) (q a')] at h3
    linarith
  refine ((axisCosh_le_cosh_dist (q k) (logNorm (q a'))).trans ?_).trans (le_max_right _ _)
  rw [cosh_le_cosh, abs_of_nonneg dist_nonneg]
  exact hdk.trans (le_abs_self _)

/-- Within `D` of a vertical line or of a half-circle, in Euclidean terms. -/
def NearLine (D : ℝ) (Q : Set (HalfSpaceModel n)) : Prop :=
  (∃ u : EuclideanSpace ℝ (Fin n), ∀ p ∈ Q, rad u p ≤ D * p.height) ∨
    ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ v ∧ ∀ p ∈ Q, rad u p * rad v p ≤ D * (p.height * ‖u - v‖)

/-- The Morse lemma: a quasi-geodesic sequence stays near the line through its ends. -/
theorem exists_near_line_of_quasiGeodesic (S L C : ℝ) (hL : 0 < L) :
    ∃ D, 1 ≤ D ∧ ∀ (q : ℤ → HalfSpaceModel n) (a b : ℤ),
      (∀ i, a ≤ i → i < b → dist (q i) (q (i + 1)) ≤ S) →
      (∀ i j, a ≤ i → i ≤ j → j ≤ b → ((j - i : ℤ) : ℝ) / L - C ≤ dist (q i) (q j)) →
      NearLine D (q '' Set.Icc a b) := by
  obtain ⟨D, hD1, hD⟩ := exists_axisCosh_le_of_quasiGeodesic (n := n) S L C hL
  refine ⟨D, hD1, fun q a b hstep hlow => ?_⟩
  by_cases h : horiz (q a) = horiz (q b)
  · refine Or.inl ⟨horiz (q a), ?_⟩
    rintro p ⟨k, ⟨hk, hk'⟩, rfl⟩
    set g := horizTranslation (-horiz (q a)) with hg
    have hone : ∀ i, horiz (q i) = horiz (q a) → axisCosh (g (q i)) ≤ 1 := fun i hi => by
      rw [hg, axisCosh_horizTranslation, div_le_one (height_pos' _)]
      refine le_of_pow_le_pow_left₀ two_ne_zero (height_pos' _).le ?_
      rw [rad_sq, hi]
      simp
    have := hD (fun i => g (q i)) a b
      (fun i hi hi' => by rw [IsometryEquiv.dist_eq]; exact hstep i hi hi')
      (fun i j hi hij hj => by rw [IsometryEquiv.dist_eq]; exact hlow i j hi hij hj)
      (hone a rfl) (hone b h.symm) k hk hk'
    rwa [hg, axisCosh_horizTranslation, div_le_iff₀ (height_pos' _)] at this
  · obtain ⟨u, v, huv, hu, hv⟩ := exists_halfCircle_through h
    refine Or.inr ⟨u, v, huv, ?_⟩
    rintro p ⟨k, ⟨hk, hk'⟩, rfl⟩
    set g := halfCircleToAxis u v with hg
    have huv' : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
    have hone : ∀ i, rad u (q i) * rad v (q i) = (q i).height * ‖u - v‖ →
        axisCosh (g (q i)) ≤ 1 := fun i hi => by
      rw [hg, axisCosh_halfCircleToAxis huv, hi,
        div_self (mul_pos (height_pos' _) huv').ne']
    have := hD (fun i => g (q i)) a b
      (fun i hi hi' => by rw [IsometryEquiv.dist_eq]; exact hstep i hi hi')
      (fun i j hi hij hj => by rw [IsometryEquiv.dist_eq]; exact hlow i j hi hij hj)
      (hone a hu) (hone b hv) k hk hk'
    rwa [hg, axisCosh_halfCircleToAxis huv, div_le_iff₀ (mul_pos (height_pos' _) huv')] at this

/-- A map of `ℤ` to `ℝ` with bounded steps that separates far indices goes to opposite infinities
at the two ends. -/
theorem ends_of_coarse_line {x : ℤ → ℝ} {S L C : ℝ} (hL : 0 < L)
    (hstep : ∀ i, |x i - x (i + 1)| ≤ S)
    (hsep : ∀ i j, i ≤ j → ((j - i : ℤ) : ℝ) / L - C ≤ |x i - x j|) :
    (Tendsto x atTop atTop ∧ Tendsto x atBot atBot) ∨
      (Tendsto x atTop atBot ∧ Tendsto x atBot atTop) := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hstep 0)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, L * (2 * S + C + |x 0| + 1) < N := exists_nat_gt _
  -- beyond `N` the absolute value exceeds one step, so the sign is constant
  have hbig : ∀ i : ℤ, (N : ℤ) ≤ |i| → S < |x i| := by
    intro i hi
    have h : ((|i| : ℤ) : ℝ) / L - C ≤ |x i - x 0| := by
      rcases le_total 0 i with h0 | h0
      · have := hsep 0 i h0
        rw [abs_of_nonneg h0, abs_sub_comm]
        simpa using this
      · have := hsep i 0 h0
        rw [abs_of_nonpos h0]
        simpa using this
    have hi' : (N : ℝ) ≤ ((|i| : ℤ) : ℝ) := by exact_mod_cast hi
    have : 2 * S + C + |x 0| + 1 < ((|i| : ℤ) : ℝ) / L := by
      rw [lt_div_iff₀ hL]
      linarith
    have := abs_sub (x i) (x 0)
    linarith
  have hsame : ∀ i j : ℤ, |x i - x j| ≤ S → S < |x i| → S < |x j| → (0 < x i ↔ 0 < x j) := by
    intro i j h hi hj
    rw [abs_le] at h
    constructor <;> intro hp <;>
      rcases lt_abs.1 hi with hi | hi <;> rcases lt_abs.1 hj with hj | hj <;> linarith
  have hpos : ∀ j : ℕ, (0 < x (N + j)) ↔ 0 < x N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      push_cast
      refine hsame _ _ ?_ (hbig _ (by rw [abs_of_nonneg] <;> omega))
        (hbig _ (by rw [abs_of_nonneg] <;> omega))
      rw [abs_sub_comm, ← add_assoc]
      exact hstep _
  have hneg : ∀ j : ℕ, (0 < x (-N - j)) ↔ 0 < x (-N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      push_cast
      refine hsame _ _ ?_ (hbig _ (by rw [abs_of_nonpos] <;> omega))
        (hbig _ (by rw [abs_of_nonpos] <;> omega))
      have := hstep (-(N : ℤ) - ((j : ℤ) + 1))
      rwa [show -(N : ℤ) - ((j : ℤ) + 1) + 1 = -(N : ℤ) - j by ring] at this
  have habs : ∀ i : ℤ, ((|i| : ℤ) : ℝ) / L - C - |x 0| ≤ |x i| := by
    intro i
    have := abs_sub (x i) (x 0)
    rcases le_total 0 i with h0 | h0
    · have h := hsep 0 i h0
      rw [abs_sub_comm, sub_zero] at h
      rw [abs_of_nonneg h0]
      linarith
    · have h := hsep i 0 h0
      rw [abs_of_nonpos h0]
      rw [zero_sub] at h
      linarith
  have hgrow : ∀ M : ℝ, ∃ T : ℤ, 0 ≤ T ∧ ∀ i : ℤ, T ≤ |i| → M ≤ |x i| := by
    intro M
    obtain ⟨T, hT⟩ : ∃ T : ℕ, L * (M + C + |x 0|) ≤ T := exists_nat_ge _
    refine ⟨T, Int.natCast_nonneg T, fun i hi => ?_⟩
    have hi' : (T : ℝ) ≤ ((|i| : ℤ) : ℝ) := by exact_mod_cast hi
    have : M + C + |x 0| ≤ ((|i| : ℤ) : ℝ) / L := by
      rw [le_div_iff₀ hL]
      linarith
    linarith [habs i]
  -- the ends differ: else some large value is taken nearly at two far indices
  have hdiff : ¬ ((0 < x N) ↔ (0 < x (-N))) := by
    intro hiff
    set M := |x N| + |x (-N)| + 1 with hM
    obtain ⟨K, hK⟩ : ∃ K : ℕ, L * (2 * S + C + |x 0|) + 1 ≤ K := exists_nat_ge _
    set M' := M + (K : ℝ) * S with hM'
    obtain ⟨T, hT0, hT⟩ := hgrow M'
    have hex : ∀ f : ℕ → ℤ, f 0 = N ∨ f 0 = -N → (∀ j, |x (f j) - x (f (j + 1))| ≤ S) →
        (∀ j : ℕ, (j : ℤ) ≤ |f j|) → ∃ j, M' ≤ |x (f j)| ∧ |x (f j)| ≤ M' + S ∧ K ≤ j := by
      intro f hf0 hfs hfj
      have hex : ∃ j, M' ≤ |x (f j)| := ⟨T.toNat, hT _ (by have := hfj T.toNat; omega)⟩
      classical
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_, ?_⟩
      · have h0 : |x (f 0)| < M' := by
          have : 0 ≤ (K : ℝ) * S := by positivity
          rcases hf0 with h | h <;> rw [h] <;>
            linarith [abs_nonneg (x N), abs_nonneg (x (-(N : ℤ)))]
        obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
          have := Nat.find_spec hex
          rw [h] at this
          linarith
        have hlt := not_le.1 (Nat.find_min hex (m := j) (by omega))
        rw [hj]
        have := abs_sub_abs_le_abs_sub (x (f (j + 1))) (x (f j))
        rw [abs_sub_comm (x (f (j + 1)))] at this
        linarith [hfs j]
      · by_contra hlt
        push Not at hlt
        have hbd : ∀ j : ℕ, |x (f j)| ≤ |x (f 0)| + j * S := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have := abs_sub_abs_le_abs_sub (x (f (j + 1))) (x (f j))
            rw [abs_sub_comm (x (f (j + 1)))] at this
            push_cast
            linarith [hfs j]
        have h1 := Nat.find_spec hex
        have h2 := hbd (Nat.find hex)
        have h3 : (Nat.find hex : ℝ) * S ≤ K * S :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hS
        rcases hf0 with h | h <;> rw [h] at h2 <;>
          linarith [abs_nonneg (x N), abs_nonneg (x (-(N : ℤ)))]
    obtain ⟨j, hj1, hj2, hjK⟩ := hex (fun j => N + j) (Or.inl (by simp))
      (fun j => by push_cast; rw [← add_assoc]; exact hstep _)
      fun j => by rw [abs_of_nonneg] <;> omega
    obtain ⟨k, hk1, hk2, hkK⟩ := hex (fun j => -N - j) (Or.inr (by simp))
      (fun j => by
        have := hstep (-(N : ℤ) - ((j : ℤ) + 1))
        rw [show -(N : ℤ) - ((j : ℤ) + 1) + 1 = -(N : ℤ) - j by ring, abs_sub_comm] at this
        push_cast
        exact this)
      fun j => by rw [abs_of_nonpos] <;> omega
    have h := hsep (-(N : ℤ) - k) (N + j) (by omega)
    have hKL : 2 * S + C + |x 0| < ((((N : ℤ) + j) - (-(N : ℤ) - k) : ℤ) : ℝ) / L := by
      rw [lt_div_iff₀ hL]
      push_cast
      have : (K : ℝ) ≤ j := by exact_mod_cast hjK
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      linarith
    have hx0 := abs_nonneg (x 0)
    by_cases hp : 0 < x N
    · rw [abs_of_pos ((hpos j).2 hp)] at hj1 hj2
      rw [abs_of_pos ((hneg k).2 (hiff.1 hp))] at hk1 hk2
      have : |x (-(N : ℤ) - k) - x (N + j)| ≤ S := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · rw [abs_of_nonpos (not_lt.1 fun hc => hp ((hpos j).1 hc))] at hj1 hj2
      rw [abs_of_nonpos (not_lt.1 fun hc => hp (hiff.2 ((hneg k).1 hc)))] at hk1 hk2
      have : |x (-(N : ℤ) - k) - x (N + j)| ≤ S := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  -- divergence with the constant sign
  have htop : ∀ M : ℝ, ∃ T : ℤ, ∀ i, T ≤ i → (M ≤ |x i| ∧ (0 < x i ↔ 0 < x N)) := fun M => by
    obtain ⟨T, _, hT⟩ := hgrow M
    refine ⟨max T N, fun i hi => ⟨hT i ?_, ?_⟩⟩
    · rw [abs_of_nonneg] <;> omega
    · rw [show i = N + ((i - N).toNat : ℤ) by omega]
      exact hpos _
  have hbot : ∀ M : ℝ, ∃ T : ℤ, ∀ i, i ≤ T → (M ≤ |x i| ∧ (0 < x i ↔ 0 < x (-N))) := fun M => by
    obtain ⟨T, _, hT⟩ := hgrow M
    refine ⟨min (-T) (-N), fun i hi => ⟨hT i ?_, ?_⟩⟩
    · rw [abs_of_nonpos] <;> omega
    · rw [show i = -N - ((-N - i).toNat : ℤ) by omega]
      exact hneg _
  by_cases hp : 0 < x N
  · have hm : ¬ 0 < x (-N) := fun h => hdiff (iff_of_true hp h)
    refine Or.inl ⟨tendsto_atTop.2 fun M => ?_, tendsto_atBot.2 fun M => ?_⟩
    · obtain ⟨T, hT⟩ := htop M
      filter_upwards [eventually_ge_atTop T] with i hi
      have h := hT i hi
      rw [abs_of_pos (h.2.2 hp)] at h
      exact h.1
    · obtain ⟨T, hT⟩ := hbot (-M)
      filter_upwards [eventually_le_atBot T] with i hi
      have h := hT i hi
      rw [abs_of_nonpos (not_lt.1 fun hc => hm (h.2.1 hc))] at h
      linarith [h.1]
  · have hm : 0 < x (-N) := by
      by_contra h
      exact hdiff (iff_of_false hp h)
    refine Or.inr ⟨tendsto_atBot.2 fun M => ?_, tendsto_atTop.2 fun M => ?_⟩
    · obtain ⟨T, hT⟩ := htop (-M)
      filter_upwards [eventually_ge_atTop T] with i hi
      have h := hT i hi
      rw [abs_of_nonpos (not_lt.1 fun hc => hp (h.2.1 hc))] at h
      linarith [h.1]
    · obtain ⟨T, hT⟩ := hbot M
      filter_upwards [eventually_le_atBot T] with i hi
      have h := hT i hi
      rw [abs_of_pos (h.2.2 hm)] at h
      exact h.1

end Hyperbolic.HalfSpaceModel

end
