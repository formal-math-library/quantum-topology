import Canon.Lemmas.LatticeDynamics.QuasiLocal
import Canon.Lemmas.LatticeDynamics.LocalGroundSpace
import Canon.Lemmas.LatticeDynamics.GroundTelescope

/-!
# Quasi-local perturbations that preserve a topologically ordered ground space

Let commuting projections `q v` have ground projections that cannot be told apart on the balls of
radius up to `M`.  A sum over the sites `u` of self-adjoint elements, quasi-local around `u` and
commuting with the ground projection, is a scalar, plus an element bounded by a multiple of
`∑ q v` that is linear in the profile, plus a remainder that decays faster than every power of
`M`.  This is the relative bound of Bravyi, Hastings and Michalakis.

* `LatticeDynamics.groundProjection`: the ground projection of a set of the projections.
* `LatticeDynamics.IsQuasiLocal.exists_groundTerms`: the decomposition at one site.
* `LatticeDynamics.exists_relBound_decomposition`: the decomposition of the sum.
-/

open Finset

namespace LatticeDynamics

variable {V : Type*} {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  {G : SiteGeometry V} {u : V} {q : V → A}

/-- The ground projection of the projections with index in `S`. -/
noncomputable def groundProjection (q : V → A) (hc : ∀ i j, Commute (q i) (q j)) (S : Finset V) :
    A :=
  S.noncommProd (fun i => 1 - q i) (pairwise_commute_one_sub hc _)

/-- The bound, at the power `k`, of the tail of the pieces of an element of profile `C`. -/
noncomputable def tailProfile (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  (C 0 + 2 ^ (k + 3) * C (k + 2)) * inverseSquareSum

/-- The tail bound is linear in the profile. -/
theorem tailProfile_smul (η : ℝ) (C : ℕ → ℝ) (k : ℕ) :
    tailProfile (fun j => η * C j) k = η * tailProfile C k := by
  simp only [tailProfile]
  ring

/-- The tail bound is nonnegative for a nonnegative profile. -/
theorem tailProfile_nonneg {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) (k : ℕ) : 0 ≤ tailProfile C k := by
  have := hC 0
  have := hC (k + 2)
  exact mul_nonneg (by positivity) inverseSquareSum_nonneg

/-- The pieces beyond `j` decay like every power of `j`. -/
theorem sum_Ico_norm_le {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {f : ℕ → A}
    (hf : ∀ n j, ‖f n‖ ≤ (C 0 + 2 ^ (j + 1) * C j) / (1 + n : ℝ) ^ j) (k j N : ℕ) :
    ∑ n ∈ Ico j N, ‖f n‖ ≤ tailProfile C k / (1 + j : ℝ) ^ k := by
  have h0 : 0 ≤ (C 0 + 2 ^ (k + 3) * C (k + 2)) / (1 + j : ℝ) ^ k := by
    have := hC 0
    have := hC (k + 2)
    positivity
  calc ∑ n ∈ Ico j N, ‖f n‖
      ≤ ∑ n ∈ Ico j N,
        (C 0 + 2 ^ (k + 3) * C (k + 2)) / (1 + j : ℝ) ^ k * ((1 + n : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun n hn => (hf n (k + 2)).trans ?_
        rw [pow_add (1 + n : ℝ) k 2, ← div_eq_mul_inv, div_div]
        refine div_le_div_of_nonneg_left (by have := hC 0; have := hC (k + 2); positivity)
          (by positivity) ?_
        gcongr
        exact (Finset.mem_Ico.1 hn).1
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le _) h0).trans_eq ?_
        rw [tailProfile]
        ring

/-- A quasi-local self-adjoint element commuting with the ground projection is a scalar, plus
terms killed by the ground projections of the balls, plus a remainder small in `M`. -/
theorem IsQuasiLocal.exists_groundTerms [Fintype V] [DecidableEq V] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) (hne : groundProjection q hc Finset.univ ≠ 0) {w M : ℕ}
    (hM : 1 ≤ M)
    (hloc : ∀ R ≤ M, ∀ a ∈ P (G.ball u R), ∃ c : ℂ,
      groundProjection q hc (G.ball u (R + w)) * a * groundProjection q hc (G.ball u (R + w)) =
        c • groundProjection q hc (G.ball u (R + w)))
    {Z : A} (hZ : IsSelfAdjoint Z) (hcomm : Commute Z (groundProjection q hc Finset.univ))
    {C : ℕ → ℝ} (h : IsQuasiLocal P G u Z C) :
    ∃ (e : ℝ) (y : ℕ → A),
      (∀ j < M, IsSelfAdjoint (y j) ∧
        y j * groundProjection q hc (G.ball u (j + 1 + w)) = 0) ∧
      (∀ k, ∀ j < M, ‖y j‖ ≤ 6 * tailProfile C k / (1 + j : ℝ) ^ k) ∧
      ∀ k, ‖Z - (e : ℂ) • 1 - ∑ j ∈ range M, y j‖ ≤ 5 * tailProfile C k / (1 + M : ℝ) ^ k := by
  set p := groundProjection q hc Finset.univ with hp_def
  have hp : IsStarProjection p := isStarProjection_noncommProd hq hc _
  have hpS : ∀ S, IsStarProjection (groundProjection q hc S) :=
    fun S => isStarProjection_noncommProd hq hc S
  have hpp : ∀ S, groundProjection q hc S * p = p ∧ p * groundProjection q hc S = p := fun S =>
    ⟨noncommProd_mul_of_subset hq hc (Finset.subset_univ S),
      mul_noncommProd_of_subset hq hc (Finset.subset_univ S)⟩
  have hsame : ∀ R ≤ M, ∀ a ∈ P (G.ball u R), ∃ c : ℂ,
      groundProjection q hc (G.ball u (R + w)) * a * groundProjection q hc (G.ball u (R + w)) =
        c • groundProjection q hc (G.ball u (R + w)) ∧ p * a * p = c • p := by
    intro R hR a ha
    obtain ⟨c, hcR⟩ := hloc R hR a ha
    refine ⟨c, hcR, ?_⟩
    set pR := groundProjection q hc (G.ball u (R + w))
    calc p * a * p = (p * pR) * a * (pR * p) := by rw [(hpp _).1, (hpp _).2]
      _ = p * (pR * a * pR) * p := by simp only [mul_assoc]
      _ = c • p := by
        rw [hcR, mul_smul_comm, (hpp _).2, smul_mul_assoc, hp.isIdempotentElem.eq]
  obtain ⟨N, f₀, hsum₀, hmem₀, hsa₀, hbd₀⟩ := h.exists_pieces hP htop
  set f : ℕ → A := fun n => if n ≤ N then f₀ n else 0 with hf
  have hsum : ∀ J, N + 1 ≤ J → ∑ n ∈ range J, f n = Z := fun J hJ => by
    rw [← hsum₀, ← Finset.sum_range_add_sum_Ico _ hJ, Finset.sum_eq_zero (s := Ico (N + 1) J)
      fun n hn => if_neg (by have := (Finset.mem_Ico.1 hn).1; omega), add_zero]
    exact Finset.sum_congr rfl fun n hn => if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have hmem : ∀ n, f n ∈ P (G.ball u n) := fun n => by
    simp only [hf]
    split
    exacts [hmem₀ n, zero_mem _]
  have hsa : ∀ n, IsSelfAdjoint (f n) := fun n => by
    simp only [hf]
    split
    exacts [hsa₀ hZ n, IsSelfAdjoint.zero _]
  have hbd : ∀ n j, ‖f n‖ ≤ (C 0 + 2 ^ (j + 1) * C j) / (1 + n : ℝ) ^ j := fun n j => by
    simp only [hf]
    split
    · exact hbd₀ n j
    · rw [norm_zero]
      have := h.nonneg 0
      have := h.nonneg j
      positivity
  set S : ℕ → A := fun j => ∑ n ∈ range j, f n with hS
  have htail : ∀ k j, ‖Z - S j‖ ≤ tailProfile C k / (1 + j : ℝ) ^ k := fun k j => by
    rw [← hsum (max j (N + 1)) (le_max_right _ _),
      ← Finset.sum_range_add_sum_Ico _ (le_max_left j (N + 1)), add_sub_cancel_left]
    exact (norm_sum_le _ _).trans (sum_Ico_norm_le h.nonneg hbd k j _)
  have hSmem : ∀ j, S j ∈ P (G.ball u j) := fun j => sum_mem fun n hn =>
    hP.mono (G.ball_mono u (Finset.mem_range.1 hn).le) (hmem n)
  have hSsa : ∀ j, IsSelfAdjoint (S j) := fun j => isSelfAdjoint_sum _ fun n _ => hsa n
  obtain ⟨c, -, hcM⟩ := hsame M le_rfl _ (hSmem M)
  have hn1 : ‖p‖ = 1 := by
    have h0 : ‖p‖ * ‖p‖ = ‖p‖ := by
      rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hne) (by rw [h0, one_mul])
  have hcre : (c.re : ℂ) = c := by
    refine Complex.conj_eq_iff_re.1 ?_
    have h1 : star (p * S M * p) = p * S M * p := by
      simp only [star_mul, hp.isSelfAdjoint.star_eq, (hSsa M).star_eq, mul_assoc]
    rw [hcM, star_smul, hp.isSelfAdjoint.star_eq] at h1
    exact smul_left_injective ℂ hne h1
  have hcabs : |c.re| ≤ ‖S M‖ := by
    have h1 : ‖p * S M * p‖ ≤ ‖S M‖ := norm_projection_mul_mul_le hp hp _
    rw [hcM, norm_smul, hn1, mul_one] at h1
    exact (Complex.abs_re_le_norm c).trans h1
  set x : ℕ → A := fun n => if n = 0 then f 0 - (c.re : ℂ) • 1 else f n with hx
  have hxsum : ∀ j, 1 ≤ j → ∑ n ∈ range j, x n = S j - (c.re : ℂ) • 1 := by
    intro j hj
    have : ∀ n, x n = f n - if n = 0 then (c.re : ℂ) • 1 else 0 := fun n => by
      rcases eq_or_ne n 0 with rfl | hn <;> simp [x, *]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range,
      show 0 < j by omega, if_true, hS]
  have hkill : ∀ j ≤ M, 1 ≤ j → ∀ k,
      ‖(∑ n ∈ range j, x n) * groundProjection q hc (G.ball u (j + w))‖ ≤
        2 * (tailProfile C k / (1 + j : ℝ) ^ k) := by
    intro j hj hj1 k
    rw [hxsum j hj1]
    have hsm : S j - (c.re : ℂ) • 1 ∈ P (G.ball u j) :=
      sub_mem (hSmem j) (SMulMemClass.smul_mem _ (one_mem _))
    obtain ⟨c', h1, h2⟩ := hsame j hj _ (mul_mem (star_mem hsm) hsm)
    have hneR : groundProjection q hc (G.ball u (j + w)) ≠ 0 := fun h0 => hne (by
      rw [← hp.isIdempotentElem.eq, ← (hpp (G.ball u (j + w))).1, h0, zero_mul, mul_zero])
    rw [norm_mul_local_eq (hpS _) hp hneR hne h1 h2]
    have hA : ‖(Z - (c.re : ℂ) • 1) * p‖ ≤ tailProfile C k / (1 + j : ℝ) ^ k := by
      have e : (Z - (c.re : ℂ) • 1) * p = p * (Z - S M) * p := by
        rw [mul_sub, sub_mul (p * Z), ← hcomm.eq, mul_assoc Z, hp.isIdempotentElem.eq, hcM, hcre,
          sub_mul, smul_mul_assoc, one_mul]
      rw [e]
      refine (norm_projection_mul_mul_le hp hp _).trans ((htail k M).trans ?_)
      have := tailProfile_nonneg h.nonneg k
      gcongr
    calc ‖(S j - (c.re : ℂ) • 1) * p‖
        = ‖(Z - (c.re : ℂ) • 1) * p - (Z - S j) * p‖ := by
          rw [← sub_mul, sub_sub_sub_cancel_left]
      _ ≤ ‖(Z - (c.re : ℂ) • 1) * p‖ + ‖(Z - S j) * p‖ := norm_sub_le _ _
      _ ≤ tailProfile C k / (1 + j : ℝ) ^ k + tailProfile C k / (1 + j : ℝ) ^ k :=
          add_le_add hA ((norm_mul_le _ _).trans
            ((mul_le_of_le_one_right (norm_nonneg _) (norm_projection_le_one hp)).trans
              (htail k j)))
      _ = _ := by ring
  have hxsa : ∀ j, IsSelfAdjoint (∑ n ∈ range j, x n) := fun j => by
    refine isSelfAdjoint_sum _ fun n _ => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [hx, if_true]
      exact (hsa 0).sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one A))
    · simpa [hx, hn] using hsa n
  have hflip : ∀ (a b : A), IsSelfAdjoint a → IsSelfAdjoint b → ‖b * a‖ = ‖a * b‖ :=
    fun a b ha hb => by rw [← norm_star, star_mul, ha.star_eq, hb.star_eq]
  let pj : ℕ → A := fun j => groundProjection q hc (G.ball u (j + w))
  let g : ℕ → ℝ := fun j => ‖(∑ n ∈ range j, x n) * pj j‖
  obtain ⟨y, hy, hykill, hysum⟩ := exists_local_annihilating_terms x pj (fun j => hpS _)
    (fun j => noncommProd_mul_of_subset hq hc (G.ball_mono u (by omega))) g
    (fun j => (hflip _ _ (hxsa j) (hpS _).isSelfAdjoint).le) (fun j => le_rfl) M
  refine ⟨c.re, y, fun j _ => ⟨?_, ?_⟩, fun k j hj => ?_, fun k => ?_⟩
  · have hconj : ∀ (r a : A), IsSelfAdjoint r → IsSelfAdjoint a → IsSelfAdjoint (r * a * r) :=
      fun r a hr ha => by simpa [hr.star_eq] using ha.conjugate r
    rw [hy]
    exact (hconj _ _ (hpS _).one_sub.isSelfAdjoint (hxsa (j + 1))).sub
      (hconj _ _ (hpS _).one_sub.isSelfAdjoint (hxsa j))
  · exact (hykill j).1
  · refine (hykill j).2.2.trans ?_
    have htp := tailProfile_nonneg h.nonneg k
    rcases eq_or_ne j 0 with rfl | hj0
    · have h1 : ‖f 0‖ ≤ tailProfile C k := by
        simpa using sum_Ico_norm_le h.nonneg hbd k 0 1
      have h2 : ‖S M‖ ≤ tailProfile C k := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.range_eq_Ico]
        exact (sum_Ico_norm_le h.nonneg hbd k 0 M).trans (by simp)
      have h3 : ‖(c.re : ℂ) • (1 : A)‖ ≤ |c.re| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) norm_one_le
      have hx0 : x 0 = f 0 - (c.re : ℂ) • 1 := if_pos rfl
      simp only [g, hx0, Finset.range_zero, Finset.sum_empty, zero_mul, norm_zero, mul_zero,
        add_zero, Nat.cast_zero, one_pow, div_one]
      linarith [norm_sub_le (f 0) ((c.re : ℂ) • (1 : A))]
    · have h1 : ‖x j‖ ≤ tailProfile C k / (1 + j : ℝ) ^ k := by
        simpa [hx, hj0] using sum_Ico_norm_le h.nonneg hbd k j (j + 1)
      have h2 := hkill j hj.le (Nat.one_le_iff_ne_zero.2 hj0) k
      have h4 : 0 ≤ tailProfile C k / (1 + j : ℝ) ^ k := by positivity
      rw [mul_div_assoc]
      simp only [g, pj]
      linarith
  · rw [hysum]
    have htp := tailProfile_nonneg h.nonneg k
    have e : Z - (c.re : ℂ) • 1 -
        (1 - pj M) * (∑ r ∈ range M, x r) * (1 - pj M) =
        (Z - S M) + (pj M * (∑ r ∈ range M, x r)) +
          ((1 - pj M) * ((∑ r ∈ range M, x r) * pj M)) := by
      have h0 : Z - (c.re : ℂ) • 1 = (Z - S M) + ∑ r ∈ range M, x r := by
        rw [hxsum M hM]
        abel
      rw [h0]
      noncomm_ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    have h2 : ‖(∑ r ∈ range M, x r) * pj M‖ ≤ 2 * (tailProfile C k / (1 + M : ℝ) ^ k) :=
      hkill M le_rfl hM k
    have h3 : ‖pj M * ∑ r ∈ range M, x r‖ ≤ 2 * (tailProfile C k / (1 + M : ℝ) ^ k) :=
      (hflip _ _ (hxsa M) (hpS _).isSelfAdjoint).le.trans h2
    have h4 : ‖(1 - pj M) * ((∑ r ∈ range M, x r) * pj M)‖ ≤
        2 * (tailProfile C k / (1 + M : ℝ) ^ k) :=
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (norm_projection_le_one (hpS _).one_sub))).trans h2
    rw [mul_div_assoc]
    linarith [htail k M]

/-- **Relative bound.** The sum of quasi-local self-adjoint elements that commute with an
indistinguishable ground projection is a scalar, plus an element relatively bounded by the sum
of the projections, plus a remainder small in `M`. -/
theorem exists_relBound_decomposition [Fintype V] [DecidableEq V] [PartialOrder A]
    [StarOrderedRing A] (hP : IsLocalNet P)
    (htop : P Finset.univ = ⊤) (hq : ∀ i, IsStarProjection (q i))
    (hc : ∀ i j, Commute (q i) (q j)) (hne : groundProjection q hc Finset.univ ≠ 0) {w M : ℕ}
    (hM : 1 ≤ M)
    (hloc : ∀ u, ∀ R ≤ M, ∀ a ∈ P (G.ball u R), ∃ c : ℂ,
      groundProjection q hc (G.ball u (R + w)) * a * groundProjection q hc (G.ball u (R + w)) =
        c • groundProjection q hc (G.ball u (R + w)))
    {Z : V → A} (hZ : ∀ u, IsSelfAdjoint (Z u))
    (hcomm : ∀ u, Commute (Z u) (groundProjection q hc Finset.univ)) {C : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ C k) (h : ∀ u, IsQuasiLocal P G u (Z u) C) :
    ∃ (e : ℝ) (W E : A), ∑ u, Z u = (e : ℂ) • 1 + W + E ∧
      -((6 * G.growth * (2 + w : ℝ) ^ G.dim * tailProfile C (G.dim + 2) * inverseSquareSum) •
          ∑ v, q v) ≤ W ∧
      W ≤ (6 * G.growth * (2 + w : ℝ) ^ G.dim * tailProfile C (G.dim + 2) * inverseSquareSum) •
          ∑ v, q v ∧
      IsSelfAdjoint W ∧ IsSelfAdjoint E ∧
      ∀ k, ‖E‖ ≤ Fintype.card V * (5 * tailProfile C k / (1 + M : ℝ) ^ k) := by
  choose e y hy hbd hrest using fun u =>
    (h u).exists_groundTerms hP htop hq hc hne hM (hloc u) (hZ u) (hcomm u)
  set W := ∑ uj ∈ (Finset.univ : Finset V) ×ˢ range M, y uj.1 uj.2 with hW
  refine ⟨∑ u, e u, W, ∑ u, (Z u - (e u : ℂ) • 1 - ∑ j ∈ range M, y u j), ?_, ?_⟩
  · rw [hW, Finset.sum_product, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Complex.ofReal_sum, Finset.sum_smul]
    abel
  have hWsa : IsSelfAdjoint W := isSelfAdjoint_sum _ fun uj huj =>
    (hy _ _ (Finset.mem_range.1 (Finset.mem_product.1 huj).2)).1
  have hb : ∀ i : V,
      ∑ uj ∈ (Finset.univ : Finset V) ×ˢ range M with i ∈ G.ball uj.1 (uj.2 + 1 + w),
        6 * tailProfile C (G.dim + 2) / (1 + uj.2 : ℝ) ^ (G.dim + 2) ≤
      6 * G.growth * (2 + w : ℝ) ^ G.dim * tailProfile C (G.dim + 2) * inverseSquareSum := by
    intro i
    have hT := tailProfile_nonneg hC (G.dim + 2)
    calc ∑ uj ∈ (Finset.univ : Finset V) ×ˢ range M with i ∈ G.ball uj.1 (uj.2 + 1 + w),
          6 * tailProfile C (G.dim + 2) / (1 + uj.2 : ℝ) ^ (G.dim + 2)
        = ∑ j ∈ range M, ((G.ball i (j + 1 + w)).card : ℝ) *
            (6 * tailProfile C (G.dim + 2) / (1 + j : ℝ) ^ (G.dim + 2)) := by
          rw [Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 3
          ext v
          simp [G.mem_ball, G.dist_comm v i]
      _ ≤ ∑ j ∈ range M, 6 * G.growth * (2 + w : ℝ) ^ G.dim * tailProfile C (G.dim + 2) *
            ((1 + j : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcard : ((G.ball i (j + 1 + w)).card : ℝ) ≤
              G.growth * ((2 + w) * (1 + j : ℝ)) ^ G.dim := by
            refine (G.card_ball_le i _).trans ?_
            have := G.growth_nonneg
            gcongr
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg (α := ℝ) j)]
          refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
          rw [mul_pow, pow_add]
          field_simp
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          have := G.growth_nonneg
          exact mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le _) (by positivity)
  obtain ⟨h1, h2⟩ := sum_relBound ((Finset.univ : Finset V) ×ˢ range M) hq hc
    (fun uj => y uj.1 uj.2) (fun uj => G.ball uj.1 (uj.2 + 1 + w))
    (fun uj huj => (hy _ _ (Finset.mem_range.1 (Finset.mem_product.1 huj).2)).1)
    (fun uj huj => (hy _ _ (Finset.mem_range.1 (Finset.mem_product.1 huj).2)).2)
    (fun uj => 6 * tailProfile C (G.dim + 2) / (1 + uj.2 : ℝ) ^ (G.dim + 2))
    (fun uj huj => hbd _ _ _ (Finset.mem_range.1 (Finset.mem_product.1 huj).2))
    (6 * G.growth * (2 + w : ℝ) ^ G.dim * tailProfile C (G.dim + 2) * inverseSquareSum) hb
  refine ⟨h1, h2, hWsa, ?_, fun k => ?_⟩
  · exact isSelfAdjoint_sum _ fun u _ => ((hZ u).sub (IsSelfAdjoint.smul
      (Complex.conj_ofReal _) (IsSelfAdjoint.one A))).sub
      (isSelfAdjoint_sum _ fun j hj => (hy u j (Finset.mem_range.1 hj)).1)
  · exact (norm_sum_le_of_le _ fun u _ => hrest u k).trans_eq (by simp)

end LatticeDynamics
