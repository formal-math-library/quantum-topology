import Canon.Lemmas.JonesRep.LastBraid
import Canon.Lemmas.JonesRep.Seed
import Canon.Lemmas.JonesRep.SuTwo

/-!
# The base of the induction for the density of the path model

The density theorem for the path model is proved by induction on the number of strands, with
the claim `JonesRep.JointDense r n`. This file proves the claim for at most three strands.

* `JonesRep.jointDense_of_le_two`: with at most two strands every sector has at most one walk
  and there is nothing to prove.
* `JonesRep.jointBraid_mul_star_sub_mem`, `JonesRep.smul_jointTL_sub_mem_and_bracket_mem`: the
  seed in all sectors at once. For `r ≥ 5` other than `6` and `10` and two neighbouring
  generators, `(A² - A⁻²) (E_i - E_j)` and `E_i E_j - E_j E_i` lie in the joint Lie algebra.
* `JonesRep.jointDense_three`: with three strands the only sector with more than one walk is
  that of the vertex `2`, with the two walks `1, 2, 1, 2` and `1, 2, 3, 2`; there the two
  halves of the seed are skew-Hermitian and do not commute, so they generate all traceless
  skew-Hermitian matrices.
-/

namespace JonesRep

open NormedSpace
open scoped Matrix.Norms.L2Operator

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The difference of the images of `σ σ'⁻¹` and `σ' σ⁻¹` in terms of the Temperley–Lieb
generators. -/
theorem braid_mul_inv_sub (E F : R) {A : ℂ} (hA : A ≠ 0) :
    (A • E + A⁻¹ • (1 : R)) * (A⁻¹ • F + A • (1 : R)) -
        (A • F + A⁻¹ • (1 : R)) * (A⁻¹ • E + A • (1 : R)) =
      (A ^ 2 - A⁻¹ ^ 2) • (E - F) + (E * F - F * E) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
    sub_smul]
  match_scalars <;> field_simp <;> ring

/-- The difference of the images of `σ'⁻¹ σ` and `σ⁻¹ σ'` in terms of the Temperley–Lieb
generators. -/
theorem inv_mul_braid_sub (E F : R) {A : ℂ} (hA : A ≠ 0) :
    (A⁻¹ • F + A • (1 : R)) * (A • E + A⁻¹ • (1 : R)) -
        (A⁻¹ • E + A • (1 : R)) * (A • F + A⁻¹ • (1 : R)) =
      (A ^ 2 - A⁻¹ ^ 2) • (E - F) - (E * F - F * E) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub,
    sub_smul]
  match_scalars <;> field_simp <;> ring

/-- For two neighbouring Temperley–Lieb generators `E`, `F`, the commutator of `E - F` with
`E F - F E`, multiplied by `E` on both sides, is `2 (d² - 1) E`. -/
theorem mul_bracket_bracket_mul {E F : R} {d : ℂ} (hE : E * E = d • E) (hF : F * F = d • F)
    (h1 : E * F * E = E) (h2 : F * E * F = F) :
    E * ((E - F) * (E * F - F * E) - (E * F - F * E) * (E - F)) * E =
      (2 * (d ^ 2 - 1)) • E := by
  have hEE' : ∀ x : R, E * (E * x) = d • (E * x) := fun x => by
    rw [← mul_assoc, hE, smul_mul_assoc]
  have hFF' : ∀ x : R, F * (F * x) = d • (F * x) := fun x => by
    rw [← mul_assoc, hF, smul_mul_assoc]
  have h1' : E * (F * E) = E := by rw [← mul_assoc, h1]
  have h2' : F * (E * F) = F := by rw [← mul_assoc, h2]
  simp only [mul_sub, sub_mul, mul_assoc, hE, hF, hEE', hFF', h1', h2', mul_smul_comm,
    smul_mul_assoc, smul_smul]
  match_scalars
  ring

/-- Two commuting neighbouring Temperley–Lieb generators are equal. -/
theorem eq_of_temperleyLieb_of_commute {E F : R} {d : ℂ} (hE : E * E = d • E)
    (hF : F * F = d • F) (h1 : E * F * E = E) (h2 : F * E * F = F) (hc : E * F = F * E) :
    E = F := by
  have e1 : E = d • (E * F) := by
    conv_lhs => rw [← h1, hc, mul_assoc, hE, mul_smul_comm, ← hc]
  have e2 : F = d • (E * F) := by
    conv_lhs => rw [← h2, ← hc, mul_assoc, hF, mul_smul_comm]
  rw [e1, ← e2]

end Algebra

/-- Matrices on an index type with at most one element commute. -/
theorem mul_comm_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (X Y : Matrix ι ι ℂ) :
    X * Y = Y * X := by
  ext a b
  obtain rfl : a = b := Subsingleton.elim _ _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ a,
    Fintype.sum_subsingleton _ a, mul_comm]

variable {r n : ℕ}

/-! ### Numbers -/

/-- `A² - A⁻²` does not vanish. -/
theorem kauffmanA_sq_sub_inv_sq_ne_zero (hr : 2 ≤ r) :
    kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2 ≠ 0 := by
  have h1 := kauffmanA_mul_add_inv_ne_zero hr 1
  have h2 := kauffmanA_mul_add_inv_ne_zero hr (-1)
  have e : kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2 =
      -((kauffmanA r * ((1 : ℝ) : ℂ) + (kauffmanA r)⁻¹) *
        (kauffmanA r * ((-1 : ℝ) : ℂ) + (kauffmanA r)⁻¹)) := by
    push_cast
    ring
  rw [e]
  exact neg_ne_zero.2 (mul_ne_zero h1 h2)

/-- `A² - A⁻²` is purely imaginary. -/
theorem star_kauffmanA_sq_sub_inv_sq (r : ℕ) :
    star (kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) = -(kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) := by
  rw [star_sub, star_pow, star_pow, star_inv₀, star_kauffmanA, inv_inv]
  ring

/-- For `r ≥ 4` the loop value `d = 2 cos (π / r)` satisfies `d² ≠ 1`. -/
theorem two_cos_sq_ne_one (hr : 4 ≤ r) :
    ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ 2 ≠ 1 := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : Real.cos (Real.pi / 3) < Real.cos (Real.pi / r) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]
  rw [Real.cos_pi_div_three] at h1
  intro h
  have h2 : (2 * Real.cos (Real.pi / r)) ^ 2 = 1 := by exact_mod_cast h
  nlinarith

/-! ### Walks of at most three steps -/

/-- For `r ≥ 5` there are two walks of three steps to the vertex `2`. -/
theorem card_path_three_two (h5 : 5 ≤ r) : Fintype.card (Path r 3 2) = 2 := by
  have h1 : 1 < r := by omega
  simp (disch := omega) [card_path_succ, card_path_zero, card_path_end_zero, h1]

/-- With at most two steps there is at most one walk to each vertex. -/
theorem card_path_le_one_of_le_two (hr : 3 ≤ r) (hn : n ≤ 2) (ℓ : ℕ) :
    Fintype.card (Path r n ℓ) ≤ 1 := by
  rcases Nat.lt_or_ge ℓ n with h | h
  · by_contra hne
    have h0 : Fintype.card (Path r n ℓ) ≠ 0 := by omega
    have h1 := (card_path_ne_zero_iff hr n ℓ).1 h0
    obtain rfl : ℓ = 1 := by omega
    obtain rfl : n = 2 := by omega
    have h2 := card_path_le_one hr (n := 1) (ℓ := 1 + 1) (by norm_num)
    rw [card_path_succ r 1 1 (by norm_num) (by omega), card_path_end_zero] at hne
    omega
  · exact card_path_le_one hr h

/-- With three steps there is at most one walk to each vertex other than `2`. -/
theorem card_path_three_le_one (hr : 3 ≤ r) {ℓ : ℕ} (hℓ : ℓ ≠ 2) :
    Fintype.card (Path r 3 ℓ) ≤ 1 := by
  rcases Nat.lt_or_ge ℓ 3 with h | h
  · by_contra hne
    have h0 : Fintype.card (Path r 3 ℓ) ≠ 0 := by omega
    have := (card_path_ne_zero_iff hr 3 ℓ).1 h0
    omega
  · exact card_path_le_one hr h

/-- The walk `1, 2, 1, 2`. -/
def zigzagWalk (h : 3 ≤ r) : Path r 3 2 :=
  ⟨![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp
    · intro j
      fin_cases j <;> simp⟩

/-- The first Temperley–Lieb generator does not vanish on the walks of three steps to `2`: its
diagonal entry at the walk `1, 2, 1, 2` is `λ_2 / λ_1`. -/
theorem tl_three_two_ne_zero (h : 3 ≤ r) : tl r 3 2 ⟨0, by norm_num⟩ ≠ 0 := by
  intro h0
  have h1 := tl_diag (r := r) (n := 3) (ℓ := 2) ⟨0, by norm_num⟩ (zigzagWalk h) rfl
  rw [h0] at h1
  have e0 : (zigzagWalk h).vertex (((⟨0, by norm_num⟩ : Fin (3 - 1)) : ℕ) + 1) = 2 := rfl
  have e1 : (zigzagWalk h).vertex ((⟨0, by norm_num⟩ : Fin (3 - 1)) : ℕ) = 1 := rfl
  rw [e0, e1] at h1
  have h2 : 0 < weight r 2 := weight_pos (by norm_num) (by omega)
  have h3 : 0 < weight r 1 := weight_pos (by norm_num) (by omega)
  have h4 : 0 < weight r 2 / weight r 1 := div_pos h2 h3
  rw [← h1] at h4
  exact lt_irrefl _ h4

/-! ### At most two strands -/

/-- The claim of the induction holds with at most two strands: every sector has at most one
walk. -/
theorem jointDense_of_le_two (hr : 3 ≤ r) (hn : n ≤ 2) : JointDense r n := by
  rw [jointDense_iff]
  intro ℓ X _ hXt
  have : Subsingleton (Path r n ℓ) :=
    Fintype.card_le_one_iff_subsingleton.1 (card_path_le_one_of_le_two hr hn ℓ)
  exact mem_sectorLie_of_subsingleton hXt

/-! ### The seed in all sectors at once -/

/-- The joint Temperley–Lieb generators satisfy `E² = d E`. -/
theorem jointTL_mul_self (i : Fin (n - 1)) :
    jointTL r n i * jointTL r n i =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • jointTL r n i :=
  funext fun _ => tl_map_mul_self i

/-- Neighbouring joint Temperley–Lieb generators satisfy `E F E = E`. -/
theorem jointTL_mul_mul_self {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    jointTL r n i * jointTL r n j * jointTL r n i = jointTL r n i :=
  funext fun _ => tl_map_mul_mul_self h

/-- Neighbouring joint Temperley–Lieb generators satisfy `F E F = F`. -/
theorem jointTL_mul_mul_self' {i j : Fin (n - 1)} (h : (j : ℕ) = i + 1) :
    jointTL r n j * jointTL r n i * jointTL r n j = jointTL r n j :=
  funext fun _ => tl_map_mul_mul_self' h

/-- The seed in all sectors at once: for `r ≥ 5` other than `6` and `10` and two neighbouring
generators, the difference of the joint matrices of the braids `σ_i σ_j⁻¹` and `σ_j σ_i⁻¹` lies
in the joint Lie algebra. -/
theorem jointBraid_mul_star_sub_mem (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    jointBraid r n i * star (jointBraid r n j) - jointBraid r n j * star (jointBraid r n i) ∈
      jointLie r n := by
  rw [star_jointBraid, star_jointBraid, jointBraid_eq, jointBraid_eq]
  refine sub_mem_lieSet_of_temperleyLieb h5 h6 h10 (jointTL_mul_self i) (jointTL_mul_self j)
    (jointTL_mul_mul_self hij) (jointTL_mul_mul_self' hij) isClosed_jointClosure (fun k => ?_)
  rw [← jointBraid_eq, ← star_jointBraid]
  exact pow_mem (mul_mem (jointBraid_mem i) (star_jointBraid_mem j)) k

/-- The two halves of the seed: for `r ≥ 5` other than `6` and `10` and two neighbouring
generators, `(A² - A⁻²) (E_i - E_j)` and `E_i E_j - E_j E_i` lie in the joint Lie algebra. -/
theorem smul_jointTL_sub_mem_and_bracket_mem (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1) :
    (kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) • (jointTL r n i - jointTL r n j) ∈ jointLie r n ∧
      jointTL r n i * jointTL r n j - jointTL r n j * jointTL r n i ∈ jointLie r n := by
  have hA := kauffmanA_ne_zero r
  have hX := jointBraid_mul_star_sub_mem (n := n) h5 h6 h10 hij
  have hX' := jointLie_conj' j hX
  have e' : star (jointBraid r n j) *
      (jointBraid r n i * star (jointBraid r n j) - jointBraid r n j * star (jointBraid r n i)) *
        jointBraid r n j =
      star (jointBraid r n j) * jointBraid r n i - star (jointBraid r n i) * jointBraid r n j := by
    have h1 : star (jointBraid r n j) * (jointBraid r n i * star (jointBraid r n j)) *
        jointBraid r n j = star (jointBraid r n j) * jointBraid r n i := by
      rw [mul_assoc, mul_assoc, star_mul_jointBraid, mul_one]
    have h2 : star (jointBraid r n j) * (jointBraid r n j * star (jointBraid r n i)) *
        jointBraid r n j = star (jointBraid r n i) * jointBraid r n j := by
      rw [← mul_assoc, star_mul_jointBraid, one_mul]
    rw [mul_sub, sub_mul, h1, h2]
  rw [e'] at hX'
  rw [star_jointBraid, star_jointBraid, jointBraid_eq, jointBraid_eq,
    braid_mul_inv_sub _ _ hA] at hX
  rw [star_jointBraid, star_jointBraid, jointBraid_eq, jointBraid_eq,
    inv_mul_braid_sub _ _ hA] at hX'
  constructor
  · have h := jointLie_smul (1 / 2 : ℝ) (jointLie_add hX hX')
    have e : (kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) • (jointTL r n i - jointTL r n j) +
        (jointTL r n i * jointTL r n j - jointTL r n j * jointTL r n i) +
        ((kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) • (jointTL r n i - jointTL r n j) -
          (jointTL r n i * jointTL r n j - jointTL r n j * jointTL r n i)) =
        (2 : ℝ) • ((kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) •
          (jointTL r n i - jointTL r n j)) := by
      rw [two_smul]
      abel
    rwa [e, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
  · have h := jointLie_smul (1 / 2 : ℝ) (jointLie_sub hX hX')
    have e : (kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) • (jointTL r n i - jointTL r n j) +
        (jointTL r n i * jointTL r n j - jointTL r n j * jointTL r n i) -
        ((kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2) • (jointTL r n i - jointTL r n j) -
          (jointTL r n i * jointTL r n j - jointTL r n j * jointTL r n i)) =
        (2 : ℝ) • (jointTL r n i * jointTL r n j - jointTL r n j * jointTL r n i) := by
      rw [two_smul]
      abel
    rwa [e, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h

/-- A family of matrices that vanishes away from the sector `ℓ` is the extension by zero of its
component at `ℓ`. -/
theorem eq_single_of_forall_ne {M : JointAlg r n} {ℓ : Fin r} (h : ∀ m, m ≠ ℓ → M m = 0) :
    M = Pi.single ℓ (M ℓ) := by
  funext m
  by_cases hm : m = ℓ
  · subst hm
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hm, h m hm]

/-! ### Three strands -/

/-- The claim of the induction holds with three strands, for `r ≥ 5` other than `6` and `10`. -/
theorem jointDense_three (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) : JointDense r 3 := by
  rw [jointDense_iff]
  intro ℓ Z hZs hZt
  by_cases hℓ : (ℓ : ℕ) = 2
  swap
  · have : Subsingleton (Path r 3 ℓ) :=
      Fintype.card_le_one_iff_subsingleton.1 (card_path_three_le_one (by omega) hℓ)
    exact mem_sectorLie_of_subsingleton hZt
  obtain ⟨ℓ, hlt⟩ := ℓ
  subst hℓ
  set i : Fin (3 - 1) := ⟨0, by norm_num⟩ with hi
  set j : Fin (3 - 1) := ⟨1, by norm_num⟩ with hj
  have hij : (j : ℕ) = i + 1 := rfl
  set c : ℂ := kauffmanA r ^ 2 - (kauffmanA r)⁻¹ ^ 2 with hc
  have hc0 : c ≠ 0 := kauffmanA_sq_sub_inv_sq_ne_zero (by omega)
  set E : Matrix (Path r 3 2) (Path r 3 2) ℂ := (tl r 3 2 i).map Complex.ofReal with hE
  set F : Matrix (Path r 3 2) (Path r 3 2) ℂ := (tl r 3 2 j).map Complex.ofReal with hF
  have hEE : E * E = ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • E := tl_map_mul_self i
  have hFF : F * F = ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • F := tl_map_mul_self j
  have hEFE : E * F * E = E := tl_map_mul_mul_self hij
  have hFEF : F * E * F = F := tl_map_mul_mul_self' hij
  have hEs : E.conjTranspose = E := star_tl_map i
  have hFs : F.conjTranspose = F := star_tl_map j
  -- away from the sector `2` the two halves of the seed vanish
  have hzero : ∀ m : Fin r, m ≠ ⟨2, hlt⟩ →
      jointTL r 3 i m = jointTL r 3 j m ∧
        jointTL r 3 i m * jointTL r 3 j m = jointTL r 3 j m * jointTL r 3 i m := by
    intro m hm
    have hm2 : (m : ℕ) ≠ 2 := fun h => hm (Fin.ext h)
    have : Subsingleton (Path r 3 m) :=
      Fintype.card_le_one_iff_subsingleton.1 (card_path_three_le_one (by omega) hm2)
    have hcomm := mul_comm_of_subsingleton (jointTL r 3 i m) (jointTL r 3 j m)
    exact ⟨eq_of_temperleyLieb_of_commute (tl_map_mul_self i) (tl_map_mul_self j)
      (tl_map_mul_mul_self hij) (tl_map_mul_mul_self' hij) hcomm, hcomm⟩
  obtain ⟨hU, hV⟩ := smul_jointTL_sub_mem_and_bracket_mem (n := 3) h5 h6 h10 hij
  have hU' : c • (E - F) ∈ sectorLie r 3 ⟨2, hlt⟩ := by
    rw [mem_sectorLie]
    have e := eq_single_of_forall_ne (M := c • (jointTL r 3 i - jointTL r 3 j)) (ℓ := ⟨2, hlt⟩)
      (fun m hm => by
        show c • (jointTL r 3 i m - jointTL r 3 j m) = 0
        rw [(hzero m hm).1, sub_self, smul_zero])
    rw [e] at hU
    exact hU
  have hV' : E * F - F * E ∈ sectorLie r 3 ⟨2, hlt⟩ := by
    rw [mem_sectorLie]
    have e := eq_single_of_forall_ne
      (M := jointTL r 3 i * jointTL r 3 j - jointTL r 3 j * jointTL r 3 i) (ℓ := ⟨2, hlt⟩)
      (fun m hm => by
        show jointTL r 3 i m * jointTL r 3 j m - jointTL r 3 j m * jointTL r 3 i m = 0
        rw [(hzero m hm).2, sub_self])
    rw [e] at hV
    exact hV
  have hUs : (c • (E - F)).conjTranspose = -(c • (E - F)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hEs, hFs, hc,
      star_kauffmanA_sq_sub_inv_sq, neg_smul]
  have hVs : (E * F - F * E).conjTranspose = -(E * F - F * E) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hEs, hFs,
      neg_sub]
  have hne : c • (E - F) * (E * F - F * E) ≠ (E * F - F * E) * (c • (E - F)) := by
    intro h
    rw [smul_mul_assoc, mul_smul_comm] at h
    have h' : (E - F) * (E * F - F * E) - (E * F - F * E) * (E - F) = 0 :=
      sub_eq_zero.2 (smul_right_injective _ hc0 h)
    have h2 := mul_bracket_bracket_mul hEE hFF hEFE hFEF
    rw [h', mul_zero, zero_mul] at h2
    have hd : (2 : ℂ) * (((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ 2 - 1) ≠ 0 :=
      mul_ne_zero two_ne_zero (sub_ne_zero.2 (two_cos_sq_ne_one (by omega)))
    have hE0 : E = 0 := (smul_eq_zero.1 h2.symm).resolve_left hd
    apply tl_three_two_ne_zero (r := r) (by omega)
    ext p q
    have h3 := congrFun (congrFun hE0 p) q
    rw [hE, Matrix.map_apply, Matrix.zero_apply] at h3
    rw [Matrix.zero_apply]
    exact Complex.ofReal_eq_zero.1 h3
  have key : ∀ (N : Submodule ℝ (Matrix (Path r 3 2) (Path r 3 2) ℂ)), LieClosed N →
      c • (E - F) ∈ N → E * F - F * E ∈ N → Z ∈ N := by
    intro N hN h1 h2
    exact mem_of_bracket_mem_of_card_eq_two (card_path_three_two h5)
      (N := (N : Set (Matrix (Path r 3 2) (Path r 3 2) ℂ))) (fun X hX Y hY => add_mem hX hY)
      (fun a X hX => N.smul_mem a hX) (fun X hX Y hY => hN X hX Y hY) h1 h2 hUs hVs hne hZs hZt
  exact key _ (lieClosed_sectorLie _) hU' hV'

end JonesRep
