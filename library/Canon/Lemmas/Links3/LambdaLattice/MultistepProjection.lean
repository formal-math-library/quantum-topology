import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Published2.JonesProjection.MultiStep

/-!
# Properties of the projection of several steps

The Jones projection of `k` steps in a tower of algebras obeys a recursion in `k`, from which it
follows that it is a projection which implements the conditional expectation over `k` steps. The
laws of the tower that are needed hold in the Jones tower of a subfactor and in the first row of a
λ-lattice.

## Main definitions and statements

* `Published3.IsMarkovTower T e tr d`: the laws that are needed.
* `Published3.multiStepJonesProjection_succ`: the recursion.
* `Published3.IsMarkovTower.isStarProjection_multiStepJonesProjection`: it is a projection.
* `Published3.IsMarkovTower.exists_multiStepJonesProjection_mul_mul`: `f * x * f = E x * f`.
* `Published3.IsMarkovTower.tr_multiStepJonesProjection_mul`: the Markov property.
-/

namespace Published3

open Published2 (multiStepJonesProjection)

section Words

variable {R : Type*} [Monoid R]

/-- The product `e a * e (a - 1) * ⋯` of `k` letters with falling indices. -/
def fallingWord (e : ℕ → R) (a k : ℕ) : R :=
  ((List.range k).map fun j => e (a - j)).prod

theorem fallingWord_zero (e : ℕ → R) (a : ℕ) : fallingWord e a 0 = 1 := rfl

/-- The first letter of a falling word. -/
theorem fallingWord_succ (e : ℕ → R) (a k : ℕ) :
    fallingWord e (a + 1) (k + 1) = e (a + 1) * fallingWord e a k := by
  have h : (fun j => e (a + 1 - j)) ∘ Nat.succ = fun j => e (a - j) :=
    funext fun j => congrArg e (Nat.succ_sub_succ a j)
  rw [fallingWord, List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, h,
    Nat.sub_zero, fallingWord]

/-- An element that commutes with all letters of a falling word commutes with the word. -/
theorem commute_fallingWord {e : ℕ → R} {x : R} {a k : ℕ}
    (h : ∀ j < k, Commute x (e (a - j))) : Commute x (fallingWord e a k) :=
  Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact h j (List.mem_range.1 hj)

/-- Moving the first letters of the rows of a staircase to the left. -/
theorem prod_mul_fallingWord {e : ℕ → R} {n k : ℕ} (hk : k ≤ n)
    (he : ∀ i l, 1 ≤ i → i + 2 ≤ l → e i * e l = e l * e i) (j : ℕ) :
    ((List.range j).map fun i => e (n + 1 + i) * fallingWord e (n + i) k).prod =
      ((List.range j).map fun i => e (n + 1 + i)).prod *
        ((List.range j).map fun i => fallingWord e (n + i) k).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : Commute (e (n + 1 + j)) ((List.range j).map fun i => fallingWord e (n + i) k).prod :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        have hi := List.mem_range.1 hi
        exact commute_fallingWord fun l hl => (he _ _ (by omega) (by omega)).symm
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_singleton]
    rw [ih, mul_assoc, mul_assoc, ← mul_assoc _ (e (n + 1 + j)), ← h.eq, mul_assoc]

end Words

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {d : ℝ} {e : ℕ → 𝔄}

/-- The projection of `k` steps lies in every subalgebra that contains its letters. -/
theorem multiStepJonesProjection_mem {S : Subalgebra ℂ 𝔄} {m k : ℕ}
    (h : ∀ i, m + 1 ≤ i → i + 1 ≤ m + 2 * k → e i ∈ S) :
    multiStepJonesProjection (d : ℂ) e m k ∈ S := by
  refine S.smul_mem (list_prod_mem fun y hy => ?_) _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  refine list_prod_mem fun z hz => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
  have hi := List.mem_range.1 hi
  have hj := List.mem_range.1 hj
  exact h _ (by omega) (by omega)

/-- The recursion for the projection of `k` steps. -/
theorem multiStepJonesProjection_succ (he : ∀ i l, 1 ≤ i → i + 2 ≤ l → e i * e l = e l * e i)
    (m k : ℕ) : multiStepJonesProjection (d : ℂ) e m (k + 1) = ((d : ℂ) ^ 2) ^ k •
      (((List.range k).map fun i => e (m + k + 1 + i)).prod *
        (e (m + k + k + 1) * multiStepJonesProjection (d : ℂ) e m k) *
          fallingWord e (m + k + k) k) := by
  have h1 : ∀ i, ((List.range (k + 1)).map fun j => e (m + (k + 1) + i - j)).prod =
      e (m + k + 1 + i) * fallingWord e (m + k + i) k := fun i => by
    have := fallingWord_succ e (m + k + i) k
    rw [add_right_comm (m + k) i 1] at this
    rw [← this]
    rfl
  have h2 : (d : ℂ) ^ ((k + 1) * (k + 1 - 1)) = ((d : ℂ) ^ 2) ^ k * (d : ℂ) ^ (k * (k - 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    cases k with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [multiStepJonesProjection, h2, mul_smul, multiStepJonesProjection, funext h1,
    prod_mul_fallingWord (by omega) he, List.range_succ, List.map_append, List.prod_append,
    List.map_append, List.prod_append]
  simp only [List.map_singleton, List.prod_singleton, mul_smul_comm, smul_mul_assoc, mul_assoc,
    add_right_comm (m + k) 1 k]
  rfl

variable [StarRing 𝔄] [StarModule ℂ 𝔄]

/-- The laws of a tower of star-algebras `T 0 ⊆ T 1 ⊆ ⋯` with the trace `tr` and the Jones
projections `e 1, e 2, …` of index `d ^ 2` on which the projection of several steps rests. -/
structure IsMarkovTower (T : ℕ → StarSubalgebra ℂ 𝔄) (e : ℕ → 𝔄) (tr : 𝔄 →ₗ[ℂ] ℂ) (d : ℝ) :
    Prop where
  /-- The modulus is positive. -/
  modulus_pos : 0 < d
  /-- The algebras increase. -/
  mono : Monotone T
  /-- The trace property, on each algebra. -/
  tr_mul_comm : ∀ k, ∀ x ∈ T k, ∀ y ∈ T k, tr (x * y) = tr (y * x)
  /-- The Jones projection `e (k + 1)` lies in `T (k + 2)`. -/
  e_mem : ∀ k, e (k + 1) ∈ T (k + 2)
  /-- The Jones projections are projections. -/
  e_isStarProjection : ∀ k, IsStarProjection (e (k + 1))
  /-- The Jones projection `e (k + 1)` commutes with `T k`. -/
  e_commute : ∀ k, ∀ x ∈ T k, e (k + 1) * x = x * e (k + 1)
  /-- One of the Temperley-Lieb relations. -/
  e_succ_mul_e_mul_e_succ : ∀ k, e (k + 2) * e (k + 1) * e (k + 2) = ((d : ℂ)⁻¹ ^ 2) • e (k + 2)
  /-- The Jones projection `e (k + 1)` implements the conditional expectation of `T (k + 1)` onto
  `T k`. -/
  e_mul_mul_e : ∀ k, ∀ x ∈ T (k + 1), ∃ y ∈ T k,
    (∀ z ∈ T k, tr (y * z) = tr (x * z)) ∧ e (k + 1) * x * e (k + 1) = y * e (k + 1)
  /-- The Markov property of the trace. -/
  markov : ∀ k, ∀ x ∈ T (k + 1), tr (x * e (k + 1)) = (d : ℂ)⁻¹ ^ 2 * tr x

namespace IsMarkovTower

variable {T : ℕ → StarSubalgebra ℂ 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ} (h : IsMarkovTower T e tr d)

include h

/-- The Jones projection `e k` commutes with the algebras two steps below. -/
theorem e_mul_comm_of_mem {j k : ℕ} (hjk : j + 1 ≤ k) {x : 𝔄} (hx : x ∈ T j) :
    e k * x = x * e k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  exact h.e_commute k x (h.mono (by omega) hx)

/-- The Jones projection `e i` lies in the algebras from `T (i + 1)` on. -/
theorem e_mem_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i + 1 ≤ j) : e i ∈ T j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.mono (by omega) (h.e_mem i)

/-- Jones projections whose indices differ by at least two commute. -/
theorem e_mul_comm (i l : ℕ) (hi : 1 ≤ i) (hl : i + 2 ≤ l) : e i * e l = e l * e i :=
  (h.e_mul_comm_of_mem (j := i + 1) (by omega) (h.e_mem_of_le hi le_rfl)).symm

/-- The adjoint of the word `e (n + k) * ⋯ * e (n + 1)` is the word with rising indices. -/
theorem star_fallingWord (n k : ℕ) :
    star (fallingWord e (n + k) k) = ((List.range k).map fun i => e (n + 1 + i)).prod := by
  induction k with
  | zero => simp [fallingWord_zero]
  | succ k ih =>
    rw [← add_assoc, fallingWord_succ, star_mul, ih,
      (h.e_isStarProjection (n + k)).isSelfAdjoint.star_eq, List.range_succ, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, add_right_comm n k 1]

/-- The word `e (n + k) * ⋯ * e (n + 1)` lies in `T (n + k + 1)`. -/
theorem fallingWord_mem (n k : ℕ) : fallingWord e (n + k) k ∈ T (n + k + 1) := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [← add_assoc, fallingWord_succ]
    exact mul_mem (h.e_mem (n + k)) (h.mono (by omega) ih)

/-- The projection of `k` steps lies in `T (m + 2 * k)`. -/
theorem multiStepJonesProjection_mem (m k : ℕ) :
    multiStepJonesProjection (d : ℂ) e m k ∈ T (m + 2 * k) :=
  Published3.multiStepJonesProjection_mem (S := (T (m + 2 * k)).toSubalgebra) fun i hi hk =>
    h.e_mem_of_le (by omega) hk

/-- The recursion for the projection of `k` steps. -/
theorem multiStepJonesProjection_succ (m k : ℕ) :
    multiStepJonesProjection (d : ℂ) e m (k + 1) = ((d : ℂ) ^ 2) ^ k •
      (star (fallingWord e (m + k + k) k) *
        (e (m + k + k + 1) * multiStepJonesProjection (d : ℂ) e m k) *
          fallingWord e (m + k + k) k) := by
  rw [Published3.multiStepJonesProjection_succ h.e_mul_comm, h.star_fallingWord]

/-- Compression by the word `e (n + k + 1) * ⋯ * e (n + 1)` is compression by `e (n + 1)`, up to the
factor `d ^ (-2 * k)`. -/
theorem e_mul_fallingWord_mul (n k : ℕ) {x y : 𝔄} (hy : y ∈ T n)
    (hxy : e (n + 1) * x * e (n + 1) = y * e (n + 1)) :
    e (n + k + 1) * (fallingWord e (n + k) k * x * star (fallingWord e (n + k) k)) * e (n + k + 1) =
      ((d : ℂ)⁻¹ ^ 2) ^ k • (y * e (n + k + 1)) := by
  induction k with
  | zero => simpa [fallingWord_zero] using hxy
  | succ k ih =>
    have hc : e (n + k + 2) * y = y * e (n + k + 2) := h.e_mul_comm_of_mem (by omega) hy
    have hs := (h.e_isStarProjection (n + k)).isSelfAdjoint.star_eq
    calc e (n + k + 2) * (fallingWord e (n + (k + 1)) (k + 1) * x *
            star (fallingWord e (n + (k + 1)) (k + 1))) * e (n + k + 2)
        = e (n + k + 2) * (e (n + k + 1) * (fallingWord e (n + k) k * x *
            star (fallingWord e (n + k) k)) * e (n + k + 1)) * e (n + k + 2) := by
          rw [← add_assoc n k 1, fallingWord_succ, star_mul, hs]
          simp only [mul_assoc]
      _ = ((d : ℂ)⁻¹ ^ 2) ^ k • (y * (e (n + k + 2) * e (n + k + 1) * e (n + k + 2))) := by
          rw [ih, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hc]
          simp only [mul_assoc]
      _ = _ := by
          rw [h.e_succ_mul_e_mul_e_succ (n + k), mul_smul_comm, smul_smul, pow_succ]
          rfl

/-- The factor in the recursion cancels the one that a compression brings in. -/
theorem sq_pow_mul_inv_sq_pow (k : ℕ) : ((d : ℂ) ^ 2) ^ k * ((d : ℂ)⁻¹ ^ 2) ^ k = 1 := by
  rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 h.modulus_pos.ne'), one_pow,
    one_pow]

/-- If `e (m + k + 1)` compresses `x` to `y`, and the projection of `k` steps `y` to `z`, then the
projection of `k + 1` steps compresses `x` to `z`. -/
theorem multiStepJonesProjection_succ_mul_mul (m k : ℕ) {x y z : 𝔄} (hy : y ∈ T (m + k))
    (hz : z ∈ T m) (hxy : e (m + k + 1) * x * e (m + k + 1) = y * e (m + k + 1))
    (hyz : multiStepJonesProjection (d : ℂ) e m k * y * multiStepJonesProjection (d : ℂ) e m k =
      z * multiStepJonesProjection (d : ℂ) e m k) :
    multiStepJonesProjection (d : ℂ) e m (k + 1) * x *
        multiStepJonesProjection (d : ℂ) e m (k + 1) =
      z * multiStepJonesProjection (d : ℂ) e m (k + 1) := by
  have hef := h.e_mul_comm_of_mem (k := m + k + k + 1) (by omega)
    (h.multiStepJonesProjection_mem m k)
  have hzD : Commute z (star (fallingWord e (m + k + k) k)) := by
    rw [h.star_fallingWord]
    exact Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact (h.e_mul_comm_of_mem (by omega) hz).symm
  have key := h.e_mul_fallingWord_mul (m + k) k hy hxy
  rw [h.multiStepJonesProjection_succ]
  set f := multiStepJonesProjection (d : ℂ) e m k
  set D := fallingWord e (m + k + k) k
  set p := e (m + k + k + 1)
  set c := ((d : ℂ) ^ 2) ^ k
  calc (c • (star D * (p * f) * D)) * x * (c • (star D * (p * f) * D))
      = c • c • (star D * (p * f) * D * x * (star D * (p * f) * D)) := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = c • c • (star D * (f * p) * D * x * (star D * (p * f) * D)) := by rw [← hef]
    _ = c • c • (star D * f * (p * (D * x * star D) * p) * f * D) := by simp only [mul_assoc]
    _ = c • (star D * f * (y * p) * f * D) := by
        rw [key, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul c (((d : ℂ)⁻¹ ^ 2) ^ k),
          h.sq_pow_mul_inv_sq_pow, one_smul]
    _ = c • (star D * (f * y * (p * f)) * D) := by simp only [mul_assoc]
    _ = c • (star D * (f * y * f * p) * D) := by
        rw [hef]
        simp only [mul_assoc]
    _ = c • (star D * z * (f * p) * D) := by
        rw [hyz]
        simp only [mul_assoc]
    _ = z * c • (star D * (p * f) * D) := by
        rw [← hzD.eq, hef, mul_smul_comm]
        simp only [mul_assoc]

/-- **The projection of `k` steps is a projection.** -/
theorem isStarProjection_multiStepJonesProjection (m k : ℕ) :
    IsStarProjection (multiStepJonesProjection (d : ℂ) e m k) := by
  induction k with
  | zero =>
    rw [show multiStepJonesProjection (d : ℂ) e m 0 = 1 by simp [multiStepJonesProjection]]
    exact .one _
  | succ k ih =>
    constructor
    · have h1 := h.multiStepJonesProjection_succ_mul_mul m k (one_mem _) (one_mem _) (x := 1)
        (by rw [mul_one, one_mul, (h.e_isStarProjection (m + k)).isIdempotentElem.eq])
        (by rw [mul_one, one_mul, ih.isIdempotentElem.eq])
      rwa [mul_one, one_mul] at h1
    · have h1 := h.e_mul_comm_of_mem (k := m + k + k + 1) (by omega)
        (h.multiStepJonesProjection_mem m k)
      have hs := (h.e_isStarProjection (m + k + k)).isSelfAdjoint.star_eq
      rw [isSelfAdjoint_iff, h.multiStepJonesProjection_succ, star_smul, star_mul, star_mul,
        star_mul, star_star, ih.isSelfAdjoint.star_eq, hs, ← h1]
      simp [mul_assoc]

/-- **The projection of `k` steps implements the conditional expectation** of `T (m + k)` onto
`T m`. -/
theorem exists_multiStepJonesProjection_mul_mul (m k : ℕ) {x : 𝔄} (hx : x ∈ T (m + k)) :
    ∃ y ∈ T m, (∀ z ∈ T m, tr (y * z) = tr (x * z)) ∧
      multiStepJonesProjection (d : ℂ) e m k * x * multiStepJonesProjection (d : ℂ) e m k =
        y * multiStepJonesProjection (d : ℂ) e m k := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, fun _ _ => rfl, by simp [multiStepJonesProjection]⟩
  | succ k ih =>
    obtain ⟨y, hy, hy1, hy2⟩ := h.e_mul_mul_e (m + k) x hx
    obtain ⟨z, hz, hz1, hz2⟩ := ih hy
    exact ⟨z, hz, fun w hw => (hz1 w hw).trans (hy1 w (h.mono (by omega) hw)),
      h.multiStepJonesProjection_succ_mul_mul m k hy hz hy2 hz2⟩

/-- The trace of the projection of `k` steps against `T m`. -/
theorem tr_multiStepJonesProjection_mul_of_mem (m k : ℕ) {z : 𝔄} (hz : z ∈ T m) :
    tr (multiStepJonesProjection (d : ℂ) e m k * z) = ((d : ℂ)⁻¹ ^ 2) ^ k * tr z := by
  induction k with
  | zero => simp [multiStepJonesProjection]
  | succ k ih =>
    have hf := h.multiStepJonesProjection_mem m k
    have hfz : multiStepJonesProjection (d : ℂ) e m k * z ∈ T (m + k + k + 1) :=
      mul_mem (h.mono (by omega) hf) (h.mono (by omega) hz)
    have hef := h.e_mul_comm_of_mem (k := m + k + k + 1) (by omega) hf
    have hez := h.e_mul_comm_of_mem (k := m + k + k + 1) (by omega) hz
    have hee := (h.e_isStarProjection (m + k + k)).isIdempotentElem.eq
    have hzD : Commute z (fallingWord e (m + k + k) k) := commute_fallingWord fun j hj =>
      (h.e_mul_comm_of_mem (by omega) hz).symm
    have key := h.e_mul_fallingWord_mul (m + k) k (x := 1) (one_mem _)
      (by rw [mul_one, one_mul, (h.e_isStarProjection (m + k)).isIdempotentElem.eq])
    rw [mul_one, one_mul] at key
    have hm := h.markov (m + k + k) _ hfz
    have hp : e (m + k + k + 1) ∈ T (m + k + k + 2) := h.e_mem (m + k + k)
    have hD : fallingWord e (m + k + k) k ∈ T (m + k + k + 2) :=
      h.mono (by omega) (h.fallingWord_mem (m + k) k)
    replace hfz : multiStepJonesProjection (d : ℂ) e m k * z ∈ T (m + k + k + 2) :=
      h.mono (by omega) hfz
    rw [h.multiStepJonesProjection_succ]
    set f := multiStepJonesProjection (d : ℂ) e m k
    set D := fallingWord e (m + k + k) k
    set p := e (m + k + k + 1)
    set c := ((d : ℂ) ^ 2) ^ k
    have h1 : p * f * z = f * z * p := by rw [hef, mul_assoc, hez, mul_assoc]
    calc tr (c • (star D * (p * f) * D) * z)
        = c * tr (star D * (p * (f * z) * D)) := by
          rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc _ D z, ← hzD.eq]
          simp only [mul_assoc]
      _ = c * tr (p * (f * z * p * (D * star D))) := by
          rw [h.tr_mul_comm _ _ (star_mem hD) _ (mul_mem (mul_mem hp hfz) hD), ← mul_assoc p f, h1]
          congr 2
          rw [← mul_assoc p, ← mul_assoc p (f * z), ← mul_assoc p f, h1, mul_assoc (f * z) p p, hee,
            mul_assoc]
      _ = c * tr (f * z * (p * (D * star D) * p)) := by
          rw [h.tr_mul_comm _ _ hp _ (mul_mem (mul_mem hfz hp) (mul_mem hD (star_mem hD)))]
          simp only [mul_assoc]
      _ = tr (f * z * p) := by
          rw [key, mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, h.sq_pow_mul_inv_sq_pow,
            one_mul]
      _ = _ := by rw [hm, ih, pow_succ']; ring

/-- **The Markov property** of the projection of `k` steps. -/
theorem tr_multiStepJonesProjection_mul (m k : ℕ) {x : 𝔄} (hx : x ∈ T (m + k)) :
    tr (multiStepJonesProjection (d : ℂ) e m k * x) = ((d : ℂ)⁻¹ ^ 2) ^ k * tr x := by
  have hf := (h.isStarProjection_multiStepJonesProjection m k).isIdempotentElem.eq
  obtain ⟨y, hy, hy1, hy2⟩ := h.exists_multiStepJonesProjection_mul_mul m k hx
  have hfT := h.multiStepJonesProjection_mem m k
  have h1 := hy1 1 (one_mem _)
  rw [mul_one, mul_one] at h1
  rw [← hf, mul_assoc, h.tr_mul_comm _ _ hfT _ (mul_mem hfT (h.mono (by omega) hx)), hy2,
    h.tr_mul_comm _ _ (h.mono (by omega) hy) _ hfT,
    h.tr_multiStepJonesProjection_mul_of_mem m k hy, h1]

end IsMarkovTower

/-- The Jones tower of a subfactor has these laws. -/
theorem isMarkovTower_of_isAlgebraicJonesTower {T : ℕ → StarSubalgebra ℂ 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ}
    (h : Subfactor.IsAlgebraicJonesTower T e tr) (hd : 0 < d) (he : tr (e 1) = (d : ℂ)⁻¹ ^ 2) :
    IsMarkovTower T e tr d where
  modulus_pos := hd
  mono := monotone_nat_of_le_succ h.mono
  tr_mul_comm := h.tr_mul_comm
  e_mem := h.e_mem
  e_isStarProjection := h.e_isStarProjection
  e_commute k _ := h.e_commute k
  e_succ_mul_e_mul_e_succ k := he ▸ h.e_succ_mul_e_mul_e_succ k
  e_mul_mul_e := h.e_mul_mul_e
  markov := he ▸ h.markov

/-- The first row of a λ-lattice has these laws. -/
theorem isMarkovTower_lambdaLattice (L : LambdaLattice 𝔄) :
    IsMarkovTower (L.alg 0) L.e L.tr L.modulus where
  modulus_pos := L.modulus_pos
  mono := fun i j hij => L.alg_mono 0 i 0 j le_rfl hij
  tr_mul_comm _ x _ y _ := L.tr_mul_comm x y
  e_mem k := L.alg_mono k (k + 2) 0 (k + 2) (Nat.zero_le k) le_rfl (L.e_mem (k + 1) (by omega))
  e_isStarProjection k := L.e_isStarProjection (k + 1) (by omega)
  e_commute k _ hx := L.e_mul_comm_of_mem le_rfl hx
  e_succ_mul_e_mul_e_succ k := L.e_succ_mul_e_mul_e_succ (k + 1) (by omega)
  e_mul_mul_e k x hx := ⟨L.cond 0 k x, L.cond_mem 0 k x, fun z hz => L.tr_cond_mul 0 k x z hz,
    L.e_mul_mul_e 0 (k + 1) (by omega) x hx⟩
  markov k _ hx := L.tr_mul_e (by omega) hx

end Published3
