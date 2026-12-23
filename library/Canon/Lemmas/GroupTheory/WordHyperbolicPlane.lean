/-
The lattice of the plane is not word-hyperbolic.
-/
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The lattice of the plane is not word-hyperbolic

For every finite generating set a generator `a` of largest Euclidean norm and the next generator
`b` on the boundary of the convex hull carry a linear function that is largest at both. So the
two ways round the parallelogram on `n a` and `n b` are geodesics far apart.
-/

namespace Group

open SimpleGraph

/-- The homomorphism `v ↦ m v₁ + k v₂` on the lattice of the plane. -/
def planeForm (m k : ℤ) : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    (AddMonoidHom.mk' (fun v : ℤ × ℤ => m * v.1 + k * v.2) fun x y => by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)

@[simp]
theorem toAdd_planeForm (m k : ℤ) (v : Multiplicative (ℤ × ℤ)) :
    (planeForm m k v).toAdd = m * v.toAdd.1 + k * v.toAdd.2 := rfl

/-- A finite generating set of the lattice has two independent elements `a`, `b`, up to sign, and
a linear function that takes its largest absolute value over the set at both. -/
theorem exists_supporting_pair {S : Set (Multiplicative (ℤ × ℤ))} (hf : S.Finite)
    (hS : Subgroup.closure S = ⊤) :
    ∃ a b : Multiplicative (ℤ × ℤ), (a ∈ S ∨ a⁻¹ ∈ S) ∧ (b ∈ S ∨ b⁻¹ ∈ S) ∧
      a.toAdd.1 * b.toAdd.2 - a.toAdd.2 * b.toAdd.1 ≠ 0 ∧
      ∃ m k M : ℤ, 0 < M ∧ (planeForm m k a).toAdd = M ∧ (planeForm m k b).toAdd = M ∧
        ∀ s ∈ S, |(planeForm m k s).toAdd| ≤ M := by
  classical
  set T : Finset (Multiplicative (ℤ × ℤ)) := hf.toFinset ∪ hf.toFinset.image (·⁻¹) with hT
  have memT : ∀ v, v ∈ T ↔ v ∈ S ∨ v⁻¹ ∈ S := fun v => by simp [hT, inv_eq_iff_eq_inv]
  have negT : ∀ v, v ∈ T → v⁻¹ ∈ T := fun v hv => by
    rw [memT] at hv ⊢
    simpa [or_comm] using hv
  have hTne : T.Nonempty := by
    obtain ⟨s, hs⟩ : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Subgroup.closure_empty] at hS
      exact bot_ne_top hS
    exact ⟨s, (memT s).2 (Or.inl hs)⟩
  let N : Multiplicative (ℤ × ℤ) → ℤ := fun v => v.toAdd.1 ^ 2 + v.toAdd.2 ^ 2
  obtain ⟨a, haT, hamax⟩ := T.exists_max_image N hTne
  set p := a.toAdd.1 with hp
  set q := a.toAdd.2 with hq
  let u : Multiplicative (ℤ × ℤ) → ℤ := fun v => p * v.toAdd.1 + q * v.toAdd.2
  let w : Multiplicative (ℤ × ℤ) → ℤ := fun v => p * v.toAdd.2 - q * v.toAdd.1
  -- some element of `T` lies strictly to the left of `a`
  have hW : (T.filter fun v => 0 < w v).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h0 : ∀ s ∈ S, w s = 0 := fun s hs => by
      have h1 := h ((memT s).2 (Or.inl hs))
      have h2 := h (negT s ((memT s).2 (Or.inl hs)))
      simp only [w, not_lt, toAdd_inv, Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢
      linarith
    have hker : Subgroup.closure S ≤ (planeForm (-q) p).ker := by
      refine (Subgroup.closure_le _).2 fun s hs => MonoidHom.mem_ker.2 ?_
      refine Multiplicative.toAdd.injective ?_
      rw [toAdd_planeForm, toAdd_one]
      linarith [h0 s hs]
    rw [hS] at hker
    have e1 := congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.1 (hker (Subgroup.mem_top (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))))))
    have e2 := congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.1 (hker (Subgroup.mem_top (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))))
    simp at e1 e2
    -- then `a` is zero, so all of `T` is
    have hz : ∀ s ∈ S, s = 1 := fun s hs => by
      have := hamax s ((memT s).2 (Or.inl hs))
      simp only [N, ← hp, ← hq, e1, e2] at this
      refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_) <;> simp only [toAdd_one] <;>
        simp only [Prod.fst_zero, Prod.snd_zero] <;>
        nlinarith [sq_nonneg s.toAdd.1, sq_nonneg s.toAdd.2]
    have : (Subgroup.closure S) = ⊥ := (Subgroup.closure_eq_bot_iff).2 fun s hs => hz s hs
    exact bot_ne_top (this.symm.trans hS)
  -- among these, the neighbour `b` of `a` on the boundary of the hull
  obtain ⟨b, hb, hbmin⟩ := (T.filter fun v => 0 < w v).exists_min_image
    (fun v => ((N a - u v : ℤ) : ℚ) / (w v : ℚ)) hW
  rw [Finset.mem_filter] at hb
  obtain ⟨hbT, hwb⟩ := hb
  have hua : ∀ v ∈ T, u v ≤ N a := fun v hv => by
    have := hamax v hv
    simp only [N, u, ← hp, ← hq] at this ⊢
    nlinarith [sq_nonneg (p - v.toAdd.1), sq_nonneg (q - v.toAdd.2)]
  set c := N a - u b with hc
  have hc0 : 0 ≤ c := sub_nonneg.2 (hua b hbT)
  have hNa : 0 < N a := by
    simp only [N, ← hp, ← hq]
    by_contra h
    have h1 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have h2 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    simp [w, h1, h2] at hwb
  set φ := planeForm (w b * p - c * q) (w b * q + c * p) with hφ
  have hval : ∀ v, (φ v).toAdd = w b * u v + c * w v := fun v => by
    simp only [hφ, toAdd_planeForm, u, w]
    ring
  have hle : ∀ v ∈ T, (φ v).toAdd ≤ N a * w b := fun v hv => by
    rw [hval]
    by_cases hwv : 0 < w v
    · have h := hbmin v (Finset.mem_filter.2 ⟨hv, hwv⟩)
      rw [div_le_div_iff₀ (by exact_mod_cast hwb) (by exact_mod_cast hwv)] at h
      have h' : c * w v ≤ (N a - u v) * w b := by exact_mod_cast h
      nlinarith
    · push Not at hwv
      nlinarith [hua v hv, mul_nonneg hc0 (neg_nonneg.2 hwv)]
  refine ⟨a, b, (memT a).1 haT, (memT b).1 hbT, ?_, _, _, N a * w b, mul_pos hNa hwb, ?_, ?_,
    fun s hs => abs_le.2 ⟨?_, hle s ((memT s).2 (Or.inl hs))⟩⟩
  · simp only [w] at hwb
    exact ne_of_gt hwb
  · rw [← hφ, hval]
    simp only [u, w, N, ← hp, ← hq]
    ring
  · rw [← hφ, hval, hc]
    ring
  · have := hle _ (negT s ((memT s).2 (Or.inl hs)))
    rw [map_inv, toAdd_inv] at this
    linarith

/-- **The lattice of the plane is not word-hyperbolic**, whatever finite generating set is
taken. -/
theorem not_isWordHyperbolic_plane : ¬IsWordHyperbolic (Multiplicative (ℤ × ℤ)) := by
  rw [isWordHyperbolic_iff_exists_isCentredHyperbolic]
  rintro ⟨S, hf, hS, k, hconn, hk⟩
  obtain ⟨a, b, ha, hb, hdet, m, l, M, hM, haM, hbM, hsM⟩ := exists_supporting_pair hf hS
  set D := a.toAdd.1 * b.toAdd.2 - a.toAdd.2 * b.toAdd.1 with hD
  -- the two coordinate functions in the basis `a`, `b`, up to the factor `D`
  let A := planeForm b.toAdd.2 (-b.toAdd.1)
  let B := planeForm (-a.toAdd.2) a.toAdd.1
  obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ s ∈ S, |(A s).toAdd| ≤ L ∧ |(B s).toAdd| ≤ L := by
    obtain ⟨L₁, hL₁⟩ := (hf.image fun s => |(A s).toAdd|).bddAbove
    obtain ⟨L₂, hL₂⟩ := (hf.image fun s => |(B s).toAdd|).bddAbove
    exact ⟨max L₁ L₂, fun s hs => ⟨(hL₁ ⟨s, hs, rfl⟩).trans (le_max_left _ _),
      (hL₂ ⟨s, hs, rfl⟩).trans (le_max_right _ _)⟩⟩
  have hA : ∀ x y, |(A y).toAdd - (A x).toAdd| ≤ L * (mulCayley S).dist x y := fun x y => by
    have := abs_map_inv_mul_le_mul_dist hS A (fun s hs => (hL s hs).1) x y
    rwa [map_mul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_sub] at this
  have hB : ∀ x y, |(B y).toAdd - (B x).toAdd| ≤ L * (mulCayley S).dist x y := fun x y => by
    have := abs_map_inv_mul_le_mul_dist hS B (fun s hs => (hL s hs).2) x y
    rwa [map_mul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_sub] at this
  have hAa : (A a).toAdd = D := by simp [A, hD]; ring
  have hAb : (A b).toAdd = 0 := by simp [A]; ring
  have hBa : (B a).toAdd = 0 := by simp [B]; ring
  have hBb : (B b).toAdd = D := by simp [B, hD]; ring
  have coordA : ∀ i j : ℕ, (A (a ^ i * b ^ j)).toAdd = i * D := fun i j => by
    simp [map_mul, map_pow, toAdd_pow, hAa, hAb]
  have coordB : ∀ i j : ℕ, (B (a ^ i * b ^ j)).toAdd = j * D := fun i j => by
    simp [map_mul, map_pow, toAdd_pow, hBa, hBb]
  -- a large parallelogram
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 0 ≤ k → ⌊k⌋₊ ≤ d := ⟨⌊k⌋₊, fun _ => le_rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 * (L.natAbs * d) < n := ⟨_, Nat.lt_succ_self _⟩
  have far : ∀ i j : ℕ, (planeForm m l (a ^ i * b ^ j)).toAdd = (i + j : ℤ) * M := fun i j => by
    rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, haM, hbM]
    simp
    ring
  have geo : ∀ {i j i' j' : ℕ} (w : (mulCayley S).Walk (a ^ i * b ^ j) (a ^ i' * b ^ j')) (e : ℕ),
      |((i' + j' : ℤ) - (i + j))| = e → w.length ≤ e →
        w.length = (mulCayley S).dist (a ^ i * b ^ j) (a ^ i' * b ^ j') := by
    intro i j i' j' w e he hw
    refine le_antisymm (hw.trans ?_) (dist_le w)
    have h := abs_map_inv_mul_le_mul_dist hS (planeForm m l) hsM (a ^ i * b ^ j) (a ^ i' * b ^ j')
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, far, far, neg_add_eq_sub, ← sub_mul, abs_mul,
      abs_of_pos hM, he, mul_comm M] at h
    exact_mod_cast le_of_mul_le_mul_right h hM
  obtain ⟨p₁, hp₁, hs₁⟩ := exists_walk_pow ha (1 : Multiplicative (ℤ × ℤ)) n
  obtain ⟨p₂, hp₂, hs₂⟩ := exists_walk_pow hb (1 * a ^ n) n
  obtain ⟨q, hq, hsq⟩ := exists_walk_pow ha (b ^ n) n
  obtain ⟨r, hr, hsr⟩ := exists_walk_pow hb (1 : Multiplicative (ℤ × ℤ)) n
  let P : (mulCayley S).Walk (a ^ 0 * b ^ 0) (a ^ n * b ^ n) :=
    (p₁.append p₂).copy (by simp) (by simp)
  let Q : (mulCayley S).Walk (a ^ n * b ^ n) (a ^ 0 * b ^ n) :=
    (q.copy (v' := a ^ n * b ^ n) rfl (mul_comm _ _)).reverse.copy rfl (by simp)
  let R : (mulCayley S).Walk (a ^ 0 * b ^ n) (a ^ 0 * b ^ 0) :=
    r.reverse.copy (by simp) (by simp)
  obtain ⟨c, ⟨x, hx, hcx⟩, ⟨y, hy, hcy⟩, ⟨z, hz, hcz⟩⟩ := hk _ _ _ P Q R
    (geo P (2 * n) (by push_cast; rw [abs_of_nonneg (by linarith)]; ring)
      (by simp [P]; omega))
    (geo Q n (by push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring)
      (by simp [Q]; omega))
    (geo R n (by push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring)
      (by simp [R]; omega))
  have hk0 : (0 : ℝ) ≤ k := (Nat.cast_nonneg _).trans hcx
  have near : ∀ v, ((mulCayley S).dist c v : ℝ) ≤ k → (mulCayley S).dist c v ≤ d := fun v hv =>
    (Nat.le_floor hv).trans (hd hk0)
  have hxy : (mulCayley S).dist x y ≤ 2 * d := by
    have := hconn.dist_triangle (u := x) (v := c) (w := y)
    have hcomm : (mulCayley S).dist x c = (mulCayley S).dist c x := dist_comm
    linarith [near x hcx, near y hcy]
  have hxz : (mulCayley S).dist x z ≤ 2 * d := by
    have := hconn.dist_triangle (u := x) (v := c) (w := z)
    have hcomm : (mulCayley S).dist x c = (mulCayley S).dist c x := dist_comm
    linarith [near x hcx, near z hcz]
  obtain ⟨j, hj, rfl⟩ : ∃ j ≤ n, z = a ^ 0 * b ^ j := by
    simp only [R, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hz
    obtain ⟨j, hj, rfl⟩ := hsr z hz
    exact ⟨j, hj, by simp⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i ≤ n, y = a ^ i * b ^ n := by
    simp only [Q, Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hy
    obtain ⟨i, hi, rfl⟩ := hsq y hy
    exact ⟨i, hi, mul_comm _ _⟩
  have hAxz := hA x (a ^ 0 * b ^ j)
  have hBxy := hB x (a ^ i * b ^ n)
  rw [coordA] at hAxz
  rw [coordB] at hBxy
  have hD1 : 1 ≤ |D| := Int.one_le_abs hdet
  have big : ∀ (t : ℤ) (δ : ℕ), δ ≤ 2 * d → |t| = (n : ℤ) * |D| → |t| ≤ L * δ → False := by
    intro t δ hδ ht hle
    have h1 : (n : ℤ) ≤ |t| := by
      rw [ht]
      exact le_mul_of_one_le_right (Int.natCast_nonneg n) hD1
    have h2 : L * δ ≤ (L.natAbs : ℤ) * (2 * d : ℕ) := by
      refine (mul_le_mul_of_nonneg_right (Int.le_natAbs) (Int.natCast_nonneg δ)).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hδ) (Int.natCast_nonneg _)
    have h3 : (n : ℤ) ≤ ((L.natAbs * (2 * d) : ℕ) : ℤ) := by push_cast at h2 ⊢; linarith
    have : n ≤ L.natAbs * (2 * d) := by exact_mod_cast h3
    have : L.natAbs * (2 * d) = 2 * (L.natAbs * d) := by ring
    omega
  simp only [P, Walk.support_copy, Walk.mem_support_append_iff] at hx
  rcases hx with hx | hx
  · obtain ⟨i', -, rfl⟩ := hs₁ x hx
    refine big _ _ hxy ?_ hBxy
    rw [map_mul, map_one, one_mul, map_pow, toAdd_pow, hBa]
    simp [abs_mul]
  · obtain ⟨j', -, rfl⟩ := hs₂ x hx
    refine big _ _ hxz ?_ hAxz
    rw [one_mul, coordA]
    simp [abs_mul]

end Group
