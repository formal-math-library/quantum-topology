import Canon.Lemmas.Braid.CableGen
import Canon.Lemmas.JonesRep.Rep

/-!
# Cables in the path model

The strands of the path model on `m * n` strands are grouped into `n` cables of `m` strands: the
cable `k` consists of the strands `m k, …, m k + m - 1`. This file defines

* `JonesRep.Cable.fineGen`, `JonesRep.Cable.fineTL`: the unitary braid matrices and the
  Temperley–Lieb matrices of a sector as families indexed by the natural numbers;
* `JonesRep.Cable.cableBraid r m n ℓ k`: the matrix that crosses the cable `k` with the cable
  `k + 1`, a product of `m * m` braid matrices;
* `JonesRep.Cable.cableSpace r m n ℓ`: the vectors killed by every Temperley–Lieb matrix that
  acts inside a cable (the image of the tensor power of the Jones–Wenzl idempotent);

and proves that the cable crossings are unitary, satisfy the braid relations, preserve the cable
space, move the Temperley–Lieb matrices of the two cables that they cross, and act by the scalar
`A^{-m²}` on the vectors killed by all Temperley–Lieb matrices of the two cables.
-/

namespace ArtinFamily

variable {G H : Type*} [Group G] [Group H] {s : ℕ → G} {M : ℕ}

/-- The braid relations are preserved by homomorphisms. -/
lemma Rel.map (h : Rel s M) (f : G →* H) : Rel (fun i => f (s i)) M where
  comm i j hij hj := by rw [← map_mul, ← map_mul, h.comm i j hij hj]
  braid i hi := by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, h.braid i hi]

end ArtinFamily

namespace JonesRep.Cable

open Braid ArtinFamily Matrix

variable {r N ℓ : ℕ}

/-- The unitary braid matrices of a sector of the path model as a family indexed by the natural
numbers: the member `i < N - 1` is the matrix of the Artin generator `σ i`, the others are the
identity. -/
noncomputable def fineGen (r N ℓ : ℕ) (i : ℕ) : Matrix.unitaryGroup (Path r N ℓ) ℂ :=
  sectorHom r N ℓ (BraidGroup.σNat N i)

/-- The braid matrices satisfy the braid relations. -/
theorem fineGen_rel (r N ℓ : ℕ) : Rel (fineGen r N ℓ) (N - 1) :=
  (BraidGroup.σNat_rel N).map (sectorHom r N ℓ)

/-- The Temperley–Lieb matrices of a sector of the path model, with complex entries, as a family
indexed by the natural numbers: the member `i < N - 1` is `tl r N ℓ i`, the others are zero. -/
noncomputable def fineTL (r N ℓ : ℕ) (i : ℕ) : Matrix (Path r N ℓ) (Path r N ℓ) ℂ :=
  if h : i < N - 1 then (tl r N ℓ ⟨i, h⟩).map Complex.ofReal else 0

/-- For `i < N - 1` the matrix `fineTL r N ℓ i` is the Temperley–Lieb matrix `tl r N ℓ i`, with
complex entries. -/
theorem fineTL_of_lt {i : ℕ} (h : i < N - 1) :
    fineTL r N ℓ i = (tl r N ℓ ⟨i, h⟩).map Complex.ofReal :=
  dif_pos h

/-- For `N - 1 ≤ i` the matrix `fineTL r N ℓ i` is zero. -/
theorem fineTL_of_le {i : ℕ} (h : N - 1 ≤ i) : fineTL r N ℓ i = 0 :=
  dif_neg (by omega)

/-- The braid matrix is `A E_i + A⁻¹`. -/
theorem coe_fineGen {i : ℕ} (h : i < N - 1) :
    (fineGen r N ℓ i : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      kauffmanA r • fineTL r N ℓ i + (kauffmanA r)⁻¹ • (1 : Matrix _ _ ℂ) := by
  rw [fineGen, BraidGroup.σNat_of_lt h, sectorHom_σ, fineTL_of_lt h]
  rfl

/-- A unitary matrix that carries the braid matrix `b` to the braid matrix `a` carries the
Temperley–Lieb matrix `b` to the Temperley–Lieb matrix `a`. -/
theorem fineTL_mul_of_fineGen_mul {a b : ℕ} (ha : a < N - 1) (hb : b < N - 1)
    {X : Matrix.unitaryGroup (Path r N ℓ) ℂ} (h : fineGen r N ℓ a * X = X * fineGen r N ℓ b) :
    fineTL r N ℓ a * (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) * fineTL r N ℓ b := by
  have h1 := congrArg (fun Y : Matrix.unitaryGroup (Path r N ℓ) ℂ =>
    (Y : Matrix (Path r N ℓ) (Path r N ℓ) ℂ)) h
  simp only [Matrix.UnitaryGroup.mul_val, coe_fineGen ha, coe_fineGen hb, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h1
  have h2 := add_right_cancel h1
  have hA := kauffmanA_ne_zero r
  have h3 := congrArg (fun Y : Matrix (Path r N ℓ) (Path r N ℓ) ℂ => (kauffmanA r)⁻¹ • Y) h2
  simpa [smul_smul, inv_mul_cancel₀ hA] using h3

/-- The same for the adjoint of the unitary matrix. -/
theorem fineTL_mul_star_of_fineGen_mul {a b : ℕ} (ha : a < N - 1) (hb : b < N - 1)
    {X : Matrix.unitaryGroup (Path r N ℓ) ℂ} (h : fineGen r N ℓ a * X = X * fineGen r N ℓ b) :
    fineTL r N ℓ b * star (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      star (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) * fineTL r N ℓ a := by
  have h' : fineGen r N ℓ b * X⁻¹ = X⁻¹ * fineGen r N ℓ a := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_assoc, mul_inv_cancel, mul_one]
  exact fineTL_mul_of_fineGen_mul hb ha h'

variable {m n : ℕ}

/-- The crossing of the cable `k` with the cable `k + 1`, as a unitary matrix on a sector of the
path model on `m * n` strands. -/
noncomputable def cableUnitary (r m n ℓ k : ℕ) : Matrix.unitaryGroup (Path r (m * n) ℓ) ℂ :=
  cableGen (fineGen r (m * n) ℓ) m k

/-- The matrix that crosses the cable `k` (the strands `m k, …, m k + m - 1`) with the cable
`k + 1` in a sector of the path model on `m * n` strands: the product of the `m * m` braid
matrices of the crossing `ArtinFamily.cableGen`. It is meant for `k + 2 ≤ n`. -/
noncomputable def cableBraid (r m n ℓ k : ℕ) :
    Matrix (Path r (m * n) ℓ) (Path r (m * n) ℓ) ℂ :=
  (cableUnitary r m n ℓ k : Matrix (Path r (m * n) ℓ) (Path r (m * n) ℓ) ℂ)

/-- The matrix `cableBraid r m n ℓ k`, which crosses two neighbouring cables, is unitary. -/
theorem cableBraid_mem_unitaryGroup (r m n ℓ k : ℕ) :
    cableBraid r m n ℓ k ∈ Matrix.unitaryGroup (Path r (m * n) ℓ) ℂ :=
  (cableUnitary r m n ℓ k).2

/-- The product of the matrix `cableBraid r m n ℓ k` and its conjugate transpose is the identity. -/
theorem cableBraid_mul_star (r m n ℓ k : ℕ) :
    cableBraid r m n ℓ k * star (cableBraid r m n ℓ k) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (cableBraid_mem_unitaryGroup r m n ℓ k)

/-- The product of the conjugate transpose of `cableBraid r m n ℓ k` and the matrix itself is the
identity. -/
theorem star_mul_cableBraid (r m n ℓ k : ℕ) :
    star (cableBraid r m n ℓ k) * cableBraid r m n ℓ k = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (cableBraid_mem_unitaryGroup r m n ℓ k)

/-- The bound on the strands used by the crossing of the cables `k` and `k + 1`. -/
theorem mul_add_le {m n k j : ℕ} (hk : k + j ≤ n) : m * (k + j) ≤ m * n - 1 + 1 :=
  le_trans (Nat.mul_le_mul_left m hk) (by omega)

/-- The cable crossings satisfy the braid relations. -/
theorem cableUnitary_rel (r m n ℓ : ℕ) : Rel (cableUnitary r m n ℓ) (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i j _ hj => absurd hj (by omega), fun i hi => absurd hi (by omega)⟩
  · refine (fineGen_rel r (m * n) ℓ).cableGen_rel ?_
    have e : n - 1 + 1 = n := by omega
    rw [e]
    omega

/-- The braid relation between the crossings of adjacent cables. -/
theorem cableBraid_braid {k : ℕ} (hk : k + 3 ≤ n) :
    cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) * cableBraid r m n ℓ k =
      cableBraid r m n ℓ (k + 1) * cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) := by
  have h := (cableUnitary_rel r m n ℓ).braid k (by omega)
  exact congrArg (fun Y : Matrix.unitaryGroup (Path r (m * n) ℓ) ℂ =>
    (Y : Matrix (Path r (m * n) ℓ) (Path r (m * n) ℓ) ℂ)) h

/-- Crossings of cables that are not adjacent commute. -/
theorem cableBraid_comm {k k' : ℕ} (hkk : k + 2 ≤ k') (hk : k' + 2 ≤ n) :
    cableBraid r m n ℓ k * cableBraid r m n ℓ k' =
      cableBraid r m n ℓ k' * cableBraid r m n ℓ k := by
  have h := (cableUnitary_rel r m n ℓ).comm k k' hkk (by omega)
  exact congrArg (fun Y : Matrix.unitaryGroup (Path r (m * n) ℓ) ℂ =>
    (Y : Matrix (Path r (m * n) ℓ) (Path r (m * n) ℓ) ℂ)) h

/-- A Temperley–Lieb matrix inside the cable `k` passes through the crossing of the cables `k`
and `k + 1` and comes out inside the place of the cable `k + 1`. -/
theorem fineTL_mul_cableBraid {k i : ℕ} (hk : k + 2 ≤ n) (hi : i + 1 < m) :
    fineTL r (m * n) ℓ (m * k + m + i) * cableBraid r m n ℓ k =
      cableBraid r m n ℓ k * fineTL r (m * n) ℓ (m * k + i) := by
  have h1 : m * (k + 2) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 2) = m * k + (m + m) := by ring
  exact fineTL_mul_of_fineGen_mul (by omega) (by omega)
    ((fineGen_rel r (m * n) ℓ).mul_cableGen hi (mul_add_le hk))

/-- A Temperley–Lieb matrix inside the cable `k + 1` passes through the crossing of the cables
`k` and `k + 1` and comes out inside the place of the cable `k`. -/
theorem fineTL_mul_cableBraid' {k i : ℕ} (hk : k + 2 ≤ n) (hi : i + 1 < m) :
    fineTL r (m * n) ℓ (m * k + i) * cableBraid r m n ℓ k =
      cableBraid r m n ℓ k * fineTL r (m * n) ℓ (m * k + m + i) := by
  have h1 : m * (k + 2) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 2) = m * k + (m + m) := by ring
  exact fineTL_mul_of_fineGen_mul (by omega) (by omega)
    ((fineGen_rel r (m * n) ℓ).mul_cableGen' hi (mul_add_le hk))

/-- The same for the adjoint of the crossing. -/
theorem fineTL_mul_star_cableBraid {k i : ℕ} (hk : k + 2 ≤ n) (hi : i + 1 < m) :
    fineTL r (m * n) ℓ (m * k + i) * star (cableBraid r m n ℓ k) =
      star (cableBraid r m n ℓ k) * fineTL r (m * n) ℓ (m * k + m + i) := by
  have h1 : m * (k + 2) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 2) = m * k + (m + m) := by ring
  exact fineTL_mul_star_of_fineGen_mul (by omega) (by omega)
    ((fineGen_rel r (m * n) ℓ).mul_cableGen hi (mul_add_le hk))

/-- The same for the adjoint of the crossing. -/
theorem fineTL_mul_star_cableBraid' {k i : ℕ} (hk : k + 2 ≤ n) (hi : i + 1 < m) :
    fineTL r (m * n) ℓ (m * k + m + i) * star (cableBraid r m n ℓ k) =
      star (cableBraid r m n ℓ k) * fineTL r (m * n) ℓ (m * k + i) := by
  have h1 : m * (k + 2) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 2) = m * k + (m + m) := by ring
  exact fineTL_mul_star_of_fineGen_mul (by omega) (by omega)
    ((fineGen_rel r (m * n) ℓ).mul_cableGen' hi (mul_add_le hk))

/-- A unitary matrix that commutes with the braid matrix `a` commutes with the Temperley–Lieb
matrix `a`, and so does its adjoint. -/
theorem fineTL_comm_of_commute {a : ℕ} {X : Matrix.unitaryGroup (Path r N ℓ) ℂ}
    (h : Commute (fineGen r N ℓ a) X) :
    fineTL r N ℓ a * (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
        (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) * fineTL r N ℓ a ∧
      fineTL r N ℓ a * star (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
        star (X : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) * fineTL r N ℓ a := by
  by_cases ha : a < N - 1
  · exact ⟨fineTL_mul_of_fineGen_mul ha ha h.eq, fineTL_mul_star_of_fineGen_mul ha ha h.eq⟩
  · rw [fineTL_of_le (by omega)]
    simp

/-- A Temperley–Lieb matrix away from the cables `k` and `k + 1` commutes with their crossing
and with its adjoint. -/
theorem fineTL_comm_cableBraid {k i : ℕ} (hk : k + 2 ≤ n)
    (hi : i + 2 ≤ m * k ∨ m * (k + 2) ≤ i) :
    fineTL r (m * n) ℓ i * cableBraid r m n ℓ k = cableBraid r m n ℓ k * fineTL r (m * n) ℓ i ∧
      fineTL r (m * n) ℓ i * star (cableBraid r m n ℓ k) =
        star (cableBraid r m n ℓ k) * fineTL r (m * n) ℓ i := by
  by_cases hiN : i < m * n - 1
  · refine fineTL_comm_of_commute ?_
    rcases hi with hi | hi
    · exact (fineGen_rel r (m * n) ℓ).commute_cableGen_of_lt hi (mul_add_le hk)
    · exact (fineGen_rel r (m * n) ℓ).commute_cableGen_of_le hi hiN
  · rw [fineTL_of_le (by omega)]
    simp

/-- Every Temperley–Lieb matrix among the strands of the cables `k` and `k + 1`, also the one
at their common boundary, passes through the product of the crossings `k` and `k + 1` and comes
out `m` places further. -/
theorem fineTL_mul_cableBraid_mul_cableBraid {k i : ℕ} (hk : k + 3 ≤ n) (hi : i + 1 < m + m) :
    fineTL r (m * n) ℓ (m * (k + 1) + i) * (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1)) =
      cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) * fineTL r (m * n) ℓ (m * k + i) := by
  have h1 : m * (k + 3) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 3) = m * k + (m + m + m) := by ring
  have h3 : m * (k + 1) = m * k + m := by ring
  exact fineTL_mul_of_fineGen_mul (X := cableUnitary r m n ℓ k * cableUnitary r m n ℓ (k + 1))
    (by omega) (by omega)
    ((fineGen_rel r (m * n) ℓ).mul_cableGen_mul_cableGen hi (mul_add_le hk))

/-- The crossing of the cables `k + 1` and `k + 2` is conjugate to the crossing of the cables
`k` and `k + 1` by the product of the two. -/
theorem cableBraid_succ_mul {k : ℕ} (hk : k + 3 ≤ n) :
    cableBraid r m n ℓ (k + 1) * (cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1)) =
      cableBraid r m n ℓ k * cableBraid r m n ℓ (k + 1) * cableBraid r m n ℓ k := by
  rw [cableBraid_braid hk, mul_assoc]

/-! ### The cable space -/

/-- The cable space of a sector of the path model on `m * n` strands: the vectors killed by every
Temperley–Lieb matrix `E_i` whose two strands `i`, `i + 1` lie in the same cable, that is
`i % m ≠ m - 1`. It is the image of the `n`-th tensor power of the Jones–Wenzl idempotent on `m`
strands. -/
noncomputable def cableSpace (r m n ℓ : ℕ) : Submodule ℂ (Path r (m * n) ℓ → ℂ) :=
  ⨅ (i : ℕ) (_ : i % m ≠ m - 1), LinearMap.ker (Matrix.mulVecLin (fineTL r (m * n) ℓ i))

/-- A vector lies in the cable space exactly if it is killed by the matrix `fineTL r (m * n) ℓ i`
for every `i` with `i % m ≠ m - 1`. -/
theorem mem_cableSpace {v : Path r (m * n) ℓ → ℂ} :
    v ∈ cableSpace r m n ℓ ↔ ∀ i, i % m ≠ m - 1 → fineTL r (m * n) ℓ i *ᵥ v = 0 := by
  simp [cableSpace, Submodule.mem_iInf]

/-- The position of a Temperley–Lieb matrix inside a cable, relative to the cables `k` and
`k + 1`: to the left of them, inside the first, inside the second, or to the right. -/
theorem cases_of_mod_ne {m i : ℕ} (k : ℕ) (h : i % m ≠ m - 1) :
    i + 2 ≤ m * k ∨ (∃ t, t + 1 < m ∧ i = m * k + t) ∨ (∃ t, t + 1 < m ∧ i = m * k + m + t) ∨
      m * (k + 2) ≤ i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · right; right; right; simp
  have hd := Nat.div_add_mod i m
  have ht : i % m < m := Nat.mod_lt i hm
  rcases lt_trichotomy (i / m) k with hq | hq | hq
  · left
    have : m * (i / m + 1) ≤ m * k := Nat.mul_le_mul_left m hq
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · right; left
    exact ⟨i % m, by omega, by rw [← hq]; omega⟩
  · rcases Nat.lt_or_ge (i / m) (k + 2) with hq2 | hq2
    · right; right; left
      have hq3 : i / m = k + 1 := by omega
      refine ⟨i % m, by omega, ?_⟩
      rw [hq3, Nat.mul_add, Nat.mul_one] at hd
      omega
    · right; right; right
      have : m * (k + 2) ≤ m * (i / m) := Nat.mul_le_mul_left m hq2
      omega

/-- The index of a Temperley–Lieb matrix inside a cable stays inside a cable when moved by `m`. -/
theorem mod_ne_of_lt {m t : ℕ} (a : ℕ) (ht : t + 1 < m) : (m * a + t) % m ≠ m - 1 := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The crossings of the cables preserve the cable space. -/
theorem cableBraid_mulVec_mem {k : ℕ} (hk : k + 2 ≤ n) {v : Path r (m * n) ℓ → ℂ}
    (hv : v ∈ cableSpace r m n ℓ) : cableBraid r m n ℓ k *ᵥ v ∈ cableSpace r m n ℓ := by
  rw [mem_cableSpace] at hv ⊢
  intro i hi
  rw [Matrix.mulVec_mulVec]
  rcases cases_of_mod_ne k hi with h | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | h
  · rw [(fineTL_comm_cableBraid hk (Or.inl h)).1, ← Matrix.mulVec_mulVec, hv i hi,
      Matrix.mulVec_zero]
  · rw [fineTL_mul_cableBraid' hk ht, ← Matrix.mulVec_mulVec,
      hv _ (by
        have e : m * k + m + t = m * (k + 1) + t := by ring
        rw [e]
        exact mod_ne_of_lt (k + 1) ht), Matrix.mulVec_zero]
  · rw [fineTL_mul_cableBraid hk ht, ← Matrix.mulVec_mulVec, hv _ (mod_ne_of_lt k ht),
      Matrix.mulVec_zero]
  · rw [(fineTL_comm_cableBraid hk (Or.inr h)).1, ← Matrix.mulVec_mulVec, hv i hi,
      Matrix.mulVec_zero]

/-- The adjoints of the crossings of the cables preserve the cable space. -/
theorem star_cableBraid_mulVec_mem {k : ℕ} (hk : k + 2 ≤ n) {v : Path r (m * n) ℓ → ℂ}
    (hv : v ∈ cableSpace r m n ℓ) : star (cableBraid r m n ℓ k) *ᵥ v ∈ cableSpace r m n ℓ := by
  rw [mem_cableSpace] at hv ⊢
  intro i hi
  rw [Matrix.mulVec_mulVec]
  rcases cases_of_mod_ne k hi with h | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | h
  · rw [(fineTL_comm_cableBraid hk (Or.inl h)).2, ← Matrix.mulVec_mulVec, hv i hi,
      Matrix.mulVec_zero]
  · rw [fineTL_mul_star_cableBraid hk ht, ← Matrix.mulVec_mulVec,
      hv _ (by
        have e : m * k + m + t = m * (k + 1) + t := by ring
        rw [e]
        exact mod_ne_of_lt (k + 1) ht), Matrix.mulVec_zero]
  · rw [fineTL_mul_star_cableBraid' hk ht, ← Matrix.mulVec_mulVec, hv _ (mod_ne_of_lt k ht),
      Matrix.mulVec_zero]
  · rw [(fineTL_comm_cableBraid hk (Or.inr h)).2, ← Matrix.mulVec_mulVec, hv i hi,
      Matrix.mulVec_zero]

/-! ### The top channel -/

/-- A descending product of braid matrices multiplies a vector killed by their Temperley–Lieb
matrices by a power of `A⁻¹`. -/
theorem descProd_shift_mulVec {v : Path r N ℓ → ℂ} (j : ℕ) :
    ∀ k, j + k ≤ N - 1 → (∀ i, j ≤ i → i < j + k → fineTL r N ℓ i *ᵥ v = 0) →
      ((descProd (shift j (fineGen r N ℓ)) k : Matrix.unitaryGroup (Path r N ℓ) ℂ) :
        Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ v =
        (kauffmanA r)⁻¹ ^ k • v
  | 0, _, _ => by simp
  | k + 1, hk, hv => by
    rw [descProd_succ, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec,
      descProd_shift_mulVec j k (by omega) (fun i h1 h2 => hv i h1 (by omega)),
      Matrix.mulVec_smul, shift_apply, coe_fineGen (by omega), Matrix.add_mulVec,
      Matrix.smul_mulVec, hv (j + k) (by omega) (by omega), smul_zero, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, pow_succ]

/-- The crossing of two cables of `a` and `b` strands multiplies a vector killed by all
Temperley–Lieb matrices of their strands by `A^{-ab}`. -/
theorem blockProd_shift_mulVec {v : Path r N ℓ → ℂ} (j b : ℕ) :
    ∀ a, j + a + b ≤ N → (∀ i, j ≤ i → i + 1 < j + a + b → fineTL r N ℓ i *ᵥ v = 0) →
      ((blockProd (shift j (fineGen r N ℓ)) a b : Matrix.unitaryGroup (Path r N ℓ) ℂ) :
        Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ v =
        (kauffmanA r)⁻¹ ^ (a * b) • v
  | 0, _, _ => by simp
  | a + 1, ha, hv => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    rw [blockProd_succ_left, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, shift_shift,
      descProd_shift_mulVec (j + a) b (by omega) (fun i h1 h2 => hv i (by omega) (by omega)),
      Matrix.mulVec_smul,
      blockProd_shift_mulVec j b a (by omega) (fun i h1 h2 => hv i h1 (by omega)), smul_smul,
      ← pow_add]
    congr 2
    ring

/-- **The top channel.** The crossing of the cables `k` and `k + 1` multiplies a vector killed
by all Temperley–Lieb matrices among the strands of the two cables, also the one at their common
boundary, by `A^{-m²}`. -/
theorem cableBraid_mulVec_of_forall {k : ℕ} (hk : k + 2 ≤ n) {v : Path r (m * n) ℓ → ℂ}
    (hv : ∀ i, m * k ≤ i → i + 1 < m * (k + 2) → fineTL r (m * n) ℓ i *ᵥ v = 0) :
    cableBraid r m n ℓ k *ᵥ v = (kauffmanA r)⁻¹ ^ (m * m) • v := by
  have h1 : m * (k + 2) ≤ m * n := Nat.mul_le_mul_left m hk
  have h2 : m * (k + 2) = m * k + (m + m) := by ring
  exact blockProd_shift_mulVec (m * k) m m (by omega) (fun i hi1 hi2 => hv i hi1 (by omega))

end JonesRep.Cable
