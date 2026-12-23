import Canon.Lemmas.Braid.CableRev
import Canon.Lemmas.JonesRep.Cable.CoarseGen
import Canon.Lemmas.JonesRep.TLKernel

/-!
# The scalars of the crossing of two cables

The crossing of two cables of `m` strands acts on the line `JonesRep.Cable.cableSpace r m 2 ℓ`
of the channel `ℓ = 2 m + 1 - 2 j` as the scalar

`lam r m j = (-1) ^ j * A ^ (2 j (2 m + 1 - j)) * A⁻¹ ^ (m * m)`

(`cableBraid_mulVec_two`). The proof is an induction on `j` that lowers `m` and keeps the
channel `ℓ`:

* in a group with braid relations the crossing of two cables of `m + 1` strands is
  `(s_m ⋯ s_1) * X * s_0 * (s_1 ⋯ s_m)`, where `X` is the crossing of two cables of `m` strands
  moved by two places (`ArtinFamily.Rel.blockProd_succ_succ`);
* the restriction `cupRestr` of a vector to the walks that begin `1, 2, 1` (a cup on the first
  two strands) intertwines the braid matrices `i + 2` and `i`, and turns the first braid matrix
  into the scalar `-A³` (`cupRestr_mul_fineGen`, `cupRestr_mulVec_fineGen_zero`);
* on a vector of the cable space, the restriction after `s_1 ⋯ s_m` and after
  `s_1⁻¹ ⋯ s_m⁻¹` are both multiples of the restriction after `E_0 E_1 ⋯ E_m`, with the
  factors `A ^ m` and `A⁻¹ ^ m` (`fineTL_zero_mulVec_ascProd_mulVec`);
* the restriction after `s_1 ⋯ s_m` maps the cable space of `m + 1` strands to the cable space
  of `m` strands (`cupRestr_mulVec_ascProd_mem`), injectively below the top channel
  (`eq_zero_of_cupRestr_mulVec_ascProd`).

Together these give `cableBraid_mulVec_two_succ`: the scalar of the channel `ℓ` for `m + 1`
strands is `-A ^ (2 m + 3)` times the scalar of the same channel for `m` strands. The top
channel `ℓ = 2 m + 1` is `cableBraid_mulVec_two_top`.
-/

namespace ArtinFamily

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- An element that commutes with the first `k` members of a family commutes with their
ascending product. -/
lemma commute_ascProd {x : G} {k : ℕ} (hx : ∀ i, i < k → Commute x (s i)) :
    Commute x (Garside.ascProd s k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    rw [Garside.ascProd_succ]
    exact (ih fun i hi => hx i (by omega)).mul_right (hx k (by omega))

/-- The crossing of two cables of `m + 1` strands, with the first strand of each cable split
off: the rest of the first cable crosses the first strand of the second, the two first strands
cross, the two rests cross, and the first strand of the first cable crosses the rest of the
second. -/
lemma Rel.blockProd_succ_succ (h : Rel s M) {m : ℕ} (hM : 2 * m + 2 ≤ M + 1) :
    blockProd s (m + 1) (m + 1) =
      descProd (shift 1 s) m * blockProd (shift 2 s) m m * s 0 *
        Garside.ascProd (shift 1 s) m := by
  have h1 : Rel (shift 1 s) (M - 1) := h.shifted 1
  have hc : Commute (s 0) (blockProd (shift 2 s) m m) :=
    commute_blockProd_of_forall fun i hi => by
      rw [shift_apply]
      exact h.commute (by omega) (by omega) (Or.inl (by omega))
  have e : blockProd s (m + 1) (m + 1) =
      blockProd s 1 (m + 1) * blockProd (shift 1 s) m (m + 1) := by
    rw [Nat.add_comm m 1]
    exact blockProd_add_left s 1 m (1 + m)
  have e1 : blockProd s 1 (m + 1) = descProd s (m + 1) := by
    simp [blockProd]
  rw [e, e1, h1.blockProd_succ_right' (by omega), shift_shift, descProd_succ_eq]
  simp only [mul_assoc]
  rw [← mul_assoc (s 0), hc.eq, mul_assoc]

end ArtinFamily

namespace JonesRep.Cable

open Matrix ArtinFamily

variable {r N M K ℓ : ℕ}

/-! ### Relations of the Temperley–Lieb matrices indexed by the natural numbers -/

/-- Temperley–Lieb matrices that are not adjacent commute. -/
theorem fineTL_mul_comm {i j : ℕ} (h : i + 2 ≤ j) :
    fineTL r N ℓ i * fineTL r N ℓ j = fineTL r N ℓ j * fineTL r N ℓ i := by
  by_cases hj : j < N - 1
  · rw [fineTL_of_lt hj, fineTL_of_lt (by omega : i < N - 1)]
    exact tl_map_comm_of_add_two_le h
  · rw [fineTL_of_le (by omega : N - 1 ≤ j), Matrix.mul_zero, Matrix.zero_mul]

/-- `E_{i+1} E_i E_{i+1} = E_{i+1}`. -/
theorem fineTL_succ_mul_mul_self {i : ℕ} (h : i + 1 < N - 1) :
    fineTL r N ℓ (i + 1) * fineTL r N ℓ i * fineTL r N ℓ (i + 1) = fineTL r N ℓ (i + 1) := by
  rw [fineTL_of_lt h, fineTL_of_lt (by omega : i < N - 1)]
  exact tl_map_mul_mul_self' rfl

/-- The Temperley–Lieb matrices are Hermitian. -/
theorem star_fineTL (r N ℓ i : ℕ) : star (fineTL r N ℓ i) = fineTL r N ℓ i := by
  by_cases h : i < N - 1
  · rw [fineTL_of_lt h]
    exact star_tl_map _
  · rw [fineTL_of_le (by omega), star_zero]

/-! ### Chains of Temperley–Lieb matrices -/

/-- A product of the braid matrices `1, …, n`, or of their inverses, followed by the first
Temperley–Lieb matrix, acts on a vector killed by the Temperley–Lieb matrices `0, …, n - 1` as a
power of `A`, or of `A⁻¹`, times the product of the Temperley–Lieb matrices `0, …, n`. -/
theorem fineTL_zero_mulVec_ascProd_mulVec {a : ℂ} {t : ℕ → Matrix.unitaryGroup (Path r N ℓ) ℂ}
    (ht : ∀ i, i < N - 1 → (t i : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      a • fineTL r N ℓ i + a⁻¹ • (1 : Matrix _ _ ℂ)) (n : ℕ) (hn : n + 2 ≤ N)
    (w : Path r N ℓ → ℂ) (hw : ∀ i, i < n → fineTL r N ℓ i *ᵥ w = 0) :
    fineTL r N ℓ 0 *ᵥ ((Garside.ascProd (shift 1 t) n : Matrix.unitaryGroup (Path r N ℓ) ℂ) :
        Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ w =
      a ^ n • Garside.ascProd (fineTL r N ℓ) (n + 1) *ᵥ w := by
  induction n generalizing w with
  | zero =>
    rw [Garside.ascProd_zero, Garside.ascProd_succ, Garside.ascProd_zero, Matrix.one_mul,
      pow_zero, one_smul]
    congr 1
    exact Matrix.one_mulVec w
  | succ n ih =>
    have hw' : ∀ i, i < n → fineTL r N ℓ i *ᵥ
        ((t (1 + n) : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ w) = 0 := by
      intro i hi
      rw [ht (1 + n) (by omega), Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, fineTL_mul_comm (by omega : i + 2 ≤ 1 + n), ← Matrix.mulVec_mulVec,
        hw i (by omega), Matrix.mulVec_zero, smul_zero, smul_zero, add_zero]
    have hE : Garside.ascProd (fineTL r N ℓ) (n + 1) *ᵥ w = 0 := by
      rw [Garside.ascProd_succ, ← Matrix.mulVec_mulVec, hw n (by omega), Matrix.mulVec_zero]
    rw [Garside.ascProd_succ, Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, shift_apply,
      ih (by omega) _ hw', ht (1 + n) (by omega), Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hE, smul_zero, add_zero, Matrix.mulVec_mulVec, Nat.add_comm 1 n,
      ← Garside.ascProd_succ, smul_smul, pow_succ]

/-- A vector killed by the product of the Temperley–Lieb matrices `0, …, n` is killed by the
Temperley–Lieb matrix `n`. -/
theorem fineTL_mulVec_eq_zero_of_ascProd (n : ℕ) (hn : n + 2 ≤ N) (w : Path r N ℓ → ℂ)
    (h : Garside.ascProd (fineTL r N ℓ) (n + 1) *ᵥ w = 0) : fineTL r N ℓ n *ᵥ w = 0 := by
  induction n generalizing w with
  | zero =>
    rwa [Garside.ascProd_succ, Garside.ascProd_zero, Matrix.one_mul] at h
  | succ n ih =>
    rw [Garside.ascProd_succ, ← Matrix.mulVec_mulVec] at h
    have h2 := congrArg (fun y => fineTL r N ℓ (n + 1) *ᵥ y) (ih (by omega) _ h)
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
    rwa [← Matrix.mul_assoc, fineTL_succ_mul_mul_self (by omega)] at h2

/-! ### The walks that begin `1, 2, 1` -/

/-- The walk `1, 2, 1` exists for `r ≥ 3`. -/
theorem nonempty_path_two_one (hr : 3 ≤ r) : Nonempty (Path r 2 1) :=
  ⟨Seg.ofFun (r := r) (a := 1) (k := 2) (d := 1) (fun j => if j = 1 then 2 else 1)
    ⟨rfl, rfl, fun j _ => by split_ifs <;> omega, fun j _ => by split_ifs <;> omega,
      fun j hj => by interval_cases j <;> simp⟩⟩

/-- There is at most one walk of two steps from `1` to `1`. -/
instance subsingleton_path_two_one : Subsingleton (Path r 2 1) :=
  ⟨fun p q => Path.ext_vertex fun j hj => by
    have h0 := p.vertex_zero
    have h0' := q.vertex_zero
    have h1 := Path.vertex_one (by omega : 1 ≤ 2) p
    have h1' := Path.vertex_one (by omega : 1 ≤ 2) q
    have h2 := p.vertex_last
    have h2' := q.vertex_last
    interval_cases j <;> omega⟩

/-- `λ_2 / λ_1 = 2 cos(π/r)`. -/
theorem weight_two_div_weight_one (hr : 2 ≤ r) :
    weight r 2 / weight r 1 = 2 * Real.cos (Real.pi / r) := by
  have h1 : 0 < weight r 1 := weight_pos one_ne_zero (by omega)
  rw [div_eq_iff h1.ne']
  unfold weight
  have e : Real.pi * ((2 : ℕ) : ℝ) / r = 2 * (Real.pi / r) := by push_cast; ring
  have e' : Real.pi * ((1 : ℕ) : ℝ) / r = Real.pi / r := by push_cast; ring
  rw [e, e', Real.sin_two_mul]
  ring

/-- The first Temperley–Lieb matrix multiplies the values of a vector at the walks that begin
`1, 2, 1` by `2 cos(π/r)` and replaces its other values by zero. -/
theorem fineTL_zero_mulVec_apply (hM : 2 ≤ M) (y : Path r M ℓ → ℂ) (p : Path r M ℓ) :
    (fineTL r M ℓ 0 *ᵥ y) p =
      if p.vertex 2 = 1 then ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) * y p else 0 := by
  have h0 : 0 < M - 1 := by omega
  rw [fineTL_of_lt h0]
  have hv0 := p.vertex_zero
  have hv1 := p.vertex_one (by omega : 1 ≤ M)
  split_ifs with h2
  · have huniq : ∀ q : Path r M ℓ,
        (∀ j : Fin (M + 1), (j : ℕ) ≠ ((⟨0, h0⟩ : Fin (M - 1)) : ℕ) + 1 → p.1 j = q.1 j) →
          q = p := by
      intro q hq
      refine Path.eq_of_agree (fun j hj => (hq j hj).symm) ?_
      change q.vertex 1 = p.vertex 1
      rw [q.vertex_one (by omega), hv1]
    have hflat : p.vertex ((⟨0, h0⟩ : Fin (M - 1)) : ℕ) =
        p.vertex (((⟨0, h0⟩ : Fin (M - 1)) : ℕ) + 2) := by
      change p.vertex 0 = p.vertex 2
      rw [hv0, h2]
    rw [tl_mulVec_apply_eq_single _ y huniq, tl_diag _ p hflat]
    change ((weight r (p.vertex 1) / weight r (p.vertex 0) : ℝ) : ℂ) * y p = _
    rw [hv1, hv0, weight_two_div_weight_one (by have := p.vertex_lt (j := 1) (by omega); omega)]
  · refine tl_mulVec_apply_of_vertex_ne _ y p ?_
    change p.vertex 0 ≠ p.vertex 2
    rw [hv0]
    exact fun h => h2 h.symm

/-- The matrix that restricts a vector on the walks of `M = 2 + K` steps to the walks that begin
`1, 2, 1`, seen as walks of `K` steps from `1`. -/
def cupRestr (π₀ : Path r 2 1) (h : 2 + K = M) : Matrix (Path r K ℓ) (Path r M ℓ) ℂ :=
  (glueRight π₀ h)ᵀ

variable (π₀ : Path r 2 1) (h : 2 + K = M)

/-- The restriction `cupRestr π₀ h` of a vector `y` takes at a walk `t` the value of `y` at the walk
`π₀.glue t h`. -/
theorem cupRestr_mulVec_apply (y : Path r M ℓ → ℂ) (t : Path r K ℓ) :
    (cupRestr (ℓ := ℓ) π₀ h *ᵥ y) t = y (π₀.glue t h) :=
  transpose_glueRight_mulVec π₀ h y t

/-- The restriction intertwines the Temperley–Lieb matrices. -/
theorem cupRestr_mul_fineTL (i : ℕ) :
    cupRestr π₀ h * fineTL r M ℓ (2 + i) = fineTL r K ℓ i * cupRestr π₀ h := by
  have hR := congrArg Matrix.transpose (fineTL_mul_glueRight (r := r) (ℓ := ℓ) π₀ h i)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_fineTL, transpose_segTL] at hR
  rw [fineTL_eq_segTL r K ℓ i]
  exact hR

/-- The restriction intertwines the braid matrices. -/
theorem cupRestr_mul_fineGen {i : ℕ} (hi : i + 2 ≤ K) :
    cupRestr π₀ h * (fineGen r M ℓ (2 + i) : Matrix (Path r M ℓ) (Path r M ℓ) ℂ) =
      (fineGen r K ℓ i : Matrix (Path r K ℓ) (Path r K ℓ) ℂ) * cupRestr π₀ h := by
  rw [coe_fineGen (by omega), coe_fineGen (by omega), Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, cupRestr_mul_fineTL, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]

/-- The restriction of the image of a vector under the first Temperley–Lieb matrix. -/
theorem cupRestr_mulVec_fineTL_zero (y : Path r M ℓ → ℂ) :
    cupRestr π₀ h *ᵥ (fineTL r M ℓ 0 *ᵥ y) =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • cupRestr π₀ h *ᵥ y := by
  funext t
  rw [cupRestr_mulVec_apply, fineTL_zero_mulVec_apply (by omega), Pi.smul_apply,
    cupRestr_mulVec_apply, if_pos (Path.vertex_glue_mid π₀ t h), smul_eq_mul]

/-- The restriction of the image of a vector under the first braid matrix: the scalar
`-A³` of the crossing on the channel of the unit. -/
theorem cupRestr_mulVec_fineGen_zero (y : Path r M ℓ → ℂ) :
    cupRestr π₀ h *ᵥ ((fineGen r M ℓ 0 : Matrix (Path r M ℓ) (Path r M ℓ) ℂ) *ᵥ y) =
      (-kauffmanA r ^ 3) • cupRestr π₀ h *ᵥ y := by
  have hA := kauffmanA_ne_zero r
  have hd := kauffmanA_sq_add_inv_sq r
  rw [coe_fineGen (by omega), Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    cupRestr_mulVec_fineTL_zero, smul_smul, ← add_smul]
  congr 1
  have e : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) = -(kauffmanA r ^ 2 + (kauffmanA r)⁻¹ ^ 2) := by
    rw [hd, neg_neg]
  rw [e]
  field_simp
  ring

/-- A vector that vanishes at the walks that begin `1, 2, 1` is killed by the first
Temperley–Lieb matrix. -/
theorem fineTL_zero_mulVec_eq_zero_of_cupRestr {y : Path r M ℓ → ℂ}
    (hy : cupRestr π₀ h *ᵥ y = 0) : fineTL r M ℓ 0 *ᵥ y = 0 := by
  funext p
  rw [fineTL_zero_mulVec_apply (by omega), Pi.zero_apply]
  split_ifs with h2
  · have e := Path.glue_take_drop p h 1 h2
    rw [Subsingleton.elim (p.take h 1 h2) π₀] at e
    have h3 : y (π₀.glue (p.drop h 1 h2) h) = 0 :=
      (cupRestr_mulVec_apply π₀ h y (p.drop h 1 h2)).symm.trans (congrFun hy _)
    rw [e] at h3
    rw [h3, mul_zero]
  · rfl


/-! ### The step from `m` to `m + 1` strands -/

variable {m : ℕ}

/-- The number of strands of two cables of `m + 1` strands. -/
theorem two_add_mul_two (m : ℕ) : 2 + m * 2 = (m + 1) * 2 := by ring

/-- The crossing of two cables of `m + 1` strands with the first strand of each cable split
off. -/
theorem cableBraid_succ_two_eq (r m ℓ : ℕ) :
    cableBraid r (m + 1) 2 ℓ 0 =
      ((descProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m *
          blockProd (shift 2 (fineGen r ((m + 1) * 2) ℓ)) m m * fineGen r ((m + 1) * 2) ℓ 0 *
          Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m :
        Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
        Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) := by
  unfold cableBraid cableUnitary
  rw [cableGen_def, Nat.mul_zero, shift_zero,
    (fineGen_rel r ((m + 1) * 2) ℓ).blockProd_succ_succ (by omega)]

/-- The restriction to the walks that begin `1, 2, 1` carries the crossing of the two cables of
`m` strands on the strands `2, …, 2 m + 1` to the crossing of two cables of `m` strands. -/
theorem cupRestr_mul_blockProd (π₀ : Path r 2 1) :
    cupRestr π₀ (two_add_mul_two m) *
        ((blockProd (shift 2 (fineGen r ((m + 1) * 2) ℓ)) m m :
          Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) =
      cableBraid r m 2 ℓ 0 * cupRestr π₀ (two_add_mul_two m) := by
  rw [cableBraid_eq_crossProd, coe_blockProd]
  refine (crossProd_mul_of_forall _ _ _ m m fun i hi => ?_).symm
  simp only [shift_apply, Nat.mul_zero, Nat.zero_add]
  exact (cupRestr_mul_fineGen π₀ (two_add_mul_two m) (by omega)).symm

/-- The restriction, after the first strand of the second cable has been moved next to the
first strand of the first cable, maps the cable space of `m + 1` strands into the cable space
of `m` strands. -/
theorem cupRestr_mulVec_ascProd_mem (π₀ : Path r 2 1) {u : Path r ((m + 1) * 2) ℓ → ℂ}
    (hu : u ∈ cableSpace r (m + 1) 2 ℓ) :
    cupRestr π₀ (two_add_mul_two m) *ᵥ
        ((Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m :
          Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ u ∈
      cableSpace r m 2 ℓ := by
  have hrel := fineGen_rel r ((m + 1) * 2) ℓ
  have hrel1 : Garside.ArtinFamily (shift 1 (fineGen r ((m + 1) * 2) ℓ)) ((m + 1) * 2 - 1 - 1) :=
    ⟨(hrel.shifted 1).comm, (hrel.shifted 1).braid⟩
  rw [mem_cableSpace] at hu ⊢
  intro i hi
  rcases cases_of_mod_ne 0 hi with h | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | h
  · omega
  · have hslide := fineTL_mul_of_fineGen_mul (r := r) (N := (m + 1) * 2) (ℓ := ℓ)
      (a := 2 + (m * 0 + t)) (b := 1 + t) (by omega) (by omega)
      (X := Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m) (by
        have := hrel1.mul_ascProd (i := t) (k := m) ht (by omega)
        simpa [shift_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
    rw [Matrix.mulVec_mulVec, ← cupRestr_mul_fineTL, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u,
      hslide, ← Matrix.mulVec_mulVec,
      hu (1 + t) (by rw [Nat.mod_eq_of_lt (by omega)]; omega), Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  · have hcomm := (fineTL_comm_of_commute (r := r) (N := (m + 1) * 2) (ℓ := ℓ)
      (a := 2 + (m * 0 + m + t))
      (X := Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m)
      (commute_ascProd fun j hj => by
        rw [shift_apply]
        exact hrel.commute (by omega) (by omega) (Or.inr (by omega)))).1
    rw [Matrix.mulVec_mulVec, ← cupRestr_mul_fineTL, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec u,
      hcomm, ← Matrix.mulVec_mulVec,
      hu (2 + (m * 0 + m + t)) (by
        have e : 2 + (m * 0 + m + t) = (m + 1) * 1 + (t + 1) := by ring
        rw [e]
        exact mod_ne_of_lt 1 (by omega)), Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [fineTL_of_le (by omega), Matrix.zero_mulVec]

/-- `2 cos(π/r)` is not zero for `r ≥ 3`. -/
theorem two_cos_ne_zero (hr : 3 ≤ r) : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ≠ 0 := by
  rw [← weight_two_div_weight_one (by omega : 2 ≤ r)]
  exact Complex.ofReal_ne_zero.2
    (div_pos (weight_pos two_ne_zero (by omega)) (weight_pos one_ne_zero (by omega))).ne'

/-- On the cable space, the restriction after the product `s_1 ⋯ s_m` of braid matrices is
`A ^ (2 m)` times the restriction after the product `s_1⁻¹ ⋯ s_m⁻¹` of their inverses. -/
theorem cupRestr_mulVec_ascProd_eq (π₀ : Path r 2 1) (hr : 3 ≤ r) {w : Path r ((m + 1) * 2) ℓ → ℂ}
    (hw : w ∈ cableSpace r (m + 1) 2 ℓ) :
    cupRestr π₀ (two_add_mul_two m) *ᵥ
        ((Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m :
          Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ w =
      kauffmanA r ^ (2 * m) • cupRestr π₀ (two_add_mul_two m) *ᵥ
        (((descProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m)⁻¹ :
          Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ w := by
  have hA := kauffmanA_ne_zero r
  have hw0 : ∀ i, i < m → fineTL r ((m + 1) * 2) ℓ i *ᵥ w = 0 := fun i hi =>
    mem_cableSpace.1 hw i (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h1 := fineTL_zero_mulVec_ascProd_mulVec (a := kauffmanA r)
    (t := fineGen r ((m + 1) * 2) ℓ) (fun i hi => coe_fineGen hi) m (by omega) w hw0
  have h2 := fineTL_zero_mulVec_ascProd_mulVec (a := (kauffmanA r)⁻¹)
    (t := fun i => (fineGen r ((m + 1) * 2) ℓ i)⁻¹) (fun i hi => by
      rw [Matrix.UnitaryGroup.inv_val, coe_fineGen hi, star_add, star_smul, star_smul,
        star_fineTL, star_one, star_inv₀, star_kauffmanA]) m (by omega) w hw0
  have e : (descProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m)⁻¹ =
      Garside.ascProd (shift 1 fun i => (fineGen r ((m + 1) * 2) ℓ i)⁻¹) m :=
    inv_descProd _ _
  have g1 := congrArg (fun y => cupRestr π₀ (two_add_mul_two m) *ᵥ y) h1
  have g2 := congrArg (fun y => cupRestr π₀ (two_add_mul_two m) *ᵥ y) h2
  simp only [cupRestr_mulVec_fineTL_zero, Matrix.mulVec_smul] at g1 g2
  refine smul_right_injective _ (two_cos_ne_zero hr) ?_
  simp only
  rw [g1, smul_comm, e, g2, smul_smul]
  congr 1
  rw [pow_mul, inv_pow, sq, mul_pow]
  field_simp

/-- Below the top channel, a vector of the cable space of `m + 1` strands whose restriction
after `s_1 ⋯ s_m` vanishes is zero. -/
theorem eq_zero_of_cupRestr_mulVec_ascProd (π₀ : Path r 2 1) (hℓ : ℓ ≠ (m + 1) * 2 + 1)
    {u : Path r ((m + 1) * 2) ℓ → ℂ} (hu : u ∈ cableSpace r (m + 1) 2 ℓ)
    (h0 : cupRestr π₀ (two_add_mul_two m) *ᵥ
        ((Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m :
          Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ u = 0) : u = 0 := by
  have hu' := mem_cableSpace.1 hu
  have hw0 : ∀ i, i < m → fineTL r ((m + 1) * 2) ℓ i *ᵥ u = 0 := fun i hi =>
    hu' i (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h1 := fineTL_zero_mulVec_ascProd_mulVec (a := kauffmanA r)
    (t := fineGen r ((m + 1) * 2) ℓ) (fun i hi => coe_fineGen hi) m (by omega) u hw0
  rw [fineTL_zero_mulVec_eq_zero_of_cupRestr π₀ (two_add_mul_two m) h0] at h1
  have hY : Garside.ascProd (fineTL r ((m + 1) * 2) ℓ) (m + 1) *ᵥ u = 0 :=
    (smul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ (kauffmanA_ne_zero r))
  have hm := fineTL_mulVec_eq_zero_of_ascProd m (by omega) u hY
  refine eq_zero_of_forall_tl_mulVec_eq_zero hℓ u fun i => ?_
  have hi := i.isLt
  have e := fineTL_of_lt (r := r) (ℓ := ℓ) hi
  rw [show (⟨(i : ℕ), hi⟩ : Fin ((m + 1) * 2 - 1)) = i from rfl] at e
  rw [← e]
  by_cases hmod : (i : ℕ) % (m + 1) = m
  · have him : (i : ℕ) = m := by
      rcases Nat.lt_or_ge (i : ℕ) (m + 1) with hlt | hge
      · rwa [Nat.mod_eq_of_lt hlt] at hmod
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    rw [him]
    exact hm
  · exact hu' i (by omega)

/-- **The step.** If the crossing of two cables of `m` strands acts on the cable space of the
channel `ℓ` as the scalar `μ`, then the crossing of two cables of `m + 1` strands acts on the
cable space of the same channel as the scalar `-A ^ (2 m + 3) μ`. -/
theorem cableBraid_mulVec_two_succ (hr : 3 ≤ r) (hℓ : ℓ ≠ (m + 1) * 2 + 1) {μ : ℂ}
    (H : ∀ w ∈ cableSpace r m 2 ℓ, cableBraid r m 2 ℓ 0 *ᵥ w = μ • w)
    {v : Path r ((m + 1) * 2) ℓ → ℂ} (hv : v ∈ cableSpace r (m + 1) 2 ℓ) :
    cableBraid r (m + 1) 2 ℓ 0 *ᵥ v = (-kauffmanA r ^ (2 * m + 3) * μ) • v := by
  obtain ⟨π₀⟩ := nonempty_path_two_one hr
  have hXv : cableBraid r (m + 1) 2 ℓ 0 *ᵥ v ∈ cableSpace r (m + 1) 2 ℓ :=
    cableBraid_mulVec_mem (k := 0) le_rfl hv
  have hmem : cableBraid r (m + 1) 2 ℓ 0 *ᵥ v - (-kauffmanA r ^ (2 * m + 3) * μ) • v ∈
      cableSpace r (m + 1) 2 ℓ :=
    Submodule.sub_mem _ hXv (Submodule.smul_mem _ _ hv)
  refine sub_eq_zero.1 (eq_zero_of_cupRestr_mulVec_ascProd π₀ hℓ hmem ?_)
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, sub_eq_zero,
    cupRestr_mulVec_ascProd_eq π₀ hr hXv]
  have key : (((descProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m)⁻¹ :
        Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
        Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ
        cableBraid r (m + 1) 2 ℓ 0 *ᵥ v =
      ((blockProd (shift 2 (fineGen r ((m + 1) * 2) ℓ)) m m :
        Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
        Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ
        (fineGen r ((m + 1) * 2) ℓ 0 :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ
        ((Garside.ascProd (shift 1 (fineGen r ((m + 1) * 2) ℓ)) m :
          Matrix.unitaryGroup (Path r ((m + 1) * 2) ℓ) ℂ) :
          Matrix (Path r ((m + 1) * 2) ℓ) (Path r ((m + 1) * 2) ℓ) ℂ) *ᵥ v := by
    rw [cableBraid_succ_two_eq, Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val,
      ← Matrix.UnitaryGroup.mul_val]
    congr 2
    group
  rw [key, Matrix.mulVec_mulVec, cupRestr_mul_blockProd, ← Matrix.mulVec_mulVec,
    cupRestr_mulVec_fineGen_zero, Matrix.mulVec_smul,
    H _ (cupRestr_mulVec_ascProd_mem π₀ hv), smul_smul, smul_smul]
  congr 1
  ring

/-! ### The scalars -/

/-- The scalar of the crossing of two cables of `m` strands on the channel `2 m + 1 - 2 j`:
`(-1) ^ j A ^ (2 j (2 m + 1 - j)) A⁻¹ ^ (m²)`. -/
noncomputable def lam (r m j : ℕ) : ℂ :=
  (-1) ^ j * kauffmanA r ^ (2 * j * (2 * m + 1 - j)) * (kauffmanA r)⁻¹ ^ (m * m)

/-- The scalar of the top channel. -/
theorem lam_zero (r m : ℕ) : lam r m 0 = (kauffmanA r)⁻¹ ^ (m * m) := by
  simp [lam]

/-- The recursion of the scalars: one more strand in each cable and one more cap between
them. -/
theorem lam_succ_succ (r : ℕ) {m j : ℕ} (hj : j ≤ m) :
    lam r (m + 1) (j + 1) = -kauffmanA r ^ (2 * m + 3) * lam r m j := by
  have hA := kauffmanA_ne_zero r
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j ≤ 2 * m + 1 by omega)
  have e1 : 2 * (m + 1) + 1 - (j + 1) = k + 1 := by omega
  have e2 : 2 * m + 1 - j = k := by omega
  have e3 : 2 * (j + 1) * (k + 1) = 2 * j * k + (2 * m + 3) + (2 * m + 1) := by
    have : 2 * (j + 1) * (k + 1) = 2 * j * k + 2 * (j + k) + 2 := by ring
    rw [this, ← hk]
    ring
  have e4 : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
  have h1 : kauffmanA r ^ (2 * m + 1) * (kauffmanA r)⁻¹ ^ (2 * m + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hA, one_pow]
  unfold lam
  rw [e1, e2, e3, e4, pow_add, pow_add, pow_add, pow_succ]
  linear_combination (-(-1) ^ j * kauffmanA r ^ (2 * j * k) * kauffmanA r ^ (2 * m + 3) *
    (kauffmanA r)⁻¹ ^ (m * m)) * h1

/-- **The top channel of two cables.** On the sector `2 m + 1`, which has one walk, the
crossing of two cables of `m` strands is the scalar `A⁻¹ ^ (m²)`. -/
theorem cableBraid_mulVec_two_top (r m : ℕ) (v : Path r (m * 2) (m * 2 + 1) → ℂ) :
    cableBraid r m 2 (m * 2 + 1) 0 *ᵥ v = (kauffmanA r)⁻¹ ^ (m * m) • v := by
  refine cableBraid_mulVec_of_forall le_rfl fun i _ _ => ?_
  by_cases hi : i < m * 2 - 1
  · rw [fineTL_of_lt hi, tl_last_eq_zero, Matrix.map_zero _ Complex.ofReal_zero,
      Matrix.zero_mulVec]
  · rw [fineTL_of_le (by omega), Matrix.zero_mulVec]

/-- The scalars of the crossing of two cables, with the channel as a parameter: on the cable
space of the channel `ℓ = 2 m + 1 - 2 j` the crossing is the scalar `lam r m j`. -/
theorem cableBraid_mulVec_two_of_eq {r : ℕ} :
    ∀ {j m ℓ : ℕ}, ℓ + 2 * j = 2 * m + 1 → 3 ≤ r ∨ j = 0 →
      ∀ {v : Path r (m * 2) ℓ → ℂ}, v ∈ cableSpace r m 2 ℓ →
        cableBraid r m 2 ℓ 0 *ᵥ v = lam r m j • v
  | 0, m, ℓ, hℓ, _, v, _ => by
    obtain rfl : ℓ = m * 2 + 1 := by omega
    rw [lam_zero]
    exact cableBraid_mulVec_two_top r m v
  | j + 1, m, ℓ, hℓ, hr, v, hv => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hr3 : 3 ≤ r := hr.resolve_right (Nat.succ_ne_zero j)
    rw [lam_succ_succ r (by omega : j ≤ m)]
    exact cableBraid_mulVec_two_succ hr3 (by omega)
      (fun w hw => cableBraid_mulVec_two_of_eq (j := j) (by omega) (Or.inl hr3) hw) hv

/-- **The scalars of the crossing of two cables.** For `j ≤ m` the crossing of two cables of
`m` strands acts on the cable space of the channel `2 m + 1 - 2 j`, a line, as the scalar
`lam r m j = (-1) ^ j A ^ (2 j (2 m + 1 - j)) A⁻¹ ^ (m²)`. -/
theorem cableBraid_mulVec_two {r m j : ℕ} {v : Path r (m * 2) (2 * m + 1 - 2 * j) → ℂ}
    (hv : v ∈ cableSpace r m 2 (2 * m + 1 - 2 * j)) (hj : j ≤ m) (h : 2 * m + 2 ≤ r) :
    cableBraid r m 2 (2 * m + 1 - 2 * j) 0 *ᵥ v = lam r m j • v :=
  cableBraid_mulVec_two_of_eq (by omega) (by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (by omega)) hv

end JonesRep.Cable
