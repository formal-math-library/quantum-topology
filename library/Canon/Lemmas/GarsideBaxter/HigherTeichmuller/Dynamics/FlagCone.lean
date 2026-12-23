/-
The cone of non-negative flags and its contraction by totally positive matrices.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveLimit

/-!
# The cone of non-negative flags

A flag is non-negative when, for each `k`, the maximal minors of the first `k` columns of its
frames all have the same weak sign.  A totally positive matrix maps this closed set into itself,
and the images of it under the products of a sequence of totally positive matrices from a finite
family meet in at most one flag.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isClosed_setOf_isNonnegFlag`: the set is closed.
* `GarsideBaxter.HigherTeichmuller.IsNonnegFlag.smul`: it is preserved by totally positive
  matrices.
* `GarsideBaxter.HigherTeichmuller.isNonnegFlag_plusFlag` and
  `GarsideBaxter.HigherTeichmuller.isNonnegFlag_smul_minusFlag`: its elements `E⁺` and `u E⁻`.
* `GarsideBaxter.HigherTeichmuller.eq_of_forall_mem_image`: the uniqueness of the limit flag.
-/

open FockGoncharov Matrix Finset GarsideBaxter.Anosov
open HigherTeichmuller (borelUpper)
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {m k : ℕ}

/-- The minor of a matrix on the rows `r` and its first `k` columns. -/
def columnMinor (A : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m) (r : Fin k → Fin m) : ℝ :=
  (A.submatrix r (Fin.castLE hk)).det

/-- A flag is **non-negative** when, for each `k`, the minors of a frame on its first `k` columns
do not take both signs. -/
def IsNonnegFlag (F : RealFlag m) : Prop :=
  ∀ g : GL (Fin m) ℝ, (g : RealFlag m) = F → ∀ (k : ℕ) (hk : k ≤ m) (r r' : Fin k → Fin m),
    StrictMono r → StrictMono r' → 0 ≤ columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r *
      columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r'

/-- The minors on the leading columns of a product, by Cauchy–Binet. -/
theorem columnMinor_mul (A B : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m) (r : Fin k → Fin m) :
    columnMinor (A * B) hk r =
      ∑ s : Fin k ↪o Fin m, (A.submatrix r s).det * columnMinor B hk s :=
  det_submatrix_mul_eq_sum_orderEmbedding A B r _

/-- A change of frame multiplies the minors on the first `k` columns by one number. -/
theorem columnMinor_mul_borel (A : Matrix (Fin m) (Fin m) ℝ) {b : GL (Fin m) ℝ}
    (hb : b ∈ borelUpper m ℝ) (hk : k ≤ m) :
    ∃ c : ℝ, ∀ r, columnMinor (A * (b : Matrix (Fin m) (Fin m) ℝ)) hk r =
      c * columnMinor A hk r := by
  refine ⟨columnMinor (b : Matrix (Fin m) (Fin m) ℝ) hk (Fin.castLE hk), fun r => ?_⟩
  rw [columnMinor, mul_comm, columnMinor, columnMinor, ← det_mul]
  congr 1
  ext i j
  rw [submatrix_apply, mul_apply, mul_apply]
  simp only [submatrix_apply]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hk)))
    fun x _ hx => ?_).symm.trans (Finset.sum_map _ _ _)
  refine mul_eq_zero_of_right _ (hb ?_)
  by_contra h
  refine hx (Finset.mem_map.2 ⟨⟨x, ?_⟩, Finset.mem_univ _, rfl⟩)
  have h1 := j.isLt
  simp only [id_eq, Fin.lt_def, Fin.val_castLE, not_lt] at h
  omega

/-- Non-negativity may be checked on one frame. -/
theorem isNonnegFlag_mk_iff (g : GL (Fin m) ℝ) :
    IsNonnegFlag (g : RealFlag m) ↔
      ∀ (k : ℕ) (hk : k ≤ m) (r r' : Fin k → Fin m), StrictMono r → StrictMono r' →
        0 ≤ columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r *
          columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r' := by
  refine ⟨fun h => h g rfl, fun h g' hg' k hk r r' hr hr' => ?_⟩
  obtain ⟨c, hc⟩ := columnMinor_mul_borel (g : Matrix (Fin m) (Fin m) ℝ)
    (QuotientGroup.eq.1 hg'.symm) hk
  have e : (g' : Matrix (Fin m) (Fin m) ℝ) =
      (g : Matrix (Fin m) (Fin m) ℝ) * ((g⁻¹ * g' : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  rw [e, hc, hc, mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg c) (h k hk r r' hr hr')

/-- The non-negative flags form a closed set. -/
theorem isClosed_setOf_isNonnegFlag : IsClosed {F : RealFlag m | IsNonnegFlag F} := by
  refine (QuotientGroup.isQuotientMap_mk (borelUpper m ℝ)).isClosed_preimage.1 ?_
  rw [show QuotientGroup.mk ⁻¹' {F : RealFlag m | IsNonnegFlag F} = {g | ∀ (k : ℕ) (hk : k ≤ m)
      (r r' : Fin k → Fin m), StrictMono r → StrictMono r' →
        0 ≤ columnMinor ((g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) hk r *
          columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r'} from Set.ext isNonnegFlag_mk_iff]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun hk => isClosed_iInter fun r =>
    isClosed_iInter fun r' => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  have hc : ∀ q : Fin k → Fin m,
      Continuous fun g : GL (Fin m) ℝ => columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk q :=
    fun q => (Units.continuous_val.matrix_submatrix _ _).matrix_det
  exact isClosed_le continuous_const ((hc r).mul (hc r'))

/-- The standard flag is non-negative. -/
theorem isNonnegFlag_plusFlag : IsNonnegFlag (plusFlag m) := by
  refine (isNonnegFlag_mk_iff 1).2 fun k hk r r' hr hr' => ?_
  have h : ∀ q : Fin k → Fin m, StrictMono q →
      0 ≤ columnMinor ((1 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) hk q := by
    intro q hq
    rw [columnMinor, Units.val_one]
    by_cases h : ∀ i, ∃ j, q i = Fin.castLE hk j
    · choose f hf using h
      have hinj : StrictMono f := fun i j hij => by
        have := hq hij
        rw [hf, hf] at this
        exact this
      have hid : f = id := (hinj.range_inj strictMono_id).1 (by
        rw [Set.range_id, (Finite.injective_iff_surjective.1 hinj.injective).range_eq])
      obtain rfl : q = Fin.castLE hk := funext fun i => by rw [hf, hid, id_eq]
      rw [submatrix_one _ (Fin.castLE_injective hk), det_one]
      exact zero_le_one
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [det_eq_zero_of_row_eq_zero i fun j => by rw [submatrix_apply, one_apply_ne (hi j)]]
  exact mul_nonneg (h r hr) (h r' hr')

/-- The flag `u E⁻` of a matrix `u` with non-negative minors is non-negative. -/
theorem isNonnegFlag_smul_minusFlag {u : GL (Fin m) ℝ}
    (hu : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      0 ≤ ((u : Matrix (Fin m) (Fin m) ℝ).submatrix r c).det) :
    IsNonnegFlag (u • minusFlag m) := by
  rw [minusFlag, MulAction.Quotient.smul_mk, isNonnegFlag_mk_iff]
  intro k hk r r' hr hr'
  set c : Fin k → Fin m := Fin.rev ∘ Fin.castLE hk ∘ Fin.rev with hcdef
  have hc : StrictMono c := fun i j hij => by
    have h1 := Fin.rev_lt_rev.2 hij
    simp only [hcdef, Function.comp_apply]
    exact Fin.rev_lt_rev.2 h1
  have h : ∀ q : Fin k → Fin m,
      columnMinor ((u : Matrix (Fin m) (Fin m) ℝ) *
        (1 : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id) hk q =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℝ) *
        ((u : Matrix (Fin m) (Fin m) ℝ).submatrix q c).det := by
    intro q
    rw [← det_permute', columnMinor, submatrix_submatrix]
    congr 1
    ext i j
    rw [submatrix_apply, mul_apply, Finset.sum_eq_single (Fin.castLE hk j).rev (fun x _ hx => by
      simp [Fin.rev_eq_iff, hx]) (by simp)]
    simp [hcdef, Fin.revPerm_apply, one_apply]
  simp only [smul_eq_mul, Units.val_mul, h]
  rw [mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (hu k r c hr hc) (hu k r' c hr' hc))

/-- The non-zero minors on the first `k` columns of a frame of a non-negative flag can be made
non-negative by one factor. -/
theorem exists_smul_columnMinor_nonneg {g : GL (Fin m) ℝ} (hg : IsNonnegFlag (g : RealFlag m))
    (hk : k ≤ m) :
    ∃ σ : ℝ, (∀ r : Fin k ↪o Fin m, 0 ≤ σ * columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r) ∧
      0 < ∑ r : Fin k ↪o Fin m, σ * columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r := by
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin k ↪o Fin m,
      columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := columnMinor_mul ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
      (g : Matrix (Fin m) (Fin m) ℝ) hk (Fin.castLE hk)
    rw [Units.inv_mul, columnMinor, submatrix_one _ (Fin.castLE_injective hk), det_one] at h1
    simp [h] at h1
  refine ⟨columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r₀,
    fun r => (isNonnegFlag_mk_iff g).1 hg k hk r₀ r r₀.strictMono r.strictMono, ?_⟩
  exact Finset.sum_pos' (fun r _ => (isNonnegFlag_mk_iff g).1 hg k hk r₀ r r₀.strictMono
    r.strictMono) ⟨r₀, Finset.mem_univ _, mul_self_pos.2 hr₀⟩

/-- A totally positive matrix sends non-negative flags to flags all of whose minors on the first
`k` columns are non-zero and of one sign. -/
theorem IsNonnegFlag.columnMinor_mul_pos {g A : GL (Fin m) ℝ}
    (hg : IsNonnegFlag (g : RealFlag m))
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive) (hk : k ≤ m)
    {r r' : Fin k → Fin m} (hr : StrictMono r) (hr' : StrictMono r') :
    0 < columnMinor ((A * g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) hk r *
      columnMinor ((A * g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) hk r' := by
  obtain ⟨σ, hσ, hpos⟩ := exists_smul_columnMinor_nonneg hg hk
  have key : ∀ q : Fin k → Fin m, StrictMono q →
      0 < σ * columnMinor ((A * g : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) hk q := by
    intro q hq
    rw [Units.val_mul, columnMinor_mul, Finset.mul_sum]
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine Finset.sum_pos' (fun t _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩ <;> rw [mul_left_comm]
    · exact mul_nonneg (hA k q t hq t.strictMono).le (hσ t)
    · exact mul_pos (hA k q s hq s.strictMono) ((hσ s).lt_of_ne' hs)
  have h := mul_pos (key r hr) (key r' hr')
  rw [mul_mul_mul_comm] at h
  exact pos_of_mul_pos_right h (mul_self_nonneg σ)

/-- A totally positive matrix maps non-negative flags to non-negative flags. -/
theorem IsNonnegFlag.smul {F : RealFlag m} (hF : IsNonnegFlag F) {A : GL (Fin m) ℝ}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive) : IsNonnegFlag (A • F) := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, isNonnegFlag_mk_iff]
    exact fun k hk r r' hr hr' => (hF.columnMinor_mul_pos hA hk hr hr').le

/-- Two frames whose minors on leading columns are proportional give one flag. -/
theorem eq_of_columnMinor_eq {g g' : GL (Fin m) ℝ}
    (h : ∀ (k : ℕ) (hk : k ≤ m), ∃ c : ℝ, ∀ r : Fin k ↪o Fin m,
      columnMinor (g' : Matrix (Fin m) (Fin m) ℝ) hk r =
        c * columnMinor (g : Matrix (Fin m) (Fin m) ℝ) hk r) :
    (g : RealFlag m) = g' := by
  rw [QuotientGroup.eq]
  set b := g⁻¹ * g'
  -- every minor of `b` on leading columns is that of the identity, up to a factor
  have hb : ∀ (k : ℕ) (hk : k ≤ m) (r : Fin k → Fin m),
      (∃ i, ∀ j, r i ≠ Fin.castLE hk j) → columnMinor (b : Matrix (Fin m) (Fin m) ℝ) hk r = 0 := by
    intro k hk r hr
    obtain ⟨c, hc⟩ := h k hk
    obtain ⟨i, hi⟩ := hr
    rw [Units.val_mul, columnMinor_mul]
    simp only [hc, ← mul_assoc, mul_comm _ c]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← columnMinor_mul, Units.inv_mul, columnMinor,
      det_eq_zero_of_row_eq_zero i fun j => by rw [submatrix_apply, one_apply_ne (hi j)],
      mul_zero]
  have key : ∀ (j : ℕ) (hj : j < m), ∀ i : Fin m, j < i →
      (b : Matrix (Fin m) (Fin m) ℝ) i ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj i hi
    have hd : ∀ l : Fin j, (b : Matrix (Fin m) (Fin m) ℝ) (Fin.castLE hj.le l)
        (Fin.castLE hj.le l) ≠ 0 := by
      intro l h0
      have hl : (l : ℕ) < j := l.isLt
      -- otherwise the first `l + 1` columns would be dependent
      have hdet : (b : Matrix (Fin m) (Fin m) ℝ).det = 0 := by
        have hlm : (l : ℕ) < m := hl.trans hj
        obtain ⟨v, hv, hbv⟩ : ∃ v : Fin ((l : ℕ) + 1) → ℝ, v ≠ 0 ∧
            (b : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hlm) (Fin.castLE hlm) *ᵥ v = 0 :=
          exists_mulVec_eq_zero_iff.2 (by
            rw [det_of_isUpperTriangular fun p q hpq => ?_]
            · exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last _)) h0
            · have h1 : (q : ℕ) < p := hpq
              have h2 := p.isLt
              exact ih q (by omega) (by omega) _ h1)
        refine exists_mulVec_eq_zero_iff.1 ⟨Function.extend (Fin.castLE hlm) v 0, ?_, ?_⟩
        · intro h1
          exact hv (funext fun p => by
            simpa [(Fin.castLE_injective hlm).extend_apply] using congrFun h1 (Fin.castLE hlm p))
        · ext p
          rw [mulVec, dotProduct, ← Finset.sum_subset
            (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hlm))) fun x _ hx => by
              rw [Function.extend_apply', Pi.zero_apply, mul_zero]
              rintro ⟨y, rfl⟩
              exact hx (Finset.mem_map.2 ⟨y, Finset.mem_univ _, rfl⟩), Finset.sum_map]
          simp only [Fin.castLEEmb_apply, (Fin.castLE_injective hlm).extend_apply]
          by_cases hp : (p : ℕ) < l + 1
          · exact congrFun hbv ⟨p, hp⟩
          · refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left ?_ _
            exact ih q (lt_of_le_of_lt (Nat.le_of_lt_succ q.isLt) hl) _ p
              (by have := q.isLt; omega)
      exact ((isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero hdet
    set r : Fin (j + 1) → Fin m := Fin.snoc (fun l => Fin.castLE hj.le l) i
    have hz := hb (j + 1) hj r ⟨Fin.last j, fun l hl => by
      have h1 := congrArg Fin.val hl
      have h2 := l.isLt
      simp [r] at h1
      omega⟩
    rw [columnMinor, det_of_isUpperTriangular fun p q hpq => ?_] at hz
    · rw [Fin.prod_univ_castSucc, mul_eq_zero, Finset.prod_eq_zero_iff] at hz
      rcases hz with ⟨l, -, hl⟩ | hz
      · exact absurd (by simpa [r] using hl) (hd l)
      · simp only [r, submatrix_apply, Fin.snoc_last] at hz
        exact hz
    · rw [id, id, Fin.lt_def] at hpq
      have hq : (q : ℕ) < j := lt_of_lt_of_le hpq (Nat.le_of_lt_succ p.isLt)
      refine ih q hq (hq.trans hj) _ ?_
      induction p using Fin.lastCases with
      | last => simp only [r, Fin.snoc_last]; omega
      | cast p => simpa [r] using hpq
  exact fun i j hij => key j j.isLt i hij

/-- **Uniqueness of the limit flag.**  Two flags that lie, for every `n`, in the image of the
non-negative flags under `T (l 0) * ⋯ * T (l (n - 1))`, for a finite family `T` of totally
positive matrices, are equal. -/
theorem eq_of_forall_mem_image {ι : Type*} [Finite ι] {T : ι → GL (Fin m) ℝ}
    (hT : ∀ e, (T e : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive) (l : ℕ → ι) {F F' : RealFlag m}
    (hF : ∀ n, ∃ G, IsNonnegFlag G ∧ F = ((List.range n).map fun i => T (l i)).prod • G)
    (hF' : ∀ n, ∃ G, IsNonnegFlag G ∧ F' = ((List.range n).map fun i => T (l i)).prod • G) :
    F = F' := by
  classical
  have := Fintype.ofFinite ι
  induction F using QuotientGroup.induction_on with
  | H g =>
  induction F' using QuotientGroup.induction_on with
  | H g' =>
  refine eq_of_columnMinor_eq fun k hk => ?_
  have : Nonempty (Fin k ↪o Fin m) := ⟨Fin.castLEOrderEmb hk⟩
  -- the matrices of minors of the family and a common interval for their entries
  set C : ι → Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) ℝ :=
    fun e r s => ((T e : Matrix (Fin m) (Fin m) ℝ).submatrix r s).det
  obtain ⟨a, b, ha, hab, hC⟩ : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ e r s, a ≤ C e r s ∧ C e r s ≤ b := by
    have hpos : ∀ p : ι × (Fin k ↪o Fin m) × (Fin k ↪o Fin m), 0 < C p.1 p.2.1 p.2.2 :=
      fun p => hT p.1 k _ _ p.2.1.strictMono p.2.2.strictMono
    have : Nonempty ι := ⟨l 0⟩
    obtain ⟨p, hp⟩ := Finite.exists_min fun p : ι × (Fin k ↪o Fin m) × (Fin k ↪o Fin m) =>
      C p.1 p.2.1 p.2.2
    obtain ⟨q, hq⟩ := Finite.exists_max fun p : ι × (Fin k ↪o Fin m) × (Fin k ↪o Fin m) =>
      C p.1 p.2.1 p.2.2
    exact ⟨_, _, hpos p, hp q, fun e r s => ⟨hp (e, r, s), hq (e, r, s)⟩⟩
  obtain ⟨w, θ, K, hθ0, hθ1, -, hw⟩ :=
    exists_limitDirection (ι := Fin k ↪o Fin m) ha hab
  set S : ℕ → Matrix (Fin k ↪o Fin m) (Fin k ↪o Fin m) ℝ := fun i => C (l i)
  obtain ⟨-, hw1, -, hwn⟩ := hw S fun i r s => hC (l i) r s
  have hminor : ∀ (n : ℕ) (G : GL (Fin m) ℝ) (r : Fin k ↪o Fin m),
      columnMinor ((((List.range n).map fun i => T (l i)).prod * G : GL (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ) hk r =
      (partialProd S n *ᵥ fun s : Fin k ↪o Fin m =>
        columnMinor (G : Matrix (Fin m) (Fin m) ℝ) hk s) r := by
    intro n
    induction n with
    | zero => intro G r; simp [partialProd]
    | succ n ih =>
      intro G r
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc, ih, partialProd_add]
      simp only [← mulVec_mulVec]
      congr 1
      ext s
      rw [Units.val_mul, columnMinor_mul,
        show partialProd (fun j => S (n + j)) 1 = S n by simp [partialProd, List.range_one]]
      rfl
  -- the minors of both frames are proportional to the limit direction
  have key : ∀ x : GL (Fin m) ℝ,
      (∀ n, ∃ G, IsNonnegFlag G ∧
        (x : RealFlag m) = ((List.range n).map fun i => T (l i)).prod • G) →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ r : Fin k ↪o Fin m,
        c * columnMinor (x : Matrix (Fin m) (Fin m) ℝ) hk r = w S r := by
    intro x hx
    set v : (Fin k ↪o Fin m) → ℝ := fun r => columnMinor (x : Matrix (Fin m) (Fin m) ℝ) hk r
    have hshare : ∀ r, share v r = w S r := by
      intro r
      have hle : ∀ n, |share v r - w S r| ≤ K * θ ^ n := by
        intro n
        obtain ⟨G, hG, hxG⟩ := hx n
        induction G using QuotientGroup.induction_on with
        | H G =>
        rw [MulAction.Quotient.smul_mk, smul_eq_mul] at hxG
        set P := ((List.range n).map fun i => T (l i)).prod
        obtain ⟨σ, hσ, hpos⟩ := exists_smul_columnMinor_nonneg hG hk
        set u : (Fin k ↪o Fin m) → ℝ :=
          fun s => σ * columnMinor (G : Matrix (Fin m) (Fin m) ℝ) hk s
        have hσ0 : σ ≠ 0 := by
          rintro rfl
          exact hpos.ne' (Finset.sum_eq_zero fun s _ => by simp)
        obtain ⟨c, hc⟩ := columnMinor_mul_borel ((P * G : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
          (QuotientGroup.eq.1 hxG.symm) hk
        have hv : v = (c / σ) • (partialProd S n *ᵥ u) := by
          ext s
          simp only [v, Pi.smul_apply, smul_eq_mul]
          rw [show (x : Matrix (Fin m) (Fin m) ℝ) =
              ((P * G : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *
                (((P * G)⁻¹ * x : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) by
            rw [← Units.val_mul, mul_inv_cancel_left], hc, hminor n G]
          rw [show u = σ • fun s : Fin k ↪o Fin m =>
            columnMinor (G : Matrix (Fin m) (Fin m) ℝ) hk s from rfl, mulVec_smul]
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
        have hc0 : c / σ ≠ 0 := by
          intro h0
          have h1 := columnMinor_mul ((x⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
            (x : Matrix (Fin m) (Fin m) ℝ) hk (Fin.castLE hk)
          rw [Units.inv_mul, columnMinor, submatrix_one _ (Fin.castLE_injective hk), det_one] at h1
          have hv0 : ∀ s, v s = 0 := fun s => by rw [hv, h0]; simp
          simp only [v] at hv0
          simp [hv0] at h1
        rw [hv, share_smul hc0]
        exact (Finset.single_le_sum (f := fun r => |share (partialProd S n *ᵥ u) r - w S r|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ r)).trans (hwn n u hσ hpos)
      have ht : Filter.Tendsto (fun n => K * θ ^ n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul K
      exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' ht hle))
    refine ⟨(∑ r, v r)⁻¹, fun h0 => ?_, fun r => hshare r⟩
    exact one_ne_zero (hw1.symm.trans (Finset.sum_eq_zero fun r _ => by
      rw [← hshare r, share, Pi.smul_apply, h0, zero_smul]))
  obtain ⟨c, hc0, hc⟩ := key g hF
  obtain ⟨c', hc'0, hc'⟩ := key g' hF'
  exact ⟨c / c', fun r => by
    rw [div_mul_eq_mul_div, eq_div_iff hc'0, mul_comm, hc', hc]⟩

end GarsideBaxter.HigherTeichmuller
