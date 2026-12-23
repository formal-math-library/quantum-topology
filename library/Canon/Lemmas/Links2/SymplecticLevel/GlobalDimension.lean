import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.GarsideBaxter.Anosov.CauchyBinet
import Canon.Lemmas.TensorCat.SymplecticLevel.SineDet
import Canon.Published2.SymplecticLevel

/-!
# The global dimension of the even part of the symplectic fusion category

The diagrams with at most `n` rows and at most `k` columns correspond to the increasing vectors
with `n` entries between `1` and `k + n`, and the squares of the determinants of sines that these
vectors cut out are summed by the Cauchy–Binet formula.

## Main results

* `Published2.SymplecticLevel.exists_shiftedWeight_eq`, `shiftedWeight_injOn`: the correspondence.
* `Published2.SymplecticLevel.evenGlobalDimension_eq`: the global dimension of the even part.
-/

open Real Finset
open TubaWenzl (symplecticLabels)

namespace Published2.SymplecticLevel

variable {n k : ℕ}

/-- The shifted weight of the empty diagram is `(n, n - 1, …, 1)`. -/
theorem shiftedWeight_bot (n : ℕ) (i : Fin n) : shiftedWeight n ⊥ i = n - i := by
  simp [shiftedWeight, YoungDiagram.rowLen]

/-- The shifted weight is strictly decreasing. -/
theorem shiftedWeight_strictAnti (n : ℕ) (μ : YoungDiagram) : StrictAnti (shiftedWeight n μ) :=
  fun i j h => by
    have := μ.rowLen_anti i j h.le
    have : (i : ℕ) < j := h
    have := j.isLt
    simp only [shiftedWeight]
    omega

/-- For a diagram with at most `k` columns the values lie between `1` and `k + n`. -/
theorem shiftedWeight_mem {μ : YoungDiagram} (hμ : μ ∈ symplecticLabels n k) (i : Fin n) :
    1 ≤ shiftedWeight n μ i ∧ shiftedWeight n μ i ≤ k + n := by
  have := μ.rowLen_anti 0 i (Nat.zero_le _)
  have := hμ.2
  have := i.isLt
  simp only [shiftedWeight]
  omega

/-- A diagram with at most `n` rows is determined by its shifted weight. -/
theorem shiftedWeight_injOn : Set.InjOn (shiftedWeight n) (symplecticLabels n k) := by
  intro μ hμ ν hν h
  have hrow : ∀ i, μ.rowLen i = ν.rowLen i := fun i => by
    rcases lt_or_ge i n with hi | hi
    · have := congrFun h ⟨i, hi⟩
      simp only [shiftedWeight] at this
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hμ.1.trans hi),
        YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (hν.1.trans hi)]
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, hrow]

/-- Every strictly decreasing vector between `1` and `k + n` is the shifted weight of a diagram. -/
theorem exists_shiftedWeight_eq {f : Fin n → ℕ} (hf : StrictAnti f)
    (hmem : ∀ i, 1 ≤ f i ∧ f i ≤ k + n) : ∃ μ ∈ symplecticLabels n k, shiftedWeight n μ = f := by
  have hgap : ∀ i j (hj : j < n) (hij : i ≤ j), f ⟨j, hj⟩ + (j - i) ≤ f ⟨i, by omega⟩ := by
    intro i j hj hij
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      simp
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · simp
      · have h1 := ih (by omega) (by omega)
        have h2 : f ⟨j + 1, hj⟩ < f ⟨j, by omega⟩ := hf (Nat.lt_succ_self j)
        omega
  have hlow : ∀ i (hi : i < n), n - i ≤ f ⟨i, hi⟩ := fun i hi => by
    have := hgap i (n - 1) (by omega) (by omega)
    have := (hmem ⟨n - 1, by omega⟩).1
    omega
  let r : ℕ → ℕ := fun i => if h : i < n then f ⟨i, h⟩ - (n - i) else 0
  have hr : Antitone r := fun i j hij => by
    simp only [r]
    split_ifs with hj hi
    · have := hgap i j hj hij
      have := hlow j hj
      omega
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  have hrow := YoungDiagram.rowLen_ofRows n r hr
  have hlt : ∀ i (hi : i < n), (YoungDiagram.ofRows n r hr).rowLen i = f ⟨i, hi⟩ - (n - i) :=
    fun i hi => by simp [hrow, r, hi]
  refine ⟨YoungDiagram.ofRows n r hr, ⟨?_, ?_⟩, ?_⟩
  · by_contra h
    have := YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h))
    simp [hrow] at this
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hrow]
    · have := (hmem ⟨0, hn⟩).2
      rw [hlt 0 hn]
      omega
  · funext i
    have := hlow i i.isLt
    rw [shiftedWeight, hlt i i.isLt]
    simp only [Fin.eta] at *
    omega

/-- The sines of the multiples of `π / h` are orthogonal. -/
theorem sum_sin_mul_sin {h a b : ℕ} (ha : 0 < a) (ha' : a < h) (hb : 0 < b) (hb' : b < h) :
    ∑ j ∈ range h, sin (π * a * j / h) * sin (π * b * j / h) = if a = b then (h : ℝ) / 2 else 0 := by
  have key : ∀ j : ℕ, sin (π * a * j / h) * sin (π * b * j / h) =
      (cos (π * ((a : ℤ) - b : ℤ) / h * j) - cos (π * ((a : ℤ) + b : ℤ) / h * j)) / 2 := fun j => by
    rw [show π * ((a : ℤ) - b : ℤ) / h * j = π * a * j / h - π * b * j / h by push_cast; ring,
      show π * ((a : ℤ) + b : ℤ) / h * j = π * a * j / h + π * b * j / h by push_cast; ring,
      cos_sub, cos_add]
    ring
  rw [sum_congr rfl fun j _ => key j, ← sum_div, sum_sub_distrib,
    TensorCat.SymplecticLevel.sum_cos_pi_div (k := (a : ℤ) + b) (by omega) (by rw [abs_lt]; omega)]
  split_ifs with hab
  · subst hab
    simp [← two_mul, zpow_mul]
  · rw [TensorCat.SymplecticLevel.sum_cos_pi_div (k := (a : ℤ) - b) (by omega)
      (by rw [abs_lt]; omega), show (a : ℤ) + b = (a - b) + 2 * b by ring,
      zpow_add₀ (by norm_num), zpow_mul]
    simp

/-- The matrix of the sines of `π a j / (k + n + 1)`, with rows `a = n, …, 1`. -/
private noncomputable def sines (n k : ℕ) : Matrix (Fin n) (Fin (k + n)) ℝ :=
  Matrix.of fun i j => sin (π * (n - i : ℕ) * (j + 1 : ℕ) / (k + n + 1 : ℕ))

private theorem sum_fin_succ {m : ℕ} {f : ℕ → ℝ} (h0 : f 0 = 0) :
    ∑ j : Fin m, f (j + 1) = ∑ j ∈ range (m + 1), f j := by
  rw [sum_range_succ', h0, add_zero, Fin.sum_univ_eq_sum_range fun j => f (j + 1)]

private theorem sines_mul_transpose (n k : ℕ) :
    sines n k * (sines n k).transpose = Matrix.diagonal fun _ => ((k : ℝ) + n + 1) / 2 := by
  ext i j
  have h := sum_sin_mul_sin (h := k + n + 1) (a := n - i) (b := n - j) (by omega) (by omega)
    (by omega) (by omega)
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [sines, Matrix.transpose_apply, Matrix.of_apply]
  rw [sum_fin_succ (f := fun x => sin (π * (n - i : ℕ) * x / (k + n + 1 : ℕ)) *
    sin (π * (n - j : ℕ) * x / (k + n + 1 : ℕ))) (by simp), h]
  have : n - (i : ℕ) = n - j ↔ i = j := by
    rw [Fin.ext_iff]
    omega
  simp only [this]
  push_cast
  rfl

private theorem det_sines_sign (hn : 0 < n) (hk : 0 < k) :
    (sines n k * Matrix.diagonal (fun j : Fin (k + n) => (-1 : ℝ) ^ ((j : ℕ) + 1)) *
      (sines n k).transpose).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨n - 1, by omega⟩ fun j => ?_
  have h := sum_sin_mul_sin (h := k + n + 1) (a := k + n) (b := n - j) (by omega) (by omega)
    (by omega) (by omega)
  rw [if_neg (by omega)] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, sines, Matrix.transpose_apply, Matrix.of_apply]
  rw [sum_fin_succ (f := fun x => sin (π * (n - (n - 1) : ℕ) * x / (k + n + 1 : ℕ)) * (-1) ^ x *
    sin (π * (n - j : ℕ) * x / (k + n + 1 : ℕ))) (by simp), ← neg_eq_zero, ← sum_neg_distrib, ← h]
  refine sum_congr rfl fun x _ => ?_
  rw [← neg_mul]
  congr 1
  have e : π * (k + n : ℕ) * x / (k + n + 1 : ℕ) =
      x * π - π * (n - (n - 1) : ℕ) * x / (k + n + 1 : ℕ) := by
    rw [show n - (n - 1) = 1 by omega]
    have : ((k + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  rw [e, sin_nat_mul_pi_sub]
  ring

private theorem sum_orderEmbedding {m : ℕ} (w : Fin m → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ∑ s : Fin n ↪o Fin m, (∏ i, w (s i)) * (A.submatrix id s).det ^ 2 =
      (A * Matrix.diagonal w * A.transpose).det := by
  have h := GarsideBaxter.det_submatrix_mul_eq_sum_orderEmbedding (A * Matrix.diagonal w)
    A.transpose id id
  rw [Matrix.submatrix_id_id] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  have e : (A * Matrix.diagonal w).submatrix id s =
      Matrix.of fun i j => w (s j) * A.submatrix id s i j := by
    ext i j
    simp [mul_comm]
  rw [e, Matrix.det_mul_row, ← Matrix.transpose_submatrix, Matrix.det_transpose]
  ring

/-- The diagrams of the label set are numbered by the increasing vectors. -/
private theorem exists_bijOn (n k : ℕ) : ∃ e : (Fin n ↪o Fin (k + n)) → YoungDiagram,
    Set.BijOn e Set.univ (symplecticLabels n k) ∧
      ∀ s i, shiftedWeight n (e s) i = s (Fin.rev i) + 1 := by
  have h : ∀ s : Fin n ↪o Fin (k + n), ∃ μ ∈ symplecticLabels n k,
      shiftedWeight n μ = fun i => (s (Fin.rev i) : ℕ) + 1 := fun s =>
    exists_shiftedWeight_eq
      (fun i j hij => Nat.succ_lt_succ (s.strictMono (Fin.rev_lt_rev.2 hij)))
      fun i => ⟨Nat.le_add_left 1 _, (s (Fin.rev i)).isLt⟩
  choose e he hes using h
  refine ⟨e, ⟨fun s _ => he s, fun s _ t _ hst => ?_, fun μ hμ => ?_⟩, fun s => congrFun (hes s)⟩
  · refine DFunLike.ext _ _ fun i => Fin.ext ?_
    have := congrFun ((hes s).symm.trans ((congrArg (shiftedWeight n) hst).trans (hes t)))
      (Fin.rev i)
    simpa using this
  · let s : Fin n ↪o Fin (k + n) := OrderEmbedding.ofStrictMono
      (fun i => ⟨shiftedWeight n μ (Fin.rev i) - 1, by
        have := shiftedWeight_mem hμ (Fin.rev i)
        omega⟩)
      fun i j hij => by
        have h1 := shiftedWeight_strictAnti n μ (Fin.rev_lt_rev.2 hij)
        have := shiftedWeight_mem hμ (Fin.rev i)
        exact Fin.mk_lt_mk.2 (by omega)
    refine ⟨s, Set.mem_univ _, shiftedWeight_injOn (he s) hμ ((hes s).trans (funext fun i => ?_))⟩
    have h1 := shiftedWeight_mem hμ i
    have h2 : (s (Fin.rev i) : ℕ) = shiftedWeight n μ i - 1 := by
      change shiftedWeight n μ (Fin.rev (Fin.rev i)) - 1 = _
      rw [Fin.rev_rev]
    rw [h2]
    omega

/-- **The global dimension of the even part** is half of `((k + n + 1) / 2) ^ n` divided by the
square of the determinant of sines of the empty diagram. -/
theorem evenGlobalDimension_eq (hn : 0 < n) (hk : 0 < k) :
    evenGlobalDimension n k =
      (((k : ℝ) + n + 1) / 2) ^ n / (2 * (sineMatrix n k ⊥ ⊥).det ^ 2) := by
  obtain ⟨e, he, hes⟩ := exists_bijOn n k
  have hdet : ∀ s, (sineMatrix n k (e s) ⊥).det ^ 2 = ((sines n k).submatrix id s).det ^ 2 := by
    intro s
    have h : (sineMatrix n k (e s) ⊥).transpose =
        ((sines n k).submatrix id s).submatrix id Fin.revPerm := by
      ext i j
      simp only [sineMatrix, sines, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.of_apply, hes, Fin.revPerm_apply, id_eq, shiftedWeight_bot]
      push_cast
      ring_nf
    rw [← Matrix.det_transpose, h, Matrix.det_permute', mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
  have hcard : ∀ s, (-1 : ℝ) ^ (e s).card =
      (-1) ^ (∑ i : Fin n, (n - (i : ℕ))) * ∏ i, (-1 : ℝ) ^ ((s i : ℕ) + 1) := by
    intro s
    have h1 : ∑ i : Fin n, ((s i : ℕ) + 1) = (e s).card + ∑ i : Fin n, (n - (i : ℕ)) := by
      rw [← Equiv.sum_comp Fin.revPerm, YoungDiagram.card_eq_sum (he.mapsTo (Set.mem_univ s)).1,
        ← Fin.sum_univ_eq_sum_range, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => (hes s i).symm
    rw [prod_pow_eq_pow_sum, h1, pow_add, mul_comm, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hsum := sum_orderEmbedding (fun j : Fin (k + n) => (-1 : ℝ) ^ ((j : ℕ) + 1)) (sines n k)
  rw [det_sines_sign hn hk] at hsum
  have hall := sum_orderEmbedding (fun _ : Fin (k + n) => (1 : ℝ)) (sines n k)
  rw [Matrix.diagonal_one, Matrix.mul_one, sines_mul_transpose, Matrix.det_diagonal] at hall
  simp only [prod_const_one, one_mul, prod_const, card_univ, Fintype.card_fin] at hall
  classical
  have hbij : Set.BijOn e {s | Even (e s).card} {μ | μ ∈ symplecticLabels n k ∧ Even μ.card} :=
    ⟨fun s hs => ⟨he.mapsTo (Set.mem_univ s), hs⟩, he.injOn.mono (Set.subset_univ _),
      fun μ hμ => by
        obtain ⟨s, -, rfl⟩ := he.surjOn hμ.1
        exact ⟨s, hμ.2, rfl⟩⟩
  rw [evenGlobalDimension, ← finsum_mem_eq_of_bijOn (f := fun s => quantumDimension n k (e s) ^ 2)
    e hbij fun _ _ => rfl, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have hfilter : (Set.toFinite {s | Even (e s).card}).toFinset =
      univ.filter fun s => Even (e s).card := by
    ext s
    simp
  have hterm : ∀ s, (if Even (e s).card then quantumDimension n k (e s) ^ 2 else 0) =
      (((sines n k).submatrix id s).det ^ 2 + (-1) ^ (∑ i : Fin n, (n - (i : ℕ))) *
        ((∏ i, (-1 : ℝ) ^ ((s i : ℕ) + 1)) * ((sines n k).submatrix id s).det ^ 2)) /
          (2 * (sineMatrix n k ⊥ ⊥).det ^ 2) := by
    intro s
    rw [← mul_assoc, ← hcard, ← hdet, quantumDimension, sMatrix, div_pow]
    split_ifs with h
    · rw [h.neg_one_pow]
      ring
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]
      ring
  rw [hfilter, sum_filter, sum_congr rfl fun s _ => hterm s, ← sum_div, sum_add_distrib, ← mul_sum,
    hsum, hall, mul_zero, add_zero]

end Published2.SymplecticLevel
