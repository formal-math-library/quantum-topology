/-
Minors of the transport matrix of the triangle.
-/
import Canon.Lemmas.QuantumMatrix.Det
import Canon.Lemmas.QuantumMatrix.Transpose
import Canon.Lemmas.QuantumTrace.SLn.TransportIdentities

/-!
# Minors of the transport matrix of the triangle

The quantum minor of the arcs from consecutive segments of the bottom side to the last segments of
the right side is one monomial: only one family of paths does not intersect.  In the auxiliary
torus the transport matrix is a product of staircase matrices, and the minor is multiplied in each
strip by the quantum determinant of a triangular matrix.

## Main results

* `QuantumGroup.IsQMatrix.qdet_mul_of_commute`: the quantum determinant of a product.
* `SLnTriangle.qdet_partialTransport`: the minors in the auxiliary torus.
* `SLnTriangle.qdet_bottomMatrix_minor`: the minors of the bottom matrix.
-/

open Finset
open scoped TensorProduct

namespace QuantumGroup

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}

/-- The quantum determinant of the product of a quantum matrix with a matrix whose entries commute
with its own. -/
theorem IsQMatrix.qdet_mul_of_commute {X : Fin n → Fin n → B} (hX : IsQMatrix q X)
    (Y : Fin n → Fin n → B) (h : ∀ i j k l, Commute (X i j) (Y k l)) :
    qdet q (fun i j => ∑ k, X i k * Y k j) = qdet q X * qdet q Y := by
  let SX := Algebra.adjoin R (Set.range fun p : Fin n × Fin n => X p.1 p.2)
  let SY := Subalgebra.centralizer R (SX : Set B)
  let f : SX ⊗[R] SY →ₐ[R] B := Algebra.TensorProduct.lift SX.val SY.val fun x y =>
    (Subalgebra.mem_centralizer_iff R).1 y.2 x x.2
  have hf : ∀ (a : SX) (b : SY), f (a ⊗ₜ[R] b) = (a : B) * b := fun a b =>
    Algebra.TensorProduct.lift_tmul SX.val SY.val _ a b
  let X' : Fin n → Fin n → SX := fun i j => ⟨X i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  let Y' : Fin n → Fin n → SY := fun i j => ⟨Y i j, (Subalgebra.mem_centralizer_iff R).2
    fun x hx => by
      have hle : SX ≤ Subalgebra.centralizer R {Y i j} := Algebra.adjoin_le (by
        rintro _ ⟨p, rfl⟩
        exact (Subalgebra.mem_centralizer_iff R).2 fun y hy => by
          rw [Set.mem_singleton_iff.1 hy]
          exact (h p.1 p.2 i j).symm.eq)
      exact ((Subalgebra.mem_centralizer_iff R).1 (hle hx) _ rfl).symm⟩
  have hX' : IsQMatrix q X' :=
    ⟨fun i k l hkl => Subtype.ext (hX.row i hkl), fun i j k hij => Subtype.ext (hX.col hij k),
      fun i j k l hij hkl => Subtype.ext (hX.anti hij hkl),
      fun i j k l hij hkl => Subtype.ext (hX.diag hij hkl)⟩
  have key := congrArg f (hX'.qdet_tmul Y')
  rw [map_qdet, hf] at key
  simp only [map_sum, hf] at key
  exact key.trans (congrArg₂ _ (map_qdet SX.val q X') (map_qdet SY.val q Y'))

/-- The quantum determinant of a triangular matrix. -/
theorem qdet_of_triangular {X : Fin n → Fin n → B}
    (h : (∀ i j, i < j → X i j = 0) ∨ ∀ i j, j < i → X i j = 0) (q : Rˣ) :
    qdet q X = (List.ofFn fun i => X i i).prod := by
  unfold qdet
  rw [Fintype.sum_eq_single 1]
  · have h0 : inversions (1 : Equiv.Perm (Fin n)) = 0 := inversions_id
    rw [h0, pow_zero, one_smul]
    rfl
  · intro σ hσ
    have hsum : ∑ i, ((σ i : ℕ)) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp σ fun i => (i : ℕ)
    obtain ⟨i, hi⟩ : ∃ i, X (σ i) i = 0 := by
      by_contra! hne
      refine hσ (Equiv.ext fun i => Fin.ext ?_)
      rcases h with h | h
      · exact ((sum_eq_sum_iff_of_le fun i _ =>
          Fin.val_le_of_le (not_lt.1 fun hi => hne i (h _ _ hi))).1 hsum.symm i (mem_univ i)).symm
      · exact (sum_eq_sum_iff_of_le fun i _ =>
          Fin.val_le_of_le (not_lt.1 fun hi => hne i (h _ _ hi))).1 hsum i (mem_univ i)
    rw [List.prod_eq_zero, smul_zero]
    exact List.mem_ofFn.2 ⟨i, hi⟩

end QuantumGroup

namespace Skein.QuantumTorus

/-- The product of monomials whose forms vanish. -/
theorem prod_ofFn_e {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
    {β : Λ →+ Λ →+ ℤ} : ∀ {k : ℕ} (a : Fin k → Λ), (∀ i j, β (a i) (a j) = 0) →
      (List.ofFn fun i => e (R := R) q β (a i)).prod = e q β (∑ i, a i)
  | 0, a, _ => by simp [e_zero]
  | k + 1, a, h => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_e (fun i => a i.succ) fun i j => h _ _,
      e_mul_e, map_sum, sum_eq_zero fun i _ => h _ _, zpow_zero, Units.val_one, one_smul,
      Fin.sum_univ_succ]

end Skein.QuantumTorus

namespace SLnTriangle

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### The minors in the auxiliary torus -/

/-- The position on the line `M` of the path with the number `c` in the family that does not
intersect: all paths first descend and then stay. -/
def framePath (n i k c M : ℕ) : ℕ :=
  if M ≤ i + k then n + i + c - M else n - k + c

/-- An entry of a partial product vanishes if no path leads to it. -/
theorem partialTransport_eq_zero (u : Rˣ) : ∀ (M : ℕ) (I c : Fin (2 * n)),
    (c : ℕ) + M < I ∨ n ≤ (c : ℕ) ∧ (c : ℕ) + M ≠ I → partialTransport (R := R) u n M I c = 0
  | 0, I, c, h => if_neg fun he => by subst he; omega
  | M + 1, I, c, h => by
    refine sum_eq_zero fun d _ => ?_
    by_cases hs : IsStep n M d c
    · rw [partialTransport_eq_zero u M I d (by unfold IsStep at hs; omega), zero_mul]
    · rw [stepMatrix, if_neg hs, mul_zero]

/-- The number of points of the line `M` on the left of the path with the number `c`. -/
theorem lineState_framePath {i k c M : ℕ} (hik : i + k ≤ n) (hc : c < k) (hM : M ≤ n) :
    lineState n M (framePath n i k c M) =
      if M ≤ i + c then M + 1 else if M ≤ i + k then i + c + 1 else M + 1 + c - k := by
  unfold framePath lineState
  split_ifs <;> omega

/-- Two steps of the family in one strip pair to zero. -/
theorem chipForm_framePath_step {i k : ℕ} (hik : i + k ≤ n) {M : ℕ} (hM : M < n) (c d : Fin k) :
    chipForm n (stepVec n M (framePath n i k c M) (framePath n i k c (M + 1)))
      (stepVec n M (framePath n i k d M) (framePath n i k d (M + 1))) = 0 := by
  -- the chips of the strip have numbers of one parity
  let A : Fin k → ℕ := fun c =>
    if M < i + c then 0 else if M < i + k then 2 * (i + c + 1) else 2 * (M + c - k) + 3
  have e : ∀ c : Fin k, chipVec n M (framePath n i k c M) (framePath n i k c (M + 1)) M =
      fun t => if t + 1 = A c then 1 else 0 := fun c => by
    funext t
    have hc := c.2
    simp only [chipVec, lineState_framePath hik c.2 hM.le, lineState_framePath hik c.2 hM, A,
      true_and]
    exact if_congr (by grind) rfl rfl
  have hA : ∀ c, A c ≤ 2 * M + 2 := fun c => by
    have hc := c.2
    simp only [A]
    split_ifs <;> omega
  have hpar : ∀ c d, ¬ (1 ≤ A c ∧ A d = A c + 1) := fun c d h => by
    simp only [A] at h
    grind
  rw [chipForm_stepVec, if_pos ⟨rfl, hM⟩, e, e, chipPairing_single _ _ _ (hA c) (hA d),
    if_neg (hpar c d), if_neg (hpar d c), sub_self]

/-- The weight of the steps up to a line pairs to zero with the later steps. -/
theorem chipForm_pathWeight_stepVec (p : ℕ → ℕ) (M c c' : ℕ) :
    chipForm n (pathWeight n M p) (stepVec n M c c') = 0 := by
  rw [chipForm_apply]
  refine sum_eq_zero fun r _ => ?_
  by_cases hr : r < M
  · simp [chipPairing, stepVec, chipVec, hr.ne]
  · simp [chipPairing, fst_pathWeight, hr]

/-- The rows of the minor. -/
def frameRow {i k : ℕ} (hik : i + k ≤ n) (c : Fin k) : Fin (2 * n) :=
  ⟨n + i + c, by omega⟩

/-- The columns of the minor on the line `M`. -/
def frameColumn {i k : ℕ} (hik : i + k ≤ n) (M : ℕ) (c : Fin k) : Fin (2 * n) :=
  ⟨framePath n i k c M, by
    have := c.2
    unfold framePath
    split_ifs <;> omega⟩

/-- The columns of the minor are in increasing order. -/
theorem strictMono_frameColumn {i k : ℕ} (hik : i + k ≤ n) (M : ℕ) :
    StrictMono (frameColumn hik M) := fun c d (h : (c : ℕ) < d) => by
  show framePath n i k c M < framePath n i k d M
  have := d.2
  unfold framePath
  split_ifs <;> omega

/-- **The minors of the partial products** are monomials. -/
theorem qdet_partialTransport (u : Rˣ) {i k : ℕ} (hik : i + k ≤ n) : ∀ M, M ≤ n →
    QuantumGroup.qdet (u ^ 2)⁻¹ (fun r c : Fin k =>
        partialTransport (R := R) u n M (frameRow hik r) (frameColumn hik M c)) =
      e u (chipForm n) (∑ c : Fin k, pathWeight n M (framePath n i k c))
  | 0, _ => by
    have hd : ∀ r c : Fin k,
        partialTransport (R := R) u n 0 (frameRow hik r) (frameColumn hik 0 c) =
          if r = c then e u (chipForm n) (startVec n (n + i + c)) else 0 := fun r c => by
      have hrc : frameRow hik r = frameColumn hik 0 c ↔ r = c := by
        simp [frameRow, frameColumn, framePath, Fin.ext_iff]
      by_cases h : r = c
      · subst h
        rw [partialTransport, if_pos (hrc.2 rfl), if_pos rfl]
        rfl
      · rw [partialTransport, if_neg fun h' => h (hrc.1 h'), if_neg h]
    simp only [hd]
    rw [QuantumGroup.qdet_of_triangular (.inl fun r c h => if_neg h.ne)]
    simp only [if_true]
    rw [prod_ofFn_e _ fun c d => by simp [chipForm_apply, chipPairing, startVec]]
    simp [pathWeight, framePath]
  | M + 1, hM => by
    have hrec : ∀ r c : Fin k,
        partialTransport (R := R) u n (M + 1) (frameRow hik r) (frameColumn hik (M + 1) c) =
          ∑ l : Fin k, partialTransport u n M (frameRow hik r) (frameColumn hik M l) *
            stepMatrix u n M (frameColumn hik M l) (frameColumn hik (M + 1) c) := fun r c => by
      refine (Fintype.sum_of_injective _ (strictMono_frameColumn hik M).injective _ _
        (fun d hd => ?_) fun _ => rfl).symm
      by_cases hs : IsStep n M d (frameColumn hik (M + 1) c)
      · rw [partialTransport_eq_zero, zero_mul]
        have hne : ∀ l, l < k → framePath n i k l M ≠ d := fun l hl h =>
          hd ⟨⟨l, hl⟩, Fin.ext h⟩
        have h0 := hne c c.2
        have h1 := hne (c - 1) (by omega)
        have h2 : (c : ℕ) + 1 < k → framePath n i k (c + 1) M ≠ d := hne (c + 1)
        have hc := c.2
        have hr := r.2
        simp only [IsStep, frameColumn, frameRow, framePath] at hs h0 h1 h2 ⊢
        split_ifs at hs h0 h1 h2 <;> omega
      · rw [stepMatrix, if_neg hs, mul_zero]
    have hcomm : ∀ I d d' c : Fin (2 * n),
        Commute (partialTransport (R := R) u n M I d) (stepMatrix u n M d' c) := fun I d d' c => by
      rw [partialTransport_eq_sum u n M (by omega), stepMatrix]
      split_ifs
      · refine Commute.list_sum_left _ _ fun x hx => ?_
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact commute_e_of_form_eq_zero u n (chipForm_pathWeight_stepVec p M _ _)
      · exact Commute.zero_right _
    have hstep : ∀ c : Fin k, IsStep n M (frameColumn hik M c) (frameColumn hik (M + 1) c) :=
      fun c => by
        have hc := c.2
        simp only [IsStep, frameColumn, framePath]
        split_ifs <;> omega
    simp only [hrec]
    rw [QuantumGroup.IsQMatrix.qdet_mul_of_commute
      ((isQMatrix_partialTransport u n M (by omega)).submatrix (f := frameRow hik)
        (fun c d h => Nat.add_lt_add_left h _) (strictMono_frameColumn hik M))
      (fun l c => stepMatrix u n M (frameColumn hik M l) (frameColumn hik (M + 1) c))
      fun _ _ _ _ => hcomm _ _ _ _, qdet_partialTransport u hik M (by omega),
      QuantumGroup.qdet_of_triangular]
    · simp only [stepMatrix, if_pos (hstep _)]
      rw [prod_ofFn_e
        (fun c : Fin k => stepVec n M (frameColumn hik M c) (frameColumn hik (M + 1) c))
        fun c d => chipForm_framePath_step hik hM c d, e_mul_e, map_sum, map_sum,
        sum_eq_zero fun c _ => ?_, zpow_zero, Units.val_one, one_smul, ← sum_add_distrib]
      · rfl
      · rw [AddMonoidHom.finsetSum_apply]
        exact sum_eq_zero fun d _ => chipForm_pathWeight_stepVec _ M _ _
    · have hzero : ∀ l c : Fin k, ¬ IsStep n M (frameColumn hik M l) (frameColumn hik (M + 1) c) →
          stepMatrix (R := R) u n M (frameColumn hik M l) (frameColumn hik (M + 1) c) = 0 :=
        fun l c h => if_neg h
      rcases Nat.lt_or_ge M (i + k) with h | h
      · refine .inr fun l c hlc => hzero l c ?_
        have hlc' : (c : ℕ) < l := hlc
        have hl := l.2
        simp only [IsStep, frameColumn, framePath]
        split_ifs <;> omega
      · refine .inl fun l c hlc => hzero l c ?_
        have hlc' : (l : ℕ) < c := hlc
        have hc := c.2
        simp only [IsStep, frameColumn, framePath]
        split_ifs <;> omega

/-! ### The minors of the bottom matrix -/

section Transfer

variable {B : Type*} [Ring B] [Algebra R B] {ω : Rˣ} {y : (Point n → ℤ) → B}

variable (R n ω) in
/-- The span of the monomials of the weights that count each path as one from the bottom side. -/
def bottomSpan : Submodule R (Skein.QuantumTorus R (ω ^ n ^ 2) (chipForm n)) :=
  Submodule.span R (e (ω ^ n ^ 2) (chipForm n) ''
    {v | v ∈ weightLattice n ∧ bottomCount v = v.2.2})

/-- On weights from the bottom side the reading is multiplicative. -/
theorem evalWeight_mul (hy : IsMonomialFamily n ω y) (hn : 0 < n)
    {x x' : Skein.QuantumTorus R (ω ^ n ^ 2) (chipForm n)} (hx : x ∈ bottomSpan R n ω)
    (hx' : x' ∈ bottomSpan R n ω) :
    x * x' ∈ bottomSpan R n ω ∧ evalWeight ω y (x * x') = evalWeight ω y x * evalWeight ω y x' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    induction hx' using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨v', hv', rfl⟩ := hx'
      constructor
      · rw [e_mul_e]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨add_mem hv.1 hv'.1, ?_⟩, rfl⟩)
        exact congrArg₂ (· + ·) hv.2 hv'.2
      · rw [evalWeight_e, evalWeight_e, monomialOf_mul hy hn hv.1 hv'.1, hv.2, hv'.2, sub_self,
          mul_zero, zpow_zero, Units.val_one, one_smul]
    | zero => simp
    | add x' z _ _ h h' =>
      rw [mul_add, map_add, map_add, mul_add, h.2, h'.2]
      exact ⟨add_mem h.1 h'.1, rfl⟩
    | smul r x' _ h =>
      rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h.2]
      exact ⟨Submodule.smul_mem _ _ h.1, rfl⟩
  | zero => simp
  | add x z _ _ h h' =>
    rw [add_mul, map_add, map_add, add_mul, h.2, h'.2]
    exact ⟨add_mem h.1 h'.1, rfl⟩
  | smul r x _ h =>
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h.2]
    exact ⟨Submodule.smul_mem _ _ h.1, rfl⟩

/-- The reading of a product of sums of weights from the bottom side. -/
theorem evalWeight_prod (hy : IsMonomialFamily n ω y) (hn : 0 < n) :
    ∀ {k : ℕ} {x : Fin k → Skein.QuantumTorus R (ω ^ n ^ 2) (chipForm n)},
      (∀ i, x i ∈ bottomSpan R n ω) → (List.ofFn x).prod ∈ bottomSpan R n ω ∧
        evalWeight ω y (List.ofFn x).prod = (List.ofFn fun i => evalWeight ω y (x i)).prod
  | 0, x, _ => by
    simp only [List.ofFn_zero, List.prod_nil, ← e_zero (q := ω ^ n ^ 2) (ω := chipForm n),
      evalWeight_e, monomialOf, map_zero, hy.map_zero, and_true]
    exact Submodule.subset_span ⟨0, ⟨zero_mem _, rfl⟩, rfl⟩
  | k + 1, x, hx => by
    obtain ⟨h1, h2⟩ := evalWeight_prod hy hn fun i => hx i.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← h2]
    exact evalWeight_mul hy hn (hx 0) h1

/-- The entries of the bottom block are sums of weights from the bottom side. -/
theorem partialTransport_mem_bottomSpan {I c : Fin (2 * n)} (hI : n ≤ (I : ℕ)) (hc : (c : ℕ) < n) :
    partialTransport (ω ^ n ^ 2) n n I c ∈ bottomSpan R n ω := by
  rw [partialTransport_eq_sum _ n n le_rfl]
  refine list_sum_mem fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h0, h1, hs⟩ := eq_and_isStep_of_mem_paths n n I c p hp
  refine Submodule.subset_span ⟨_, ⟨pathWeight_mem (by omega) hs, ?_⟩, rfl⟩
  have hl : lineState n 0 I = 1 := by
    unfold lineState
    omega
  rw [degree_pathWeight, bottomCount, rows_pathWeight, h0]
  simp [hl]

/-- **The minors of the bottom matrix**: the minor of the rows `i, …, i + k - 1` and the last `k`
columns is the monomial of the paths that do not intersect. -/
theorem qdet_bottomMatrix_minor (hy : IsMonomialFamily n ω y) (hn : 0 < n) {i k : ℕ}
    (hik : i + k ≤ n) :
    QuantumGroup.qdet (ω ^ (2 * n ^ 2))⁻¹ (fun r c : Fin k =>
        bottomMatrix n y ⟨i + r, by omega⟩ ⟨n - k + c, by omega⟩) =
      y (onPoints n (pathExponent n (∑ c : Fin k, pathWeight n n (framePath n i k c)))) := by
  have hcol : ∀ c : Fin k, (frameColumn hik n c : ℕ) = n - k + c := fun c => by
    simp only [frameColumn, framePath]
    split_ifs <;> omega
  have hentry : ∀ r c : Fin k, evalWeight ω y (partialTransport (ω ^ n ^ 2) n n (frameRow hik r)
      (frameColumn hik n c)) = bottomMatrix n y ⟨i + r, by omega⟩ ⟨n - k + c, by omega⟩ :=
    fun r c => by
      rw [evalWeight_partialTransport, hcol]
      show _ = transportSum n y (n + (i + r)) (n - k + c)
      rw [← add_assoc]
      rfl
  have hmem : ∀ r c : Fin k, partialTransport (ω ^ n ^ 2) n n (frameRow hik r)
      (frameColumn hik n c) ∈ bottomSpan R n ω := fun r c =>
    partialTransport_mem_bottomSpan (Nat.le_add_right_of_le (Nat.le_add_right _ _))
      (by rw [hcol]; omega)
  have h := congrArg (evalWeight ω y) (qdet_partialTransport (ω ^ n ^ 2) hik n le_rfl)
  rw [evalWeight_e, QuantumGroup.qdet, map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  rw [map_smul, (evalWeight_prod hy hn fun c => hmem (σ c) c).2]
  simp only [hentry]
  rw [show ((ω ^ n ^ 2) ^ 2)⁻¹ = (ω ^ (2 * n ^ 2))⁻¹ by rw [← pow_mul, mul_comm]]

end Transfer

end SLnTriangle
