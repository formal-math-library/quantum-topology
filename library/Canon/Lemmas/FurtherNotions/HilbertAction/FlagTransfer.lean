/-
The relations between the operators that add boxes to Young diagrams.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagModel
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagOperators
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagRows
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagShifts

/-!
# From row lengths to Young diagrams

The first `n` row lengths take the operators that add boxes to Young diagrams to the operators on
row lengths, as long as the diagrams have at most `n` boxes.  So the relations between the latter
hold for the former.

## Main definitions

* `FurtherNotions.HilbertAction.rowModel hqt n`: the operators on the lengths of `n` rows.
* `FurtherNotions.HilbertAction.stableOperators K`: the operators on diagrams that are given by
  operators on row lengths.

## Main results

* `FurtherNotions.HilbertAction.D_rows`: the operators on a diagram and on its row lengths.
* `FurtherNotions.HilbertAction.flagRelations_chainOperator`: the relations.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open Finset FurtherTheory FlagModel

variable {K : Type*} [Field K] {q t : K} {n : ℕ}

/-! ### Row lengths -/

/-- The lengths of the first `n` rows. -/
def rows (n : ℕ) (ν : YoungDiagram) : Fin n → ℕ := fun i => ν.rowLen i

/-- A diagram with at most `n` boxes is determined by its first `n` rows. -/
theorem eq_of_rows_eq {ν μ : YoungDiagram} (hν : ν.card ≤ n) (hμ : μ.card ≤ n)
    (h : rows n ν = rows n μ) : ν = μ :=
  TopologicalVertex.rowLen_injOn ((DAHA.TypeA.colLen_le_card ν).trans hν)
    ((DAHA.TypeA.colLen_le_card μ).trans hμ) (congrFun h)

/-- The row `i` of the new box of a cover. -/
theorem exists_row_eq_of_covBy {ν μ : YoungDiagram} (h : ν ⋖ μ) {i : ℕ}
    (hi : μ.rowLen i ≠ ν.rowLen i) : (i, ν.rowLen i) ∉ ν.cells ∧
      μ.cells = insert (i, ν.rowLen i) ν.cells ∧ ν.colLen (ν.rowLen i) = i ∧
      μ.rowLen = Function.update ν.rowLen i (ν.rowLen i + 1) ∧
      μ.colLen = Function.update ν.colLen (ν.rowLen i) (i + 1) := by
  obtain ⟨j, h1⟩ := exists_row_of_covBy h
  obtain rfl : i = j := by
    by_contra hij
    exact hi (by rw [h1.2.2.2.1, Function.update_of_ne hij])
  exact h1

variable {ν μ : YoungDiagram} (h : ν ⋖ μ) {i j : Fin n}

include h

theorem exists_rows_ne (hn : μ.card ≤ n) : ∃ i, rows n μ i ≠ rows n ν i := by
  by_contra! h1
  exact h.lt.ne' (eq_of_rows_eq hn ((YoungDiagram.card_lt_card_of_lt h.lt).le.trans hn) (funext h1))

theorem rows_eq_add (hi : rows n μ i ≠ rows n ν i) : rows n μ = rows n ν + Pi.single i 1 := by
  funext j
  rw [rows, (exists_row_eq_of_covBy h hi).2.2.2.1]
  rcases eq_or_ne j i with rfl | hj
  · simp [rows]
  · simp [rows, hj, Fin.val_injective.ne hj]

/-- The row after that of the new box is shorter. -/
theorem rows_ne_of_covBy (hj : rows n μ j ≠ rows n ν j) (hij : (i : ℕ) = j + 1) :
    rows n μ i ≠ rows n μ j := by
  have h1 : i ≠ j := fun e => by
    subst e
    omega
  have h2 : rows n ν i ≤ rows n ν j := ν.rowLen_anti _ _ (by omega)
  rw [rows_eq_add h hj]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1]
  omega

omit h

/-- The row lengths of a diagram with a marked box, and the row of the box. -/
def markedRows (n : ℕ) : (YoungDiagram × YoungDiagram →₀ K) →ₗ[K] V₁ K (Fin n) :=
  Finsupp.linearCombination K fun p => ∑ i with rows n p.2 i ≠ rows n p.1 i, ket1 (rows n p.2) i

include h in
theorem markedRows_single (hi : rows n μ i ≠ rows n ν i) :
    markedRows n (Finsupp.single (ν, μ) (1 : K)) = ket1 (rows n μ) i := by
  rw [markedRows, Finsupp.linearCombination_single, one_smul, sum_filter, sum_eq_single i,
    if_pos hi]
  · intro j _ hj
    refine if_neg (not_not.2 ?_)
    rw [rows_eq_add h hi]
    simp [hj]
  · exact fun h => absurd (mem_univ i) h

/-- The sums over the diagrams with one box more are sums over the rows that can be made longer. -/
theorem markedRows_sum {G : YoungDiagram → K} {y : Fin n → K}
    (h : ∀ μ i, ν ⋖ μ → rows n μ i ≠ rows n ν i → G μ = y i)
    (h0 : ∀ i l : Fin n, (i : ℕ) = l + 1 → rows n ν i = rows n ν l → y i = 0) :
    markedRows n (∑ μ ∈ ν.upperCovers, Finsupp.single (ν, μ) (G μ)) =
      ∑ i, y i • ket1 (rows n ν + Pi.single i 1) i := by
  have hcov {κ : YoungDiagram} : κ ∈ ν.upperCovers ↔ ν ⋖ κ :=
    YoungDiagram.mem_upperCovers.trans YoungDiagram.covBy_iff.symm
  simp only [map_sum, markedRows, Finsupp.linearCombination_single, smul_sum, sum_filter, smul_ite,
    smul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) = 0 ∨ ν.rowLen i < ν.rowLen (i - 1)
  · obtain ⟨μ, hμ, hrow⟩ := exists_covBy_of_row hi
    have hne : rows n μ i ≠ rows n ν i := by simp [rows, hrow]
    rw [sum_eq_single μ (fun κ hκ hne' => if_neg fun h1 => hne' (YoungDiagram.ext ?_))
      fun hμ' => absurd (hcov.2 hμ) hμ', if_pos hne, h μ i hμ hne, rows_eq_add hμ hne]
    rw [(exists_row_eq_of_covBy (hcov.1 hκ) h1).2.1, (exists_row_eq_of_covBy hμ hne).2.1]
  · have h1 : (i : ℕ) = (⟨i - 1, by omega⟩ : Fin n) + 1 := by
      simp only
      omega
    have h2 : ν.rowLen i = ν.rowLen (i - 1) :=
      le_antisymm (ν.rowLen_anti _ _ (Nat.sub_le _ _)) (by omega)
    rw [h0 i _ h1 h2, zero_smul]
    refine sum_eq_zero fun κ hκ => if_neg fun h3 => ?_
    have h5 := κ.rowLen_anti _ _ (Nat.sub_le (i : ℕ) 1)
    rw [(exists_row_eq_of_covBy (hcov.1 hκ) h3).2.2.2.1, Function.update_self,
      Function.update_of_ne (by omega)] at h5
    omega

/-! ### Chains of diagrams -/

/-- The number of boxes at the end of a chain. -/
theorem card_of_chainVector_ne_zero (ν : YoungDiagram) (S : List ℤ) :
    ∀ p, chainVector q t ν S p ≠ 0 → p.2.card = ν.card + S.length := by
  classical
  induction S using List.twoStepInduction with
  | nil => exact fun p hp => absurd rfl hp
  | singleton s =>
    rintro ⟨lam, μ⟩ hp
    rw [chainVector_singleton_apply] at hp
    obtain ⟨⟨rfl, h⟩, -⟩ := ite_ne_right_iff.1 hp
    exact (YoungDiagram.covBy_iff.1 h).2
  | cons_cons s s' S _ ih =>
    rintro ⟨lam, μ⟩ hp
    rw [chainVector_cons_apply] at hp
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hp
    obtain ⟨κ, -, hκ⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h2)
    rw [(YoungDiagram.covBy_iff.1 h1).2, ih s' (κ, lam) fun e => hκ (by rw [e, zero_div])]
    rfl

/-- Linear maps that agree at the diagrams with a marked box agree at the chains. -/
theorem eq_of_chainVector {M : Type*} [AddCommGroup M] [Module K M]
    {f g : (YoungDiagram × YoungDiagram →₀ K) →ₗ[K] M} {ν : YoungDiagram} {S : List ℤ}
    {v : YoungDiagram × YoungDiagram →₀ K} (hv : chainVector q t ν S = v)
    (hn : ν.card + S.length ≤ n) (h : ∀ κ μ : YoungDiagram, κ ⋖ μ → μ.card ≤ n →
      f (Finsupp.single (κ, μ) 1) = g (Finsupp.single (κ, μ) 1)) : f v = g v := by
  rw [← v.sum_single, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun p hp => ?_
  have hp := Finsupp.mem_support_iff.1 hp
  rw [← hv] at hp
  rw [← mul_one (v p), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
    h p.1 p.2 (covBy_of_chainVector_ne_zero q t ν S p hp)
      ((card_of_chainVector_ne_zero ν S p hp).trans_le hn)]

theorem markWeight_zero (v : YoungDiagram × YoungDiagram →₀ K) : markWeight q t 0 v = v := by
  ext p
  rw [markWeight_apply, zpow_zero, one_mul]

/-! ### The operators on row lengths -/

section Transfer

variable [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])

include hqt in
/-- Boxes with the same weight agree. -/
theorem eq_of_weight_eq {i j k l : ℕ} (h : t ^ i * q ^ k = t ^ j * q ^ l) : i = j ∧ k = l := by
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  have := eq_zero_of_zpow_mul_zpow_eq_one hqt (a := (k : ℤ) - l) (b := (i : ℤ) - j) (by
    rw [zpow_sub₀ hq, zpow_sub₀ ht, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      div_mul_div_comm, mul_comm, h, mul_comm (t ^ j), div_self (by positivity)])
  omega

/-- The operators on the lengths of `n` rows. -/
def rowModel (n : ℕ) : FlagModel q t (Fin n) where
  b s := t / ((1 - q) * (s - t ^ n))
  τ i := t ^ (i : ℕ)
  q_ne_zero := hqt.ne_zero 0
  t_ne_one h :=
    one_ne_zero (eq_of_weight_eq hqt (i := 1) (j := 0) (k := 0) (l := 0) (by simp [h])).1
  τ_ne_zero i := pow_ne_zero _ (hqt.ne_zero 1)
  separated _ _ hij h := hij (Fin.ext (eq_of_weight_eq hqt h).1)

/-- A row that is as long as the one before cannot be made longer. -/
theorem u_eq_zero (c : Fin n → ℕ) {B : Finset (Fin n)} {l : Fin n} (hil : (i : ℕ) = l + 1)
    (hl : l ∉ B) (h : c i = c l) : (rowModel hqt n).u c B i = 0 := by
  refine mul_eq_zero_of_right _ (prod_eq_zero (i := l) ?_ (div_eq_zero_iff.2 (Or.inl ?_)))
  · have : l ≠ i := fun e => by
      subst e
      omega
    simp [hl, this]
  · rw [FlagModel.s, FlagModel.s, h]
    simp only [rowModel]
    rw [hil]
    ring

/-- The coefficient of a new box after a marked one. -/
theorem u_div_eq_a (c : Fin n → ℕ) (h : (i : ℕ) = j + 1 → c i ≠ c j) :
    (rowModel hqt n).u c ∅ i / (1 - t * ((rowModel hqt n).s c j / (rowModel hqt n).s c i)) =
      (rowModel hqt n).a c {j} j i := by
  have h1 : (rowModel hqt n).s c i - t * (rowModel hqt n).s c j ≠ 0 := sub_ne_zero.2 fun e => by
    have h2 : t ^ (i : ℕ) * q ^ c i = t ^ ((j : ℕ) + 1) * q ^ c j := by
      rw [pow_succ', mul_assoc]
      exact e
    exact h (eq_of_weight_eq hqt h2).1 (eq_of_weight_eq hqt h2).2
  have h2 := (rowModel hqt n).s_ne_zero c i
  rw [(rowModel hqt n).u_eq_mul c ∅ i j, FlagModel.a, insert_empty_eq, insert_empty_eq]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, if_pos (mem_singleton_self i), div_self h2, mul_one, one_mul, div_eq_inv_mul]
  · have h3 := (rowModel hqt n).s_sub_ne_zero c hij
    have h4 : 1 - t * ((rowModel hqt n).s c j / (rowModel hqt n).s c i) =
        ((rowModel hqt n).s c i - t * (rowModel hqt n).s c j) / (rowModel hqt n).s c i := by
      field_simp
    rw [if_neg hij, if_neg (by simpa using hij.symm), FlagModel.r, h4]
    field_simp

include h

theorem addedWeight_eq (hi : rows n μ i ≠ rows n ν i) :
    addedWeight q t ν μ = (rowModel hqt n).s (rows n ν) i := by
  obtain ⟨h1, h2, -⟩ := exists_row_eq_of_covBy h hi
  rw [addedWeight, h2, insert_sdiff_cancel h1, prod_singleton, mul_comm]
  rfl

theorem coverFactor_eq_u (hn : ν.card ≤ n) (hi : rows n μ i ≠ rows n ν i) :
    coverFactor q t ν μ = (rowModel hqt n).u (rows n ν) ∅ i := by
  obtain ⟨-, -, h3, h4, h5⟩ := exists_row_eq_of_covBy h hi
  rw [coverFactor_eq_prod hqt i.2 ((DAHA.TypeA.colLen_le_card ν).trans hn) h3 h4 h5, FlagModel.u,
    ← filter_ne', prod_filter, prod_range, insert_empty_eq, ← prod_filter]
  congr 1
  exact prod_congr (by ext; simp [Fin.ext_iff]) fun l _ => rfl

/-- The weight of the marked box. -/
theorem s_rows (hi : rows n μ i ≠ rows n ν i) :
    (rowModel hqt n).s (rows n μ) i = q * addedWeight q t ν μ := by
  rw [rows_eq_add h hi, s_add_self, addedWeight_eq h hqt hi]

/-- Moving the mark to a new box. -/
theorem φ_markedRows (hn : μ.card ≤ n) :
    (rowModel hqt n).φ (markedRows n (Finsupp.single (ν, μ) 1)) =
      markedRows n (moveMark q t (Finsupp.single (ν, μ) 1)) := by
  obtain ⟨j, hj⟩ := exists_rows_ne h hn
  rw [markedRows_single h hj, moveMark, Finsupp.linearCombination_single, one_smul, φ_ket1]
  refine (markedRows_sum (fun κ i hκ hi => ?_) fun i l hil hc => ?_).symm
  · rw [coverFactor_eq_u hκ hqt hn hi, ← u_div_eq_a hqt _ (rows_ne_of_covBy h hj), s_rows h hqt hj,
      addedWeight_eq hκ hqt hi]
    ring_nf
  · refine mul_eq_zero_of_right _ (u_eq_zero hqt _ hil (fun hl => ?_) hc)
    rw [mem_singleton.1 hl] at hil hc
    exact rows_ne_of_covBy h hj hil hc

/-- The powers of the weight of the marked box. -/
theorem zUnit_zpow_markedRows (s : ℤ) (hn : μ.card ≤ n) :
    (↑((rowModel hqt n).zUnit ^ s) : Module.End K (V₁ K (Fin n)))
        (markedRows n (Finsupp.single (ν, μ) 1)) =
      markedRows n (markWeight q t s (Finsupp.single (ν, μ) 1)) := by
  obtain ⟨j, hj⟩ := exists_rows_ne h hn
  have h1 : addedWeight q t ν μ ≠ 0 := addedWeight_eq h hqt hj ▸ FlagModel.s_ne_zero _ _ _
  rw [markWeight, Finsupp.linearCombination_single, one_smul, ← mul_one (addedWeight q t ν μ ^ s),
    ← smul_eq_mul, ← Finsupp.smul_single, map_smul, markedRows_single h hj]
  induction s with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, zpow_add_one₀ h1, Units.val_mul, Module.End.mul_apply, coe_zUnit, z_ket1,
      map_smul, ih, s_rows h hqt hj, mul_div_cancel_left₀ _ (rowModel hqt n).q_ne_zero, smul_smul,
      mul_comm]
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one₀ h1, Units.val_mul, Module.End.mul_apply, coe_zUnit_inv,
      zInv_ket1, map_smul, ih, s_rows h hqt hj, div_mul_cancel_left₀ (rowModel hqt n).q_ne_zero,
      smul_smul, mul_comm]

omit h

theorem W_rows {S : List ℤ} (hS : S ≠ []) (hn : ν.card + S.length ≤ n) :
    (rowModel hqt n).system.W S ((rowModel hqt n).e (ket0 (rows n ν))) =
      markedRows n (chainVector q t ν S) := by
  have hz (s : ℤ) {v : YoungDiagram × YoungDiagram →₀ K} {S' : List ℤ}
      (hn : ν.card + (0 :: S').length ≤ n) (hv : chainVector q t ν (0 :: S') = v) :
      (↑((rowModel hqt n).zUnit ^ s) : Module.End K (V₁ K (Fin n))) (markedRows n v) =
        markedRows n (markWeight q t s v) :=
    eq_of_chainVector (f := _ ∘ₗ markedRows n) (g := markedRows n ∘ₗ markWeight q t s) hv hn
      fun κ μ h h' => zUnit_zpow_markedRows h hqt s h'
  induction S using List.twoStepInduction with
  | nil => exact absurd rfl hS
  | singleton s =>
    have h1 : (rowModel hqt n).e (ket0 (rows n ν)) =
        markedRows n (addMarked q t (Finsupp.single ν 1)) := by
      rw [addMarked, Finsupp.linearCombination_single, one_smul, e_ket0]
      exact (markedRows_sum (fun μ i h hi => coverFactor_eq_u h hqt (by omega) hi)
        fun i l hil h => u_eq_zero hqt _ hil (notMem_empty l) h).symm
    exact (congrArg _ h1).trans (hz s hn (markWeight_zero _))
  | cons_cons s s' S _ ih =>
    have h1 : ν.card + (s' :: S).length ≤ n := (Nat.add_le_add_left (Nat.le_succ _) _).trans hn
    refine (congrArg _ ((congrArg (rowModel hqt n).φ (ih s' (by simp) h1)).trans ?_)).trans
      (hz s hn (markWeight_zero _))
    exact eq_of_chainVector (f := (rowModel hqt n).φ ∘ₗ markedRows n)
      (g := markedRows n ∘ₗ moveMark q t) rfl h1 fun κ μ h h' => φ_markedRows h hqt h'

/-- **The operators that add boxes to a diagram** and those on its row lengths. -/
theorem D_rows {S : List ℤ} (hS : S ≠ []) (hn : ν.card + S.length ≤ n) :
    (rowModel hqt n).system.D S (ket0 (rows n ν)) =
      (chainOperator q t S (Finsupp.single ν 1)).mapDomain (rows n) := by
  rw [chainOperator_single]
  refine (congrArg (d K (Fin n)) (W_rows hqt hS hn)).trans (eq_of_chainVector (q := q) (t := t)
    (f := d K (Fin n) ∘ₗ markedRows n) (g := Finsupp.lmapDomain K K (rows n) ∘ₗ
      Finsupp.lmapDomain K K Prod.snd) rfl hn fun κ μ h h' => ?_)
  obtain ⟨j, hj⟩ := exists_rows_ne h h'
  simp [markedRows_single h hj, d_ket1, ket0]

end Transfer

/-! ### The relations -/

variable (K) in
/-- The span of the diagrams with at most `k` boxes. -/
def fewBoxes (k : ℕ) : Submodule K (YoungDiagram →₀ K) :=
  Finsupp.supported K K {ν | ν.card ≤ k}

theorem fewBoxes_mono : Monotone (fewBoxes K) := fun _ _ h =>
  Finsupp.supported_mono fun _ h' => le_trans h' h

variable (K) in
/-- The operators on diagrams, with families of operators on row lengths that agree with them at the
diagrams with few boxes. -/
def stableOperators :
    Subalgebra K ((∀ n, Module.End K (V₀ K (Fin n))) × Module.End K (YoungDiagram →₀ K)) where
  carrier := {x | ∃ m, ∀ k, ∀ v ∈ fewBoxes K k, x.2 v ∈ fewBoxes K (k + m) ∧
    ∀ n, k + m ≤ n → x.1 n (v.mapDomain (rows n)) = (x.2 v).mapDomain (rows n)}
  mul_mem' := by
    rintro x y ⟨m, hx⟩ ⟨m', hy⟩
    refine ⟨m' + m, fun k v hv => ?_⟩
    rw [← add_assoc]
    obtain ⟨h1, h2⟩ := hy k v hv
    exact (hx _ _ h1).imp id fun h n hn => (congrArg (x.1 n) (h2 n (by omega))).trans (h n hn)
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨m', hy⟩
    refine ⟨m + m', fun k v hv => ⟨add_mem (fewBoxes_mono (by omega) (hx k v hv).1)
      (fewBoxes_mono (by omega) (hy k v hv).1), fun n hn => ?_⟩⟩
    exact (congrArg₂ (· + ·) ((hx k v hv).2 n (by omega)) ((hy k v hv).2 n (by omega))).trans
      Finsupp.mapDomain_add.symm
  algebraMap_mem' := fun c => ⟨0, fun k v hv => ⟨Submodule.smul_mem _ c hv,
    fun n _ => (Finsupp.mapDomain_smul c v).symm⟩⟩

/-- The family determines the operator on diagrams. -/
theorem eq_of_mem_stableOperators
    {x y : (∀ n, Module.End K (V₀ K (Fin n))) × Module.End K (YoungDiagram →₀ K)}
    (hx : x ∈ stableOperators K) (hy : y ∈ stableOperators K) (h : x.1 = y.1) : x.2 = y.2 := by
  refine Finsupp.lhom_ext' fun ν => LinearMap.ext_ring ?_
  have hν : Finsupp.single ν 1 ∈ fewBoxes K ν.card :=
    Finsupp.single_mem_supported K 1 (le_refl ν.card)
  obtain ⟨m, hx⟩ := hx
  obtain ⟨m', hy⟩ := hy
  obtain ⟨h1, h2⟩ := hx _ _ hν
  obtain ⟨h3, h4⟩ := hy _ _ hν
  rw [← h] at h4
  exact Finsupp.mapDomain_injOn _ (fun μ hμ κ hκ => eq_of_rows_eq hμ hκ)
    (fewBoxes_mono (by omega) h1) (fewBoxes_mono (by omega) h3)
    ((h2 (ν.card + (m + m')) (by omega)).symm.trans (h4 _ (by omega)))

/-- Commutators of operators on row lengths give commutators of operators on diagrams. -/
theorem commutator_eq_of_mem {f g h : ∀ n, Module.End K (V₀ K (Fin n))}
    {F G H : Module.End K (YoungDiagram →₀ K)} (hF : (f, F) ∈ stableOperators K)
    (hG : (g, G) ∈ stableOperators K) (hH : (h, H) ∈ stableOperators K) {c : K}
    (hc : ∀ n, f n * g n - g n * f n = c • h n) : F * G - G * F = c • H := by
  refine (sub_eq_iff_eq_add (a := F * G)).2 ?_
  exact eq_of_mem_stableOperators (mul_mem hF hG)
    (add_mem (Subalgebra.smul_mem _ hH c) (mul_mem hG hF))
    (funext fun n => (sub_eq_iff_eq_add (a := f n * g n)).1 (hc n))

variable [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t])

theorem mem_stableOperators {S : List ℤ} (hS : S ≠ []) :
    (fun n => (rowModel hqt n).system.D S, chainOperator q t S) ∈ stableOperators K := by
  refine ⟨S.length, fun k v hv => ?_⟩
  rw [fewBoxes, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨ν, hν, rfl⟩ := hv
    have hν : ν.card ≤ k := hν
    refine ⟨fun μ hμ => ?_, fun n hn => ?_⟩
    · rw [SetLike.mem_coe, Finsupp.mem_support_iff, chainOperator_single_apply] at hμ
      obtain ⟨κ, -, hκ⟩ := exists_ne_zero_of_sum_ne_zero hμ
      exact (card_of_chainVector_ne_zero ν S _ hκ).trans_le (Nat.add_le_add_right hν _)
    · simpa [ket0] using D_rows hqt hS (ν := ν) (n := n) (by omega)
  | zero => simp
  | add v w _ _ h1 h2 =>
    refine ⟨by simpa using add_mem h1.1 h2.1, fun n hn => ?_⟩
    simp only [Finsupp.mapDomain_add, map_add, h1.2 n hn, h2.2 n hn]
  | smul c v _ h =>
    refine ⟨by simpa using Submodule.smul_mem _ c h.1, fun n hn => ?_⟩
    simp only [Finsupp.mapDomain_smul, map_smul, h.2 n hn]

include hqt in
/-- **The relations between the operators that add boxes to Young diagrams.** -/
theorem flagRelations_chainOperator : FlagRelations q t (chainOperator q t) fun c l n =>
    ∑ j ∈ range (n + 1), c ^ j • chainOperator q t (shiftedExponents l (n + 1) j) := by
  have ht : t ≠ 0 := hqt.ne_zero 1
  have h1 {l : List ℤ} (hl : l ≠ []) := mem_stableOperators hqt hl
  have h2 (c : K) {l : List ℤ} (hl : l ≠ []) (k : ℕ) :
      (fun n => (rowModel hqt n).system.diagonal c l k,
        ∑ j ∈ range (k + 1), c ^ j • chainOperator q t (shiftedExponents l (k + 1) j)) ∈
        stableOperators K := by
    convert sum_mem fun j (_ : j ∈ range (k + 1)) =>
      Subalgebra.smul_mem _ (h1 (shiftedExponents_ne_nil hl k.succ_pos j)) (c ^ j) using 1
    refine Prod.ext (funext fun n => ?_) ?_
    · simp [FlagSystem.diagonal_eq_sum_D _ c hl, Prod.fst_sum]
    · simp [Prod.snd_sum]
  have h3 {l : List ℤ} (hl : l ≠ []) (k : ℕ) : (fun n => (rowModel hqt n).system.H l k,
      repeated (chainOperator q t) l k) ∈ stableOperators K := by
    cases k with
    | zero => exact one_mem _
    | succ k =>
      simp only [FlagSystem.H_succ _ hl, repeated]
      exact h1 (repeatList_ne_nil l hl k)
  refine ⟨fun {v w} h => ?_, fun {v w} h n => ?_, fun m n => ?_, fun {c w} h {l} hl n => ?_⟩
  · exact commutator_eq_of_mem (h1 h.ne_nil.2) (h1 h.ne_nil.1) (h1 (by simp [h.ne_nil]))
      fun n => (rowModel hqt n).system.commutator ht h
  · exact commutator_eq_of_mem (h1 (repeatList_ne_nil _ h.ne_nil.2 n)) (h1 h.ne_nil.1)
      (h2 1 (by simp [h.ne_nil]) n) fun m => (rowModel hqt m).system.commutator_repeatList ht h n
  · exact commutator_eq_of_mem (h1 (repeatList_ne_nil _ (by simp) n)) (h1 (by simp))
      (h2 1 (by simp) (n + 1)) fun k =>
        (rowModel hqt k).system.commutator_repeatList_singleton ht m n
  · have h4 := eq_of_mem_stableOperators (sum_mem fun p (_ : p ∈ antidiagonal n) =>
      Subalgebra.smul_mem _ (mul_mem (h2 c hl p.1) (h3 hl p.2)) (w ^ p.1))
      (Subalgebra.smul_mem _ (h3 hl (n + 1)) (∑ i ∈ range (n + 1), w ^ i)) (funext fun m => by
        simpa [Prod.fst_sum] using (rowModel hqt m).system.sum_diagonal_mul_H h l n)
    simpa [Prod.snd_sum] using h4

end FurtherNotions.HilbertAction

end
