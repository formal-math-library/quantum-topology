/-
A normal form of three flags in general position.
-/
import Canon.Lemmas.FockGoncharov.Atlas.FlagFrame
import Canon.Lemmas.FockGoncharov.Atlas.RowTable
import Canon.Lemmas.FockGoncharov.PositiveFrame

/-!
# The normal form of a triple of flags

In the frame of its first side a generic triple of flags consists of the standard flag, the
opposite one and the flag of the inverse of the left edge of the table of forms whose factors are
products of the vertex ratios.  So the triples up to `PGL_m` correspond to the values of the vertex
functions, which are arbitrary non-zero numbers.

## Main statements

* `FockGoncharov.exists_vertexCoordinate_eq`: every choice of non-zero values occurs.
* `FockGoncharov.exists_smul_eq_of_vertexCoordinate_eq`: the values determine the triple.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The triples of positive integers with sum `m`. -/
abbrev TripleIndex (m : ℕ) : Type :=
  {a : Fin 3 → ℕ // a ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0}

/-- The factors of the table of given vertex ratios. -/
def tableFactor (m : ℕ) (r : ℕ → ℕ → ℕ → K) (a c : ℕ) : K :=
  (∏ k ∈ Finset.range a, r (k + 1) (m - 2 - c - k) (c + 1))⁻¹

theorem isFullTable_tableFactor {r : ℕ → ℕ → ℕ → K}
    (hr : ∀ a b c, a + b + c + 3 = m → r (a + 1) (b + 1) (c + 1) ≠ 0) :
    IsFullTable m (tableFactor m r) := fun a c h =>
  inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have := hr k (m - 3 - c - k) c (by omega)
    rwa [show m - 3 - c - k + 1 = m - 2 - c - k by omega] at this)

theorem tableFactor_zero (r : ℕ → ℕ → ℕ → K) (c : ℕ) : tableFactor m r 0 c = 1 := by
  simp [tableFactor]

theorem frameVertexRatio_ne_zero {g : Fin 3 → Matrix (Fin m) (Fin m) K} (hg : IsGenericFrames g)
    (a b c : ℕ) (h : a + b + c + 3 = m) :
    frameVertexRatio g (a + 1) (b + 1) (c + 1) ≠ 0 := by
  simp only [frameVertexRatio, Nat.add_sub_cancel]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
    (hg _ _ _ (by omega))) (mul_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
    (hg _ _ _ (by omega)))

variable {g : Fin 3 → Matrix (Fin m) (Fin m) K}

theorem rowFactor_eq (hg : IsGenericFrames g) {a b c : ℕ} (h : a + b + c + 2 = m) :
    rowFactor g a b c =
      rowFactor g 0 (a + b) c * tableFactor m (frameVertexRatio g) a c := by
  induction a generalizing b with
  | zero => simp [tableFactor_zero]
  | succ a ih =>
    have h1 := rowFactor_succ hg (show a + b + c + 3 = m by omega)
    rw [ih (b := b + 1) (by omega)] at h1
    have hx := frameVertexRatio_ne_zero hg a b c (by omega)
    rw [show a + 1 + b = a + (b + 1) by omega, tableFactor, Finset.prod_range_succ, mul_inv,
      ← mul_assoc, show m - 2 - c - a = b + 1 by omega, ← tableFactor, eq_mul_inv_iff_mul_eq₀ hx]
    exact h1

/-- The forms of a generic triple in the frame of its first side. -/
theorem frameRow_eq_tableRow (hg : IsGenericFrames g) {c : ℕ} (hc : c < m) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ a, a + c < m → frameRow g a (m - 1 - a - c) c =
      κ • (tableRow (tableFactor m (frameVertexRatio g)) c a ᵥ* frameMatrix g) := by
  induction c with
  | zero =>
    refine ⟨1, one_ne_zero, fun a ha => ?_⟩
    have e : (tableRow (tableFactor m (frameVertexRatio g)) 0 a : Fin m → K) =
        Pi.single ⟨a, by omega⟩ 1 := funext fun j => by
      simp [tableRow, Pi.single_apply, Fin.ext_iff]
    rw [one_smul, e, single_one_vecMul]
    rfl
  | succ c ih =>
    obtain ⟨κ, hκ, hrow⟩ := ih (by omega)
    refine ⟨rowFactor g 0 (m - 2 - c) c * κ, mul_ne_zero ?_ hκ, fun a ha => ?_⟩
    · exact div_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
        (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
    have h1 := hrow a (by omega)
    have h2 := hrow (a + 1) (by omega)
    rw [show m - 1 - a - c = m - 1 - a - (c + 1) + 1 by omega] at h1
    rw [show m - 1 - (a + 1) - c = m - 1 - a - (c + 1) by omega] at h2
    rw [frameRow_succ hg (by omega), h1, h2, rowFactor_eq hg (by omega),
      show a + (m - 1 - a - (c + 1)) = m - 2 - c by omega, tableRow, smul_vecMul, add_vecMul]
    module

/-- A form vanishes on the vectors in its blocks. -/
theorem frameRow_dotProduct_eq_zero {a b c : ℕ} (h : a + b + c + 1 = m) (i : Fin 3) {r : ℕ}
    (hr : r < ![a, b, c] i) : frameRow g a b c ⬝ᵥ colVec (g i) r = 0 := by
  rw [frameRow_dotProduct g h]
  have hl : (prefixCols (g 0) a ++ (prefixCols (g 1) b ++ prefixCols (g 2) c)).length < m := by
    simp; omega
  have hmem : colVec (g i) r ∈ prefixCols (g 0) a ++ (prefixCols (g 1) b ++ prefixCols (g 2) c) :=
    by fin_cases i <;> simp_all [colVec_mem_prefixCols]
  have := rowsDet_eq_zero_of_mem _ [] hmem hl
  simp only [List.append_assoc] at this
  rw [this, mul_zero]

theorem mul_apply_eq_dotProduct (A B : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (A * B) i j = A i ⬝ᵥ colVec B j := by
  simp [colVec, Matrix.mul_apply, dotProduct]

/-- The reversal of the coordinates. -/
def revFrame : GL (Fin m) K where
  val := Matrix.of fun i j => if j = i.rev then 1 else 0
  inv := Matrix.of fun i j => if j = i.rev then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => by simp [hk]) (by simp)]
    simp [Matrix.one_apply, eq_comm]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun k _ hk => by simp [hk]) (by simp)]
    simp [Matrix.one_apply, eq_comm]

/-- The three frames of the normal form of a table. -/
noncomputable def tableFrames {ρ : ℕ → ℕ → K} (hρ : IsFullTable m ρ) : Fin 3 → GL (Fin m) K :=
  ![1, revFrame, (GeneralLinearGroup.mkOfDetNeZero _ (det_edgeMatrix_ne_zero hρ))⁻¹]

theorem tableFrames_two {ρ : ℕ → ℕ → K} (hρ : IsFullTable m ρ) :
    (tableFrames hρ 2 : Matrix (Fin m) (Fin m) K) = (edgeMatrix ρ)⁻¹ := by
  simp [tableFrames, Matrix.coe_units_inv]

theorem tableFrames_congr {ρ ρ' : ℕ → ℕ → K} (hρ : IsFullTable m ρ) (hρ' : IsFullTable m ρ')
    (h : (edgeMatrix ρ : Matrix (Fin m) (Fin m) K) = edgeMatrix ρ') :
    tableFrames hρ = tableFrames hρ' := by
  unfold tableFrames
  congr 4
  exact Units.ext h

theorem rowsDet_ne_zero {l : List (Fin m → K)} (h : l.length = m)
    (hv : ∀ v : Fin m → K, (∀ u ∈ l, u ⬝ᵥ v = 0) → v = 0) : rowsDet l ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hmul⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine hv0 (hv v fun u hu => ?_)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have := congrFun hmul ⟨i, by omega⟩
  simpa [rowsMatrix, mulVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this

theorem isGenericFrames_tableFrames {ρ : ℕ → ℕ → K} (hρ : IsFullTable m ρ) :
    IsGenericFrames fun i => (tableFrames hρ i : Matrix (Fin m) (Fin m) K) := by
  intro a b c h
  refine rowsDet_ne_zero (by simp; omega) fun v hv => ?_
  have h0 : ∀ r, r < a → colVec (1 : Matrix (Fin m) (Fin m) K) r ⬝ᵥ v = 0 := fun r hr =>
    hv _ (List.mem_append_left _ (colVec_mem_prefixCols _ hr))
  have h1 : ∀ r, r < b → colVec (tableFrames hρ 1 : Matrix (Fin m) (Fin m) K) r ⬝ᵥ v = 0 :=
    fun r hr => hv _ (List.mem_append_right _ (List.mem_append_left _
      (colVec_mem_prefixCols _ hr)))
  have h2 : ∀ r, r < c → colVec (tableFrames hρ 2 : Matrix (Fin m) (Fin m) K) r ⬝ᵥ v = 0 :=
    fun r hr => hv _ (List.mem_append_right _ (List.mem_append_right _
      (colVec_mem_prefixCols _ hr)))
  refine eq_zero_of_kills hρ (a := a) (c := c) (fun j hj => ?_) (fun j hj => ?_) fun r hr => ?_
  · have := h0 j hj
    simpa [colVec, dotProduct, one_apply] using this
  · have hlt := j.2
    have := h1 (j.rev : ℕ) (by simp only [Fin.val_rev]; omega)
    rw [colVec, dif_pos j.rev.2, Fin.eta] at this
    simpa [tableFrames, revFrame, dotProduct, Fin.rev_eq_iff, eq_comm] using this
  · have := h2 r hr
    rw [tableFrames_two, colVec, dif_pos r.2, dotProduct_comm] at this
    exact this

theorem frameMatrix_tableFrames {ρ : ℕ → ℕ → K} (hρ : IsFullTable m ρ) :
    frameMatrix (fun i => (tableFrames hρ i : Matrix (Fin m) (Fin m) K)) = 1 := by
  set g : Fin 3 → Matrix (Fin m) (Fin m) K := fun i => (tableFrames hρ i : Matrix _ _ K) with hg
  have hgen := isGenericFrames_tableFrames hρ
  set h := colVec (g 2) 0
  have hsucc : ∀ a (ha : a + 1 < m), h ⟨a + 1, ha⟩ = -h ⟨a, by omega⟩ := by
    intro a ha
    have e := tableRow_vecMul_eq_zero hρ (c := 1) (a := a) (r := ⟨0, by omega⟩) (by omega)
      Nat.one_pos
    rw [tableRow, smul_vecMul, Pi.smul_apply, smul_eq_mul,
      mul_eq_zero, or_iff_right (hρ a 0 (by omega)), add_vecMul, Pi.add_apply] at e
    have hv : ∀ p (hp : p < m), (tableRow ρ 0 p ᵥ* (edgeMatrix ρ)⁻¹) (⟨0, by omega⟩ : Fin m) =
        h ⟨p, hp⟩ :=
      fun p hp => by
      have es : (tableRow ρ 0 p : Fin m → K) = Pi.single ⟨p, hp⟩ 1 := funext fun j => by
        simp [tableRow, Pi.single_apply, Fin.ext_iff]
      rw [es, single_one_vecMul]
      simp [h, g, tableFrames_two, colVec, dif_pos (show 0 < m by omega)]
    rw [hv a (by omega), hv (a + 1) ha] at e
    linear_combination e
  have hzero : ∀ hm : 0 < m, h ⟨0, hm⟩ = 1 := fun hm => by
    have e := congrFun (congrFun (mul_nonsing_inv (edgeMatrix ρ)
      (isUnit_iff_ne_zero.2 (det_edgeMatrix_ne_zero hρ))) ⟨0, hm⟩) ⟨0, hm⟩
    rw [one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hm⟩] at e
    · simpa [edgeMatrix, tableRow, h, g, tableFrames_two, colVec, hm] using e
    · intro j _ hj
      simp [edgeMatrix, tableRow]
      exact fun hj' => absurd (Fin.ext hj') hj
    · simp
  have hh : ∀ a (ha : a < m), h ⟨a, ha⟩ = (-1) ^ a := by
    intro a
    induction a with
    | zero => intro ha; simpa using hzero ha
    | succ a ih => intro ha; rw [hsucc a ha, ih, pow_succ]; ring
  ext i j
  have hoff : ∀ j : Fin m, j ≠ i → frameMatrix g i j = 0 := fun j hj => by
    have hij : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    have e : ∀ u : Fin m → K, u = Pi.single j 1 →
        frameRow g i (m - 1 - i) 0 ⬝ᵥ u = 0 → frameMatrix g i j = 0 := by
      rintro u rfl hu
      rwa [dotProduct_single, mul_one] at hu
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine e _ ?_ (frameRow_dotProduct_eq_zero (by omega) 0 (r := (j : ℕ)) hlt)
      ext k
      simp [g, tableFrames, colVec, Pi.single_apply, one_apply]
    · refine e _ ?_ (frameRow_dotProduct_eq_zero (by omega) 1 (r := (j.rev : ℕ))
        (by simp [Fin.val_rev]; omega))
      rw [colVec, dif_pos j.rev.2, Fin.eta]
      ext k
      simp [g, tableFrames, revFrame, Pi.single_apply, eq_comm]
  by_cases hji : j = i
  · subst hji
    have e : frameMatrix g j ⬝ᵥ h = (-1) ^ (j : ℕ) := by
      show frameRow g j (m - 1 - j) 0 ⬝ᵥ h = _
      rw [frameRow_dotProduct g (by omega)]
      simp only [prefixCols_zero, List.nil_append]
      have hne : frameMinor g j (m - 1 - j) 1 ≠ 0 := hgen _ _ _ (by omega)
      have hf : frameMinor g j (m - 1 - j) (0 + 1) =
          rowsDet (prefixCols (g 0) j ++ (prefixCols (g 1) (m - 1 - j) ++ [h])) := by
        simp [frameMinor, prefixCols_succ, h]
      rw [← hf, div_mul_cancel₀ _ hne]
    rw [dotProduct, Finset.sum_eq_single j (fun k _ hk => by rw [hoff k hk, zero_mul]) (by simp),
      hh j j.2] at e
    rw [one_apply_eq]
    exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) (e.trans (one_mul _).symm)
  · rw [hoff j hji, one_apply_ne (Ne.symm hji)]

/-- **A generic triple in the frame of its first side.** -/
theorem smul_eq_tableFrames (g : Fin 3 → GL (Fin m) K)
    (hg : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) K)) (i : Fin 3) :
    projFrameOf g • (g i : Flag K m) = (tableFrames (isFullTable_tableFactor
      (frameVertexRatio_ne_zero hg)) i : Flag K m) := by
  rw [projFrameOf, dif_pos (det_frameMatrix_ne_zero hg)]
  show ((GeneralLinearGroup.mkOfDetNeZero _ (det_frameMatrix_ne_zero hg) * g i : GL (Fin m) K) :
    Flag K m) = _
  refine (QuotientGroup.eq.2 ?_).symm
  set g' : Fin 3 → Matrix (Fin m) (Fin m) K := fun i => (g i : Matrix (Fin m) (Fin m) K)
  set ρ := tableFactor m (frameVertexRatio g')
  intro p q hqp
  change q < p at hqp
  fin_cases i
  · show ((((1 : GL (Fin m) K)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (frameMatrix g' * g' 0)) p q = 0
    simp only [inv_one, Units.val_one, one_mul]
    rw [mul_apply_eq_dotProduct]
    exact frameRow_dotProduct_eq_zero (by omega) 0 hqp
  · show (((revFrame⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      (frameMatrix g' * g' 1)) p q = 0
    have e : ((revFrame⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        Matrix.of fun i j => if j = i.rev then 1 else 0 := rfl
    simp only [e, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := frameRow_dotProduct_eq_zero (g := g') (a := (p.rev : ℕ))
      (b := m - 1 - (p.rev : ℕ)) (c := 0) (by omega) 1 (r := (q : ℕ))
      (by simp [Fin.val_rev]; omega)
    simpa [dotProduct, colVec, q.2, frameMatrix] using this
  · show ((edgeMatrix ρ : Matrix (Fin m) (Fin m) K) * (frameMatrix g' * g' 2)) p q = 0
    rw [← Matrix.mul_assoc, mul_apply_eq_dotProduct, Matrix.mul_apply_eq_vecMul]
    obtain ⟨κ, hκ, hrow⟩ := frameRow_eq_tableRow hg p.2
    have e := frameRow_dotProduct_eq_zero (g := g') (a := 0) (b := m - 1 - 0 - (p : ℕ))
      (c := (p : ℕ)) (by omega) 2 (r := (q : ℕ)) hqp
    rw [hrow 0 (by omega), smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hκ] at e
    exact e

theorem vertexCoordinate_eq_frameVertexRatio (g : Fin 3 → GL (Fin m) K) (w : Fin 3 → ℕ)
    (hw : w 0 + w 1 + w 2 = m) (hpos : ∀ i, w i ≠ 0) :
    vertexCoordinate (fun i => (g i : Flag K m)) w =
      frameVertexRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) (w 0) (w 1) (w 2) := by
  rw [vertexCoordinate_mk, HigherTeichmuller.vertexXRatio]
  have e : ∀ (v : Fin 3 → ℕ) (x y z : ℕ), v 0 = x → v 1 = y → v 2 = z → x + y + z = m →
      HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames g) v =
        frameMinor (fun i => (g i : Matrix (Fin m) (Fin m) K)) x y z := by
    rintro v x y z rfl rfl rfl hv
    exact wedgeMinor_three g v hv
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  rw [e _ (w 0 - 1) (w 1 + 1) (w 2) ?_ ?_ ?_ (by omega),
    e _ (w 0) (w 1 - 1) (w 2 + 1) ?_ ?_ ?_ (by omega),
    e _ (w 0 + 1) (w 1) (w 2 - 1) ?_ ?_ ?_ (by omega),
    e _ (w 0 + 1) (w 1 - 1) (w 2) ?_ ?_ ?_ (by omega),
    e _ (w 0) (w 1 + 1) (w 2 - 1) ?_ ?_ ?_ (by omega),
    e _ (w 0 - 1) (w 1) (w 2 + 1) ?_ ?_ ?_ (by omega)]
  · rfl
  all_goals simp

open Classical in
/-- Values of the vertex functions as ratios at all triples of numbers, one outside the triples. -/
noncomputable def extendTriples (r : TripleIndex m → K) (a b c : ℕ) : K :=
  if h : ![a, b, c] ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 then
    r ⟨_, h⟩ else 1

theorem extendTriples_ne_zero {r : TripleIndex m → K} (hr : ∀ a, r a ≠ 0) (a b c : ℕ) :
    extendTriples r a b c ≠ 0 := by
  rw [extendTriples]
  split_ifs
  exacts [hr _, one_ne_zero]

theorem isFullTable_extendTriples {r : TripleIndex m → K} (hr : ∀ a, r a ≠ 0) :
    IsFullTable m (tableFactor m (extendTriples r)) :=
  isFullTable_tableFactor fun a b c _ => extendTriples_ne_zero hr (a + 1) (b + 1) (c + 1)

/-- The normal form has the given values. -/
theorem vertexCoordinate_tableFrames {r : TripleIndex m → K} (hr : ∀ a, r a ≠ 0)
    (a : TripleIndex m) : vertexCoordinate
      (fun i => (tableFrames (isFullTable_extendTriples hr) i : Flag K m)) a.1 = r a := by
  set s := extendTriples r
  have hs := extendTriples_ne_zero hr
  have hρ : IsFullTable m (tableFactor m s) := isFullTable_extendTriples hr
  have hgen := isGenericFrames_tableFrames hρ
  obtain ⟨a, ha⟩ := a
  obtain ⟨hsum, hpos⟩ := Finset.mem_filter.1 ha
  rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hsum
  set g : Fin 3 → Matrix (Fin m) (Fin m) K := fun i => (tableFrames hρ i : Matrix _ _ K)
  have hfac : ∀ a c, a + c + 1 < m →
      tableFactor m (frameVertexRatio g) a c = tableFactor m s a c := by
    refine factor_eq_of_forall_kills hρ
      (isFullTable_tableFactor (frameVertexRatio_ne_zero hgen)) (tableFactor_zero s)
      (tableFactor_zero _) fun c a hca q hq => ?_
    obtain ⟨κ, hκ, hrow⟩ := frameRow_eq_tableRow hgen (show c < m by omega)
    have e := frameRow_dotProduct_eq_zero (g := g) (a := a) (b := m - 1 - a - c) (c := c)
      (by omega) 2 (r := (q : ℕ)) hq
    rw [hrow a hca, frameMatrix_tableFrames, vecMul_one, smul_dotProduct, smul_eq_mul, mul_eq_zero,
      or_iff_right hκ] at e
    simpa [g, tableFrames_two, colVec, q.2, vecMul, dotProduct] using e
  obtain ⟨x, hx⟩ : ∃ x, a 0 = x + 1 := ⟨a 0 - 1, by have := hpos 0; omega⟩
  obtain ⟨y, hy⟩ : ∃ y, a 1 = y + 1 := ⟨a 1 - 1, by have := hpos 1; omega⟩
  obtain ⟨z, hz⟩ : ∃ z, a 2 = z + 1 := ⟨a 2 - 1, by have := hpos 2; omega⟩
  have h1 := hfac x z (by omega)
  have h2 := hfac (x + 1) z (by omega)
  simp only [tableFactor, Finset.prod_range_succ, mul_inv] at h2
  rw [← tableFactor, ← tableFactor, h1, show m - 2 - z - x = y + 1 by omega] at h2
  have h3 := mul_left_cancel₀ (isFullTable_tableFactor
    (fun a b c _ => hs (a + 1) (b + 1) (c + 1)) x z (by omega)) h2
  rw [vertexCoordinate_eq_frameVertexRatio _ a hsum hpos, hx, hy, hz, inv_inj.1 h3]
  have e : ![x + 1, y + 1, z + 1] = a := by
    funext i
    fin_cases i <;> simp [hx, hy, hz]
  simp only [s, extendTriples, e, dif_pos ha]

/-- **Every choice of non-zero values of the vertex functions occurs.** -/
theorem exists_vertexCoordinate_eq (r : TripleIndex m → K) (hr : ∀ a, r a ≠ 0) :
    ∃ G : Fin 3 → Flag K m, IsGenericTriple G ∧
      ∀ a : TripleIndex m, vertexCoordinate G a.1 = r a :=
  ⟨_, (isGenericFrames_iff _).1 (isGenericFrames_tableFrames (isFullTable_extendTriples hr)),
    vertexCoordinate_tableFrames hr⟩

/-- **The values of the vertex functions determine a generic triple up to `PGL_m`.** -/
theorem exists_smul_eq_of_vertexCoordinate_eq {G G' : Fin 3 → Flag K m} (hG : IsGenericTriple G)
    (hG' : IsGenericTriple G') (h : ∀ a : TripleIndex m,
      vertexCoordinate G a.1 = vertexCoordinate G' a.1) :
    ∃ B : PGL(m, K), ∀ i, B • G i = G' i := by
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  choose g' hg' using fun i => QuotientGroup.mk_surjective (G' i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  obtain rfl : G' = fun i => (g' i : Flag K m) := funext fun i => (hg' i).symm
  have hgen := (isGenericFrames_iff g).2 hG
  have hgen' := (isGenericFrames_iff g').2 hG'
  have hfac : ∀ a c, a + c + 1 < m →
      tableFactor m (frameVertexRatio fun i => (g i : Matrix (Fin m) (Fin m) K)) a c =
        tableFactor m (frameVertexRatio fun i => (g' i : Matrix (Fin m) (Fin m) K)) a c := by
    intro a c hac
    refine congrArg Inv.inv (Finset.prod_congr rfl fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    have hmem : ![k + 1, m - 2 - c - k, c + 1] ∈
        (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
      rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      refine ⟨by simp; omega, fun i => ?_⟩
      fin_cases i <;> simp; omega
    have e := h ⟨_, hmem⟩
    rw [vertexCoordinate_eq_frameVertexRatio _ _ (by simp; omega)
        (Finset.mem_filter.1 hmem).2,
      vertexCoordinate_eq_frameVertexRatio _ _ (by simp; omega)
        (Finset.mem_filter.1 hmem).2] at e
    simpa using e
  refine ⟨(projFrameOf g')⁻¹ * projFrameOf g, fun i => ?_⟩
  have e1 := smul_eq_tableFrames g hgen i
  have e2 := smul_eq_tableFrames g' hgen' i
  have e3 : tableFrames (isFullTable_tableFactor (frameVertexRatio_ne_zero hgen)) =
      tableFrames (isFullTable_tableFactor (frameVertexRatio_ne_zero hgen')) :=
    tableFrames_congr _ _ (funext fun p => tableRow_congr hfac (show 0 + (p : ℕ) < m by omega))
  rw [e3] at e1
  rw [mul_smul, e1, ← e2, inv_smul_smul]

end FockGoncharov
