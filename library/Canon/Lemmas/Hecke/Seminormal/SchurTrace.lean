/-
Multiplicative traces of the Hecke algebras take Jacobi–Trudi values on the matrix units.
-/
import Canon.Lemmas.Hecke.Seminormal.LRFactorisation
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.SymmetricFunction.JacobiTrudiPieri
import Canon.Lemmas.Young.AlcoveResidues
import Mathlib.Data.List.OfFn

/-!
# Multiplicative traces and Schur functions

Let `τ n` be linear maps with the trace property from the Hecke algebras at an admissible
parameter over a field of characteristic zero to a commutative algebra, with `τ 0 1 = 1`, which
take juxtaposition of elements to products; the closure of braids in the skein of the annulus is
such a family.  Then the value of `τ n` on a diagonal matrix unit, a primitive idempotent,
depends only on the shape `λ` of the tableau, and it is the Jacobi–Trudi determinant of `λ` in the
values at the one-row tableaux.

The proof multiplies by one row at a time: on the side of the traces the product is the sum over
the horizontal strips by `HeckeAlgebraB.ContentRep.lrNumber_row`, on the side of the determinants
by `JacobiTrudi.mul_jtDet_eq_sum_strip`, and all terms but one have a shorter last row.

## Main results

* `HeckeAlgebraB.ContentRep.IsTraceFamily`: the hypotheses on the family.
* `HeckeAlgebraB.ContentRep.IsTraceFamily.apply_matUnit_eq_jtDet`: the determinant formula.
* `HeckeAlgebraB.ContentRep.IsTraceFamily.apply_eq_sum_blockTrace`: every value is the combination
  of the determinants with the block traces as coefficients.
-/

namespace YoungDiagram

/-- The sequence of the first `N` row lengths. -/
def rowSeq (μ : YoungDiagram) (N : ℕ) : Fin N → ℕ := fun i => μ.rowLen i

/-- A diagram with at most `N` rows has empty rows from the row `N` on. -/
theorem rowLen_eq_zero_of_colLen_le {μ : YoungDiagram} {N i : ℕ} (hμ : μ.colLen 0 ≤ N)
    (hi : N ≤ i) : μ.rowLen i = 0 := by
  by_contra hne
  have h : (i, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
  rw [mem_iff_lt_colLen] at h
  omega

/-- A diagram whose rows from the row `N` on are empty has at most `N` rows. -/
theorem colLen_le_of_rowLen_eq_zero {μ : YoungDiagram} {N : ℕ}
    (h : ∀ i, N ≤ i → μ.rowLen i = 0) : μ.colLen 0 ≤ N := by
  by_contra hlt
  have h1 : (N, 0) ∈ μ := mem_iff_lt_colLen.2 (by omega)
  rw [mem_iff_lt_rowLen, h N le_rfl] at h1
  exact absurd h1 (lt_irrefl 0)

/-- A diagram is determined by its row lengths. -/
theorem eq_of_forall_rowLen_eq {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) :
    μ = ν :=
  YoungDiagram.ext (Finset.ext fun x => by
    change (x.1, x.2) ∈ μ ↔ (x.1, x.2) ∈ ν
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, h])

/-- Every weakly decreasing sequence of length `N` gives the row lengths of a diagram with at most
`N` rows. -/
theorem exists_rowSeq_eq {N : ℕ} (f : Fin N → ℕ) (hf : Antitone f) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ N ∧ μ.rowSeq N = f := by
  have hs : (List.ofFn f).SortedGE := List.Pairwise.sortedGE (List.pairwise_ofFn.2
    fun i j hij => hf hij.le)
  refine ⟨ofRowLens (List.ofFn f) hs, colLen_le_of_rowLen_eq_zero fun i hi => ?_,
    funext fun i => ?_⟩
  · by_contra hne
    obtain ⟨h, -⟩ := mem_ofRowLens.1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) :
      (i, 0) ∈ ofRowLens (List.ofFn f) hs)
    rw [List.length_ofFn] at h
    omega
  · have h := rowLen_ofRowLens (hw := hs) (⟨i.val, by simp⟩ : Fin (List.ofFn f).length)
    simpa [rowSeq] using h

/-- The row lengths of a diagram decrease. -/
theorem antitone_rowSeq (μ : YoungDiagram) (N : ℕ) : Antitone (μ.rowSeq N) :=
  fun _ _ h => μ.rowLen_anti _ _ h

/-- Two diagrams with at most `N` rows and the same first `N` row lengths are equal. -/
theorem eq_of_rowSeq_eq {μ ν : YoungDiagram} {N : ℕ} (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (h : μ.rowSeq N = ν.rowSeq N) : μ = ν := by
  refine eq_of_forall_rowLen_eq fun i => ?_
  by_cases hi : i < N
  · exact congrFun h ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_colLen_le hμ (not_lt.1 hi),
      rowLen_eq_zero_of_colLen_le hν (not_lt.1 hi)]

/-- Adding a horizontal strip adds at most one row. -/
theorem IsHorizontalStrip.colLen_le {lam nu : YoungDiagram} (h : IsHorizontalStrip lam nu) {N : ℕ}
    (hN : lam.colLen 0 ≤ N) : nu.colLen 0 ≤ N + 1 :=
  colLen_le_of_rowLen_eq_zero fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have := h.2 j
    rw [rowLen_eq_zero_of_colLen_le hN (by omega : N ≤ j)] at this
    omega

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Finset JacobiTrudi

variable {K : Type*} [Field K] {S : Type*} [CommRing S] [Algebra K S] {t : Kˣ}

/-- A family of traces on the Hecke algebras that takes juxtaposition to products. -/
structure IsTraceFamily (t : Kˣ)
    (τ : ∀ n, HeckeAlgebraB K ((t : K) - 1) t n →ₗ[K] S) : Prop where
  /-- The value at the unit on no strands is `1`. -/
  map_one : τ 0 1 = 1
  /-- The maps are traces. -/
  map_mul_comm : ∀ n x y, τ n (x * y) = τ n (y * x)
  /-- Juxtaposition goes to products. -/
  map_juxt : ∀ k l x y, τ (k + l)
    (incl _ _ (Nat.le_add_right k l) x * shift ((t : K) - 1) (t : K) k y) = τ k x * τ l y

/-- The product of a row with the Jacobi–Trudi determinant of a diagram is the sum of the
determinants over the horizontal strips, for a choice of a tableau for every shape. -/
theorem sum_strip_jtDet {C : Type*} [CommRing C] (h : ℕ → C) {lam : YoungDiagram} {k d N : ℕ}
    (hk : lam.card = k) (hlam : lam.colLen 0 ≤ N) {ι : Type*} [Fintype ι]
    (rep : ι → Std (k + d)) (hrep' : ∀ T : Std (k + d), ∃! i, (rep i).shape = T.shape)
    [DecidablePred fun i => IsHorizontalStrip lam (rep i).shape] :
    h d * jtDet h (lam.rowSeq N) =
      ∑ i with IsHorizontalStrip lam (rep i).shape, jtDet h ((rep i).shape.rowSeq (N + 1)) := by
  classical
  have hlast : lam.rowSeq (N + 1) (Fin.last N) = 0 :=
    rowLen_eq_zero_of_colLen_le hlam le_rfl
  refine (mul_jtDet_eq_sum_strip _ (lam.rowSeq (N + 1)) (antitone_rowSeq _ _)
    hlast d).trans ?_
  symm
  refine sum_bij (fun i _ j => (rep i).shape.rowLen j.val - lam.rowLen j.val)
    (fun i hi => ?_) (fun i hi i' hi' hii => ?_) (fun f hf => ?_) (fun i hi => ?_)
  · have hs := (mem_filter.1 hi).2
    have hle : ∀ j, lam.rowLen j ≤ (rep i).shape.rowLen j := fun j => by
      by_contra hcon
      have h1 : (j, (rep i).shape.rowLen j) ∈ (rep i).shape :=
        hs.1 (mem_iff_lt_rowLen.2 (not_le.1 hcon))
      exact lt_irrefl _ (mem_iff_lt_rowLen.1 h1)
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun j _ => mem_univ j⟩, fun j => ?_⟩
    · have h1 := YoungDiagram.sum_rowLen (hs.colLen_le hlam)
      have h2 := YoungDiagram.sum_rowLen (hlam.trans (Nat.le_succ N))
      change ∑ j : Fin (N + 1), _ = d
      rw [← Finset.sum_range fun j => (rep i).shape.rowLen j - lam.rowLen j]
      rw [Finset.sum_tsub_distrib _ fun j _ => hle j, h1, h2, hk, show (rep i).shape.card = k + d from (rep i).card_shape]
      omega
    · have h1 := hs.2 j.val
      have h2 := hle (j.val + 1)
      simp only [rowSeq, Fin.val_succ, Fin.val_castSucc]
      omega
  · have h1 : ∀ j : Fin (N + 1), (rep i).shape.rowLen j.val = (rep i').shape.rowLen j.val := by
      intro j
      have hj := congrFun hii j
      have hle : ∀ i, IsHorizontalStrip lam (rep i).shape →
          lam.rowLen j.val ≤ (rep i).shape.rowLen j.val := fun i hs => by
        by_contra hcon
        have h1 : (j.val, (rep i).shape.rowLen j.val) ∈ (rep i).shape :=
          hs.1 (mem_iff_lt_rowLen.2 (not_le.1 hcon))
        exact lt_irrefl _ (mem_iff_lt_rowLen.1 h1)
      have := hle i (mem_filter.1 hi).2
      have := hle i' (mem_filter.1 hi').2
      omega
    have h2 := eq_of_rowSeq_eq ((mem_filter.1 hi).2.colLen_le hlam)
      ((mem_filter.1 hi').2.colLen_le hlam) (funext h1)
    exact (hrep' (rep i)).unique rfl h2.symm
  · obtain ⟨hf1, hf2⟩ := mem_filter.1 hf
    have hmono : Antitone fun j : Fin (N + 1) => lam.rowSeq (N + 1) j + f j :=
      Fin.antitone_iff_succ_le.2 fun j => (hf2 j).trans (Nat.le_add_right _ _)
    obtain ⟨nu, hnu, hnu'⟩ := exists_rowSeq_eq _ hmono
    have hnurow : ∀ j : Fin (N + 1), nu.rowLen j.val = lam.rowLen j.val + f j :=
      fun j => congrFun hnu' j
    have hcard : nu.card = k + d := by
      rw [← YoungDiagram.sum_rowLen hnu, ← hk,
        ← YoungDiagram.sum_rowLen (hlam.trans (Nat.le_succ N)), Finset.sum_range,
        Finset.sum_range, sum_congr rfl fun j _ => hnurow j, sum_add_distrib,
        (mem_piAntidiag.1 hf1).1]
    obtain ⟨T, hT, -⟩ := exists_std_rowReading nu hcard
    obtain ⟨i, hi, -⟩ := hrep' T
    rw [hT] at hi
    have hs : IsHorizontalStrip lam nu := by
      refine ⟨fun x hx => ?_, fun j => ?_⟩
      · have h1 : x.2 < lam.rowLen x.1 := mem_iff_lt_rowLen.1 hx
        have h2 : x.1 < N + 1 := by
          by_contra hcon
          rw [rowLen_eq_zero_of_colLen_le hlam (by omega)] at h1
          omega
        refine (mem_iff_lt_rowLen.2 ?_ : (x.1, x.2) ∈ nu)
        have h3 : nu.rowLen x.1 = lam.rowLen x.1 + f ⟨x.1, h2⟩ := hnurow ⟨x.1, h2⟩
        omega
      · by_cases hj : j < N
        · have h1 := hnurow ⟨j + 1, by omega⟩
          have h2 := hf2 ⟨j, hj⟩
          simp only [rowSeq, Fin.succ_mk, Fin.castSucc_mk] at h1 h2
          omega
        · rw [rowLen_eq_zero_of_colLen_le hnu (by omega)]
          exact Nat.zero_le _
    refine ⟨i, mem_filter.2 ⟨mem_univ _, by rw [hi]; exact hs⟩, funext fun j => ?_⟩
    have := hnurow j
    rw [hi]
    omega
  · congr 1
    funext j
    have hle : lam.rowLen j.val ≤ (rep i).shape.rowLen j.val := by
      by_contra hcon
      have h1 : (j.val, (rep i).shape.rowLen j.val) ∈ (rep i).shape :=
        (mem_filter.1 hi).2.1 (mem_iff_lt_rowLen.2 (not_le.1 hcon))
      exact lt_irrefl _ (mem_iff_lt_rowLen.1 h1)
    simp only [rowSeq, Pi.add_apply]
    omega

variable {τ : ∀ n, HeckeAlgebraB K ((t : K) - 1) t n →ₗ[K] S} (ht : Admissible t)

/-- The values of a trace family at the idempotents of the rows. -/
noncomputable def rowValue (τ : ∀ n, HeckeAlgebraB K ((t : K) - 1) t n →ₗ[K] S)
    (ht : Admissible t) (k : ℕ) : S :=
  τ k (matUnit ht (Std.row k) (Std.row k))

namespace IsTraceFamily

/-- The value at a diagonal matrix unit depends only on the shape. -/
theorem apply_matUnit_congr (hτ : IsTraceFamily t τ) {n : ℕ} {U V : Std n}
    (h : U.shape = V.shape) : τ n (matUnit ht U U) = τ n (matUnit ht V V) := by
  have e1 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := V) (W := U) h h.symm
  have e2 := matUnit_mul_matUnit ht (U := V) (V := U) (V' := U) (W := V) h.symm h
  rw [if_pos rfl] at e1 e2
  rw [← e1, hτ.map_mul_comm, e2]

/-- The matrix unit of the only tableau without cells is `1`. -/
theorem apply_matUnit_zero (hτ : IsTraceFamily t τ) (U : Std 0) : τ 0 (matUnit ht U U) = 1 := by
  have h1 := sum_matUnit_self ht 0
  rw [Fintype.sum_eq_single U fun V hV => absurd (Std.ext fun j => j.elim0) hV] at h1
  rw [h1, hτ.map_one]

/-- The value at the empty row is `1`. -/
theorem rowValue_zero (hτ : IsTraceFamily t τ) : rowValue τ ht 0 = 1 :=
  hτ.apply_matUnit_zero ht _

variable [CharZero K]

/-- The product with a row is the sum over the horizontal strips: for a choice `rep` of a tableau
for every shape with `k + l` cells. -/
theorem mul_rowValue (hτ : IsTraceFamily t τ) {k : ℕ} (U : Std k) (l : ℕ) {ι : Type*} [Fintype ι]
    (rep : ι → Std (k + l)) (hrep : ∀ T : Std (k + l), ∃! i, (rep i).shape = T.shape)
    [DecidablePred fun i => IsHorizontalStrip U.shape (rep i).shape] :
    τ k (matUnit ht U U) * rowValue τ ht l =
      ∑ i with IsHorizontalStrip U.shape (rep i).shape,
        τ (k + l) (matUnit ht (rep i) (rep i)) := by
  classical
  obtain ⟨u, v, hEu, hvE, huv, hsum⟩ :=
    exists_factorisation_lrIdem ht U (Std.row l) rep hrep
  rw [rowValue, ← hτ.map_juxt, ← lrIdem, ← hsum, map_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∀ j, τ (k + l) (v i j * u i j) = τ (k + l) (matUnit ht (rep i) (rep i)) := fun j => by
    rw [hτ.map_mul_comm, huv, if_pos rfl]
  rw [map_sum, sum_congr rfl fun j _ => h1 j, sum_const, card_univ, Fintype.card_fin,
    lrNumber_row U (rep i).shape (rep i).card_shape]
  split_ifs <;> simp

/-- **The determinant formula.** The value of a trace family at the diagonal matrix unit of a
tableau with at most `N` rows is the Jacobi–Trudi determinant of its shape in the values at the
rows. -/
theorem apply_matUnit_eq_jtDet (hτ : IsTraceFamily t τ) :
    ∀ (N : ℕ) {n : ℕ} (U : Std n), U.shape.colLen 0 ≤ N →
      τ n (matUnit ht U U) = jtDet (rowValue τ ht) (U.shape.rowSeq N) := by
  classical
  intro N
  induction N with
  | zero =>
    intro n U hU
    obtain rfl : n = 0 := by
      have := YoungDiagram.sum_rowLen hU
      rw [Finset.sum_range_zero] at this
      exact U.card_shape.symm.trans this.symm
    rw [hτ.apply_matUnit_zero, jtDet_fin_zero]
  | succ N ihN =>
    suffices ∀ (d : ℕ) {n : ℕ} (U : Std n), U.shape.colLen 0 ≤ N + 1 → U.shape.rowLen N = d →
        τ n (matUnit ht U U) = jtDet (rowValue τ ht) (U.shape.rowSeq (N + 1)) from
      fun {n} U hU => this _ U hU rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro n U hU hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have hUN : U.shape.colLen 0 ≤ N := colLen_le_of_rowLen_eq_zero fun i hi => by
          rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · exact hd
          · exact rowLen_eq_zero_of_colLen_le hU hlt
        rw [ihN U hUN]
        exact jtDet_castSucc (rowValue τ ht) (hτ.rowValue_zero ht) (U.shape.rowSeq (N + 1)) hd
      -- split off the last row
      obtain ⟨lam, hlam, hlam'⟩ :=
        exists_rowSeq_eq (U.shape.rowSeq N) (U.shape.antitone_rowSeq N)
      have hlamrow : ∀ i, lam.rowLen i = if i < N then U.shape.rowLen i else 0 := fun i => by
        split_ifs with hi
        · exact congrFun hlam' ⟨i, hi⟩
        · exact rowLen_eq_zero_of_colLen_le hlam (not_lt.1 hi)
      obtain ⟨k, hk⟩ : ∃ k, lam.card = k := ⟨_, rfl⟩
      obtain rfl : k + d = n := by
        rw [← hk, ← U.card_shape, ← YoungDiagram.sum_rowLen hlam]
        refine Eq.trans ?_ (YoungDiagram.sum_rowLen hU)
        rw [Finset.sum_range_succ, hd]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [hlamrow, if_pos (Finset.mem_range.1 hi)]
      obtain ⟨S₀, hS₀, -⟩ := exists_std_rowReading lam hk
      subst hS₀
      -- one tableau for every shape, among them `U`
      have hmem : ∀ T : Std (k + d), T.shape ∈ (univ : Finset (Std (k + d))).image Std.shape :=
        fun T => mem_image_of_mem _ (mem_univ T)
      obtain ⟨rep, hrep⟩ : ∃ rep : (univ : Finset (Std (k + d))).image Std.shape → Std (k + d),
          ∀ i, (rep i).shape = i.1 :=
        ⟨fun i => (mem_image.1 i.2).choose, fun i => (mem_image.1 i.2).choose_spec.2⟩
      have hrep' : ∀ T : Std (k + d), ∃! i, (rep i).shape = T.shape := fun T =>
        ⟨⟨T.shape, hmem T⟩, hrep _, fun i hi => Subtype.ext ((hrep i).symm.trans hi)⟩
      have hL := hτ.mul_rowValue ht S₀ d rep hrep'
      have hR := sum_strip_jtDet (rowValue τ ht) S₀.card_shape hlam rep hrep'
      rw [ihN S₀ hlam, mul_comm, hR] at hL
      -- all the other terms have a shorter last row
      obtain ⟨i₀, hi₀, -⟩ := hrep' U
      have hstrip : IsHorizontalStrip S₀.shape (rep i₀).shape := by
        rw [hi₀]
        refine ⟨fun x hx => ?_, fun j => ?_⟩
        · have h1 : x.2 < S₀.shape.rowLen x.1 := mem_iff_lt_rowLen.1 hx
          rw [hlamrow] at h1
          refine (mem_iff_lt_rowLen.2 ?_ : (x.1, x.2) ∈ U.shape)
          split_ifs at h1 <;> omega
        · rw [hlamrow]
          split_ifs with hj
          · exact U.shape.rowLen_anti _ _ (Nat.le_succ j)
          · rw [rowLen_eq_zero_of_colLen_le hU (by omega)]
      have hother : ∀ i, IsHorizontalStrip S₀.shape (rep i).shape → i ≠ i₀ →
          (rep i).shape.rowLen N < d := by
        intro i hs hne
        have hle : ∀ j, S₀.shape.rowLen j ≤ (rep i).shape.rowLen j := fun j => by
          by_contra hcon
          have h1 : (j, (rep i).shape.rowLen j) ∈ (rep i).shape :=
            hs.1 (mem_iff_lt_rowLen.2 (not_le.1 hcon))
          exact lt_irrefl _ (mem_iff_lt_rowLen.1 h1)
        by_contra hcon
        have hnd := not_lt.1 hcon
        have h1 := YoungDiagram.sum_rowLen (hs.colLen_le hlam)
        rw [Finset.sum_range_succ, show (rep i).shape.card = k + d from (rep i).card_shape] at h1
        have h2 := YoungDiagram.sum_rowLen hlam
        rw [hk] at h2
        have h3 : ∑ j ∈ range N, S₀.shape.rowLen j ≤ ∑ j ∈ range N, (rep i).shape.rowLen j :=
          sum_le_sum fun j _ => hle j
        have h4 : ∀ j ∈ range N, S₀.shape.rowLen j = (rep i).shape.rowLen j :=
          (sum_eq_sum_iff_of_le fun j _ => hle j).1 (by omega)
        refine hne (Subtype.ext ((hrep i).symm.trans (Eq.trans ?_ (hrep i₀))))
        rw [hi₀]
        refine eq_of_rowSeq_eq (hs.colLen_le hlam) hU (funext fun j => ?_)
        simp only [rowSeq]
        by_cases hj : j.val < N
        · rw [← h4 j.val (Finset.mem_range.2 hj), hlamrow, if_pos hj]
        · rw [show j.val = N by omega, hd]
          omega
      have hsum : ∑ i ∈ ((univ.filter fun i => IsHorizontalStrip S₀.shape (rep i).shape).erase i₀),
            τ (k + d) (matUnit ht (rep i) (rep i)) =
          ∑ i ∈ ((univ.filter fun i => IsHorizontalStrip S₀.shape (rep i).shape).erase i₀),
            jtDet (rowValue τ ht) ((rep i).shape.rowSeq (N + 1)) := by
        refine sum_congr rfl fun i hi => ?_
        obtain ⟨hne, hi'⟩ := mem_erase.1 hi
        exact ihd _ (hother i (mem_filter.1 hi').2 hne) (rep i)
          ((mem_filter.1 hi').2.colLen_le hlam) rfl
      have hmem₀ : i₀ ∈ univ.filter fun i => IsHorizontalStrip S₀.shape (rep i).shape :=
        mem_filter.2 ⟨mem_univ _, hstrip⟩
      rw [← add_sum_erase _ _ hmem₀, ← add_sum_erase _ _ hmem₀, hsum] at hL
      rw [hτ.apply_matUnit_congr ht hi₀.symm, ← hi₀]
      exact (add_right_cancel hL).symm

omit [CharZero K] in
/-- The value at a matrix unit off the diagonal is zero. -/
theorem apply_matUnit_of_ne (hτ : IsTraceFamily t τ) {n : ℕ} {U V : Std n} (h : U ≠ V) :
    τ n (matUnit ht U V) = 0 := by
  by_cases hs : U.shape = V.shape
  · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl hs
    have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) hs rfl
    rw [if_pos rfl] at e1
    rw [if_neg h.symm] at e2
    rw [← e1, hτ.map_mul_comm, e2, map_zero]
  · rw [matUnit_of_shape_ne ht hs, map_zero]

/-- **The characteristic map.** The value of a trace family at any element is the sum, over the
shapes, of its block trace times the Jacobi–Trudi determinant of the shape in the values at the
rows. -/
theorem apply_eq_sum_blockTrace [DecidableEq YoungDiagram] (hτ : IsTraceFamily t τ) {n : ℕ}
    (x : HeckeAlgebraB K ((t : K) - 1) t n) :
    τ n x = ∑ nu ∈ (univ : Finset (Std n)).image Std.shape,
      Matrix.blockTrace (seminormalRep ht n x) Std.shape nu •
        jtDet (rowValue τ ht) (nu.rowSeq (nu.colLen 0)) := by
  classical
  conv_lhs => rw [eq_sum_matUnit ht x]
  simp only [map_sum, map_smul]
  rw [← sum_fiberwise_of_maps_to (g := Std.shape) fun U hU => mem_image_of_mem _ hU]
  refine sum_congr rfl fun nu _ => ?_
  rw [Matrix.blockTrace, sum_smul]
  refine sum_congr (filter_congr fun U _ => Iff.rfl) fun U hU => ?_
  rw [Fintype.sum_eq_single U fun V hV => by rw [hτ.apply_matUnit_of_ne ht hV.symm, smul_zero],
    hτ.apply_matUnit_eq_jtDet ht (U.shape.colLen 0) U le_rfl, (mem_filter.1 hU).2]

end IsTraceFamily

end ContentRep

end HeckeAlgebraB
