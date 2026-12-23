/-
The power sum element and the Casimir preimage of one at a root of unity.
-/
import Canon.Lemmas.Hecke.Seminormal.LRTrace
import Canon.Lemmas.Hecke.Seminormal.YoungScalarHook
import Canon.Lemmas.LMOV.Congruence.Basic
import Canon.Lemmas.LMOV.Congruence.StandardTrace
import Canon.Lemmas.Young.Reading

/-!
# The element of a power sum in the Hecke algebra at a root of unity

For a diagram `ν` with hook lengths `h c` in the rows `i c` put
`α ν = t ^ (-∑ i c) ∏ [h c]`.  The quasi-idempotent of `ν` has coefficients in every ring, the
standard trace `1`, and in a field with admissible image of `t` its block traces are `α ν` at `ν`
and `0` at the other shapes.  When the quantum integers below `[n]` are units, `α ν` is a unit for
the diagrams with less than `n` cells and divides `[n]` for the diagrams with `n` cells, as at
most one hook length reaches `n`.  So the element with block traces `[n]` times the values of the
characters at the cycle of length `n` is defined over the ring, and so is an element whose
Casimir sum is `1` on fewer than `n` strands.

## Main results

* `LMOV.Congruence.exists_shapeElt`: the quasi-idempotent of a shape.
* `LMOV.Congruence.map_stdTrace_eq_sum`: the standard trace through the block traces.
* `LMOV.Congruence.exists_isPowerSumElt`: the element of the power sum.
* `LMOV.Congruence.exists_casimir_eq_one`: the preimage of `1` under the Casimir sum.
* `LMOV.Congruence.hookWeight`: the values of the standard trace at the hooks, times `[n]` and the
  sign: congruent to each other modulo `[n]`, with the sum `(-z) ^ (n - 1)`.
-/

noncomputable section

namespace LMOV.Congruence

open Finset HeckeAlgebraB HeckeAlgebraB.ContentRep HeckeAlgebraB.Induced YoungDiagram

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The scalar `t ^ (-∑ i) ∏ [h]` of the quasi-idempotent of a diagram. -/
def hookScalar (ν : YoungDiagram) : R :=
  (((s ^ 2)⁻¹ : Rˣ) : R) ^ (∑ c ∈ ν.cells, c.1) *
    ∏ c ∈ ν.cells, qnum (s ^ 2) (ν.hookLength c : ℤ)

section Hooks

variable {ν : YoungDiagram}

/-- A cell has a positive hook length. -/
theorem hookLength_pos {c : ℕ × ℕ} (hc : c ∈ ν) : 0 < ν.hookLength c := by
  have h1 : c.2 < ν.rowLen c.1 := mem_iff_lt_rowLen.1 hc
  have h2 : c.1 < ν.colLen c.2 := mem_iff_lt_colLen.1 hc
  unfold YoungDiagram.hookLength
  omega

/-- The hook of the corner cell has no more cells than the diagram. -/
theorem hookLength_zero_le_card : ν.hookLength (0, 0) ≤ ν.card := by
  rcases Nat.eq_zero_or_pos (ν.colLen 0) with h0 | h0
  · have h1 : ν.rowLen 0 = 0 := by
      by_contra h1
      have h2 : (0, 0) ∈ ν := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h1)
      rw [mem_iff_lt_colLen] at h2
      omega
    simp only [YoungDiagram.hookLength]
    omega
  · obtain ⟨r, hr⟩ : ∃ r, ν.colLen 0 = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    have h1 := YoungDiagram.sum_rowLen (le_refl (ν.colLen 0))
    rw [hr, sum_range_succ'] at h1
    have h2 : ∑ _i ∈ range r, 1 ≤ ∑ i ∈ range r, ν.rowLen (i + 1) := sum_le_sum fun i hi => by
      have h3 : (i + 1, 0) ∈ ν := mem_iff_lt_colLen.2 (by rw [mem_range] at hi; omega)
      rw [mem_iff_lt_rowLen] at h3
      omega
    rw [sum_const, card_range, smul_eq_mul, mul_one] at h2
    simp only [YoungDiagram.hookLength, hr]
    omega

/-- Away from the corner the hooks are shorter than the diagram. -/
theorem hookLength_lt_card {c : ℕ × ℕ} (hc : c ∈ ν) (hne : c ≠ (0, 0)) :
    ν.hookLength c < ν.card := by
  refine lt_of_lt_of_le ?_ hookLength_zero_le_card
  have h1 := ν.rowLen_anti 0 c.1 (Nat.zero_le _)
  have h2 := ν.colLen_anti 0 c.2 (Nat.zero_le _)
  have h3 : c.2 < ν.rowLen c.1 := mem_iff_lt_rowLen.1 hc
  have h4 : c.1 < ν.colLen c.2 := mem_iff_lt_colLen.1 hc
  have h5 : 0 < c.1 + c.2 := by
    by_contra h6
    exact hne (Prod.ext (by omega) (by omega))
  simp only [YoungDiagram.hookLength]
  omega

/-- The scalar of a diagram is a unit when the quantum integers of its hook lengths are. -/
theorem isUnit_hookScalar (h : ∀ c ∈ ν, IsUnit (qnum (s ^ 2) (ν.hookLength c : ℤ))) :
    IsUnit (hookScalar s ν) :=
  (((s ^ 2)⁻¹).isUnit.pow _).mul (IsUnit.prod_iff.2 fun c hc => h c hc)

/-- The rows of a diagram whose corner hook has all cells, with leg `j`. -/
theorem rowLen_of_hook {n j : ℕ} (hν : ν.card = n) (hook : ν.hookLength (0, 0) = n)
    (hj : ν.colLen 0 = j + 1) (i : ℕ) :
    ν.rowLen i = if i = 0 then n - j else if i ≤ j then 1 else 0 := by
  obtain ⟨r, hr⟩ : ∃ r, ν.rowLen 0 = r + 1 := ⟨ν.rowLen 0 - 1, by
    have h1 : (0, 0) ∈ ν := mem_iff_lt_colLen.2 (by omega)
    rw [mem_iff_lt_rowLen] at h1
    omega⟩
  have hn : n = r + j + 1 := by
    simp only [YoungDiagram.hookLength, hr, hj] at hook
    omega
  have hge : ∀ i ∈ range j, 1 ≤ ν.rowLen (i + 1) := fun i hi => by
    have h1 : (i + 1, 0) ∈ ν := mem_iff_lt_colLen.2 (by rw [mem_range] at hi; omega)
    rw [mem_iff_lt_rowLen] at h1
    omega
  have hsum := YoungDiagram.sum_rowLen (le_refl (ν.colLen 0))
  rw [hj, sum_range_succ', hr] at hsum
  have h2 : ∑ _i ∈ range j, 1 = ∑ i ∈ range j, ν.rowLen (i + 1) := by
    rw [sum_const, card_range, smul_eq_mul, mul_one]
    omega
  rcases i with _ | i
  · rw [if_pos rfl]
    omega
  · rw [if_neg (Nat.succ_ne_zero i)]
    split_ifs with hi
    · exact ((sum_eq_sum_iff_of_le hge).1 h2 i (mem_range.2 (by omega))).symm
    · exact rowLen_eq_zero_of_colLen_le hj.le (by omega)

/-- A diagram whose corner hook has all cells is determined by its leg. -/
theorem eq_of_hook {μ : YoungDiagram} {n : ℕ} (hn : 0 < n) (hν : ν.card = n) (hμ : μ.card = n)
    (hookν : ν.hookLength (0, 0) = n) (hookμ : μ.hookLength (0, 0) = n)
    (h : ν.colLen 0 - 1 = μ.colLen 0 - 1) : ν = μ := by
  have hpos : ∀ A : YoungDiagram, A.card = n → A.colLen 0 = A.colLen 0 - 1 + 1 := fun A hA => by
    rcases Nat.eq_zero_or_pos (A.colLen 0) with h0 | h0
    · have h3 := YoungDiagram.sum_rowLen h0.le
      rw [sum_range_zero] at h3
      omega
    · omega
  refine eq_of_forall_rowLen_eq fun i => ?_
  rw [rowLen_of_hook hν hookν (hpos ν hν) i, rowLen_of_hook hμ hookμ (hpos μ hμ) i, h]

/-- For every leg below `n` there is a diagram of `n` cells whose corner hook has all of them. -/
theorem exists_hook {n j : ℕ} (hj : j < n) :
    ∃ A : YoungDiagram, A.card = n ∧ A.hookLength (0, 0) = n ∧ A.colLen 0 = j + 1 := by
  obtain ⟨A, hA, hA'⟩ := exists_rowSeq_eq (fun i : Fin (j + 1) => if i.val = 0 then n - j else 1)
    fun a b hab => by
      have : a.val ≤ b.val := hab
      simp only
      split_ifs <;> omega
  have hrow : ∀ i, i ≤ j → A.rowLen i = if i = 0 then n - j else 1 :=
    fun i hi => congrFun hA' ⟨i, Nat.lt_succ_of_le hi⟩
  have h1 : (j, 0) ∈ A := mem_iff_lt_rowLen.2 (by rw [hrow j le_rfl]; split_ifs <;> omega)
  rw [mem_iff_lt_colLen] at h1
  refine ⟨A, ?_, ?_, le_antisymm hA h1⟩
  · have h2 := YoungDiagram.sum_rowLen hA
    rw [sum_range_succ', hrow 0 (Nat.zero_le j), if_pos rfl, sum_congr rfl fun i hi => by
      rw [hrow (i + 1) (by rw [mem_range] at hi; omega), if_neg (Nat.succ_ne_zero i)],
      sum_const, card_range, smul_eq_mul, mul_one] at h2
    omega
  · simp only [YoungDiagram.hookLength, hrow 0 (Nat.zero_le j), if_pos]
    omega

variable {n : ℕ} {ε : R}

/-- Below `n` cells every scalar is a unit. -/
theorem IsRootParam.isUnit_hookScalar (hp : IsRootParam s n ε) (hν : ν.card < n) :
    IsUnit (hookScalar s ν) := by
  refine Congruence.isUnit_hookScalar s fun c hc => hp.isUnit_qnum _ (hookLength_pos hc) ?_
  by_cases h0 : c = (0, 0)
  · exact lt_of_le_of_lt (h0 ▸ hookLength_zero_le_card) hν
  · exact (hookLength_lt_card hc h0).trans hν

/-- With `n` cells the scalar divides `[n]`. -/
theorem IsRootParam.hookScalar_dvd (hp : IsRootParam s n ε) (hν : ν.card = n) :
    hookScalar s ν ∣ bundleNum s n := by
  have h00 : (0, 0) ∈ ν.cells := by
    have : ν.cells.Nonempty := Finset.card_pos.1 (by
      have := hp.two_le
      change 0 < ν.card
      omega)
    obtain ⟨c, hc⟩ := this
    exact ν.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) hc
  have hrest : IsUnit (∏ c ∈ ν.cells.erase (0, 0), qnum (s ^ 2) (ν.hookLength c : ℤ)) :=
    IsUnit.prod_iff.2 fun c hc => hp.isUnit_qnum _ (hookLength_pos (mem_of_mem_erase hc))
      (hν ▸ hookLength_lt_card (mem_of_mem_erase hc) (ne_of_mem_erase hc))
  have hfirst : qnum (s ^ 2) (ν.hookLength (0, 0) : ℤ) ∣ qnum (s ^ 2) (n : ℤ) := by
    rcases eq_or_lt_of_le (hν ▸ hookLength_zero_le_card : ν.hookLength (0, 0) ≤ n) with h | h
    · rw [h]
    · exact (hp.isUnit_qnum _ (hookLength_pos h00) h).dvd
  rw [hookScalar, ← mul_prod_erase _ _ h00, bundleNum]
  refine dvd_mul_of_dvd_right ?_ _
  rw [(((s ^ 2)⁻¹).isUnit.pow _).mul_left_dvd, hrest.mul_right_dvd]
  exact hfirst

end Hooks

section Field

variable {K : Type*} [Field K] [CharZero K] (f : R →+* K)
  (ht : Admissible (Units.map (f : R →* K) (s ^ 2)))

omit [CharZero K] in
include ht in
/-- The image of the scalar is not zero. -/
theorem map_hookScalar_ne_zero (ν : YoungDiagram) : f (hookScalar s ν) ≠ 0 := by
  rw [hookScalar, map_mul f, map_pow f, map_prod f]
  refine mul_ne_zero (pow_ne_zero _ (((s ^ 2)⁻¹).isUnit.map f).ne_zero)
    (prod_ne_zero_iff.2 fun c hc => ?_)
  rw [map_qnum]
  exact (ht.isUnit_qnum (by exact_mod_cast (hookLength_pos hc).ne')).ne_zero

/-- The trace with parameter zero at a diagonal matrix unit is the inverse of the scalar. -/
theorem trGen_zero_matUnit_eq_inv {m : ℕ} (U : Std (m + 1)) :
    trGen (0 : K) m (matUnit ht U U) = (f (hookScalar s U.shape))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := trGen_zero_matUnit_mul_prod_hookLength ht U
  rw [hookScalar, map_mul f, map_pow f, map_prod f]
  simp only [map_qnum]
  rw [show f (((s ^ 2)⁻¹ : Rˣ) : R) = ((Units.map (f : R →* K) (s ^ 2) : Kˣ) : K)⁻¹ from by
    rw [← Units.val_inv_eq_inv_val]; rfl]
  rw [mul_left_comm, h, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (Units.ne_zero _))]

/-- **The standard trace through the block traces.** -/
theorem map_stdTrace_eq_sum [DecidableEq YoungDiagram] {m : ℕ} (x : Hk s (m + 1)) :
    f (stdTrace s (m + 1) x) = ∑ ν ∈ diagramsOfSize (m + 1),
      Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) x)) Std.shape ν *
        (f (hookScalar s ν))⁻¹ := by
  classical
  have h0 : f (stdTrace s (m + 1) x) = trGen (0 : K) m (mapUnit f (s ^ 2) (m + 1) x) := by
    have := trGen_mapUnit f (0 : R) x
    rw [map_zero] at this
    exact this.symm
  rw [h0]
  conv_lhs => rw [eq_sum_matUnit ht (mapUnit f (s ^ 2) (m + 1) x)]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [← sum_fiberwise_of_maps_to (g := Std.shape) (t := diagramsOfSize (m + 1))
    fun U _ => mem_diagramsOfSize.2 U.card_shape]
  refine sum_congr rfl fun ν _ => ?_
  rw [Matrix.blockTrace, Finset.sum_mul]
  refine sum_congr (filter_congr fun U _ => Iff.rfl) fun U hU => ?_
  rw [Fintype.sum_eq_single U fun V hV => ?_, trGen_zero_matUnit_eq_inv s f ht,
    (mem_filter.1 hU).2]
  by_cases hs : U.shape = V.shape
  · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl hs
    have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) hs rfl
    rw [if_pos rfl] at e1
    rw [if_neg hV] at e2
    rw [← e1, trGen_comm, e2, map_zero, mul_zero]
  · rw [matUnit_of_shape_ne ht hs, map_zero, mul_zero]

/-- **The quasi-idempotent of a shape.** It has coefficients in the ring, standard trace `1`, and
its block traces are the scalar at its shape and zero elsewhere. -/
theorem exists_shapeElt [DecidableEq YoungDiagram] {m : ℕ} {ν : YoungDiagram}
    (hν : ν.card = m + 1) :
    ∃ y : Hk s (m + 1), stdTrace s (m + 1) y = 1 ∧ y * y = hookScalar s ν • y ∧
      ∀ μ : YoungDiagram,
        Matrix.blockTrace (seminormalRep ht (m + 1) (mapUnit f (s ^ 2) (m + 1) y)) Std.shape μ =
          if μ = ν then f (hookScalar s ν) else 0 := by
  classical
  obtain ⟨P, hPs, hP⟩ := exists_std_rowReading ν hν
  obtain ⟨Q, hQs, hQ⟩ := exists_std_colReading ν hν
  have hPQ : P.shape = Q.shape := hPs.trans hQs.symm
  have hmem : ∀ a, ∃ b, P.box b = Q.box a := fun a =>
    Std.mem_shape.1 (hPQ ▸ Std.mem_shape.2 ⟨a, rfl⟩)
  choose b hb using hmem
  have hbinj : Function.Injective b := fun a a' h => Q.isStdSeq.1 (by rw [← hb a, ← hb a', h])
  obtain ⟨β, hβ⟩ : ∃ β : Equiv.Perm (Fin (m + 1)), ∀ a, P.box (β a) = Q.box a :=
    ⟨Equiv.ofBijective b (Finite.injective_iff_bijective.1 hbinj), hb⟩
  obtain ⟨v, hv⟩ := isUnit_permT (s ^ 2) β
  obtain ⟨Y, hY⟩ : ∃ Y, permT (s ^ 2) β * Y = 1 := ⟨_, by rw [← hv, Units.mul_inv]⟩
  refine ⟨youngElt (s ^ 2) P Q β Y, trGen_zero_youngElt hP hQ hβ hY, ?_, fun μ => ?_⟩
  · rw [hookScalar, ← hPs]
    exact youngElt_mul_self_hookLength (s ^ 2) hP hQ hPQ hβ hY
  have hY' : permT (Units.map (f : R →* K) (s ^ 2)) β * mapUnit f (s ^ 2) (m + 1) Y = 1 := by
    rw [← mapUnit_permT, ← map_mul, hY, map_one]
  rw [mapUnit_youngElt]
  -- the scalar
  have h1 := map_youngElt ht hP hQ hPQ β (mapUnit f (s ^ 2) (m + 1) Y) (trGen (0 : K) m)
    (trGen_comm 0 m)
  rw [trGen_zero_youngElt hP hQ hβ hY', trGen_zero_matUnit_eq_inv s f ht, hPs, smul_eq_mul] at h1
  have hα : youngScalar ht P Q β (mapUnit f (s ^ 2) (m + 1) Y) = f (hookScalar s ν) := by
    have h2 := h1.symm
    rwa [← div_eq_mul_inv, div_eq_one_iff_eq (map_hookScalar_ne_zero s f ht ν)] at h2
  let τ : HeckeAlgebraB K ((Units.map (f : R →* K) (s ^ 2) : K) - 1)
      (Units.map (f : R →* K) (s ^ 2)) (m + 1) →ₗ[K] K :=
    { toFun := fun x => Matrix.blockTrace (seminormalRep ht (m + 1) x) Std.shape μ
      map_add' := fun x y => by
        simp only [Matrix.blockTrace, map_add, Matrix.add_apply, sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Matrix.blockTrace, map_smul, Matrix.smul_apply, smul_sum, RingHom.id_apply] }
  refine (map_youngElt ht hP hQ hPQ β _ τ
    fun x y => blockTrace_seminormalRep_mul_comm ht x y μ).trans ?_
  change youngScalar ht P Q β _ • Matrix.blockTrace
    (seminormalRep ht (m + 1) (matUnit ht P P)) Std.shape μ = _
  rw [seminormalRep_matUnit ht rfl, hα, Matrix.blockTrace, sum_filter,
    Fintype.sum_eq_single P fun U hU => by simp [Ne.symm hU], hPs]
  by_cases hμ : μ = ν
  · simp [hμ]
  · simp [hμ, Ne.symm hμ]

variable [Algebra ℚ R] {n : ℕ} {ε : R}

/-- **The element of the power sum.** -/
theorem exists_isPowerSumElt (hp : IsRootParam s n ε) : ∃ X, IsPowerSumElt s f ht n X := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hp.two_le; omega⟩
  have hν : ∀ ν : {ν // ν ∈ diagramsOfSize (m + 1)}, ν.1.card = m + 1 :=
    fun ν => mem_diagramsOfSize.1 ν.2
  choose y _ _ hy using fun ν => exists_shapeElt s f ht (hν ν)
  choose c hc using fun ν => hp.hookScalar_dvd s (hν ν)
  refine ⟨∑ ν, (algebraMap ℚ R (cycleCharacter (m + 1) ν.1) * c ν) • y ν, ⟨?_⟩⟩
  intro inst μ hμ
  obtain rfl : inst = Classical.decEq YoungDiagram := Subsingleton.elim _ _
  have hq : ∀ q : ℚ, f (algebraMap ℚ R q) = (q : K) := fun q =>
    eq_ratCast (f.comp (algebraMap ℚ R)) q
  simp only [map_sum, mapUnit_smul, map_smul, Matrix.blockTrace, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [Fintype.sum_eq_single ⟨μ, mem_diagramsOfSize.2 hμ⟩ fun ν hne => ?_]
  · rw [show ∑ i with Std.shape i = μ, _ = _ from hy ⟨μ, mem_diagramsOfSize.2 hμ⟩ μ, if_pos rfl,
      hc ⟨μ, mem_diagramsOfSize.2 hμ⟩, map_mul, map_mul, hq]
    ring
  · rw [show ∑ i with Std.shape i = μ, _ = _ from hy ν μ,
      if_neg fun h => hne (Subtype.ext h.symm), mul_zero]

omit [Algebra ℚ R] in
include ht in
/-- **The Casimir sum takes the value `1`.** Below `n` strands the combination of the
quasi-idempotents with the inverse squares of their scalars is a preimage of `1`. -/
theorem exists_casimir_eq_one (hf : Function.Injective f) {a : ℕ} (hp : IsRootParam s n ε)
    (ha : a + 1 < n) : ∃ h : Hk s (a + 1), casimir s h = 1 := by
  classical
  have hν : ∀ ν : {ν // ν ∈ diagramsOfSize (a + 1)}, ν.1.card = a + 1 :=
    fun ν => mem_diagramsOfSize.1 ν.2
  choose y _ _ hy using fun ν => exists_shapeElt s f ht (hν ν)
  choose u hu using fun ν : {ν // ν ∈ diagramsOfSize (a + 1)} =>
    hp.isUnit_hookScalar s (ν := ν.1) (by rw [hν ν]; exact ha)
  refine ⟨∑ ν, (((u ν ^ 2)⁻¹ : Rˣ) : R) • y ν, sub_eq_zero.1 ?_⟩
  refine eq_zero_of_forall_trGen_zero (s ^ 2).isUnit a _ fun x => hf ?_
  rw [map_zero, trGen_comm, sub_mul, one_mul, map_sub, map_sub]
  refine sub_eq_zero.2 ((map_stdTrace_casimir_mul s f ht _ x).trans
    (Eq.trans ?_ (map_stdTrace_eq_sum s f ht x).symm))
  refine sum_congr rfl fun μ hμ => ?_
  rw [mul_comm]
  congr 1
  simp only [map_sum, mapUnit_smul, map_smul, Matrix.blockTrace, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [Fintype.sum_eq_single ⟨μ, hμ⟩ fun ν hne => ?_]
  · rw [show ∑ i with Std.shape i = μ, _ = _ from hy ⟨μ, hμ⟩ μ, if_pos rfl, ← hu ⟨μ, hμ⟩]
    exact eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, ← map_mul, mul_assoc, ← Units.val_mul, ← Units.val_mul, ← sq, inv_mul_cancel,
        Units.val_one, map_one])
  · rw [show ∑ i with Std.shape i = μ, _ = _ from hy ν μ,
      if_neg fun h => hne (Subtype.ext h.symm), mul_zero]

end Field

section Weights

/-- The product `[1] ⋯ [k]`. -/
def qfac (k : ℕ) : R := ∏ i ∈ range k, qnum (s ^ 2) ((i + 1 : ℕ) : ℤ)

/-- The product of one more quantum integer. -/
theorem qfac_succ (k : ℕ) : qfac s (k + 1) = qfac s k * qnum (s ^ 2) ((k + 1 : ℕ) : ℤ) :=
  prod_range_succ _ k

/-- The products below a regular bound are units. -/
theorem isUnit_qfac {N k : ℕ} (hk : k ≤ N)
    (h : ∀ i, 0 < i → i ≤ N → IsUnit (qnum (s ^ 2) (i : ℤ))) : IsUnit (qfac s k) :=
  IsUnit.prod_iff.2 fun i hi => h (i + 1) (Nat.succ_pos i) (by rw [mem_range] at hi; omega)

/-- A summand of the binomial theorem in quantum integers. -/
def binomTerm (N j : ℕ) : R :=
  (-1) ^ j * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 *
    (Ring.inverse (qfac s (N - j)) * Ring.inverse (qfac s j))

/-- **The binomial theorem in quantum integers.** -/
theorem sum_binomTerm (N : ℕ) (h : ∀ i, 0 < i → i ≤ N → IsUnit (qnum (s ^ 2) (i : ℤ))) :
    ∑ j ∈ range (N + 1), binomTerm s N j = (1 - ((s ^ 2 : Rˣ) : R)) ^ N := by
  induction N with
  | zero => simp [binomTerm, qfac]
  | succ N ih =>
    have hu : IsUnit (qnum (s ^ 2) ((N + 1 : ℕ) : ℤ)) := h _ (Nat.succ_pos N) le_rfl
    have hinv : ∀ k, k ≤ N → qnum (s ^ 2) ((k + 1 : ℕ) : ℤ) * Ring.inverse (qfac s (k + 1)) =
        Ring.inverse (qfac s k) := fun k hk => by
      have h1 := isUnit_qfac s (by omega : k ≤ N + 1) h
      have h2 := isUnit_qfac s (by omega : k + 1 ≤ N + 1) h
      apply h1.mul_left_cancel
      rw [Ring.mul_inverse_cancel _ h1, ← mul_assoc, ← qfac_succ, Ring.mul_inverse_cancel _ h2]
    have hsplit : ∀ j, j ≤ N + 1 → qnum (s ^ 2) ((N + 1 : ℕ) : ℤ) =
        qnum (s ^ 2) ((N + 1 - j : ℕ) : ℤ) +
          ((s ^ 2 : Rˣ) : R) ^ (N + 1 - j) * qnum (s ^ 2) (j : ℤ) := fun j hj => by
      rw [← zp_natCast, ← qnum_add, ← Nat.cast_add, Nat.sub_add_cancel hj]
    apply hu.mul_left_cancel
    have hone : qnum (s ^ 2) ((N + 1 : ℕ) : ℤ) * (1 - ((s ^ 2 : Rˣ) : R)) =
        1 - ((s ^ 2 : Rˣ) : R) ^ (N + 1) := by
      rw [← zp_natCast]
      linear_combination -(sub_one_mul_qnum (s ^ 2) ((N + 1 : ℕ) : ℤ))
    have e : ∀ j ∈ range (N + 1 + 1), qnum (s ^ 2) ((N + 1 : ℕ) : ℤ) * binomTerm s (N + 1) j =
        qnum (s ^ 2) ((N + 1 - j : ℕ) : ℤ) * binomTerm s (N + 1) j +
          ((s ^ 2 : Rˣ) : R) ^ (N + 1 - j) * qnum (s ^ 2) (j : ℤ) * binomTerm s (N + 1) j := by
      intro j hj
      rw [hsplit j (by rw [mem_range] at hj; omega)]
      ring
    have e1 : ∑ j ∈ range (N + 1 + 1),
        qnum (s ^ 2) ((N + 1 - j : ℕ) : ℤ) * binomTerm s (N + 1) j =
        ∑ j ∈ range (N + 1), binomTerm s N j := by
      rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, qnum_zero, zero_mul, add_zero]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [binomTerm, show N + 1 - j = N - j + 1 by omega]
      linear_combination ((-1) ^ j * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 *
        Ring.inverse (qfac s j)) * hinv (N - j) (by omega)
    have e2 : ∑ j ∈ range (N + 1 + 1),
        ((s ^ 2 : Rˣ) : R) ^ (N + 1 - j) * qnum (s ^ 2) (j : ℤ) * binomTerm s (N + 1) j =
        -((s ^ 2 : Rˣ) : R) ^ (N + 1) * ∑ j ∈ range (N + 1), binomTerm s N j := by
      rw [sum_range_succ', Nat.cast_zero, qnum_zero, mul_zero, zero_mul, add_zero, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have hexp : ((s ^ 2 : Rˣ) : R) ^ (N - j) * ((s ^ 2 : Rˣ) : R) ^ (j + 1 + 1).choose 2 =
          ((s ^ 2 : Rˣ) : R) ^ (N + 1) * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 := by
        rw [← pow_add, ← pow_add,
          show (j + 1 + 1).choose 2 = (j + 1).choose 1 + (j + 1).choose 2 from
            Nat.choose_succ_succ' (j + 1) 1, Nat.choose_one_right]
        congr 1
        omega
      simp only [binomTerm, show N + 1 - (j + 1) = N - j by omega, pow_succ (-1 : R)]
      linear_combination (-(-1) ^ j * Ring.inverse (qfac s (N - j)) *
        (qnum (s ^ 2) ((j + 1 : ℕ) : ℤ) * Ring.inverse (qfac s (j + 1)))) * hexp +
        (-(-1) ^ j * ((s ^ 2 : Rˣ) : R) ^ (N + 1) * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 *
          Ring.inverse (qfac s (N - j))) * hinv j (by omega)
    rw [mul_sum, sum_congr rfl e, sum_add_distrib, e1, e2,
      ih fun i h1 h2 => h i h1 (by omega), pow_succ (1 - ((s ^ 2 : Rˣ) : R)) N]
    linear_combination -(1 - ((s ^ 2 : Rˣ) : R)) ^ N * hone

/-- The value `(-1) ^ j [n] tr e` at the hook with leg `j` of `n` cells. -/
def hookWeight (n j : ℕ) : R :=
  ((s⁻¹ ^ (n - 1) : Rˣ) : R) * binomTerm s (n - 1) j

variable {n : ℕ} {ε : R}

/-- The quantum integers up to `n - 1` are units. -/
theorem IsRootParam.isUnit_qnum_le (hp : IsRootParam s n ε) :
    ∀ i, 0 < i → i ≤ n - 1 → IsUnit (qnum (s ^ 2) (i : ℤ)) :=
  fun i h1 h2 => hp.isUnit_qnum i h1 (by omega)

/-- **The sum of the weights of the hooks.** -/
theorem IsRootParam.sum_hookWeight (hp : IsRootParam s n ε) :
    ∑ j ∈ range n, hookWeight s n j = (-skeinZ s) ^ (n - 1) := by
  have h := sum_binomTerm s (n - 1) hp.isUnit_qnum_le
  rw [Nat.sub_add_cancel (le_trans one_le_two hp.two_le)] at h
  simp only [hookWeight, ← mul_sum, h, skeinZ, Units.val_pow_eq_pow_val, ← mul_pow]
  congr 1
  have h1 := s.inv_mul
  linear_combination -(s : R) * h1

/-- `[n]` is a unit multiple of the quantum integer. -/
theorem bundleNum_dvd_iff (x : R) : bundleNum s n ∣ x ↔ qnum (s ^ 2) (n : ℤ) ∣ x :=
  (s⁻¹ ^ (n - 1)).isUnit.mul_left_dvd

/-- The defect of the product `[n - 1 - j]! [j]!` is divisible by the quantum integer `[n]`. -/
theorem qnum_dvd_qfac_sub (j : ℕ) (hj : j < n) :
    qnum (s ^ 2) (n : ℤ) ∣ (-1) ^ j * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 * qfac s (n - 1) -
      qfac s (n - 1 - j) * qfac s j := by
  induction j with
  | zero => simp [qfac]
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have hsum : qnum (s ^ 2) ((j + 1 : ℕ) : ℤ) + ((s ^ 2 : Rˣ) : R) ^ (j + 1) *
        qnum (s ^ 2) ((n - 1 - j : ℕ) : ℤ) = qnum (s ^ 2) (n : ℤ) := by
      rw [← zp_natCast, ← qnum_add, ← Nat.cast_add, show j + 1 + (n - 1 - j) = n by omega]
    refine ⟨-((s ^ 2 : Rˣ) : R) ^ (j + 1) * c - qfac s (n - 1 - (j + 1)) * qfac s j, ?_⟩
    rw [show n - 1 - j = n - 1 - (j + 1) + 1 by omega] at hc hsum
    rw [qfac_succ] at hc ⊢
    have hexp : ((s ^ 2 : Rˣ) : R) ^ (j + 1 + 1).choose 2 =
        ((s ^ 2 : Rˣ) : R) ^ (j + 1) * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 := by
      rw [← pow_add, Nat.choose_succ_succ' (j + 1) 1, Nat.choose_one_right]
    rw [hexp, pow_succ (-1 : R)]
    linear_combination -((s ^ 2 : Rˣ) : R) ^ (j + 1) * hc -
      qfac s (n - 1 - (j + 1)) * qfac s j * hsum

/-- **The weights of the hooks agree modulo `[n]`.** -/
theorem IsRootParam.dvd_hookWeight_sub (hp : IsRootParam s n ε) {j : ℕ} (hj : j < n) :
    bundleNum s n ∣ hookWeight s n j - hookWeight s n 0 := by
  rw [bundleNum_dvd_iff]
  obtain ⟨c, hc⟩ := qnum_dvd_qfac_sub s j hj
  have u := fun k (hk : k ≤ n - 1) =>
    Ring.mul_inverse_cancel _ (isUnit_qfac s (k := k) hk hp.isUnit_qnum_le)
  refine ⟨((s⁻¹ ^ (n - 1) : Rˣ) : R) * c * Ring.inverse (qfac s (n - 1 - j)) *
    Ring.inverse (qfac s j) * Ring.inverse (qfac s (n - 1)), ?_⟩
  have h0 : hookWeight s n 0 =
      ((s⁻¹ ^ (n - 1) : Rˣ) : R) * Ring.inverse (qfac s (n - 1)) := by
    simp [hookWeight, binomTerm, qfac]
  rw [h0, hookWeight, binomTerm]
  linear_combination
    ((s⁻¹ ^ (n - 1) : Rˣ) : R) * Ring.inverse (qfac s (n - 1 - j)) *
      Ring.inverse (qfac s j) * Ring.inverse (qfac s (n - 1)) * hc -
    ((s⁻¹ ^ (n - 1) : Rˣ) : R) * (-1) ^ j * ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 *
      Ring.inverse (qfac s (n - 1 - j)) * Ring.inverse (qfac s j) * u (n - 1) le_rfl +
    ((s⁻¹ ^ (n - 1) : Rˣ) : R) * Ring.inverse (qfac s (n - 1)) * qfac s j *
      Ring.inverse (qfac s j) * u (n - 1 - j) (by omega) +
    ((s⁻¹ ^ (n - 1) : Rˣ) : R) * Ring.inverse (qfac s (n - 1)) * u j (by omega)

/-- **The scalar of a hook.** A diagram of `n` cells whose corner hook has all of them has, for
its leg `j`, the scalar `(-1) ^ j [n] / w_j`. -/
theorem IsRootParam.hookWeight_mul_hookScalar (hp : IsRootParam s n ε) {ν : YoungDiagram}
    (hν : ν.card = n) (hook : ν.hookLength (0, 0) = n) :
    hookWeight s n (ν.colLen 0 - 1) * hookScalar s ν =
      (-1) ^ (ν.colLen 0 - 1) * bundleNum s n := by
  have h2 := hp.two_le
  obtain ⟨j, hj⟩ : ∃ j, ν.colLen 0 = j + 1 := ⟨ν.colLen 0 - 1, by
    rcases Nat.eq_zero_or_pos (ν.colLen 0) with h0 | h0
    · have h3 := YoungDiagram.sum_rowLen h0.le
      rw [sum_range_zero] at h3
      omega
    · omega⟩
  obtain ⟨r, hr⟩ : ∃ r, ν.rowLen 0 = r + 1 := ⟨ν.rowLen 0 - 1, by
    have h3 : (0, 0) ∈ ν := mem_iff_lt_colLen.2 (by omega)
    rw [mem_iff_lt_rowLen] at h3
    omega⟩
  have hn : n = r + j + 1 := by
    simp only [YoungDiagram.hookLength, hr, hj] at hook
    omega
  have hrow : ∀ i, i < j → ν.rowLen (i + 1) = 1 := fun i hi => by
    rw [rowLen_of_hook hν hook hj, if_neg (Nat.succ_ne_zero i), if_pos (by omega)]
  have hrow1 : ν.rowLen 1 ≤ 1 := by
    rcases Nat.eq_zero_or_pos j with h3 | h3
    · exact le_of_eq_of_le (rowLen_eq_zero_of_colLen_le (by omega : ν.colLen 0 ≤ 1) le_rfl)
        zero_le_one
    · exact (hrow 0 h3).le
  have hcol : ∀ c, c < r → ν.colLen (c + 1) = 1 := fun c hc => by
    have h3 : (0, c + 1) ∈ ν := mem_iff_lt_rowLen.2 (by omega)
    rw [mem_iff_lt_colLen] at h3
    have h4 : ¬ (1, c + 1) ∈ ν := fun h5 => by
      rw [mem_iff_lt_rowLen] at h5
      omega
    rw [mem_iff_lt_colLen] at h4
    omega
  have hN : ν.colLen 0 ≤ j + 1 := hj.le
  have hprod : ∏ c ∈ ν.cells, qnum (s ^ 2) (ν.hookLength c : ℤ) =
      qnum (s ^ 2) (n : ℤ) * (qfac s r * qfac s j) := by
    rw [ν.prod_cells_eq_prod_rows hN fun c => qnum (s ^ 2) (ν.hookLength c : ℤ), prod_range_succ',
      hr, prod_range_succ', hook, qfac, qfac, ← prod_range_reflect _ r, ← prod_range_reflect _ j]
    rw [show ∀ x y z : R, x * (y * z) = z * (y * x) from fun x y z => by ring]
    refine congrArg _ (congrArg₂ _ (prod_congr rfl fun c hc => congrArg _ ?_)
      (prod_congr rfl fun i hi => ?_))
    · rw [mem_range] at hc
      simp only [YoungDiagram.hookLength, hr, hcol (r - 1 - c) (by omega)]
      omega
    · rw [mem_range] at hi
      rw [hrow (j - 1 - i) (by omega), prod_range_one]
      refine congrArg _ ?_
      simp only [YoungDiagram.hookLength, hrow (j - 1 - i) (by omega), hj]
      omega
  have hsum : ∑ c ∈ ν.cells, c.1 = (j + 1).choose 2 := by
    rw [ν.sum_cells_eq_sum_rows hN fun c => c.1, sum_range_succ', Nat.choose_two_right,
      ← sum_range_id, sum_range_succ' (fun i => i)]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (by simp)
    rw [mem_range] at hi
    simp [hrow i hi]
  have ur := Ring.mul_inverse_cancel _
    (isUnit_qfac s (k := r) (N := n - 1) (by omega) hp.isUnit_qnum_le)
  have uj := Ring.mul_inverse_cancel _
    (isUnit_qfac s (k := j) (N := n - 1) (by omega) hp.isUnit_qnum_le)
  have ut : ((s ^ 2 : Rˣ) : R) ^ (j + 1).choose 2 *
      (((s ^ 2)⁻¹ : Rˣ) : R) ^ (j + 1).choose 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hj, Nat.add_sub_cancel, hookWeight, binomTerm, hookScalar, hprod, hsum, bundleNum,
    show n - 1 - j = r by omega]
  linear_combination
    ((-1) ^ j * ((s⁻¹ ^ (n - 1) : Rˣ) : R) * qnum (s ^ 2) (n : ℤ) *
      (qfac s r * Ring.inverse (qfac s r)) * (qfac s j * Ring.inverse (qfac s j))) * ut +
    ((-1) ^ j * ((s⁻¹ ^ (n - 1) : Rˣ) : R) * qnum (s ^ 2) (n : ℤ) *
      (qfac s j * Ring.inverse (qfac s j))) * ur +
    ((-1) ^ j * ((s⁻¹ ^ (n - 1) : Rˣ) : R) * qnum (s ^ 2) (n : ℤ)) * uj

end Weights

end LMOV.Congruence
