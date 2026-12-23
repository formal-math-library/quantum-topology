/-
The strands of a Khovanov–Lauda–Rouquier algebra as operators, counted from one of them on.
-/
import Canon.Lemmas.FloerLinks.Webster.CapCoherenceOps
import Canon.Lemmas.KLR.Spanning
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The strands from a place on as operators

A Khovanov–Lauda–Rouquier algebra acts on a space. Its strands, counted from the place `q` on, give
operators that satisfy the relations of dots and crossings on the vectors with given labels.

## Main definitions

* `FurtherNotions.Webster.dots`: the polynomials in the dots.
* `FurtherNotions.Webster.rowOps`: the operators.

## Main results

* `FurtherNotions.Webster.isKLR_rowOps`: the relations.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster

variable {I k N : Type*} [CommRing k] [AddCommGroup N] [Module k N]
  (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I)

/-- Dots commute. -/
theorem dotAt_comm (a b : ℕ) : dotAt Q ν a * dotAt Q ν b = dotAt Q ν b * dotAt Q ν a := by
  unfold dotAt
  split_ifs
  · exact dotSum_comm Q _ _
  all_goals simp

open scoped IsMulCommutative in
/-- The polynomials in the dots of the strands from the place `q` on. -/
noncomputable def dots (q : ℕ) : MvPolynomial ℕ k →ₐ[k] KLRAlgebra Q ν :=
  haveI := Algebra.isMulCommutative_adjoin k (s := Set.range (dotAt Q ν))
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact dotAt_comm Q ν a b)
  (Algebra.adjoin k (Set.range (dotAt Q ν))).val.comp
    (MvPolynomial.aeval fun b => ⟨dotAt Q ν (q + b), Algebra.subset_adjoin ⟨_, rfl⟩⟩)

/-- The value of a variable. -/
@[simp]
theorem dots_X (q b : ℕ) : dots Q ν q (MvPolynomial.X b) = dotAt Q ν (q + b) := by
  simp [dots]

variable {Q ν}

/-- Dots commute with the vertical strands. -/
theorem dotAt_mul_idem_comm (a : ℕ) (s : Seq ν) :
    dotAt Q ν a * idem Q s = idem Q s * dotAt Q ν a := by
  unfold dotAt
  split_ifs
  · exact dotSum_mul_idem_comm Q _ s
  · rw [zero_mul, mul_zero]

/-- The sequence `i` has the labels `L` from the place `q` on. -/
def Reads (q : ℕ) (L : ℕ → I) (i : Seq ν) : Prop :=
  ∀ b (h : q + b < Multiset.card ν), i ⟨q + b, h⟩ = L b

variable (ρ : KLRAlgebra Q ν →ₐ[k] Module.End k N) (q : ℕ)

/-- The strands from the place `q` on, as operators. -/
noncomputable def rowOps : StrandOps I k N where
  state L := ⨅ (i : Seq ν) (_ : ¬Reads q L i), LinearMap.ker (ρ (idem Q i))
  ev := ρ.comp (dots Q ν q)
  T a := ρ (tau Q ν (q + a))

variable {ρ q}

/-- The vectors with given labels. -/
theorem mem_state {L : ℕ → I} {v : N} :
    v ∈ (rowOps ρ q).state L ↔ ∀ i : Seq ν, ¬Reads q L i → ρ (idem Q i) v = 0 := by
  simp [rowOps, Submodule.mem_iInf]

/-- Diagrams that agree on the sequences with these labels agree on such vectors. -/
theorem act_congr {L : ℕ → I} {v : N} (hv : v ∈ (rowOps ρ q).state L) {x y : KLRAlgebra Q ν}
    (h : ∀ i : Seq ν, Reads q L i → x * idem Q i = y * idem Q i) : ρ x v = ρ y v := by
  have key : ∀ z : KLRAlgebra Q ν, ρ z v = ∑ i : Seq ν, ρ (z * idem Q i) v := fun z => by
    rw [← LinearMap.sum_apply, ← map_sum, ← Finset.mul_sum, sum_idem, mul_one]
  rw [key, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : Reads q L i
  · rw [h i hi]
  · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, mem_state.1 hv i hi,
      map_zero, map_zero]

/-- Dots commute with the vertical strands. -/
theorem commute_idem_dots (i : Seq ν) (f : MvPolynomial ℕ k) :
    Commute (idem Q i) (dots Q ν q f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | add f g hf hg => rw [map_add]; exact hf.add_right hg
  | mul_X f b hf =>
    rw [map_mul, dots_X]
    refine hf.mul_right ?_
    unfold dotAt
    split_ifs
    · exact (dotSum_mul_idem_comm Q _ i).symm
    · exact Commute.zero_right _

/-- A crossing commutes with the dots of the other strands. -/
theorem commute_tau_dotAt {a b : ℕ} (h1 : b ≠ a) (h2 : b ≠ a + 1) :
    Commute (tau Q ν a) (dotAt Q ν b) := by
  unfold tau dotAt
  split_ifs
  · exact crossSum_mul_dotSum_far Q (fun h => h1 (congrArg Fin.val h))
      fun h => h2 (congrArg Fin.val h)
  all_goals simp

/-- The labels after two neighbours are exchanged. -/
theorem Reads.swap {L : ℕ → I} {a : ℕ} (ha : q + a < Multiset.card ν - 1) {i : Seq ν}
    (h : Reads q L i) : Reads q (L ∘ Equiv.swap a (a + 1)) (i.swap ⟨q + a, ha⟩) := by
  intro b hb
  rw [Function.comp_apply]
  rcases eq_or_ne b a with rfl | h1
  · rw [Equiv.swap_apply_left, ← h (b + 1) (by omega)]
    exact Seq.swap_apply_lo ⟨q + b, ha⟩ i
  rcases eq_or_ne b (a + 1) with rfl | h2
  · rw [Equiv.swap_apply_right, ← h a (by omega)]
    exact Seq.swap_apply_hi ⟨q + a, ha⟩ i
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ← h b hb]
    refine Seq.swap_apply_of_ne i (fun e => h1 ?_) fun e => h2 ?_ <;>
    · have := congrArg Fin.val e
      simp only [lo, hi] at this
      omega

/-- **The strands from a place on satisfy the relations of dots and crossings.** -/
theorem isKLR_rowOps {n : ℕ} (hn : q + n < Multiset.card ν) : (rowOps ρ q).IsKLR Q 0 n := by
  have hlab : ∀ {L : ℕ → I} {i : Seq ν} (_ : Reads q L i) {a : ℕ} (ha : a < n),
      i (lo ⟨q + a, by omega⟩) = L a ∧ i (hi ⟨q + a, by omega⟩) = L (a + 1) :=
    fun hi a ha => ⟨hi a (by omega), hi (a + 1) (by omega)⟩
  have hT : ∀ {a : ℕ} (ha : a < n), (rowOps ρ q).T a = ρ (crossSum Q ⟨q + a, by omega⟩) :=
    fun {a} ha => congrArg ρ (tau_of_lt Q (by omega))
  have hX : ∀ {a : ℕ} (ha : a ≤ n), (rowOps ρ q).ev (MvPolynomial.X a) =
      ρ (dotSum Q ⟨q + a, by omega⟩) := fun {a} ha => by
    show ρ (dots Q ν q _) = _
    rw [dots_X, dotAt_of_lt Q (by omega)]
  refine
    { ev_mem := fun f L v hv => mem_state.2 fun i hi => ?_
      T_mem := fun a _ ha L v hv => mem_state.2 fun i hi => ?_
      T_comm := fun a b _ hab _ => ?_
      T_dot := fun a b _ _ h1 h2 => ?_
      dot_T_eq := fun a _ ha L hL v hv => ?_
      dot_T_ne := fun a _ ha L hL v hv => ?_
      T_sq_eq := fun a _ ha L hL v hv => ?_
      T_sq_ne := fun a _ ha L hL v hv => ?_
      braid := fun a _ ha L hL v hv => ?_
      braid_corr := fun a _ ha L h1 h2 v hv => ?_ }
  · show ρ _ (ρ (dots Q ν q f) v) = 0
    rw [← Module.End.mul_apply, ← map_mul, (commute_idem_dots i f).eq, map_mul,
      Module.End.mul_apply, mem_state.1 hv i hi, map_zero]
  · rw [hT ha, ← Module.End.mul_apply, ← map_mul, idem_mul_crossSum_comm, map_mul,
      Module.End.mul_apply, mem_state.1 hv _ fun h => hi ?_, map_zero]
    have h3 := h.swap (a := a) (by omega)
    rwa [Seq.swap_swap] at h3
  · exact Commute.map (tau_comm_far Q (by omega)) ρ
  · show Commute (ρ _) (ρ (dots Q ν q _))
    rw [dots_X]
    exact Commute.map (commute_tau_dotAt (by omega) (by omega)) ρ
  · have h1 : ∀ i : Seq ν, Reads q L i → i (lo ⟨q + a, by omega⟩) = i (hi ⟨q + a, by omega⟩) :=
      fun i hi => by rw [(hlab hi ha).1, (hlab hi ha).2, hL]
    have h2 := act_congr hv (x := dotSum Q ⟨q + a, by omega⟩ * crossSum Q ⟨q + a, by omega⟩)
      (y := crossSum Q ⟨q + a, by omega⟩ * dotSum Q ⟨q + (a + 1), by omega⟩ + 1) fun i hi => by
        rw [add_mul, one_mul]
        exact (crossSum_mul_dotSum_hi_of_eq Q (h1 i hi)).symm
    have h3 := act_congr hv (x := crossSum Q ⟨q + a, by omega⟩ * dotSum Q ⟨q + a, by omega⟩)
      (y := dotSum Q ⟨q + (a + 1), by omega⟩ * crossSum Q ⟨q + a, by omega⟩ + 1) fun i hi => by
        rw [add_mul, one_mul]
        exact crossSum_mul_dotSum_lo_of_eq Q (h1 i hi)
    simp only [map_mul, map_add, map_one, Module.End.mul_apply, LinearMap.add_apply,
      Module.End.one_apply] at h2 h3
    rw [hT ha, hX (by omega), hX (by omega), h2, h3, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  · have h1 : ∀ i : Seq ν, Reads q L i → i (lo ⟨q + a, by omega⟩) ≠ i (hi ⟨q + a, by omega⟩) :=
      fun i hi => by rwa [(hlab hi ha).1, (hlab hi ha).2]
    have h2 := act_congr hv (x := dotSum Q ⟨q + a, by omega⟩ * crossSum Q ⟨q + a, by omega⟩)
      (y := crossSum Q ⟨q + a, by omega⟩ * dotSum Q ⟨q + (a + 1), by omega⟩) fun i hi =>
        (crossSum_mul_dotSum_hi_of_ne Q (h1 i hi)).symm
    have h3 := act_congr hv (x := dotSum Q ⟨q + (a + 1), by omega⟩ * crossSum Q ⟨q + a, by omega⟩)
      (y := crossSum Q ⟨q + a, by omega⟩ * dotSum Q ⟨q + a, by omega⟩) fun i hi =>
        (crossSum_mul_dotSum_lo_of_ne Q (h1 i hi)).symm
    simp only [map_mul, Module.End.mul_apply] at h2 h3
    rw [hT ha, hX (by omega), hX (by omega), h2, h3]
    exact ⟨rfl, rfl⟩
  · have h2 := act_congr hv (x := crossSum Q ⟨q + a, by omega⟩ * crossSum Q ⟨q + a, by omega⟩)
      (y := 0) fun i hi => by
        rw [zero_mul]
        exact crossSum_sq_mul_idem_of_eq Q (by rw [(hlab hi ha).1, (hlab hi ha).2, hL])
    simpa only [map_mul, Module.End.mul_apply, map_zero, LinearMap.zero_apply, hT ha] using h2
  · have h2 := act_congr hv (x := crossSum Q ⟨q + a, by omega⟩ * crossSum Q ⟨q + a, by omega⟩)
      (y := dots Q ν q (evalTwo (Q (L a) (L (a + 1))) 1 (MvPolynomial.X a)
        (MvPolynomial.X (a + 1)))) fun i hi => by
        have h1 : i (lo ⟨q + a, by omega⟩) ≠ i (KLRAlgebra.hi ⟨q + a, by omega⟩) := by
          rwa [(hlab hi ha).1, (hlab hi ha).2]
        rw [crossSum_sq_mul_idem_of_ne Q h1, (hlab hi ha).1, (hlab hi ha).2, evalTwo_eq_mul,
          ← (commute_idem_dots i _).eq, map_evalTwo, map_one, dots_X, dots_X,
          dotAt_of_lt Q (by omega), dotAt_of_lt Q (by omega)]
        rfl
    simp only [map_mul, Module.End.mul_apply] at h2
    rw [hT ha]
    exact h2
  · have h1 : ∀ {i : Seq ν} (_ : Reads q L i), i (hi ⟨q + (a + 1), by omega⟩) = L (a + 2) :=
      fun hi => hi (a + 2) (by omega)
    have h2 := act_congr hv
      (x := crossSum Q ⟨q + a, by omega⟩ * crossSum Q ⟨q + (a + 1), by omega⟩ *
        crossSum Q ⟨q + a, by omega⟩)
      (y := crossSum Q ⟨q + (a + 1), by omega⟩ * crossSum Q ⟨q + a, by omega⟩ *
        crossSum Q ⟨q + (a + 1), by omega⟩) fun i hi => crossSum_braid Q i rfl fun h => hL (by
          rwa [(hlab hi (show a < n by omega)).1, (hlab hi (show a < n by omega)).2, h1 hi] at h)
    simpa only [map_mul, Module.End.mul_apply, hT ha, hT (show a < n by omega)] using h2
  · have h4 : ∀ {i : Seq ν} (_ : Reads q L i), i (hi ⟨q + (a + 1), by omega⟩) = L (a + 2) :=
      fun hi => hi (a + 2) (by omega)
    have h5 := act_congr hv
      (x := crossSum Q ⟨q + a, by omega⟩ * crossSum Q ⟨q + (a + 1), by omega⟩ *
        crossSum Q ⟨q + a, by omega⟩)
      (y := crossSum Q ⟨q + (a + 1), by omega⟩ * crossSum Q ⟨q + a, by omega⟩ *
        crossSum Q ⟨q + (a + 1), by omega⟩ + dots Q ν q (divDiff (Q (L a) (L (a + 1))) 1
          (MvPolynomial.X a) (MvPolynomial.X (a + 1)) (MvPolynomial.X (a + 2)))) fun i hi => by
        have h6 := hlab hi (show a < n by omega)
        rw [crossSum_braid_of_eq Q (i := i) rfl (by rw [h6.1, h4 hi, h1]) (by rwa [h6.1, h6.2]),
          h6.1, h6.2, add_mul, divDiff_eq_mul, ← (commute_idem_dots i _).eq, map_divDiff, map_one,
          dots_X, dots_X, dots_X, dotAt_of_lt Q (by omega), dotAt_of_lt Q (by omega),
          dotAt_of_lt Q (by omega)]
        rfl
    simp only [map_mul, map_add, Module.End.mul_apply, LinearMap.add_apply] at h5
    rw [hT ha, hT (show a < n by omega)]
    exact h5

end FurtherNotions.Webster
