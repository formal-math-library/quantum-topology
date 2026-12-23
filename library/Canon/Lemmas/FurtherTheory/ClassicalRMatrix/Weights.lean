/-
The invariant form on the weights of the vector representation of a classical series.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Lemmas.Hopf.FRT.ClassicalBridge
import Canon.Lemmas.Hopf.FRT.VectorRep.Roots
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The weights of the vector representation in the invariant form

A weight `w` of the vector representation, times `n` and with the sum of all `ε l` subtracted in
type `A`, times `2` in the other series, is in the span of the simple roots. This computes the
integer `D (μ, ν)` of two such weights, with `D` the determinant of the Cartan matrix, and shows
`D ≠ 0`.

* `FurtherTheory.ClassicalRMatrix.coordinate`: the coordinates of a weight in the fundamental
  weights.
* `FurtherTheory.ClassicalRMatrix.rootFactor_mul_scaledWeightForm`,
  `FurtherTheory.ClassicalRMatrix.mul_scaledWeightForm_A`: the values of the form.
-/

open Matrix Finset

namespace FurtherTheory.ClassicalRMatrix

open ClassicalSeries (A B C D)

variable (S : ClassicalSeries) (n : ℕ)

/-- The coordinates in the fundamental weights of the weight of a vector of the vector
representation: its pairings with the simple roots divided by the symmetrizers. -/
def coordinate (a : Fin (S.dim n)) (i : Fin (S.rank n)) : ℤ :=
  S.rootWeightPairing n i a / ((S.cartanDatum n).d i : ℤ)

/-- The factor that carries a weight into the root lattice: `n` in type `A`, `2` otherwise. -/
def rootFactor : ℤ :=
  if S = A then (n : ℤ) else 2

/-- The weight times `rootFactor`, with the sum of all `ε l` subtracted in type `A`. -/
def rootTarget (a : Fin (S.dim n)) (l : Fin n) : ℤ :=
  rootFactor S n * S.vectorWeight n a l - if S = A then 1 else 0

variable {S n}

/-- Along the chain the simple root is `ε i - ε (i + 1)`. -/
theorem simpleRoot_chain {i : ℕ} (hi : i + 1 < n) (hr : i < S.rank n) :
    S.simpleRoot n ⟨i, hr⟩ =
      Pi.single ⟨i, by omega⟩ 1 - Pi.single ⟨i + 1, hi⟩ 1 := by
  funext l
  simp [ClassicalSeries.simpleRoot, hi, Pi.single_apply, Fin.ext_iff]

/-- Type `A` has all its roots along the chain. -/
theorem lt_of_rankIndex_A (i : Fin (A.rank n)) : (i : ℕ) + 1 < n :=
  Nat.add_lt_of_lt_sub i.isLt

/-- The rank is `n - 1` or `n`. -/
theorem rank_ge : n - 1 ≤ S.rank n := by
  rcases eq_or_ne S A with rfl | hS
  · exact le_rfl
  · rw [ClassicalSeries.rank_eq hS]; omega

/-- Differences of two `ε`s are in the span of the simple roots. -/
theorem sub_single_mem (a b : Fin n) :
    (Pi.single a 1 - Pi.single b 1 : Fin n → ℤ) ∈
      Submodule.span ℤ (Set.range (S.simpleRoot n)) := by
  suffices h : ∀ (m : ℕ) (hm : m < n) (h0 : 0 < n),
      (Pi.single ⟨0, h0⟩ 1 - Pi.single ⟨m, hm⟩ 1 : Fin n → ℤ) ∈
        Submodule.span ℤ (Set.range (S.simpleRoot n)) by
    have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    simpa using sub_mem (h b b.isLt h0) (h a a.isLt h0)
  intro m
  induction m with
  | zero => intro hm h0; simp
  | succ m ih =>
    intro hm h0
    have hr : m < S.rank n := lt_of_lt_of_le (by omega) rank_ge
    have h := Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := S.simpleRoot n) ⟨m, hr⟩)
    rw [simpleRoot_chain hm hr] at h
    have := add_mem (ih (by omega) h0) h
    rwa [sub_add_sub_cancel] at this

/-- Outside type `A` twice every `ε` is in the span of the simple roots. -/
theorem two_single_mem (hS : S ≠ A) (hn : S.minParam ≤ n) (a : Fin n) :
    (2 : ℤ) • (Pi.single a 1 : Fin n → ℤ) ∈
      Submodule.span ℤ (Set.range (S.simpleRoot n)) := by
  have h0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  set z : Fin n := ⟨n - 1, by omega⟩ with hz
  suffices h : (2 : ℤ) • (Pi.single z 1 : Fin n → ℤ) ∈
      Submodule.span ℤ (Set.range (S.simpleRoot n)) by
    have := add_mem (Submodule.smul_mem _ (2 : ℤ) (sub_single_mem (S := S) a z)) h
    rwa [← smul_add, sub_add_cancel] at this
  have hr : n - 1 < S.rank n := by rw [ClassicalSeries.rank_eq hS]; omega
  have hlast := Submodule.subset_span (R := ℤ)
    (Set.mem_range_self (f := S.simpleRoot n) ⟨n - 1, hr⟩)
  rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
  · suffices e : (Pi.single z 1 : Fin n → ℤ) = B.simpleRoot n ⟨n - 1, hr⟩ from
      e ▸ Submodule.smul_mem _ (2 : ℤ) hlast
    funext l
    have := l.isLt
    simp only [ClassicalSeries.simpleRoot, hz, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · suffices e : (2 : ℤ) • (Pi.single z 1 : Fin n → ℤ) = C.simpleRoot n ⟨n - 1, hr⟩ from
      e ▸ hlast
    funext l
    have := l.isLt
    simp only [ClassicalSeries.simpleRoot, hz, Pi.smul_apply, Pi.single_apply, Fin.ext_iff,
      smul_eq_mul]
    split_ifs <;> omega
  · simp only [ClassicalSeries.minParam] at hn
    set y : Fin n := ⟨n - 2, by omega⟩ with hy
    suffices e : (2 : ℤ) • (Pi.single z 1 : Fin n → ℤ) =
        D.simpleRoot n ⟨n - 1, hr⟩ - (Pi.single y 1 - Pi.single z 1) from
      e ▸ sub_mem hlast (sub_single_mem (S := D) y z)
    funext l
    have := l.isLt
    simp only [ClassicalSeries.simpleRoot, hy, hz, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
      Fin.ext_iff, smul_eq_mul]
    split_ifs <;> omega

/-- The carried weight is a combination of the simple roots. -/
theorem exists_rootCoeff (hn : S.minParam ≤ n) (a : Fin (S.dim n)) :
    ∃ u : Fin (S.rank n) → ℤ, ∀ l, ∑ i, u i * S.simpleRoot n i l = rootTarget S n a l := by
  suffices h : rootTarget S n a ∈ Submodule.span ℤ (Set.range (S.simpleRoot n)) by
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
    exact ⟨u, fun l => by rw [← hu]; simp⟩
  rcases eq_or_ne S A with rfl | hS
  · have e : rootTarget A n a =
        ∑ l : Fin n, (Pi.single (⟨a.rev, a.rev.isLt⟩ : Fin n) 1 - Pi.single l 1 : Fin n → ℤ) := by
      funext m
      simp [rootTarget, rootFactor, ClassicalSeries.vectorWeight, Finset.sum_apply,
        Pi.single_apply, Finset.sum_sub_distrib, Fin.ext_iff]
      simp [← Fin.ext_iff, Finset.filter_eq]
    rw [e]
    exact sum_mem fun l _ => sub_single_mem _ _
  · have e : rootTarget S n a =
        ∑ l : Fin n, S.vectorWeight n a l • ((2 : ℤ) • (Pi.single l 1 : Fin n → ℤ)) := by
      funext m
      simp [rootTarget, rootFactor, hS, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [e]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (two_single_mem hS hn l)

/-- The form of the Cartan datum is the scaled dot product of the simple roots, in every
series. -/
theorem form_eq (hn : S.minParam ≤ n) (i j : Fin (S.rank n)) :
    ((S.cartanDatum n).d i : ℤ) * (S.cartanDatum n).cartan i j =
      (S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ S.simpleRoot n j) := by
  rcases eq_or_ne S A with rfl | hS
  · have hi := lt_of_rankIndex_A i
    have hj := lt_of_rankIndex_A j
    rw [ClassicalSeries.simpleRoot_dotProduct_of_lt hi, ClassicalSeries.simpleRoot_of_lt hj,
      ClassicalSeries.simpleRoot_of_lt hj]
    simp only [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
      ClassicalSeries.cartanMatrix, CartanMatrix.A, Matrix.of_apply, ClassicalSeries.scale,
      Fin.ext_iff]
    push_cast
    split_ifs <;> omega
  · exact ClassicalSeries.form_eq hS hn i j

/-- The symmetrizer divides the pairing with a weight of the vector representation. -/
theorem dvd_rootWeightPairing (hn : S.minParam ≤ n) (i : Fin (S.rank n)) (a : Fin (S.dim n)) :
    ((S.cartanDatum n).d i : ℤ) ∣ S.rootWeightPairing n i a := by
  rcases eq_or_ne S A with rfl | hS
  · exact one_dvd _
  have hil := ClassicalSeries.lt_of_rankIndex hS i
  rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
    · refine Dvd.dvd.mul_right ?_ _
      simp only [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        if_neg (show ¬ (i : ℕ) + 1 = n by omega)]
      rfl
    · simp [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        show (i : ℕ) + 1 = n from hi]
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
    · simp [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        show ¬ (i : ℕ) + 1 = n by omega]
    · simp only [ClassicalSeries.cartanDatum, ClassicalSeries.symmetrizer,
        show (i : ℕ) + 1 = n from hi, if_true, ClassicalSeries.rootWeightPairing,
        ClassicalSeries.simpleRoot_dotProduct_last (Or.inr rfl) hi]
      simp [ClassicalSeries.scale]
  · exact one_dvd _

/-- The symmetrizer times the coordinate is the pairing. -/
theorem d_mul_coordinate (hn : S.minParam ≤ n) (i : Fin (S.rank n)) (a : Fin (S.dim n)) :
    ((S.cartanDatum n).d i : ℤ) * coordinate S n a i = S.rootWeightPairing n i a :=
  Int.mul_ediv_cancel' (dvd_rootWeightPairing hn i a)

/-- A root of type `A` has coordinates of sum zero. -/
theorem sum_simpleRoot_A (i : Fin (A.rank n)) : ∑ l, A.simpleRoot n i l = 0 := by
  simp [simpleRoot_chain (lt_of_rankIndex_A i) i.isLt, Finset.sum_sub_distrib]

/-- The Cartan matrix carries the coefficients of a carried weight to its coordinates. -/
theorem cartan_mulVec_rootCoeff (hn : S.minParam ≤ n) (a : Fin (S.dim n))
    {u : Fin (S.rank n) → ℤ} (hu : ∀ l, ∑ i, u i * S.simpleRoot n i l = rootTarget S n a l) :
    (S.cartanDatum n).cartan *ᵥ u = rootFactor S n • coordinate S n a := by
  funext i
  have hd : ((S.cartanDatum n).d i : ℤ) ≠ 0 := by exact_mod_cast ((S.cartanDatum n).d_pos i).ne'
  refine mul_left_cancel₀ hd ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (rootFactor S n), d_mul_coordinate hn]
  have e : ((S.cartanDatum n).d i : ℤ) * ((S.cartanDatum n).cartan *ᵥ u) i =
      (S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ rootTarget S n a) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← hu, ← mul_assoc, form_eq hn]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, ClassicalSeries.rootWeightPairing]
  have e' : S.simpleRoot n i ⬝ᵥ rootTarget S n a =
      rootFactor S n * (S.simpleRoot n i ⬝ᵥ S.vectorWeight n a) := by
    simp only [dotProduct, rootTarget, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [sub_eq_self.2]
    · exact Finset.sum_congr rfl fun l _ => by ring
    · rcases eq_or_ne S A with rfl | hS
      · simp [sum_simpleRoot_A]
      · simp [hS]
  rw [e']
  ring

/-- The form of two weights, times `rootFactor`. -/
theorem rootFactor_mul_scaledWeightForm (hn : S.minParam ≤ n)
    (a b : Fin (S.dim n)) :
    rootFactor S n * (S.cartanDatum n).scaledWeightForm (coordinate S n a) (coordinate S n b) =
      (S.cartanDatum n).index *
        ((S.scale : ℤ) * (S.vectorWeight n a ⬝ᵥ rootTarget S n b)) := by
  obtain ⟨u, hu⟩ := exists_rootCoeff hn b
  rw [← QuantumGroup.CartanDatum.scaledWeightForm_smul_right,
    ← cartan_mulVec_rootCoeff hn b hu, QuantumGroup.CartanDatum.scaledWeightForm,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    QuantumGroup.CartanDatum.index]
  congr 1
  have e : coordinate S n a ⬝ᵥ (Matrix.diagonal (fun i => ((S.cartanDatum n).d i : ℤ)) *ᵥ u) =
      ∑ i, S.rootWeightPairing n i a * u i := by
    simp only [dotProduct, Matrix.mulVec_diagonal, ← d_mul_coordinate hn]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  simp only [ClassicalSeries.rootWeightPairing, dotProduct, ← hu, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

/-- The product of two weights outside type `A`. -/
theorem vectorWeight_dot (hS : S ≠ A) (a b : Fin (S.dim n)) :
    S.vectorWeight n a ⬝ᵥ S.vectorWeight n b =
      (if a = b then 1 else 0) - if a = b.rev then 1 else 0 := by
  have hN := ClassicalSeries.dim_eq hS n
  have ha := a.isLt
  have hb := b.isLt
  have key : ∀ (x : ℕ) (f : Fin n → ℤ),
      ∑ l : Fin n, (if (l : ℕ) = x then 1 else 0) * f l =
        if h : x < n then f ⟨x, h⟩ else 0 := by
    intro x f
    by_cases h : x < n
    · rw [dif_pos h, Finset.sum_eq_single ⟨x, h⟩ (fun l _ hl => by
        rw [if_neg fun e => hl (Fin.ext e), zero_mul]) (by simp)]
      simp
    · rw [dif_neg h]
      exact Finset.sum_eq_zero fun l _ => by
        rw [if_neg fun e : (l : ℕ) = x => h (e ▸ l.isLt), zero_mul]
  simp only [dotProduct, ClassicalSeries.vectorWeight, ne_eq, hS, not_false_eq_true, true_and,
    sub_mul, Finset.sum_sub_distrib, key, Fin.val_rev, Fin.ext_iff]
  split_ifs at hN <;> split_ifs <;> omega

/-- The product of two weights of type `A`. -/
theorem vectorWeight_dot_A (a b : Fin (A.dim n)) :
    A.vectorWeight n a ⬝ᵥ A.vectorWeight n b = if a = b then 1 else 0 := by
  simp only [dotProduct, ClassicalSeries.vectorWeight, ne_eq, not_true, false_and, if_false,
    sub_zero]
  refine (Fintype.sum_eq_single (⟨a.rev, a.rev.isLt⟩ : Fin n) fun l hl => ?_).trans ?_
  · rw [if_neg fun e : (l : ℕ) = _ => hl (Fin.ext e), zero_mul]
  rw [if_pos rfl, one_mul]
  exact if_congr ⟨fun h => Fin.rev_inj.1 (Fin.ext h), fun h => by rw [h]⟩ rfl rfl

/-- Outside type `A` the form of two weights is `D` times the scaled product. -/
theorem scaledWeightForm_of_ne_A (hS : S ≠ A) (hn : S.minParam ≤ n) (a b : Fin (S.dim n)) :
    (S.cartanDatum n).scaledWeightForm (coordinate S n a) (coordinate S n b) =
      (S.cartanDatum n).index *
        ((S.scale : ℤ) * ((if a = b then 1 else 0) - if a = b.rev then 1 else 0)) := by
  have hf : rootFactor S n = 2 := by simp [rootFactor, hS]
  have h := rootFactor_mul_scaledWeightForm hn a b
  rw [hf, show rootTarget S n b = (2 : ℤ) • S.vectorWeight n b from funext fun l => by
    simp [rootTarget, rootFactor, hS], dotProduct_smul, vectorWeight_dot hS, smul_eq_mul] at h
  linarith

/-- In type `A`, `n` times the form of two weights is `D (n δ - 1)`. -/
theorem mul_scaledWeightForm_A (hn : 2 ≤ n) (a b : Fin (A.dim n)) :
    (n : ℤ) * (A.cartanDatum n).scaledWeightForm (coordinate A n a) (coordinate A n b) =
      (A.cartanDatum n).index * ((n : ℤ) * (if a = b then 1 else 0) - 1) := by
  have hf : rootFactor A n = n := by simp [rootFactor]
  have h := rootFactor_mul_scaledWeightForm (S := A) hn a b
  have e : A.vectorWeight n a ⬝ᵥ rootTarget A n b =
      (n : ℤ) * (A.vectorWeight n a ⬝ᵥ A.vectorWeight n b) - 1 := by
    simp only [dotProduct, rootTarget, hf, if_true, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_one]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · simp only [ClassicalSeries.vectorWeight, ne_eq, not_true, false_and, if_false, sub_zero]
      refine (Fintype.sum_eq_single (⟨a.rev, a.rev.isLt⟩ : Fin n) fun l hl => ?_).trans
        (if_pos rfl)
      exact if_neg fun e : (l : ℕ) = _ => hl (Fin.ext e)
  rw [hf, e, vectorWeight_dot_A] at h
  simpa [ClassicalSeries.scale] using h

/-- The simple roots are independent. -/
theorem simpleRoot_independent (hn : S.minParam ≤ n) {c : Fin (S.rank n) → ℤ}
    (h : ∀ l, ∑ i, c i * S.simpleRoot n i l = 0) : c = 0 := by
  have hnr : S.rank n ≤ n := by
    rcases eq_or_ne S A with rfl | hS
    · exact Nat.sub_le n 1
    · exact (ClassicalSeries.rank_eq hS).le
  suffices hc : ∀ (m : ℕ) (hm : m < S.rank n), c ⟨m, hm⟩ = 0 from funext fun i => hc i i.isLt
  -- the first `m` coefficients along the chain
  have chain : ∀ (m : ℕ) (hm : m < S.rank n), (S = D → m + 2 < n) →
      (∀ j (hj : j < S.rank n), j < m → c ⟨j, hj⟩ = 0) → c ⟨m, hm⟩ = 0 := by
    intro m hm hD hprev
    have hl := h ⟨m, by omega⟩
    rw [Finset.sum_eq_single ⟨m, hm⟩] at hl
    · rcases eq_or_ne S A with rfl | hS
      · rw [simpleRoot_chain (lt_of_rankIndex_A ⟨m, hm⟩) hm] at hl
        simpa [Fin.ext_iff] using hl
      · rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
        all_goals
          simp only [ClassicalSeries.simpleRoot] at hl
          split_ifs at hl <;> omega
    · intro j _ hj
      rcases lt_or_gt_of_ne (fun e : (j : ℕ) = m => hj (Fin.ext e)) with hlt | hgt
      · rw [show c j = 0 from hprev j j.isLt hlt, zero_mul]
      · have hjn : (j : ℕ) < n := lt_of_lt_of_le j.isLt hnr
        suffices e : S.simpleRoot n j ⟨m, by omega⟩ = 0 by rw [e, mul_zero]
        rcases eq_or_ne S A with rfl | hS
        · rw [ClassicalSeries.simpleRoot_of_lt (lt_of_rankIndex_A j)]
          simp only []
          split_ifs <;> omega
        · rcases ClassicalSeries.eq_B_or_C_or_D hS with rfl | rfl | rfl
          all_goals
            simp only [ClassicalSeries.simpleRoot]
            first
              | (have := hD rfl; split_ifs <;> omega)
              | (split_ifs <;> omega)
    · simp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hD : S = D ∧ n ≤ m + 2
    · obtain ⟨rfl, hm2⟩ := hD
      simp only [ClassicalSeries.minParam] at hn
      have hr : D.rank n = n := rfl
      -- the fork: both coordinates together
      set y : Fin (D.rank n) := ⟨n - 2, by omega⟩ with hy
      set z : Fin (D.rank n) := ⟨n - 1, by omega⟩ with hz
      have hz0 : ∀ j : Fin (D.rank n), j ≠ y → j ≠ z → c j = 0 := fun j h1 h2 => by
        have : (j : ℕ) ≠ n - 2 := fun e => h1 (Fin.ext e)
        have : (j : ℕ) ≠ n - 1 := fun e => h2 (Fin.ext e)
        have := j.isLt
        have hlt : (j : ℕ) + 2 < n := by omega
        rcases lt_or_ge (j : ℕ) m with hjm | hjm
        · exact ih j hjm j.isLt
        · exfalso; omega
      have e : ∀ l : Fin n, c y * D.simpleRoot n y l + c z * D.simpleRoot n z l = 0 := fun l => by
        rw [← h l, ← Finset.sum_pair (f := fun i => c i * D.simpleRoot n i l)
          (show y ≠ z from fun e => by simp [hy, hz, Fin.ext_iff] at e; omega)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hz0 j hj.1 hj.2, zero_mul]
      have e1 := e ⟨n - 2, by omega⟩
      have e2 := e ⟨n - 1, by omega⟩
      simp only [ClassicalSeries.simpleRoot, hy, hz] at e1 e2
      repeat' split_ifs at e1 e2 <;> try omega
      rcases (show m = n - 2 ∨ m = n - 1 by omega) with rfl | rfl <;> simp only [hy, hz] at * <;>
        omega
    · refine chain m hm (fun e => ?_) fun j hj hjm => ih j hjm hj
      by_contra h'
      exact hD ⟨e, by omega⟩

/-- The determinant of the Cartan matrix is not zero. -/
theorem index_ne_zero (hn : S.minParam ≤ n) : (S.cartanDatum n).index ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff
    (M := (S.cartanDatum n).cartan)).2 h0
  refine hv (simpleRoot_independent hn ?_)
  set w : Fin n → ℤ := fun l => ∑ i, v i * S.simpleRoot n i l with hw
  have hs : (S.scale : ℤ) ≠ 0 := by
    rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.scale]
  have horth : ∀ i, S.simpleRoot n i ⬝ᵥ w = 0 := fun i => by
    refine mul_left_cancel₀ hs ?_
    rw [mul_zero]
    calc (S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ w)
        = ∑ j, ((S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ S.simpleRoot n j)) * v j := by
          simp only [hw, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ((S.cartanDatum n).d i : ℤ) * ((S.cartanDatum n).cartan *ᵥ v) i := by
          simp only [← form_eq hn, Matrix.mulVec]
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      _ = 0 := by rw [hv0]; simp
  have hww : w ⬝ᵥ w = 0 := by
    calc w ⬝ᵥ w = ∑ i, v i * (S.simpleRoot n i ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum, hw, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [horth]
  intro l
  have hl := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg (w m)).1 hww l
    (Finset.mem_univ l)
  exact mul_self_eq_zero.1 hl

end FurtherTheory.ClassicalRMatrix
