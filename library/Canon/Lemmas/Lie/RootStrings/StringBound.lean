import Canon.Lemmas.Lie.RootStrings.SlTwoPowers
import Canon.Lemmas.Lie.RootStrings.WeightVectors
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Bounds for the strings of vectors

The weight vectors of a representation of a semisimple Lie algebra are killed by certain powers of
the simple raising operators. The numbers of steps, read as a weight, add up in products, and powers
of the lowering operators reflect them. So products of lowering operators lead to vectors with very
short strings.

## Main definitions

* `RootStrings.stringBound`: the span of the weight vectors with strings of bounded length.
* `RootStrings.IsRootFamily`: the relations between the simple root vectors.
* `RootStrings.IsLowered`: the images of a weight under descending sequences of reflections.

## Main result

* `RootStrings.IsRootFamily.exists_prod_smul_mem`
-/

noncomputable section

namespace RootStrings

section Bound

variable (k : Type*) {V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  (E H : ι → AddMonoid.End V)

/-- The span of the weight vectors whose strings under the raising operators `E i` have bounded
length: a vector of weight `μ` is killed by all powers `E i ^ j` with `l i < μ i + j`. -/
def stringBound (l : ι → ℤ) : Submodule k V :=
  Submodule.span k {v | ∃ μ : ι → ℤ, (∀ i, H i v = μ i • v) ∧
    ∀ (i : ι) (j : ℕ), l i < μ i + j → (E i ^ j) v = 0}

variable {E H}

theorem stringBound_mono {l l' : ι → ℤ} (h : l ≤ l') :
    stringBound k E H l ≤ stringBound k E H l' :=
  Submodule.span_mono fun _ ⟨μ, hμ, hv⟩ => ⟨μ, hμ, fun i j hj => hv i j ((h i).trans_lt hj)⟩

/-- A weight vector with finite strings satisfies some bound. -/
theorem exists_mem_stringBound [Finite ι] {v : V} {μ : ι → ℤ} (hμ : ∀ i, H i v = μ i • v)
    (hv : ∀ i, ∃ j : ℕ, (E i ^ j) v = 0) : ∃ c : ℕ, v ∈ stringBound k E H fun _ => c := by
  have := Fintype.ofFinite ι
  choose a ha using hv
  refine ⟨Finset.univ.sup fun i => a i + (μ i).natAbs, Submodule.subset_span ⟨μ, hμ,
    fun i j hj => ?_⟩⟩
  have h1 := Finset.le_sup (f := fun i => a i + (μ i).natAbs) (Finset.mem_univ i)
  beta_reduce at hj h1
  obtain ⟨b, rfl⟩ : ∃ b, j = b + a i := ⟨j - a i, by omega⟩
  rw [pow_add]
  exact (congrArg (E i ^ b) (ha i)).trans (map_zero _)

variable {k} in
theorem pow_apply_smul {E : AddMonoid.End V} (hE : ∀ (c : k) (v : V), E (c • v) = c • E v) (c : k)
    (j : ℕ) : ∀ v : V, (E ^ j) (c • v) = c • (E ^ j) v := by
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih => exact fun v => by rw [pow_succ_apply, hE, ih, ← pow_succ_apply]

/-- Strings of bounded length end. -/
theorem exists_pow_eq_zero_of_mem {i : ι} (hE : ∀ (c : k) (v : V), E i (c • v) = c • E i v)
    {l : ι → ℤ} {v : V} (hv : v ∈ stringBound k E H l) : ∃ j : ℕ, (E i ^ j) v = 0 := by
  induction hv using Submodule.closure_induction with
  | zero => exact ⟨0, rfl⟩
  | add v w _ _ hv hw => exact exists_pow_add_eq_zero hv hw
  | smul_mem c v hv =>
    obtain ⟨μ, -, hv⟩ := hv
    exact ⟨(l i - μ i + 1).toNat, by rw [pow_apply_smul hE, hv i _ (by omega), smul_zero]⟩

theorem mem_closure_of_mem {i : ι} (hH : ∀ (c : k) (v : V), H i (c • v) = c • H i v)
    {l : ι → ℤ} {v : V} (hv : v ∈ stringBound k E H l) :
    v ∈ AddSubgroup.closure {v | ∃ c : ℤ, H i v = c • v} := by
  induction hv using Submodule.closure_induction with
  | zero => exact zero_mem _
  | add v w _ _ hv hw => exact add_mem hv hw
  | smul_mem c v hv =>
    obtain ⟨μ, hμ, -⟩ := hv
    exact AddSubgroup.subset_closure ⟨μ i, by rw [hH, hμ, smul_comm]⟩

/-- A vector with bounded strings is a sum of such vectors with different weights for one of the
operators. -/
theorem exists_sum_eq_of_mem {i : ι} (hE : ∀ (c : k) (v : V), E i (c • v) = c • E i v)
    (hH : ∀ (c : k) (v : V), H i (c • v) = c • H i v) {l : ι → ℤ} {v : V}
    (hv : v ∈ stringBound k E H l) :
    ∃ (s : Finset ℤ) (y : ℤ → V), (∀ c, H i (y c) = c • y c) ∧
      (∀ (c : ℤ) (j : ℕ), l i < c + j → (E i ^ j) (y c) = 0) ∧ v = ∑ c ∈ s, y c := by
  let W : ℤ → AddSubgroup V := fun c =>
    { carrier := {v | H i v = c • v ∧ ∀ j : ℕ, l i < c + j → (E i ^ j) v = 0}
      zero_mem' := by simp
      add_mem' := fun ⟨hv, hv'⟩ ⟨hw, hw'⟩ => ⟨by rw [map_add, smul_add, hv, hw], fun j hj => by
        rw [map_add, hv' j hj, hw' j hj, add_zero]⟩
      neg_mem' := fun ⟨hv, hv'⟩ => ⟨by rw [map_neg, smul_neg, hv], fun j hj => by
        rw [map_neg, hv' j hj, neg_zero]⟩ }
  have h : v ∈ AddSubgroup.closure {v | ∃ c, v ∈ W c} := by
    induction hv using Submodule.closure_induction with
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul_mem c v hv =>
      obtain ⟨μ, hμ, hv⟩ := hv
      exact AddSubgroup.subset_closure ⟨μ i, by rw [hH, hμ, smul_comm], fun j hj => by
        rw [pow_apply_smul hE, hv i j hj, smul_zero]⟩
  obtain ⟨s, y, hy, -, rfl⟩ := exists_sum_eq_of_forall_mem h
  exact ⟨s, y, fun c => (hy c).1, fun c => (hy c).2, rfl⟩

end Bound

section Smul

variable {k D M ι : Type*} [Field k] [Ring D] [Algebra k D] [AddCommGroup M] [Module k M]
  [Module D M] [IsScalarTower k D M] {e h : ι → D}

/-- Bounds for strings add up. -/
theorem smul_mem_stringBound {δ η : ι → AddMonoid.End D} {E H : ι → AddMonoid.End M}
    (hE : ∀ i, IsOver (δ i) (E i)) (hH : ∀ i, IsOver (η i) (H i)) {l l' : ι → ℤ} {Q : D} {m : M}
    (hQ : Q ∈ stringBound k δ η l) (hm : m ∈ stringBound k E H l') :
    Q • m ∈ stringBound k E H (l + l') := by
  induction hQ using Submodule.span_induction with
  | zero => rw [zero_smul]; exact zero_mem _
  | add Q Q' _ _ hQ hQ' => rw [add_smul]; exact add_mem hQ hQ'
  | smul c Q _ hQ => rw [smul_assoc]; exact Submodule.smul_mem _ c hQ
  | mem Q hQ =>
    obtain ⟨ν, hν, hQν⟩ := hQ
    induction hm using Submodule.span_induction with
    | zero => rw [smul_zero]; exact zero_mem _
    | add m m' _ _ hm hm' => rw [smul_add]; exact add_mem hm hm'
    | smul c m _ hm => rw [smul_comm]; exact Submodule.smul_mem _ c hm
    | mem m hm =>
      obtain ⟨μ, hμ, hmμ⟩ := hm
      refine Submodule.subset_span ⟨ν + μ, fun i => ?_, fun i j hj => ?_⟩
      · rw [hH, hν, hμ, smul_comm Q, smul_assoc, Pi.add_apply, add_smul]
      · simp only [Pi.add_apply] at hj
        obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (l i - ν i + 1).toNat := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (l' i - μ i + 1).toNat := ⟨_, rfl⟩
        have h1 := hQν i p (by omega)
        have h2 := hmμ i q (by omega)
        rcases Nat.eq_zero_or_pos p with hp0 | hp0
        · rw [hp0] at h1
          rw [show Q = 0 from h1, zero_smul, map_zero]
        rcases Nat.eq_zero_or_pos q with hq0 | hq0
        · rw [hq0] at h2
          rw [show m = 0 from h2, smul_zero, map_zero]
        obtain ⟨b, rfl⟩ : ∃ b, j = b + (p + q - 1) := ⟨j - (p + q - 1), by omega⟩
        rw [pow_add]
        exact (congrArg (E i ^ b) ((hE i).pow_smul_eq_zero p q Q m h1 h2)).trans (map_zero _)

end Smul

section Lower

variable {k D M ι : Type*} [Field k] [Ring D] [Algebra k D] [AddCommGroup M] [Module k M]
  [Module D M] [IsScalarTower k D M]

/-- The relations of the simple root vectors of a Lie algebra with Cartan matrix `A`, as far as
they are needed for strings. -/
structure IsRootFamily (A : ι → ι → ℤ) (e f h : ι → D) : Prop where
  diagonal : ∀ i, A i i = 2
  raise_lower_self : ∀ i, e i * f i - f i * e i = h i
  commute : ∀ i j, i ≠ j → Commute (e i) (f j)
  weight_raise : ∀ i, h i * e i - e i * h i = (2 : ℤ) • e i
  weight_lower : ∀ i j, h i * f j - f j * h i = -A i j • f j

variable (k M) in
/-- The bound for strings in a module under elements of the ring. -/
abbrev moduleBound (e h : ι → D) (l : ι → ℤ) : Submodule k M :=
  stringBound k (fun i => Module.toAddMonoidEnd D M (e i))
    (fun i => Module.toAddMonoidEnd D M (h i)) l

/-- The power `l i + 1` of the lowering operator `f i` reflects the bound `l`. -/
theorem IsRootFamily.pow_smul_mem [IsAddTorsionFree M] {A : ι → ι → ℤ} {e f h : ι → D}
    (hR : IsRootFamily A e f h) {l : ι → ℤ} {m : M} (hm : m ∈ moduleBound k M e h l) (i : ι)
    {a : ℕ} (ha : (a : ℤ) = l i + 1) :
    f i ^ a • m ∈ moduleBound k M e h fun j => l j - a * A j i := by
  have hpow (x : D) (j : ℕ) (m : M) : (Module.toAddMonoidEnd D M x ^ j) m = x ^ j • m := by
    rw [← map_pow]
    rfl
  induction hm using Submodule.span_induction with
  | zero => rw [smul_zero]; exact zero_mem _
  | add m m' _ _ hm hm' => rw [smul_add]; exact add_mem hm hm'
  | smul c m _ hm => rw [smul_comm]; exact Submodule.smul_mem _ c hm
  | mem m hm =>
    obtain ⟨μ, hμ, hm⟩ := hm
    refine Submodule.subset_span ⟨fun j => μ j - a * A j i, fun j => ?_, fun j b hb => ?_⟩
    · refine (weight_pow_smul (hR.weight_lower j i) (hμ j) a).trans ?_
      congr 1
      ring
    · beta_reduce at hb
      have h1 := hm j b (by omega)
      rw [hpow] at h1 ⊢
      rcases eq_or_ne j i with rfl | hij
      · rcases lt_or_ge (a : ℤ) (μ j) with h0 | h0
        · rw [show m = 0 from hm j 0 (by omega), smul_zero, smul_zero]
        · obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = a - μ j := ⟨(a - μ j).toNat, by omega⟩
          have h2 := hm j c (by omega)
          rw [hpow] at h2
          obtain ⟨b, rfl⟩ : ∃ b', b = b' + c := ⟨b - c, by omega⟩
          have h3 := hR.weight_lower j j
          have h4 := pow_raise_pow_lower (hR.raise_lower_self j) (hR.weight_raise j)
            (by rw [h3, hR.diagonal]) a c m (by rw [hc, sub_sub_cancel]; exact hμ j)
          rw [pow_add, mul_smul, h4, h2, smul_zero, smul_zero]
      · rw [← mul_smul, ((hR.commute j i hij).pow_pow b a).eq, mul_smul, h1, smul_zero]

/-- The coordinates of the images of the vector with all coordinates one under sequences of simple
reflections, each of them lowering the vector. -/
inductive IsLowered (A : ι → ι → ℤ) : (ι → ℤ) → Prop
  | one : IsLowered A 1
  | reflect {μ : ι → ℤ} (i : ι) : IsLowered A μ → 0 < μ i → IsLowered A fun j => μ j - μ i * A j i

/-- Products of lowering operators move the vectors with strings bounded by `N` to vectors with
strings bounded by `(N + 1) * μ - 1`. -/
theorem IsRootFamily.exists_prod_smul_mem [IsAddTorsionFree M] {A : ι → ι → ℤ} {e f h : ι → D}
    (hR : IsRootFamily A e f h) {μ : ι → ℤ} (hμ : IsLowered A μ) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ w : List ι, w.length ≤ C * (N + 1) ∧
      ∀ m ∈ moduleBound k M e h fun _ => N,
        (w.map f).prod • m ∈ moduleBound k M e h fun j => (N + 1) * μ j - 1 := by
  induction hμ with
  | one => exact ⟨0, fun N => ⟨[], by simp, fun m hm => by simpa using hm⟩⟩
  | @reflect μ i _ hi ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(μ i).toNat + C, fun N => ?_⟩
    obtain ⟨w, hw, hwm⟩ := hC N
    refine ⟨List.replicate ((μ i).toNat * (N + 1)) i ++ w, ?_, fun m hm => ?_⟩
    · rw [List.length_append, List.length_replicate, add_mul]
      exact Nat.add_le_add_left hw _
    · have h1 := hR.pow_smul_mem (hwm m hm) i (a := (μ i).toNat * (N + 1)) (by
        push_cast
        rw [Int.toNat_of_nonneg hi.le]
        ring)
      rw [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, mul_smul]
      refine stringBound_mono k (fun j => le_of_eq ?_) h1
      push_cast
      rw [Int.toNat_of_nonneg hi.le]
      ring

end Lower

end RootStrings
