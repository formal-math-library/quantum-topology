/-
Series with one extra letter, read as completed tensors of two series.
-/
import Canon.KashiwaraVergne.TanExp
import Canon.GoldmanTuraev.CyclicSeries
import Canon.Lemmas.KashiwaraVergne.FreeLie

/-!
# The extra letter

A series in the letters `x₁, …, xₙ` and a last letter `T` in which every word contains `T` once
stands for an element of the completed tensor square: `p T q` for `p ⊗ q`.  So the double
derivation `∂ₖ` is the derivation with `xₖ ↦ T`, the composition of double derivatives is
substitution for `T`, and the projection to pairs of cyclic series sends `p T q` to `|p| ⊗ |q|`.

## Main definitions

* `GoldmanTuraev.extend`, `GoldmanTuraev.extendTuple`: series and tuples seen with the extra letter.
* `GoldmanTuraev.doubleDeriv k`: `∂ₖ`.
* `GoldmanTuraev.swapSides`, `GoldmanTuraev.forgetExtra`: `p T q ↦ q T p` and `p T q ↦ p q`.
* `GoldmanTuraev.pairClass`: `p T q ↦ |p| ⊗ |q|`, as coefficients on pairs of cyclic words.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The series with prescribed coefficients, linearly in them. -/
def ofCoeff {X : Type*} [Fintype X] : (List X → K) →ₗ[K] Ass K X where
  toFun c := (Ass.exists_coeff_eq c).choose
  map_add' c c' := Ass.ext fun w => by
    simp [(Ass.exists_coeff_eq (c + c')).choose_spec, (Ass.exists_coeff_eq c).choose_spec,
      (Ass.exists_coeff_eq c').choose_spec]
  map_smul' r c := Ass.ext fun w => by
    simp [(Ass.exists_coeff_eq (r • c)).choose_spec, (Ass.exists_coeff_eq c).choose_spec]

theorem coeff_ofCoeff {X : Type*} [Fintype X] (c : List X → K) (w : List X) :
    Ass.coeff w (ofCoeff c) = c w :=
  (Ass.exists_coeff_eq c).choose_spec w

/-- The extra letter `T`. -/
def extra : Ass K (Fin (n + 1)) :=
  Ass.gen (Fin.last n)

/-- A series in `n` letters as one in `n + 1` letters. -/
def extend : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  Ass.subst fun i => Ass.gen i.castSucc

/-- A tuple with the extra letter, which its derivation kills. -/
def extendTuple (u : Fin n → Ass K (Fin n)) : Fin (n + 1) → Ass K (Fin (n + 1)) :=
  Fin.snoc (fun i => extend (u i)) 0

/-- Every word of the series contains the extra letter exactly once. -/
def IsLinearExtra (f : Ass K (Fin (n + 1))) : Prop :=
  ∀ w, Ass.coeff w f ≠ 0 → w.count (Fin.last n) = 1

/-- The double derivation `∂ₖ`, the derivation with `xₖ ↦ T`. -/
def doubleDeriv (k : Fin n) : Ass K (Fin n) →ₗ[K] Ass K (Fin (n + 1)) :=
  Ass.der (fun j => if j = k.castSucc then extra else 0) ∘ₗ extend

/-- The map `p T q ↦ q T p`. -/
def swapSides : Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin (n + 1)) :=
  ofCoeff ∘ₗ LinearMap.pi fun w =>
    if w.count (Fin.last n) = 1 then
      Ass.coeff (w.drop (w.idxOf (Fin.last n) + 1) ++ Fin.last n :: w.take (w.idxOf (Fin.last n)))
    else 0

/-- The map `p T q ↦ p q`. -/
def forgetExtra : Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin n) :=
  ofCoeff ∘ₗ LinearMap.pi fun w => ∑ i ∈ Finset.range (w.length + 1),
    Ass.coeff ((w.map Fin.castSucc).insertIdx i (Fin.last n))

/-- The projection `p T q ↦ |p| ⊗ |q|`, as coefficients on pairs of cyclic words. -/
def pairClass : Ass K (Fin (n + 1)) →ₗ[K] Cycle (Fin n) × Cycle (Fin n) → K :=
  LinearMap.pi fun cd => ∑ p ∈ cd.1.lists.toFinset, ∑ q ∈ cd.2.lists.toFinset,
    Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc)

theorem coeff_swapSides (f : Ass K (Fin (n + 1))) (p q : List (Fin n)) :
    Ass.coeff (q.map Fin.castSucc ++ Fin.last n :: p.map Fin.castSucc) (swapSides f) =
      Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) f := by
  have h : ∀ l : List (Fin n), Fin.last n ∉ l.map Fin.castSucc := fun l h => by
    obtain ⟨i, _, hi⟩ := List.mem_map.1 h
    exact Fin.castSucc_ne_last i hi
  simp [swapSides, coeff_ofCoeff, List.count_append, List.count_eq_zero.2 (h _),
    List.idxOf_append_of_notMem (h q), List.drop_append,
    List.drop_eq_nil_of_le (as := q.map Fin.castSucc) (i := q.length + 1) (by simp)]

theorem pairClass_apply (f : Ass K (Fin (n + 1))) (cd : Cycle (Fin n) × Cycle (Fin n)) :
    pairClass f cd = ∑ p ∈ cd.1.lists.toFinset, ∑ q ∈ cd.2.lists.toFinset,
      Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) f := by
  simp [pairClass]

end GoldmanTuraev

end
