import Canon.Lemmas.Links2.ChordWord.Series
import Canon.Lemmas.Links2.ChordWord.StrandWeight
import Canon.Lemmas.Links2.Proofs.ChordDiagram.LieValue
import Canon.Published3.StrandChord.LieWeightSeries
import Canon.Published3.StrandChord.ReverseAll
import Canon.Lie.PolynomialFormula

/-!
# Series of chord diagrams and their values in a Lie algebra

What the proofs call a universal formula on `n` legs has a term for every number of chords, a linear
combination of words of chord diagrams on `n` lines.  It is a universal formula in the official
sense, with the same values, and two of them have the same values in all Lie algebras exactly when
they differ in the names of the chords alone.

Series of chord diagrams modulo the four-term relations are the official completed algebra of chord
diagrams on `n` lines.  The formulas of the proofs give all of its elements, and two of them give
the same element exactly when they differ by four-term relations and in the names of the chords.
The values for an orthonormal basis of a Lie algebra depend on this element alone.

## Main results

* `Published2.Links.ChordWord.exists_universalFormula`: the official universal formula.
* `Published2.Links.ChordWord.forall_eval_eq_iff`: formulas with the same values.
* `Published2.Links.ChordWord.toCompleted`: the element of the completed algebra.
* `Published2.Links.ChordWord.toCompleted_surjective`: every element comes from a formula.
* `Published2.Links.ChordWord.toCompleted_eq_toCompleted_iff`: formulas with the same element.
* `Published2.Links.ChordWord.eval_eq`: the values for an orthonormal basis.
-/

open scoped TensorProduct

namespace Published2.Links.ChordWord

open Canon.FiniteType StrandChord

attribute [local instance] LieRing.ofAssociativeRing

universe u v

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The terms of a universal formula, as combinations of the official words. -/
noncomputable def term (m : ℕ) : UniversalFormula k n →ₗ[k]
    Published2.ChordWord (Fin n) (Fin 0) (Fin m) →₀ k :=
  (Finsupp.domLCongr (wordEquiv (Skeleton.strands n) (Fin m))).toLinearMap ∘ₗ LinearMap.proj m

/-- The coefficients of the value of a universal formula. -/
theorem coeff_eval {g : Type v} [LieRing g] [LieAlgebra k g] (c : UniversalFormula k n)
    (t : g ⊗[k] g) (m : ℕ) :
    PowerSeries.coeff m (c.eval t) = (term m c).sum fun w r => r • w.lieValue t := by
  rw [UniversalFormula.eval, PowerSeries.coeff_mk]
  refine Eq.trans ?_ (Finsupp.sum_equivMapDomain _ _ _).symm
  exact Finsupp.sum_congr fun w _ => congrArg _ (evalTensor_eq w t)

/-- The value of a word with one state for each chord, with symbols for the components. -/
noncomputable def symbolProduct (k : Type u) [CommRing k] {n e : ℕ}
    (w : Published2.ChordWord (Fin n) (Fin 0) (Fin e)) :
    ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k (FreeLieAlgebra k (Fin e ⊕ Fin e)) :=
  (List.ofFn fun p => UniversalEnvelopingAlgebra.legι k (FreeLieAlgebra k (Fin e ⊕ Fin e)) n
    w.ends[p].1 (w.stateAt (fun j => FreeLieAlgebra.of k (Sum.inl j))
      (fun j => FreeLieAlgebra.of k (Sum.inr j)) id p)).prod

/-- Putting the components of terms for the symbols gives the part of the value in this state. -/
theorem mapTensorPower_symbolProduct {g : Type u} [LieRing g] [LieAlgebra k g] {e r : ℕ}
    (w : Published2.ChordWord (Fin n) (Fin 0) (Fin e)) (a b : Fin r → g) (i : Fin e → Fin r) :
    UniversalEnvelopingAlgebra.mapTensorPower k
        (FreeLieAlgebra.lift k (Sum.elim (a ∘ i) (b ∘ i))) n (symbolProduct k w) =
      (List.ofFn fun p =>
        UniversalEnvelopingAlgebra.legι k g n w.ends[p].1 (w.stateAt a b i p)).prod := by
  rw [symbolProduct, map_list_prod, List.map_ofFn]
  refine congrArg (fun F => (List.ofFn F).prod) (funext fun p => ?_)
  have h : FreeLieAlgebra.lift k (Sum.elim (a ∘ i) (b ∘ i))
      (w.stateAt (fun j => FreeLieAlgebra.of k (Sum.inl j))
        (fun j => FreeLieAlgebra.of k (Sum.inr j)) id p) = w.stateAt a b i p := by
    unfold Published2.ChordWord.stateAt
    beta_reduce
    split_ifs
    · exact FreeLieAlgebra.lift_of_apply _ _
    · exact FreeLieAlgebra.lift_of_apply _ _
  rw [Function.comp_apply, UniversalEnvelopingAlgebra.legι_apply,
    UniversalEnvelopingAlgebra.legι_apply, UniversalEnvelopingAlgebra.mapTensorPower_single,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, h]

/-- **A universal formula of the proofs is one in the official sense**, with the same values. -/
theorem exists_universalFormula (c : UniversalFormula k n) : ∃ U : LieAlgebra.UniversalFormula k n,
    ∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g), U.value g t = c.eval t := by
  refine ⟨⟨fun m => m + 1, fun m e =>
    if e = m then (term e c).sum fun w s => s • symbolProduct k w else 0,
    fun _ _ _ t => c.eval t, fun g _ _ r a b => ?_⟩, fun _ _ _ _ => rfl⟩
  ext m
  rw [PowerSeries.coeff_mk, coeff_eval, Finset.sum_eq_single_of_mem m
    (Finset.mem_range.2 (Nat.lt_succ_self m)) fun e _ he => by
      simp only [if_neg he, map_zero, Finset.sum_const_zero]]
  simp only [if_true, Finsupp.sum, map_sum, map_smul, mapTensorPower_symbolProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Published2.ChordWord.lieValue_sum, Finset.smul_sum]

/-- Two universal formulas have the same values in all Lie algebras exactly when their terms differ
by combinations of differences of two families of words that belong to the same chord diagram. -/
theorem forall_eval_eq_iff {c d : UniversalFormula k n} :
    (∀ (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g), c.eval t = d.eval t) ↔
      ∀ m, term m c - term m d ∈ Submodule.span k {x | ∃ w v : Published2.ChordWord _ _ _,
        w.Equivalent v ∧ x = .single w 1 - .single v 1} := by
  simp_rw [← Published2.ChordWord.forall_sum_lieValue_eq_zero_iff, PowerSeries.ext_iff, coeff_eval]
  have h (m : ℕ) (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g) :
      ((term m c - term m d).sum fun w r => r • w.lieValue t) =
        ((term m c).sum fun w r => r • w.lieValue t) - (term m d).sum fun w r => r • w.lieValue t :=
    Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _
  simp_rw [h, sub_eq_zero]
  exact ⟨fun h m g _ _ t => h g t m, fun h g _ _ t m => h m g t⟩

variable (k n) in
/-- **The element of the completed algebra of chord diagrams** on `n` lines that a universal formula
gives. -/
noncomputable def toCompleted : UniversalFormula k n →ₗ[k] CompletedChordAlgebra k (Fin n) where
  toFun c := ⟨PowerSeries.mk fun m => Published2.ChordWord.toAlgebra n m k (term m c), fun m => by
    rw [PowerSeries.coeff_mk, ← Published2.ChordWord.range_toAlgebra]
    exact LinearMap.mem_range_self _ _⟩
  map_add' c d := Subtype.ext <| PowerSeries.ext fun m => by simp
  map_smul' r c := Subtype.ext <| PowerSeries.ext fun m => by simp

theorem coeff_toCompleted (c : UniversalFormula k n) (m : ℕ) :
    PowerSeries.coeff m (toCompleted k n c).1 = Published2.ChordWord.toAlgebra n m k (term m c) :=
  PowerSeries.coeff_mk m fun m => Published2.ChordWord.toAlgebra n m k (term m c)

/-- Every element of the completed algebra comes from a universal formula. -/
theorem toCompleted_surjective : Function.Surjective (toCompleted k n) := fun x => by
  have h m : ∃ y, Published2.ChordWord.toAlgebra n m k y = PowerSeries.coeff m x.1 :=
    LinearMap.mem_range.1 (Published2.ChordWord.range_toAlgebra n m k ▸ x.2 m)
  choose c hc using h
  let e m := Finsupp.domLCongr (M := k) (R := k) (wordEquiv (Skeleton.strands n) (Fin m))
  refine ⟨fun m => (e m).symm (c m), Subtype.ext <| PowerSeries.ext fun m => ?_⟩
  exact (coeff_toCompleted _ m).trans (hc m ▸ congrArg _ ((e m).apply_symm_apply (c m)))

/-- Two universal formulas give the same element of the completed algebra exactly when their terms
agree modulo the four-term relations, up to the names of the chords. -/
theorem toCompleted_eq_toCompleted_iff {c d : UniversalFormula k n} :
    toCompleted k n c = toCompleted k n d ↔
      ∀ m, term m c - term m d ∈ Published2.ChordWord.relations n m k := by
  simp_rw [Subtype.ext_iff, PowerSeries.ext_iff, coeff_toCompleted,
    ← Published2.ChordWord.toAlgebra_eq_zero_iff, map_sub, sub_eq_zero]

/-- **The values for an orthonormal basis agree**: the official weight system multiplies the
elements on a line from its end to its start. -/
theorem eval_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Type v} [LieRing g] [LieAlgebra k g]
    (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g) (b : Module.Basis κ k g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (c : UniversalFormula k n) :
    c.eval (∑ s, b s ⊗ₜ[k] b s) = Published3.strandLieWeightSeries B hB b hb (Fin n)
      (Published3.StrandChord.reverseAll k (Fin n) (toCompleted k n c)) := by
  ext m
  have h := CompletedChordAlgebra.component_glue k (fun s : Fin n => (s, 0)) (fun _ => true) m
    (toCompleted k n c)
  refine Eq.trans ?_ (congrArg (Published3.strandLieWeight B hB b hb (Fin n))
    (h.trans (congrArg _ (coeff_toCompleted c m)))).symm
  rw [coeff_eval, Published2.ChordWord.toAlgebra, Finsupp.linearCombination_apply,
    map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [map_smul, map_smul]
  exact congrArg _ (Published2.ChordWord.lieValue_eq_strandLieWeight b B hB hb w)

end Published2.Links.ChordWord
