import Canon.Lemmas.Links3.Crystal.GlobalElement
import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightLattice
import Canon.Lemmas.Links3.Proofs.Crystal.NegativeCrystal
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Labelling
import Canon.Published3.Crystal.Surviving

/-!
# Labellings of the crystal `B(∞)`

The construction of the global basis works with a labelling of `B(∞)`: a set of labels, a vector of
`L(∞)` for each, and Kashiwara's operators on the labels.  Every labelling is a bijection of the
labels with the official crystal `B(∞)`.  It takes the labels that survive in `V(λ)` to the
official ones, and the global element of a label to the official element `G(b)`.

## Main definitions and results

* `member`: the member of `B(∞)` that belongs to a label; `bijective_member`: a bijection.
* `mem_surviving_iff`: the labels that survive in `V(λ)`.
* `ofOther_globalVec`: the global elements.
-/

noncomputable section

open QuantumGroup Canon.CrystalLattice
open scoped Pointwise

namespace Published3.Links.CrystalLabelling

variable {I ι : Type*} {C : CartanDatum I} (L : Canon.NegativeHalf.CrystalLabelling C.toOther ι)

/-- The vector of the label that a word in the operators `f̃_i` makes of the label of `1`. -/
theorem vec_foldr_sub_mem (w : List I) :
    L.vec (w.foldr L.next L.one) - w.foldr (fun i => Canon.NegativeHalf.kashiwaraF C.toOther i) 1 ∈
      qMul (Canon.NegativeHalf.crystalLattice C.toOther) := by
  induction w with
  | nil => simp [L.vec_one]
  | cons i w ih =>
    have h := add_mem (L.vec_next i (w.foldr L.next L.one))
      (map_mem_qMul _ (map_mem_wordLattice i) ih)
    rwa [map_sub, sub_add_sub_cancel] at h

/-- Every label comes from the label of `1`. -/
theorem exists_foldr_eq (b : ι) : ∃ w : List I, w.foldr L.next L.one = b := by
  induction h : (L.deg b).degree using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hb : b = L.one
    · exact ⟨[], hb.symm⟩
    · obtain ⟨i, c, rfl⟩ := L.exists_eq_next hb
      obtain ⟨w, hw⟩ := ih _ (by rw [← h, L.deg_next]; simp) c rfl
      exact ⟨i :: w, by rw [List.foldr_cons, hw]⟩

/-- The class in `L(∞) / q L(∞)` of the vector of a label. -/
def reduction (b : ι) : Reduction (Canon.NegativeHalf.crystalLattice C.toOther) :=
  reduce ⟨L.vec b, L.vec_mem b⟩

/-- The classes of the labels belong to the crystal. -/
theorem reduction_mem (b : ι) : reduction L b ∈ Canon.NegativeHalf.crystalSet C.toOther := by
  refine ⟨fun h => ?_, ?_⟩
  · exact not_isSmall_of_sub_one (L.orth.diag b) (L.mem_qMul_iff.1 (reduce_eq_zero_iff.1 h))
  · obtain ⟨w, rfl⟩ := exists_foldr_eq L b
    exact ⟨w, (reduce_eq_reduce_iff.2 (vec_foldr_sub_mem L w)).symm⟩

/-- The member of the official crystal `B(∞)` that belongs to a label. -/
def member (b : ι) : LusztigAlgebraB.crystal C :=
  ⟨NegativeCrystal.reductionEquiv C (reduction L b),
    NegativeCrystal.image_crystalSet C ▸ ⟨_, reduction_mem L b, rfl⟩⟩

/-- **The labels.**  Every member of the official crystal `B(∞)` belongs to exactly one label. -/
theorem bijective_member : Function.Bijective (member L) := by
  refine ⟨fun b c h => ?_, fun ⟨b, hb⟩ => ?_⟩
  · exact L.eq_of_sub_mem_qMul (reduce_eq_reduce_iff.1
      ((NegativeCrystal.reductionEquiv C).injective (congrArg Subtype.val h)))
  · rw [← NegativeCrystal.image_crystalSet] at hb
    obtain ⟨_, ⟨-, w, rfl⟩, rfl⟩ := hb
    exact ⟨w.foldr L.next L.one, Subtype.ext (congrArg (NegativeCrystal.reductionEquiv C)
      (reduce_eq_reduce_iff.2 (vec_foldr_sub_mem L w)))⟩

/-- **The global elements.**  The global element of a label is the official element `G(b)` of the
global crystal basis. -/
theorem ofOther_globalVec (H : ∀ n, L.IsCompatible n) (b : ι) :
    LusztigAlgebraB.ofOther C (L.globalVec H b) = BasisCrystal.globalElement (member L b) := by
  have h := L.isGlobal_globalVec H b
  refine (BasisCrystal.eq_globalElement_iff _ _).2 ⟨?_, ?_, ?_⟩
  · exact (LusztigAlgebraB.ofOther_mem_integralForm_iff C _).2 h.mem_integralForm
  · rw [← CanonicalBasis.ofOther_bar, h.bar_eq]
  · exact ⟨NegativeCrystal.latticeEquiv C ⟨_, h.mem⟩, rfl,
      congrArg (NegativeCrystal.reductionEquiv C) (reduce_eq_reduce_iff.2 h.sub_mem)⟩

/-- Labels of one member of `B(∞)` survive together. -/
theorem mem_surviving_iff_of_member_eq {κ : Type*}
    {M : Canon.NegativeHalf.CrystalLabelling C.toOther κ} {n : I → ℕ} (hM : M.IsCompatible n)
    {b : ι} {c : κ} (h : member M c = member L b) : b ∈ L.surviving n ↔ c ∈ M.surviving n := by
  have hs := hM.projHighestWeight_mem_qMul (reduce_eq_reduce_iff.1
    ((NegativeCrystal.reductionEquiv C).injective (congrArg Subtype.val h)))
  rw [map_sub] at hs
  refine not_congr ⟨fun hb => ?_, fun hc => ?_⟩
  · simpa using add_mem hs hb
  · simpa using sub_mem hc hs

/-- **The surviving labels.**  The class of a label does not vanish in `L(λ) / q L(λ)` exactly when
the member of `B(∞)` that belongs to the label survives in `V(λ)`. -/
theorem mem_surviving_iff {P : Type*} [AddCommGroup P] (W : WeightLattice C P) (lam : P)
    (hlam : W.IsDominant lam) (b : ι) :
    b ∈ L.surviving (IntegrableModule.labels W lam) ↔
      member L b ∈ BasisCrystal.surviving W lam hlam := by
  let M := Canon.QuantumGroup.crystalLabelling C.toOther
  have H : ∀ n, M.IsCompatible n := Canon.QuantumGroup.crystalLabelling_isCompatible C.toOther
  obtain ⟨c, hc⟩ := (bijective_member M).2 (member L b)
  rw [mem_surviving_iff_of_member_eq L (H _) hc, ← hc]
  change _ ↔ BasisCrystal.globalElement _ • IntegrableModule.vector W lam hlam ≠ 0
  have hp : LusztigAlgebraB.ofOther C (M.globalVec H c) • IntegrableModule.vector W lam hlam =
      HighestWeightLattice.ofOther W lam hlam (Canon.QuantumGroup.projHighestWeight C.toOther
        (IntegrableModule.labels W lam) (M.globalVec H c)) :=
    (IntegrableModule.RootForm.ofOther_proj C _ _).symm
  rw [← ofOther_globalVec M H, hp, ne_eq, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (M.isNearlyOrthonormal_projHighestWeight_globalVec H _).linearIndependent.ne_zero ⟨c, h⟩
  · by_contra hn
    exact h (M.projHighestWeight_globalVec H hn)

end Published3.Links.CrystalLabelling
