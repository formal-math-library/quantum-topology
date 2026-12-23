import Canon.Lemmas.Links3.Proofs.Crystal.Labelling
import Canon.Lemmas.Links3.Proofs.Crystal.SurvivingLabels
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.KernelBasis
import Canon.Published3.Crystal.HighestWeightSubset

/-!
# The labels of the crystal `B(λ)`

The proofs use labellings of the crystal `B(∞)`, and read the crystal `B(λ)` in the labels `b` with
`ε_i(b) ≤ ⟨h_i, λ⟩` for all `i`.  The official description of `B(λ)` inside `B(∞)` has the numbers
`ε*_i(b) = ε_i(b*)` instead.  So the anti-involution `*` takes the members of `B(∞)` with these
labels to the official ones.

## Main results

* `epsilon_member`: the numbers `ε_i` of a label are those of the member of `B(∞)`.
* `image_lowLabels`: the anti-involution takes the labels to the official subset.
-/

noncomputable section

open QuantumGroup Canon.CrystalLattice
open QuantumGroup.IntegrableModule (labels)
open QuantumGroup.IntegrableModule.RootForm (loopOutput)
open scoped Pointwise

namespace Published3.Links.HighestWeightSubset

open BasisCrystal CrystalLabelling

variable {I ι : Type*} {C : CartanDatum I} (L : Canon.NegativeHalf.CrystalLabelling C.toOther ι)

/-- The operator `ẽ_i` on the classes of the labels. -/
theorem onClasses_member {i : I} {b : ι} {x : Canon.NegativeHalf.crystalLattice C.toOther}
    (h : Canon.NegativeHalf.kashiwaraE C.toOther i (L.vec b) - x ∈
      qMul (Canon.NegativeHalf.crystalLattice C.toOther)) :
    onClasses (LusztigAlgebraB.kashiwaraE C i)
        ((loopOutput C).lusztigIsCrystalBasis.stable_e i) (member L b).1 =
      NegativeCrystal.reductionEquiv C (reduce x) := by
  have h1 : reduce (⟨_, L.kashiwaraE_mem i _ (L.vec_mem b)⟩ :
      Canon.NegativeHalf.crystalLattice C.toOther) = reduce x := reduce_eq_reduce_iff.2 h
  rw [← h1, NegativeCrystal.reductionEquiv_reduce]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (KashiwaraHalf.ofOther_kashiwaraE C i _).symm)

/-- The operator `ẽ_i` undoes the operator `f̃_i` on the labels. -/
theorem onClasses_member_next (i : I) (b : ι) :
    onClasses (LusztigAlgebraB.kashiwaraE C i)
        ((loopOutput C).lusztigIsCrystalBasis.stable_e i) (member L (L.next i b)).1 =
      (member L b).1 := by
  refine onClasses_member L (x := ⟨L.vec b, L.vec_mem b⟩) ?_
  have h := map_mem_qMul _ (L.kashiwaraE_mem i) (L.vec_next i b)
  rwa [map_sub, Canon.NegativeHalf.kashiwaraE_kashiwaraF_apply] at h

/-- The numbers `ε_i` of a label are those of the member of `B(∞)` that belongs to it. -/
theorem epsilon_member (i : I) (b : ι) :
    epsilon (loopOutput C).lusztigIsCrystalBasis i (member L b) = L.eps i b := by
  have h := (loopOutput C).lusztigIsCrystalBasis
  have hx (b : LusztigAlgebraB.crystal C) : b.1 ≠ 0 := fun h0 => h.zero_notMem (h0 ▸ b.2)
  induction hn : L.eps i b generalizing b with
  | zero =>
    have h0 := onClasses_member L (x := 0) (by simpa using L.kashiwaraE_vec i b hn)
    rw [reduce_eq_zero_iff.2 (zero_mem _), map_zero] at h0
    have h1 := (isGreatest_pow_apply_ne_zero _ (hx _)
      (exists_pow_onClasses_eq_zero h i (member L b))).1
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [epsilon] at hk
    rw [hk, Set.mem_ofPred_eq, pow_succ, Module.End.mul_apply, h0] at h1
    exact h1 (map_zero _)
  | succ n ih =>
    obtain ⟨c, rfl⟩ := L.exists_next i b (by omega)
    rw [L.eps_next] at hn
    rw [epsilon, sSup_pow_apply_ne_zero _ (by rw [onClasses_member_next]; exact hx _)
      (exists_pow_onClasses_eq_zero h i _), onClasses_member_next]
    exact congrArg (· + 1) (ih c (by omega))

/-- The anti-involution `*` of Lusztig's algebra on the classes in `L(∞) / q L(∞)`. -/
abbrev star (C : CartanDatum I) := onClasses (LusztigAlgebraB.star C)
  (fun _ => (loopOutput C).star_mem_crystalLattice)

/-- The anti-involution of the classes is an involution. -/
theorem star_star (b : LusztigAlgebraB.crystalLattice C ⧸
    Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
      ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) : star C (star C b) = b := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact congrArg _ (Subtype.ext (LusztigAlgebraB.star_star C x))

/-- The anti-involution takes the members of `B(∞)` to members of `B(∞)`. -/
theorem exists_eq_star (b : LusztigAlgebraB.crystal C) :
    ∃ b' : LusztigAlgebraB.crystal C, b'.1 = star C b.1 := by
  obtain ⟨b', h⟩ : LusztigAlgebraB.star C (globalElement b) ∈ Set.range globalElement := by
    rw [SurvivingLabels.range_globalElement, star_mem_canonicalBasis_iff,
      ← SurvivingLabels.range_globalElement]
    exact ⟨b, rfl⟩
  obtain ⟨-, -, x, hx, hb⟩ := (eq_globalElement_iff b _).1 rfl
  obtain ⟨-, -, y, hy, hb'⟩ := (eq_globalElement_iff b' _).1 rfl
  refine ⟨b', ?_⟩
  rw [← hb', ← hb, onClasses_mk]
  exact congrArg _ (Subtype.ext (hy.trans (h.trans (congrArg _ hx.symm))))

/-- **The labels of `B(λ)`.**  The anti-involution takes the members of `B(∞)` that belong to the
labels `b` with `ε_i(b) ≤ ⟨h_i, λ⟩` for all `i` to the official subset for `B(λ)`. -/
theorem image_lowLabels {P : Type*} [AddCommGroup P] (W : WeightLattice C P) {lam : P}
    (hlam : W.IsDominant lam) :
    (fun b => star C (member L b).1) '' L.lowLabels (labels W lam) =
      Subtype.val '' highestWeightSubset W lam := by
  have key {b : ι} {b' : LusztigAlgebraB.crystal C} (h : b'.1 = star C (member L b).1) :
      b' ∈ highestWeightSubset W lam ↔ b ∈ L.lowLabels (labels W lam) := by
    refine forall_congr' fun i => ?_
    rw [← epsilon_member, IntegrableModule.le_labels_iff W hlam, epsilonStar, epsilon]
    have h' : star C b'.1 = (member L b).1 := by rw [h, star_star]
    rw [← h']
  ext c
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', h⟩ := exists_eq_star (member L b)
    exact ⟨b', (key h).2 hb, h⟩
  · rintro ⟨b', hb, rfl⟩
    obtain ⟨b₁, h⟩ := exists_eq_star b'
    obtain ⟨b, rfl⟩ := (bijective_member L).2 b₁
    have h' : b'.1 = star C (member L b).1 := by rw [h, star_star]
    exact ⟨b, (key h').1 hb, h'.symm⟩

end Published3.Links.HighestWeightSubset
