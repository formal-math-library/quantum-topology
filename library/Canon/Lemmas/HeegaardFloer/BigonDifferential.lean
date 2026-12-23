/-
The map that counts the holomorphic disks between the real axis and the punctured unit circle.
-/
import Canon.Lemmas.HeegaardFloer.BigonCount

/-!
# The differential of the bigon

In the complex plane, seen as its own first symmetric product, the real axis and the unit circle
without the point `-i` meet at `-1` and `1`.  These are the two generators of the Floer
complexes of the pair.  For a condition `P` on the classes of Whitney disks,
`HeegaardFloer.PlaneModel.countingMap P` is the endomorphism of the vector space spanned by the
generators over the field with two elements that sends a generator `x` to the sum over the
generators `y` of the number of holomorphic disks, for the standard complex structure, in the
classes of Maslov index one from `x` to `y` that satisfy `P`.

* If the class of the bigon satisfies `P`, the map sends `-1` to `1` and `1` to zero, and
  every cycle is a boundary (`HeegaardFloer.PlaneModel.ker_countingMap_le_range_of_pos`).
* If the class of the bigon does not satisfy `P`, the map is zero
  (`HeegaardFloer.PlaneModel.countingMap_eq_zero_of_neg`).
-/

open Set Complex

open scoped Manifold

namespace HeegaardFloer

namespace PlaneModel

/-- The generator `-1`. -/
noncomputable abbrev genMinus : ↥(realAxisTorus ∩ puncturedCircleTorus) :=
  ⟨fun _ => -1, by rw [realAxisTorus_inter_puncturedCircleTorus]; simp⟩

/-- The generator `1`. -/
noncomputable abbrev genPlus : ↥(realAxisTorus ∩ puncturedCircleTorus) :=
  ⟨fun _ => 1, by rw [realAxisTorus_inter_puncturedCircleTorus]; simp⟩

/-- The two generators are distinct. -/
theorem genMinus_ne_genPlus : genMinus ≠ genPlus := by
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  norm_num at this

/-- There is no generator besides `-1` and `1`. -/
theorem eq_genMinus_or_eq_genPlus (x : ↥(realAxisTorus ∩ puncturedCircleTorus)) :
    x = genMinus ∨ x = genPlus := by
  have hx : (x : Fin 1 → ℂ) ∈ ({fun _ => -1, fun _ => 1} : Set (Fin 1 → ℂ)) := by
    rw [← realAxisTorus_inter_puncturedCircleTorus]
    exact x.2
  rcases hx with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- There are two generators. -/
theorem card_generators : Nat.card ↥(realAxisTorus ∩ puncturedCircleTorus) = 2 := by
  rw [Nat.card_coe_set_eq, realAxisTorus_inter_puncturedCircleTorus, Set.ncard_pair]
  intro h
  have := congrFun h 0
  norm_num at this

/-- The endomorphism of the space spanned by the generators `-1` and `1` that counts, from `x`
to `y`, the holomorphic disks for the standard complex structure in the classes of Maslov index
one that satisfy `P`. -/
noncomputable def countingMap
    (P : ∀ x y : Fin 1 → ℂ, WhitneyClass realAxisTorus puncturedCircleTorus x y → Prop) :
    (↥(realAxisTorus ∩ puncturedCircleTorus) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(realAxisTorus ∩ puncturedCircleTorus) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    ∑ᶠ y : ↥(realAxisTorus ∩ puncturedCircleTorus), Finsupp.single y
      (diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure (x : Fin 1 → ℂ)
        (y : Fin 1 → ℂ) (P x y))

variable {P : ∀ x y : Fin 1 → ℂ, WhitneyClass realAxisTorus puncturedCircleTorus x y → Prop}

/-- When the class of the bigon satisfies `P`, the counting map sends the generator `-1` to the
generator `1`: the bigon is the one holomorphic disk of Maslov index one from `-1`, up to
translation. -/
theorem countingMap_genMinus_of_pos (hP : P (fun _ => -1) (fun _ => 1) bigonClass) :
    countingMap P (Finsupp.single genMinus 1) = Finsupp.single genPlus 1 := by
  unfold countingMap
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ genPlus]
  · congr 1
    exact diskCount_bigon_of_pos hP
  · intro y hy
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · simp [diskCount_same]
    · exact (hy rfl).elim

/-- When the class of the bigon does not satisfy `P`, the counting map vanishes on the
generator `-1`. -/
theorem countingMap_genMinus_of_neg (hP : ¬ P (fun _ => -1) (fun _ => 1) bigonClass) :
    countingMap P (Finsupp.single genMinus 1) = 0 := by
  unfold countingMap
  rw [Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · simp [diskCount_same]
  · simp [diskCount_bigon_of_neg hP]

/-- The counting map vanishes on the generator `1`: there is no holomorphic disk from `1` to
`-1`, and the classes from `1` to `1` have Maslov index zero. -/
theorem countingMap_genPlus : countingMap P (Finsupp.single genPlus 1) = 0 := by
  unfold countingMap
  rw [Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · simp [diskCount_reversed]
  · simp [diskCount_same]

/-- When the class of the bigon does not satisfy `P`, the counting map is zero. -/
theorem countingMap_eq_zero_of_neg (hP : ¬ P (fun _ => -1) (fun _ => 1) bigonClass) :
    countingMap P = 0 := by
  refine Finsupp.lhom_ext fun x c => ?_
  have hs : Finsupp.single x c = c • Finsupp.single x (1 : ZMod 2) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, LinearMap.zero_apply]
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
  · rw [countingMap_genMinus_of_neg hP, smul_zero]
  · rw [countingMap_genPlus, smul_zero]

/-- When the class of the bigon satisfies `P`, every cycle of the counting map is a boundary:
the two generators cancel. -/
theorem ker_countingMap_le_range_of_pos (hP : P (fun _ => -1) (fun _ => 1) bigonClass) :
    LinearMap.ker (countingMap P) ≤ LinearMap.range (countingMap P) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hdec : c = Finsupp.single genMinus (c genMinus) + Finsupp.single genPlus (c genPlus) := by
    refine Finsupp.ext fun y => ?_
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne genMinus_ne_genPlus, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne genMinus_ne_genPlus.symm, zero_add]
  have hs : ∀ (x : ↥(realAxisTorus ∩ puncturedCircleTorus)) (α : ZMod 2),
      Finsupp.single x α = α • Finsupp.single x (1 : ZMod 2) :=
    fun x α => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : countingMap P c = Finsupp.single genPlus (c genMinus) := by
    conv_lhs => rw [hdec]
    rw [map_add, hs genMinus, hs genPlus, map_smul, map_smul, countingMap_genMinus_of_pos hP,
      countingMap_genPlus, smul_zero, add_zero, ← hs]
  rw [h1, Finsupp.single_eq_zero] at hc
  refine ⟨Finsupp.single genMinus (c genPlus), ?_⟩
  rw [hs genMinus, map_smul, countingMap_genMinus_of_pos hP, ← hs, hdec, hc]
  simp

end PlaneModel

end HeegaardFloer
