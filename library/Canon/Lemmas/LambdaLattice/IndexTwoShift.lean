import Canon.Lemmas.LambdaLattice.IndexTwo

/-!
# The shift of the tower of algebras of index two

The generators of the tower of index two may be renumbered `g m ↦ g (m + 1)`. This is an injective
star-homomorphism, carrying `A i j` onto `A (i + 1) (j + 1)`, the Jones projection `e j` to
`e (j + 1)` for `j ≥ 1`, and commuting with the expectations.
-/

noncomputable section

namespace IndexTwoAlg

/-- The renumbering of indices by the successor. -/
def shiftIdx (S : ℕ →₀ ZMod 2) : ℕ →₀ ZMod 2 :=
  Finsupp.mapDomain Nat.succ S

/-- The value of a renumbered index at a successor. -/
theorem shiftIdx_succ (S : ℕ →₀ ZMod 2) (t : ℕ) : shiftIdx S (t + 1) = S t :=
  Finsupp.mapDomain_apply Nat.succ_injective S t

/-- A renumbered index does not involve zero. -/
theorem shiftIdx_zero (S : ℕ →₀ ZMod 2) : shiftIdx S 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range S 0 (by simp)

/-- The renumbering of indices is injective. -/
theorem shiftIdx_injective : Function.Injective shiftIdx :=
  Finsupp.mapDomain_injective Nat.succ_injective

/-- The renumbering of indices is additive. -/
theorem shiftIdx_add (S T : ℕ →₀ ZMod 2) : shiftIdx (S + T) = shiftIdx S + shiftIdx T :=
  Finsupp.mapDomain_add

/-- The renumbering keeps the form. -/
theorem form_shiftIdx (S T : ℕ →₀ ZMod 2) : form (shiftIdx S) (shiftIdx T) = form S T := by
  unfold form
  rw [show shiftIdx T = Finsupp.mapDomain Nat.succ T from rfl,
    Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  exact Finsupp.sum_congr fun t _ => by rw [shiftIdx_succ]

/-- A renumbered index lies in the shifted block exactly when the index lies in the block. -/
theorem inBlock_shiftIdx {i j : ℕ} {S : ℕ →₀ ZMod 2} :
    InBlock (i + 1) (j + 1) (shiftIdx S) ↔ InBlock i j S := by
  constructor
  · intro h t ht
    have := h (t + 1) (by rwa [shiftIdx_succ])
    omega
  · intro h t ht
    cases t with
    | zero => exact absurd (shiftIdx_zero S) ht
    | succ t =>
      rw [shiftIdx_succ] at ht
      have := h t ht
      omega

/-- An index in a shifted block is a renumbered index. -/
theorem exists_shiftIdx_eq {i j : ℕ} {U : ℕ →₀ ZMod 2} (h : InBlock (i + 1) j U) :
    ∃ S, shiftIdx S = U := by
  refine ⟨U.comapDomain Nat.succ Nat.succ_injective.injOn, ?_⟩
  ext t
  cases t with
  | zero =>
    rw [shiftIdx_zero]
    by_contra h'
    have := h 0 (Ne.symm h')
    omega
  | succ t => rw [shiftIdx_succ, Finsupp.comapDomain_apply]

/-- The shift as a linear map. -/
def shiftLin : IndexTwoAlg →ₗ[ℂ] IndexTwoAlg :=
  Finsupp.lmapDomain ℂ ℂ shiftIdx

/-- The shift of a term. -/
theorem shiftLin_of (S : ℕ →₀ ZMod 2) (a : ℂ) : shiftLin (of S a) = of (shiftIdx S) a :=
  Finsupp.mapDomain_single

/-- The shift keeps products. -/
theorem shiftLin_mul (x y : IndexTwoAlg) : shiftLin (x * y) = shiftLin x * shiftLin y := by
  induction x using IndexTwoAlg.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single S a =>
    induction y using IndexTwoAlg.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
    | single T b =>
      rw [of_mul_of, shiftLin_of, shiftLin_of, shiftLin_of, of_mul_of, shiftIdx_add, twist, twist,
        form_shiftIdx]

/-- The shift keeps adjoints. -/
theorem shiftLin_star (x : IndexTwoAlg) : shiftLin (star x) = star (shiftLin x) := by
  induction x using IndexTwoAlg.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [star_add, h₁, h₂]
  | single S a => rw [star_of, shiftLin_of, shiftLin_of, star_of, twist, twist, form_shiftIdx]

/-- The shift `g m ↦ g (m + 1)` as a homomorphism of star-algebras. -/
def shift : IndexTwoAlg →⋆ₐ[ℂ] IndexTwoAlg where
  toFun := shiftLin
  map_one' := by
    rw [one_def, shiftLin_of]
    rfl
  map_mul' := shiftLin_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    show shiftLin _ = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, one_def, shiftLin_of]
    rfl
  map_star' := shiftLin_star

/-- The coefficient of the shift at a renumbered index. -/
theorem shift_apply_shiftIdx (x : IndexTwoAlg) (S : ℕ →₀ ZMod 2) :
    shift x (shiftIdx S) = x S :=
  Finsupp.mapDomain_apply shiftIdx_injective x S

/-- The coefficient of the shift away from the renumbered indices. -/
theorem shift_apply_of_forall_ne (x : IndexTwoAlg) {U : ℕ →₀ ZMod 2}
    (h : ∀ S, shiftIdx S ≠ U) : shift x U = 0 :=
  Finsupp.mapDomain_of_notMem_range x U (by rintro ⟨S, hS⟩; exact h S hS)

/-- The shift is injective. -/
theorem shift_injective : Function.Injective shift :=
  Finsupp.mapDomain_injective shiftIdx_injective

/-- An element lies in `A i j` exactly when its shift lies in `A (i + 1) (j + 1)`. -/
theorem shift_mem_block_iff {i j : ℕ} {x : IndexTwoAlg} :
    shift x ∈ block (i + 1) (j + 1) ↔ x ∈ block i j := by
  constructor
  · intro h S hS
    exact inBlock_shiftIdx.1 (h _ (by rwa [shift_apply_shiftIdx]))
  · intro h U hU
    by_cases hU' : ∃ S, shiftIdx S = U
    · obtain ⟨S, rfl⟩ := hU'
      rw [shift_apply_shiftIdx] at hU
      exact inBlock_shiftIdx.2 (h S hU)
    · exact absurd (shift_apply_of_forall_ne x fun S hS => hU' ⟨S, hS⟩) hU

/-- Every element of a shifted algebra is a shift. -/
theorem exists_shift_eq {i j : ℕ} {y : IndexTwoAlg} (hy : y ∈ block (i + 1) j) :
    ∃ x, shift x = y := by
  refine block_induction (p := fun y => ∃ x, shift x = y) ⟨0, map_zero _⟩
    (fun _ _ ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨x₁ + x₂, by rw [map_add, h₁, h₂]⟩)
    (fun U a hU => ?_) hy
  obtain ⟨S, rfl⟩ := exists_shiftIdx_eq hU
  exact ⟨of S a, shiftLin_of S a⟩

/-- The shift carries `e (m + 1)` to `e (m + 2)`. -/
theorem shift_jones_succ (m : ℕ) : shift (jones (m + 1)) = jones (m + 1 + 1) := by
  rw [jones_succ, jones_succ, map_smul, map_add, map_one]
  congr 2
  show shiftLin (gen m) = _
  rw [gen, shiftLin_of, shiftIdx, Finsupp.mapDomain_single]
  rfl

/-- The shift commutes with the expectations. -/
theorem shift_expect (i j : ℕ) (x : IndexTwoAlg) :
    shift (expect i j x) = expect (i + 1) (j + 1) (shift x) := by
  refine IndexTwoAlg.ext fun U => ?_
  by_cases hU : ∃ S, shiftIdx S = U
  · obtain ⟨S, rfl⟩ := hU
    rw [shift_apply_shiftIdx]
    by_cases hS : InBlock i j S
    · rw [expect_apply_of_inBlock hS, expect_apply_of_inBlock (inBlock_shiftIdx.2 hS),
        shift_apply_shiftIdx]
    · rw [expect_apply_of_not_inBlock hS,
        expect_apply_of_not_inBlock (fun h => hS (inBlock_shiftIdx.1 h))]
  · rw [shift_apply_of_forall_ne _ fun S hS => hU ⟨S, hS⟩]
    by_cases h : InBlock (i + 1) (j + 1) U
    · exact absurd (exists_shiftIdx_eq h) hU
    · rw [expect_apply_of_not_inBlock h]

end IndexTwoAlg
