/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ParabolicStep
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.StrandProduct
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves

/-!
# Push-forwards of products with straight strands

By the projection formula the product of a factorization with straight strands on both sides is a
push-forward itself, from the points where `g` is upper triangular in the first and the last block.
So its push-forward from the parabolic subgroup of the three blocks is one from these points.

## Main results

* `FurtherTheory.nonempty_strandProduct_iso`
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open EquivariantFactorization (tensorObj ofPotentialEqObj paritySwapIso)
open scoped TensorProduct

namespace FurtherTheory

variable {a r n : ℕ}

/-- The labels of the middle and the last block, where the first strands are in different blocks. -/
def twoBlocks (a r : ℕ) (k : Fin n) : ℕ :=
  if (k : ℕ) < a then k else if (k : ℕ) < a + r then a else a + r

theorem monotone_twoBlocks (a r : ℕ) : Monotone (twoBlocks (n := n) a r) := fun k l h => by
  have : (k : ℕ) ≤ l := h
  unfold twoBlocks
  split_ifs <;> omega

theorem mem_outerRoots_threeBlocks {k : Root n 1} : k ∈ outerRoots (threeBlocks a r) ↔
    ¬((k.col : ℕ) < a ∨ a ≤ k.row ∧ (k.col : ℕ) < a + r ∨ a + r ≤ k.row) := by
  have h : (k.row : ℕ) < k.col := k.row_lt_col
  refine (Finset.mem_filter_univ k).trans ?_
  unfold threeBlocks
  split_ifs <;> omega

theorem mem_outerRoots_twoBlocks {k : Root n 1} : k ∈ outerRoots (twoBlocks a r) ↔
    ¬(a ≤ k.row ∧ (k.col : ℕ) < a + r ∨ a + r ≤ k.row) := by
  have h : (k.row : ℕ) < k.col := k.row_lt_col
  refine (Finset.mem_filter_univ k).trans ?_
  unfold twoBlocks
  split_ifs <;> omega

theorem parabolicLocus_mono {b c : Fin n → ℕ} (hb : Monotone b) (hc : Monotone c)
    (h : outerRoots b ⊆ outerRoots c) : parabolicLocus c hc ≤ parabolicLocus b hb := by
  rw [← lowerLocus_outerRoots hb, ← lowerLocus_outerRoots hc]
  exact lowerLocus_mono _ _ h

/-- The generators of the straight strands of a block, as positions for all strands. -/
def strandRoot {s m : ℕ} (hs : s + m ≤ n) (k : outerRoots (Fin.val : Fin m → ℕ)) : Root n 1 :=
  blockRoot hs k.1

theorem strandRoot_injective {s m : ℕ} (hs : s + m ≤ n) :
    Function.Injective (strandRoot (n := n) hs) :=
  (blockRoot hs).injective.comp Subtype.val_injective

theorem mem_range_strandRoot {s m : ℕ} (hs : s + m ≤ n) {k : Root n 1} :
    k ∈ Set.range (strandRoot hs) ↔ s ≤ k.row ∧ (k.col : ℕ) < s + m := by
  rw [← mem_range_blockRoot hs]
  refine ⟨fun ⟨l, hl⟩ => ⟨l.1, hl⟩, fun ⟨l, hl⟩ => ⟨⟨l, (Finset.mem_filter_univ _).2 ?_⟩, hl⟩⟩
  exact l.row_lt_col

theorem lowerTwist_strandRoot {s m : ℕ} (hs : s + m ≤ n) (k : outerRoots (Fin.val : Fin m → ℕ))
    (g : EquivGroup Unit n 2) :
    lowerTwist (strandRoot hs k) g = lowerTwist k.1 (blockHom Unit 2 hs g) :=
  Units.ext (by simp [lowerTwist, lowerCharacter, copyEntry, strandRoot]; rfl)

variable (h : a + r ≤ n)

/-- The points where `g` is upper triangular in the first block, among those with `g` in the
subgroup of the three blocks. -/
abbrev firstMorphism (a r n : ℕ) :
    Morphism (parabolicSpace (twoBlocks (n := n) a r) (monotone_twoBlocks a r))
      (threeSpace a r n) :=
  locusMorphism (parabolicLocus_mono (monotone_threeBlocks a r) (monotone_twoBlocks a r) fun _ hk =>
    mem_outerRoots_twoBlocks.2 fun h => mem_outerRoots_threeBlocks.1 hk (.inr h))

/-- The points where `g` is upper triangular in the last block, too. -/
abbrev lastMorphism (a r n : ℕ) : Morphism (blockSpace a r n)
    (parabolicSpace (twoBlocks (n := n) a r) (monotone_twoBlocks a r)) :=
  locusMorphism (parabolicLocus_mono (monotone_twoBlocks a r) (monotone_blockLabel a r) fun _ hk =>
    mem_outerRoots_blockLabel.2 fun h => mem_outerRoots_twoBlocks.1 hk (.inl h))

/-- The product with straight strands in the first block is a push-forward. -/
theorem exists_isUniversalInclusion_first {F₂ : (threeSpace a r n).Point → ℂ}
    (Y : MixedFactorization (threeSpace a r n) F₂)
    (e : ∀ z, -reducedPotential a ((leftProjection h).toFun z) + F₂ z = -reducedPotential n z.1)
    (e' : ∀ z, F₂ ((firstMorphism a r n).toFun z) = -reducedPotential n z.1) :
    ∃ j, (∀ v : Y.carrier, j v = strandGens a (1 ⊗ₜ 1) ⊗ₜ v) ∧
      IsUniversalInclusion (F := fun z => -reducedPotential n z.1) (firstMorphism a r n)
        (ofPotentialEqObj e' ((firstMorphism a r n).pullbackObj Y))
        (ofPotentialEqObj e (tensorObj (leftStrands h) Y)) j := by
  obtain ⟨hi, hQ⟩ := isParabolicStep (monotone_threeBlocks a r) (monotone_twoBlocks (n := n) a r)
    (fun _ hk => mem_outerRoots_twoBlocks.2 fun h => mem_outerRoots_threeBlocks.1 hk (.inr h))
    (parabolicLocus_mono _ _ fun _ hk =>
      mem_outerRoots_twoBlocks.2 fun h => mem_outerRoots_threeBlocks.1 hk (.inr h))
  have hL := (isKoszulComplex_strandGens a).isKoszulLine.pullback_inflate (left_le h)
    (leftProjection h) (lowerTwist_strandRoot (left_le h))
  refine ⟨_, fun _ => rfl, hL.isUniversalInclusion_tensor hi (fun k =>
    ⟨lowerG (strandRoot (left_le h) k), g_mem_reducedRing _ _, rfl⟩)
      (hQ (strandRoot_injective (left_le h)) fun k => ?_) (fun z k =>
        z.2 (Finset.mem_filter.1 (mem_outerRoots_twoBlocks (k := strandRoot (left_le h) k).2
          ?_)).2) Y ⟨_, neg_reducedPotential_mem, rfl⟩ e e'⟩
  · rw [mem_range_strandRoot, mem_outerRoots_twoBlocks, mem_outerRoots_threeBlocks]
    have := k.row_lt_col
    omega
  · have := (mem_range_strandRoot (left_le h)).1 ⟨k, rfl⟩
    have := (strandRoot (left_le h) k).row_lt_col
    omega

/-- The product with straight strands in the last block is a push-forward. -/
theorem exists_isUniversalInclusion_last
    {F₂ : (parabolicSpace (twoBlocks (n := n) a r) (monotone_twoBlocks a r)).Point → ℂ}
    (Y : MixedFactorization _ F₂)
    (e : ∀ z, -reducedPotential (n - (a + r))
      (((firstMorphism a r n).comp (rightProjection h)).toFun z) + F₂ z = -reducedPotential n z.1)
    (e' : ∀ z, F₂ ((lastMorphism a r n).toFun z) = -reducedPotential n z.1) :
    ∃ j, (∀ v : Y.carrier, j v = strandGens (n - (a + r)) (1 ⊗ₜ 1) ⊗ₜ v) ∧
      IsUniversalInclusion (F := fun z => -reducedPotential n z.1) (lastMorphism a r n)
        (ofPotentialEqObj e' ((lastMorphism a r n).pullbackObj Y))
        (ofPotentialEqObj e (tensorObj (((firstMorphism a r n).comp (rightProjection h)).pullbackObj
          (inflateObj (right_le h) (reducedStrands (n - (a + r))))) Y)) j := by
  obtain ⟨hi, hQ⟩ := isParabolicStep (monotone_twoBlocks a r) (monotone_blockLabel (n := n) a r)
    (fun _ hk => mem_outerRoots_blockLabel.2 fun h => mem_outerRoots_twoBlocks.1 hk (.inl h))
    (parabolicLocus_mono _ _ fun _ hk =>
      mem_outerRoots_blockLabel.2 fun h => mem_outerRoots_twoBlocks.1 hk (.inl h))
  have hL := (isKoszulComplex_strandGens (n - (a + r))).isKoszulLine.pullback_inflate (right_le h)
    ((firstMorphism a r n).comp (rightProjection h)) (lowerTwist_strandRoot (right_le h))
  refine ⟨_, fun _ => rfl, hL.isUniversalInclusion_tensor hi (fun k =>
    ⟨lowerG (strandRoot (right_le h) k), g_mem_reducedRing _ _, rfl⟩)
      (hQ (strandRoot_injective (right_le h)) fun k => ?_) (fun z k =>
        z.2 (Finset.mem_filter.1 (mem_outerRoots_blockLabel (k := strandRoot (right_le h) k).2
          ?_)).2) Y ⟨_, neg_reducedPotential_mem, rfl⟩ e e'⟩
  · rw [mem_range_strandRoot, mem_outerRoots_blockLabel, mem_outerRoots_twoBlocks]
    have := k.row_lt_col
    have := k.col.2
    omega
  · have := (mem_range_strandRoot (right_le h)).1 ⟨k, rfl⟩
    have := (strandRoot (right_le h) k).row_lt_col
    omega

theorem reducedPotential_left (z : (parabolicSpace (twoBlocks (n := n) a r)
    (monotone_twoBlocks a r)).Point) :
    reducedPotential a ((leftProjection h).toFun ((firstMorphism a r n).toFun z)) = 0 :=
  reducedPotential_eq_zero fun i j (hij : j < i) => z.2 (by
    have hi := i.2
    have : (j : ℕ) < i := hij
    unfold twoBlocks
    rw [coe_blockIndex, coe_blockIndex]
    split_ifs <;> omega)

theorem reducedPotential_right (z : (blockSpace a r n).Point) :
    reducedPotential (n - (a + r)) ((rightProjection h).toFun
      ((firstMorphism a r n).toFun ((lastMorphism a r n).toFun z))) = 0 :=
  reducedPotential_eq_zero fun i j (hij : j < i) => z.2 (by
    have : (j : ℕ) < i := hij
    unfold blockLabel
    rw [coe_blockIndex, coe_blockIndex]
    split_ifs <;> omega)

theorem sign_strandGens_one (m : ℕ) :
    (reducedStrands m).sign (strandGens m (1 ⊗ₜ 1)) = strandGens m (1 ⊗ₜ 1) :=
  (isKoszulComplex_strandGens m).isKoszulLine.pow_sign_gens_one 1

theorem paritySwap_tmul_of_even {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] {σ : A →ₗ[ℂ] A} {τ : B →ₗ[ℂ] B} {a : A} (ha : σ a = a) (b : B) :
    paritySwap σ τ (a ⊗ₜ b) = b ⊗ₜ a := by
  rw [paritySwap_tmul, ha]
  module

/-- The product with straight strands on both sides is a push-forward. -/
theorem exists_isUniversalInclusion_three
    (X₀ : MixedFactorization (inflateSpace h (reducedSpace r)) fun z => -reducedPotential r z) :
    ∃ j, (∀ v : X₀.carrier, j v = strandGens a (1 ⊗ₜ 1) ⊗ₜ[ℂ]
        (v ⊗ₜ[ℂ] strandGens (n - (a + r)) (1 ⊗ₜ 1))) ∧
      IsUniversalInclusion (F := fun z : (threeSpace a r n).Point => -reducedPotential n z.1)
        ((lastMorphism a r n).comp (firstMorphism a r n))
        (ofPotentialEqObj (fun z => congrArg Neg.neg (reducedPotential_blockPoint h z).symm)
          ((blockProjection h).pullbackObj X₀))
        (ofPotentialEqObj (neg_reducedPotential_three h) (tensorObj (leftStrands h)
          (tensorObj ((middleProjection h).pullbackObj X₀) (rightStrands h)))) j := by
  let i₁ := firstMorphism a r n
  let i₂ := lastMorphism a r n
  let X := (middleProjection h).pullbackObj X₀
  let C := rightStrands h
  have e₁ (z) : -reducedPotential r ((middleProjection h).toFun (i₁.toFun z)) +
      -reducedPotential (n - (a + r)) ((rightProjection h).toFun (i₁.toFun z)) =
        -reducedPotential n z.1 := by
    have e := neg_reducedPotential_three h (i₁.toFun z)
    rwa [reducedPotential_left, neg_zero, zero_add] at e
  have e₂ (z) : -reducedPotential r ((middleProjection h).toFun (i₁.toFun (i₂.toFun z))) =
      -reducedPotential n z.1 := by
    have e := e₁ (i₂.toFun z)
    rwa [reducedPotential_right, neg_zero, add_zero] at e
  obtain ⟨j₁, hj₁, H₁⟩ := exists_isUniversalInclusion_first h (tensorObj X C)
    (neg_reducedPotential_three h) e₁
  obtain ⟨j₂, hj₂, H₂⟩ := exists_isUniversalInclusion_last h (i₁.pullbackObj X)
    (fun z => (add_comm _ _).trans (e₁ z)) e₂
  let W (z : (parabolicSpace (twoBlocks (n := n) a r) (monotone_twoBlocks a r)).Point) : ℂ :=
    -reducedPotential n z.1
  let t : ConstantIso (ofPotentialEqObj (F' := W) (fun z => (add_comm _ _).trans (e₁ z))
      (tensorObj ((i₁.comp (rightProjection h)).pullbackObj (inflateObj (right_le h)
        (reducedStrands (n - (a + r))))) (i₁.pullbackObj X)))
      (ofPotentialEqObj (F' := W) e₁ (i₁.pullbackObj (tensorObj X C))) :=
    (ConstantIso.ofPotentialEq _ _).trans ((paritySwapIso _ _).trans
      (((ConstantIso.refl _).tensor (ConstantIso.pullbackPullback _ i₁ (rightProjection h)
        (i₁.comp (rightProjection h)) (fun _ => rfl) fun _ => rfl).symm).trans
        ((ConstantIso.pullbackTensor X C i₁).symm.trans (ConstantIso.ofPotentialEq _ _).symm)))
  let W' (z : (blockSpace a r n).Point) : ℂ := -reducedPotential n z.1
  let u : ConstantIso (ofPotentialEqObj (F' := W')
      (fun z => congrArg Neg.neg (reducedPotential_blockPoint h z).symm)
        ((blockProjection h).pullbackObj X₀))
      (ofPotentialEqObj (F' := W') e₂ (i₂.pullbackObj (i₁.pullbackObj X))) :=
    (ConstantIso.ofPotentialEq _ _).trans ((((ConstantIso.pullbackPullback X₀ i₁
      (middleProjection h) (i₁.comp (middleProjection h)) (fun _ => rfl) fun _ => rfl).pullback
        i₂).trans (ConstantIso.pullbackPullback X₀ i₂ (i₁.comp (middleProjection h))
          (blockProjection h) (fun _ => rfl) fun _ => rfl)).symm.trans
            (ConstantIso.ofPotentialEq _ _).symm)
  have H := H₂.comp_iso t
  replace H := H.comp H₁
  replace H := H.iso_comp u
  exact ⟨_, fun v : X₀.carrier => (hj₁ _).trans (congrArg (strandGens a (1 ⊗ₜ 1) ⊗ₜ ·)
    ((congrArg t.toEquiv (hj₂ v)).trans (paritySwap_tmul_of_even (sign_strandGens_one _) v))), H⟩

/-- **The push-forward of the product with straight strands** on both sides, from the subgroup of
the three blocks, is the push-forward from the points where `g` is upper triangular but for the
middle block. -/
theorem nonempty_strandProduct_iso
    {L : LargeHomotopyCategory (split := false) (threeSpace a r n)
        (fun z => -reducedPotential n z.1) ⥤
      LargeHomotopyCategory (split := false) (reducedSpace n) fun z => -reducedPotential n z}
    (adj : L ⊣ (parabolicInclusion _ (monotone_threeBlocks a r)).pullbackHomotopy)
    {L' : LargeHomotopyCategory (split := false) (blockSpace a r n)
        (fun z => -reducedPotential n z.1) ⥤
      LargeHomotopyCategory (split := false) (reducedSpace n) fun z => -reducedPotential n z}
    (adj' : L' ⊣ (parabolicInclusion _ (monotone_blockLabel a r)).pullbackHomotopy) :
    Nonempty (strandProduct h ⋙ L ≅ blockPullback h ⋙ L') := by
  obtain ⟨η, hη⟩ := exists_universal_natTrans (A := leftStrands h) (C := rightStrands h)
    (F := fun z => -reducedPotential r z) (W := fun z => -reducedPotential n z.1)
    (p := middleProjection h) (q := blockProjection h)
    (j := (lastMorphism a r n).comp (firstMorphism a r n)) (neg_reducedPotential_three h)
    (a := strandGens a (1 ⊗ₜ 1)) (sign_strandGens_one a) (strandGens (n - (a + r)) (1 ⊗ₜ 1))
    (fun _ => rfl) (fun _ => rfl)
    (fun z => congrArg Neg.neg (reducedPotential_blockPoint h z).symm)
    (exists_isUniversalInclusion_three h)
  obtain ⟨f⟩ := nonempty_comp_leftAdjoint_iso adj' adj
    (pullbackHomotopyComp ((lastMorphism a r n).comp (firstMorphism a r n))
      (parabolicInclusion _ (monotone_threeBlocks a r))) η hη
  exact ⟨(Functor.isoWhiskerLeft (inflateHomotopy h) f).symm⟩

end FurtherTheory
