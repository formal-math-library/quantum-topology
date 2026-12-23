/-
The homology of a summand injects into that of a block sum.
-/
import Canon.Lemmas.Grid.Torsion.BlockSumComplex
import Canon.Lemmas.Grid.Torsion.FullCollapse

/-!
# The homology of a summand in that of a block sum

Let the block sum of two knot diagrams in normal form have its block states glued from a state of
the first diagram and one of the inner lines of the second.  Gluing with an inner cycle commutes
with the differentials, the functional that is one on the cycle and kills boundaries takes it
back, and the block states inject on homology.  So the collapsed homology of the first diagram
injects into that of the sum, and its torsion order is at most the one of the sum.

## Main results

* `Grid.Diagram.exists_injective_collapsedHomology_blockSum`: the injection.
* `Grid.Diagram.powTorsionOrder_markedMinusHomology_le_blockSum`: the comparison of the orders.
-/

open Fin Polynomial

namespace Grid

namespace Diagram

variable {o k : ℕ} {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

/-- A glued chain lies on the block states. -/
theorem blockProj_glueStates (w : States (o + 1)) (v : States k) :
    blockProj o k (glueStates o k w v) = glueStates o k w v := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single x p =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single y q => rw [glueStates_single, blockProj_single, if_pos (isBlockState_blockPerm x y)]

/-- A functional on the inner states gives a map from the states of a block sum to those of the
first diagram. -/
theorem exists_glueStates_retraction (φ : States k →ₗ[(ZMod 2)[X]] (ZMod 2)[X]) :
    ∃ r : States (o + 1 + k) →ₗ[(ZMod 2)[X]] States (o + 1),
      ∀ w v, r (glueStates o k w v) = φ v • w := by
  refine ⟨Finsupp.linearCombination (ZMod 2)[X] (Function.extend
    (fun p : Equiv.Perm (Fin (o + 1)) × Equiv.Perm (Fin k) => blockPerm p.1 p.2)
    (fun p => φ (Finsupp.single p.2 1) • Finsupp.single p.1 1) 0), fun w v => ?_⟩
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, smul_add]
  | single x p =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_smul]
    | single y q =>
      rw [glueStates_single, Finsupp.linearCombination_single]
      rw [Function.Injective.extend_apply (fun a b h => Prod.ext (blockPerm_inj.1 h).1
        (blockPerm_inj.1 h).2) _ _ (x, y), ← Finsupp.smul_single_one y q,
        ← Finsupp.smul_single_one x p, map_smul, smul_smul, smul_smul, smul_eq_mul]
      congr 1
      ring

/-- The retraction carries the differential of the block states to that of the first diagram. -/
theorem map_totalOp_blockProj (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    {φ : States k →ₗ[(ZMod 2)[X]] (ZMod 2)[X]} (hφ : ∀ y, φ (innerOp (shiftIndex G₂) y) = 0)
    {r : States (o + 1 + k) →ₗ[(ZMod 2)[X]] States (o + 1)}
    (hr : ∀ w v, r (glueStates o k w v) = φ v • w) (a : States (o + 1 + k)) :
    r ((blockSum G₁ h₂).totalOp 0 (blockProj o k a)) =
      G₁.totalOp 0 (r (blockProj o k a)) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s p =>
    rw [blockProj_single]
    split_ifs with hs
    · obtain ⟨x, y, rfl⟩ := exists_eq_blockPerm hs
      rw [show Finsupp.single (blockPerm x y) p =
          glueStates o k (Finsupp.single x p) (Finsupp.single y 1) by
          rw [glueStates_single, mul_one],
        totalOp_glueStates h₁ h₂, map_add, hr, hr, hr, hφ, zero_smul, add_zero, map_smul]
    · simp

/-- An injection of collapsed homology from the models, for the marks at all columns of a
diagram of the size `n = l' + 1`. -/
private theorem exists_injective_of_eq {l l' n : ℕ} (h : l' + 1 = n) (G : Diagram (l + 1))
    (G' : Diagram n) (f : States (l + 1) →ₗ[(ZMod 2)[X]] States n)
    (hf : ∀ z, f (G.totalOp 0 z) = G'.totalOp 0 (f z))
    (hinj : ∀ z, G.totalOp 0 z = 0 → f z ∈ LinearMap.range (G'.totalOp 0) →
      z ∈ LinearMap.range (G.totalOp 0)) :
    ∃ F : G.collapsedHomology id →ₗ[ZMod 2] G'.collapsedHomology (Fin.cast h),
      Function.Injective F ∧
        ∀ ξ, F (G.collapsedVar id ξ) = G'.collapsedVar (Fin.cast h) (F ξ) := by
  subst h
  exact exists_injective_collapsedHomology G G' f hf hinj

/-- **The homology of the first summand injects into that of a block sum** of knot diagrams,
with all columns marked. -/
theorem exists_injective_collapsedHomology_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    (hG₁ : ∀ i j, G₁.next.SameCycle i j) (hG₂ : ∀ i j, G₂.next.SameCycle i j) :
    ∃ F : G₁.collapsedHomology id →ₗ[ZMod 2]
        (blockSum G₁ h₂).collapsedHomology (Fin.cast (Nat.add_right_comm o k 1)),
      Function.Injective F ∧
        ∀ ξ, F (G₁.collapsedVar id ξ) = (blockSum G₁ h₂).collapsedVar _ (F ξ) := by
  obtain ⟨z, φ, hdz, hφ, hz⟩ :=
    h₂.isInsertion_shiftIndex.exists_inner_generator (sameCycle_next_shiftIndex hG₂)
  obtain ⟨r, hr⟩ := exists_glueStates_retraction (o := o) φ
  refine exists_injective_of_eq _ G₁ _ ((glueStates o k).flip z) (fun w => ?_)
    fun w hw ⟨u, hu⟩ => ?_
  · simp only [LinearMap.flip_apply, totalOp_glueStates h₁ h₂, hdz, map_zero, add_zero]
  · rw [LinearMap.flip_apply] at hu
    obtain ⟨a, ha, hda⟩ := (isInsertion_blockSum h₁ h₂).exists_blockState_preimage
      (sameCycle_next_blockSum h₂ hG₁ hG₂) u (by rw [hu, blockProj_glueStates])
    have h := map_totalOp_blockProj h₁ h₂ hφ hr a
    rw [ha, hda, hu, hr, hz, one_smul] at h
    exact ⟨r a, h.symm⟩

/-- **The torsion order of a summand is at most that of a block sum** of knot diagrams. -/
theorem powTorsionOrder_markedMinusHomology_le_blockSum (h₁ : G₁.IsBlockLeft)
    (h₂ : G₂.IsBlockRight) (hG₁ : ∀ i j, G₁.next.SameCycle i j)
    (hG₂ : ∀ i j, G₂.next.SameCycle i j) :
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G₁.markedMinusHomology (ZMod 2) (fun _ => 1) ![0]) ≤
      Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        ((blockSum G₁ h₂).markedMinusHomology (ZMod 2) (fun _ => 1)
          ![Fin.cast (Nat.add_right_comm o k 1) 0]) := by
  obtain ⟨F, hF, hv⟩ := exists_injective_collapsedHomology_blockSum h₁ h₂ hG₁ hG₂
  have hone : ∀ {n : ℕ} (a : Fin n), (![a] : Fin 1 → Fin n) = fun _ => a := fun a =>
    funext fun i => Matrix.cons_val_fin_one a _ i
  rw [hone, hone]
  exact powTorsionOrder_markedMinusHomology_le_of_injective G₁ (blockSum G₁ h₂)
    (m := id) (m' := Fin.cast (Nat.add_right_comm o k 1)) Function.injective_id
    (Fin.cast_injective _) (fun t => G₁.comp_eq_comp_iff.2 (hG₁ _ _))
    (fun t => (blockSum G₁ h₂).comp_eq_comp_iff.2 (sameCycle_next_blockSum h₂ hG₁ hG₂ _ _))
    F hF hv

end Diagram

end Grid
