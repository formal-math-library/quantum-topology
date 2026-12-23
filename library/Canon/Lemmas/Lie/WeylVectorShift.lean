import Canon.Lemmas.RootSystem.LongestReflection
import Canon.Lemmas.Lie.WeightLattice
import Canon.Lie.VermaModule

/-!
# The Weyl vector moved by the Weyl group

* `LieAlgebra.IsKilling.smul_halfSumPos_sub_mem_rootLattice`: `w ρ - ρ` lies in the root lattice.
* `LieAlgebra.IsKilling.smul_halfSumPos_eq_neg`: an element that sends every positive root to a
  negative root sends `ρ` to `-ρ`.
* `LieAlgebra.IsKilling.ofIdx_smul_halfSumPos`: a simple reflection sends `ρ` to `ρ - α_i`.
-/

noncomputable section

open LieModule Module

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

open scoped Classical in
/-- The Weyl vector moved by an element of the Weyl group, as half the sum of the images of the
positive roots. -/
theorem smul_halfSumPos (w : (rootSystem H).weylGroup) :
    w • halfSumPos H b =
      (2 : K)⁻¹ • ∑ α : H.root with b.IsPos α, (rootSystem H).root (w • α) := by
  have hroot : ∀ α, (rootSystem H).root (w • α) = w • (rootSystem H).root α := fun α =>
    ((rootSystem H).weylGroup_apply_root w α).symm
  change RootPairing.Equiv.weightHom (rootSystem H) w.1 (halfSumPos H b) = _
  rw [halfSumPos, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun α _ => (hroot α).symm)

open scoped Classical in
/-- `w ρ - ρ` is the sum of the negative roots among the images of the positive roots under `w`. -/
theorem smul_halfSumPos_sub (w : (rootSystem H).weylGroup) :
    w • halfSumPos H b - halfSumPos H b =
      ∑ α : H.root with b.IsPos α ∧ ¬ b.IsPos (w • α), (rootSystem H).root (w • α) := by
  rw [smul_halfSumPos, halfSumPos]
  refine (smul_sub _ _ _).symm.trans ?_
  erw [b.sum_isPos_root_smul_sub w]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul]
  norm_num

/-- `w ρ - ρ` lies in the root lattice. -/
theorem smul_halfSumPos_sub_mem_rootLattice (w : (rootSystem H).weylGroup) :
    w • halfSumPos H b - halfSumPos H b ∈ rootLattice H := by
  classical
  rw [smul_halfSumPos_sub]
  exact sum_mem fun α _ => root_mem_rootLattice H _

/-- An element that sends every positive root to a negative root sends `ρ` to `-ρ`. -/
theorem smul_halfSumPos_eq_neg {w : (rootSystem H).weylGroup}
    (hw : ∀ α : H.root, b.IsPos α → ¬ b.IsPos (w • α)) :
    w • halfSumPos H b = -halfSumPos H b := by
  classical
  have h := smul_halfSumPos_sub H b w
  have hf : ({α : H.root | b.IsPos α ∧ ¬ b.IsPos (w • α)} : Finset H.root) =
      ({α : H.root | b.IsPos α} : Finset H.root) :=
    Finset.filter_congr fun α _ => ⟨And.left, fun hα => ⟨hα, hw α hα⟩⟩
  have h2 : ∑ α : H.root with b.IsPos α, (rootSystem H).root (w • α) =
      (2 : K) • (w • halfSumPos H b) := by
    rw [smul_halfSumPos, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [hf, h2, two_smul] at h
  generalize w • halfSumPos H b = x at h ⊢
  generalize halfSumPos H b = y at h ⊢
  linear_combination (norm := module) -h

/-- A simple reflection sends `ρ` to `ρ - α_i`. -/
theorem ofIdx_smul_halfSumPos {i : H.root} (hi : i ∈ b.support) :
    RootPairing.weylGroup.ofIdx (rootSystem H) i • halfSumPos H b =
      halfSumPos H b - (rootSystem H).root i := by
  classical
  have h := smul_halfSumPos_sub H b (RootPairing.weylGroup.ofIdx (rootSystem H) i)
  have hf : ({α : H.root | b.IsPos α ∧
      ¬ b.IsPos (RootPairing.weylGroup.ofIdx (rootSystem H) i • α)} : Finset H.root) = {i} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hα, hn⟩ => by_contra fun hne => hn (hα.reflectionPerm hi hne), ?_⟩
    rintro rfl
    refine ⟨RootPairing.Base.isPos_of_mem_support hi, ?_⟩
    exact fun hp => (RootPairing.Base.IsPos.neg_iff_not b α).1 hp
      (RootPairing.Base.isPos_of_mem_support hi)
  rw [hf, Finset.sum_singleton] at h
  have hr : (rootSystem H).root (RootPairing.weylGroup.ofIdx (rootSystem H) i • i) =
      -(rootSystem H).root i :=
    ((rootSystem H).root_reflectionPerm i i).trans ((rootSystem H).reflection_apply_self i)
  rw [hr, sub_eq_iff_eq_add] at h
  rw [h]
  abel

end LieAlgebra.IsKilling

end
