/-
Associativity of the product of homology classes of three diagrams in strips.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.ChainAssoc
import Canon.Lemmas.FurtherProofs.SplitProduct.SideMap

/-!
# Associativity of the product on homology

The products of chains of three diagrams in strips agree at zero and so on homology, where the
translations act by the maps of the moved diagrams.

* `KhovanovStudies.LasagnaAlgebra.specialMul_assoc`: on chains at zero.
* `KhovanovStudies.LasagnaAlgebra.mul_assoc_shift`: **on homology.**
-/

open GlFoam FoamCat FloerLinks
open FurtherProofs.SplitProduct (Beside cycles classOf classOf_induction homologyMap_classOf
  specialChain_induction)
open FurtherProofs.LasagnaAlgebra (shiftPlane)
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} (k : Type) [CommRing k]
variable {D₁ D₂ D₁₂ D₃ E V : DrawnDiagram} {w : ℝ} (B₀ : Beside D₁ D₂ D₁₂)
  (B₁ : Beside ((shiftPlane (-w, 0)).diagram D₁₂) D₃ E)
  (B' : Beside ((shiftPlane (-w, 0)).diagram D₂) D₃ V)
  (B₂ : Beside D₁ ((shiftPlane (w, 0)).diagram V) ((shiftPlane (w, 0)).diagram E))
  (hw : 0 ≤ w) (hs : IsStripSpanned N D₂ w)

set_option maxHeartbeats 1000000 in
-- the instances of modules of chains at zero and their quotients are long to compare
include hw hs in
/-- The products of chains at zero of three diagrams in strips agree. -/
theorem specialMul_assoc {i₁ i₂ i₃ i₁₂ i₂₃ n : ℤ} (h₁₂ : i₁ + i₂ = i₁₂) (h₁ : i₁₂ + i₃ = n)
    (h₂₃ : i₂ + i₃ = i₂₃) (h₂ : i₁ + i₂₃ = n) (x : D₁.SpecialChain N ℤ k i₁)
    (y : D₂.SpecialChain N ℤ k i₂) (z : D₃.SpecialChain N ℤ k i₃) :
    ((shiftPlane (w, 0)).movedMap N E).specialMap k n (B₁.specialMul N k h₁
        (((shiftPlane (-w, 0)).movedMap N D₁₂).specialMap k i₁₂ (B₀.specialMul N k h₁₂ x y)) z) =
      B₂.specialMul N k h₂ x (((shiftPlane (w, 0)).movedMap N V).specialMap k i₂₃
        (B'.specialMul N k h₂₃
          (((shiftPlane (-w, 0)).movedMap N D₂).specialMap k i₂ y) z)) := by
  induction x using specialChain_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' e e' => simp only [map_add, LinearMap.add_apply, e, e']
  | tmul a x =>
    induction y using specialChain_induction with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' e e' => simp only [map_add, LinearMap.add_apply, e, e']
    | tmul b y =>
      induction z using specialChain_induction with
      | zero => simp only [map_zero]
      | add z z' e e' => simp only [map_add, e, e']
      | tmul c z =>
        rw [B₀.specialMul_tmul, GradedChainMap.specialMap_tmul_mk, B₁.specialMul_tmul,
          GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk, B'.specialMul_tmul,
          GradedChainMap.specialMap_tmul_mk, B₂.specialMul_tmul, mul_assoc]
        exact congrArg ((a * (b * c)) ⊗ₜ[ℤ] ·) (congrArg Submodule.Quotient.mk
          (chainMul_assoc B₀ B₁ B' B₂ h₁₂ h₁ h₂₃ h₂ hw hs x y z))

set_option maxHeartbeats 1000000 in
-- the instances of modules of chains at zero and their quotients are long to compare
include hw hs in
/-- **The products of homology classes of three diagrams in strips agree.** -/
theorem mul_assoc_shift (x : KhR N k D₁) (y : KhR N k D₂) (z : KhR N k D₃) :
    ((shiftPlane (w, 0)).movedMap N E).homologyMap k (B₁.mul N k
        (((shiftPlane (-w, 0)).movedMap N D₁₂).homologyMap k (B₀.mul N k x y)) z) =
      B₂.mul N k x (((shiftPlane (w, 0)).movedMap N V).homologyMap k
        (B'.mul N k (((shiftPlane (-w, 0)).movedMap N D₂).homologyMap k y) z)) := by
  induction x using classOf_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' e e' => simp only [map_add, LinearMap.add_apply, e, e']
  | single i j cx =>
    induction y using classOf_induction with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' e e' => simp only [map_add, LinearMap.add_apply, e, e']
    | single i' j' cy =>
      induction z using classOf_induction with
      | zero => simp only [map_zero]
      | add z z' e e' => simp only [map_add, e, e']
      | single i'' j'' cz =>
        rw [B₀.mul_classOf, homologyMap_classOf, B₁.mul_classOf, homologyMap_classOf,
          homologyMap_classOf, B'.mul_classOf, homologyMap_classOf]
        exact B₂.classOf_eq_mul k (by omega) (by omega) _ _ _
          (specialMul_assoc k B₀ B₁ B' B₂ hw hs rfl rfl rfl (by omega) cx.1 cy.1 cz.1)

end KhovanovStudies.LasagnaAlgebra
