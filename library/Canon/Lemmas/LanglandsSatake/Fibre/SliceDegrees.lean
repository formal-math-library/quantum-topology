/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardParts
import Canon.Lemmas.LanglandsSatake.Fibre.WeightProductDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.WeightSpecialisation

/-!
# The degrees of the readings at a slice

A smooth map `p` of relative dimension one carries the part of dimension `n - e` back to that of
dimension `n - (e - 1)`, and so does the direct image from a slice. So reading a family of classes
at a slice commutes with the projections to the degrees, lowered by one on the family, and a family
whose reading has one degree has the degree below it when the reading is injective.

## Main results

* `LanglandsSatake.sliceImage_map_clopenProjection`
* `LanglandsSatake.gysinClass_degreeProjection`
* `LanglandsSatake.mem_degreeClasses_of_reading`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] (p : Z ⟶ X) (s : Γ(Z.left, ⊤)) [(sliceImage p s).Additive]

/-- **The direct image from a slice carries the projection onto a part to that onto what lies
over it.** -/
theorem sliceImage_map_clopenProjection {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    (A : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (sliceImage p s).map ((clopenProjection _ hW).app A) =
      (clopenProjection (differentialOperatorSheaf Z) (W := p.left ⁻¹ᵁ W)
        (hW.preimage p.left.continuous)).app ((sliceImage p s).obj A) := by
  exact map_clopenProjection_of_isZeroOn (sliceImage p s) hW (hW.preimage p.left.continuous) A
    (isZeroOn_of_isZero_stalkAb fun y hy => isZero_stalkAb_sliceImage p s
      (Semipurity.isZero_stalkAb_of_isZeroOn
        (isZeroOn_extendFromOpen_of_disjoint (W := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩)
          (Opens.ext (Set.inter_compl_self _)) A) hy))
    (isZeroOn_of_isZero_stalkAb fun y hy => isZero_stalkAb_sliceImage p s
      (Semipurity.isZero_stalkAb_of_isZeroOn
        (isZeroOn_extendFromOpen_of_disjoint (W := W)
          (Opens.ext (Set.compl_inter_self _)) A) hy))

variable [SmoothOfRelativeDimension 1 p.left] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)]
  {O L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {O₀ A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (γ : Ext O ((sliceImage p s).obj O₀) 1) (cls : Ext L ((sliceImage p s).obj A) 1) {e : ℤ}
  {z : ∀ n, Ext O₀ A n} {ξ : ∀ n, Ext O L n}
  (hz : ∀ n, gysinClass (sliceImage p s) γ (add_comm 1 n) (z n) = (ξ n).comp cls rfl)

include hz

/-- **Reading at a slice commutes with the projections to the degrees.** -/
theorem gysinClass_degreeProjection (n : ℕ) :
    gysinClass (sliceImage p s) γ (add_comm 1 n) (degreeProjection e O₀ A z n) =
      (degreeProjection (e - 1) O L ξ n).comp cls rfl := by
  have hW := isClosed_degreeLocus (X := X) e n
  have hW' : IsClosed ((p.left ⁻¹ᵁ degreeLocus X e n : Z.left.Opens) : Set Z.left) :=
    hW.preimage p.left.continuous
  have hp : p.left ⁻¹ᵁ degreeLocus X e n = degreeLocus Z (e - 1) n := by
    simpa using preimage_degreeLocus p 1 e n
  rw [degreeProjection_apply, degreeProjection_apply,
    Ext.comp_assoc _ _ cls (add_zero n) (zero_add 1) (by omega),
    ← clopenProjection_congr hp hW', mk₀_clopenProjection_comp hW' cls,
    ← Ext.comp_assoc _ cls _ rfl (add_zero 1) (by omega), ← hz n]
  simp only [gysinClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    sliceImage_map_clopenProjection p s hW]
  simp [Ext.comp_assoc_of_third_deg_zero]

/-- **A family whose reading has degree `e` has degree `e - 1`**, when the reading is injective. -/
theorem mem_degreeClasses_of_reading
    (hinj : ∀ n, Function.Injective fun x : Ext O L n => x.comp cls (rfl : n + 1 = n + 1))
    (he : z ∈ degreeClasses e O₀ A) : ξ ∈ degreeClasses (e - 1) O L :=
  mem_degreeClasses_iff.2 <| funext fun n => by
    have h := gysinClass_degreeProjection p s γ cls (e := e) hz n
    rw [mem_degreeClasses_iff.1 he, hz n] at h
    exact hinj n h.symm

end LanglandsSatake

end
