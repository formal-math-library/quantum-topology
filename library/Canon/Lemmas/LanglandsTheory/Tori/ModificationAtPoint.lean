import Canon.ClassicalLanglands.GraphsComplement
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetTranslate
import Canon.Lemmas.LanglandsTheory.Tori.ModificationClass

/-!
# Modifications of line bundles at a moving point of a curve

A modification of a line bundle on `X × S` at an `S`-point `x` of the curve, of position `a - b`,
twists it by that multiple of the graph of `x`: in classes, `M = L · O(x) ^ (a - b)`.

## Main results

* `LanglandsTheory.mk_eq_mk_mul_graphIdealClass_zpow`: the class of a modification at a point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Autoduality

namespace LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))}

/-- The complement of the graph of one point is the complement of the image of its graph. -/
theorem range_graphsComplementι_single [IsSeparated X.hom] (x : S ⟶ X) :
    Set.range (graphsComplementι fun _ : PUnit.{1} => x).left.base =
      (Set.range (lift x (𝟙 S)).left.base)ᶜ := by
  have e : (lift x (𝟙 S)).left = Limits.pullback.lift x.left (𝟙 S.left) (by simp) := by
    apply Limits.pullback.hom_ext
    · exact (congrArg CommaMorphism.left (lift_fst x (𝟙 S))).trans
        (Limits.pullback.lift_fst _ _ _).symm
    · exact (congrArg CommaMorphism.left (lift_snd x (𝟙 S))).trans
        (Limits.pullback.lift_snd _ _ _).symm
  refine (Scheme.Opens.range_ι (graphsComplementOpens fun _ : PUnit.{1} => x)).trans ?_
  ext y
  refine (mem_graphsComplementOpens (fun _ : PUnit.{1} => x) y).trans ?_
  rw [Set.mem_compl_iff, e]
  exact ⟨fun h => h PUnit.unit, fun h _ => h⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **The class of a modification at a point**: if `L` and `M` are isomorphic off the graph of `x`
and near it `f ^ b` times a generator of `L` goes to `f ^ a` times a generator of `M`, for a local
equation `f` of the graph, then `M` is `L` twisted by `a - b` times `x`. -/
theorem mk_eq_mk_mul_graphIdealClass_zpow (x : S ⟶ X) {L M : (X ⊗ S).left.Modules}
    (hL : L.IsInvertible) (hM : M.IsInvertible)
    (e : (Scheme.Modules.pullback (graphsComplementι fun _ : PUnit.{1} => x).left).obj L ≅
      (Scheme.Modules.pullback (graphsComplementι fun _ : PUnit.{1} => x).left).obj M) {a b : ℕ}
    (hloc : ∀ y ∈ Set.range (lift x (𝟙 S)).left.base,
      ∃ (V : (X ⊗ S).left.Opens) (l : Γ(L, V)) (m : Γ(M, V))
        (q : Γ(idealModule (lift x (𝟙 S)).left, V)), y ∈ V ∧ IsGenerator L l ∧ IsGenerator M m ∧
          IsGenerator (idealModule (lift x (𝟙 S)).left) q ∧
          e.hom.app ((graphsComplementι fun _ : PUnit.{1} => x).left ⁻¹ᵁ V)
              (pullbackSectionHom (graphsComplementι fun _ : PUnit.{1} => x).left L le_rfl
                (idealFun (lift x (𝟙 S)).left q ^ b • l)) =
            pullbackSectionHom (graphsComplementι fun _ : PUnit.{1} => x).left M le_rfl
              (idealFun (lift x (𝟙 S)).left q ^ a • m)) :
    Scheme.LineClass.mk M hM =
      Scheme.LineClass.mk L hL * (graphIdealClass x)⁻¹ ^ ((a : ℤ) - b) := by
  have h : Scheme.LineClass.mk L hL * graphIdealClass x ^ b =
      Scheme.LineClass.mk M hM * graphIdealClass x ^ a :=
    mk_mul_pow_eq_of_modification (DetCohomology.isInvertible_idealModule_section (lift_left_snd x))
      (range_graphsComplementι_single x) hL hM e hloc
  rw [inv_zpow, ← zpow_neg, neg_sub, zpow_sub, zpow_natCast, zpow_natCast,
    ← mul_assoc, h, mul_inv_cancel_right]

end LanglandsTheory

end
