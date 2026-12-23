/-
Separable monads on graded objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Graded
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanLinear

/-!
# Separable monads on graded objects

A separable monad on a graded object splits below. The object through which it splits is covered by
the same labelled points, followed by the left adjoint of the splitting.

* `FurtherProofs.EmergentFermions.exists_adjunctions_comp`: covers followed by an adjunction.
* `FurtherProofs.EmergentFermions.separableMonadsSplit_graded`: the splitting.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- **A cover by adjunctions followed by an adjunction whose counit has a section** is a cover by
adjunctions. -/
theorem exists_adjunctions_comp (k : Type*) [Field k] {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    {b c : B} {J : Type*} [Fintype J] {e : J → B} {g : ∀ j, e j ⟶ b} {h : ∀ j, b ⟶ e j}
    (adj : ∀ j, g j ⊣ h j) (s : ∀ j, 𝟙 b ⟶ h j ≫ g j) (hs : ∑ j, s j ≫ (adj j).counit = 𝟙 (𝟙 b))
    {l : b ⟶ c} {r : c ⟶ b} (adj' : l ⊣ r) {s' : 𝟙 c ⟶ r ≫ l} (hs' : s' ≫ adj'.counit = 𝟙 (𝟙 c)) :
    ∃ (adj'' : ∀ j, g j ≫ l ⊣ r ≫ h j) (s'' : ∀ j, 𝟙 c ⟶ (r ≫ h j) ≫ g j ≫ l),
      ∑ j, s'' j ≫ (adj'' j).counit = 𝟙 (𝟙 c) := by
  have := HigherFusion.precomp_additive k c r
  have := HigherFusion.postcomp_additive k b l
  have hsum : ∑ j, r ◁ ((s j ≫ (adj j).counit) ▷ l) = 𝟙 (r ≫ 𝟙 b ≫ l) :=
    ((postcomp b l ⋙ precomp c r).map_sum (fun j => s j ≫ (adj j).counit) Finset.univ).symm.trans
      ((congrArg (fun t => r ◁ (t ▷ l)) hs).trans ((postcomp b l ⋙ precomp c r).map_id _))
  refine ⟨fun j => (adj j).comp adj', fun j => s' ⊗≫ r ◁ s j ▷ l ⊗≫ 𝟙 _, ?_⟩
  have key (j : J) : (s' ⊗≫ r ◁ s j ▷ l ⊗≫ 𝟙 _) ≫ ((adj j).comp adj').counit =
      (s' ≫ r ◁ (λ_ l).inv) ≫ r ◁ ((s j ≫ (adj j).counit) ▷ l) ≫ r ◁ (λ_ l).hom ≫ adj'.counit := by
    change _ ≫ Adjunction.compCounit (adj j) adj' = _
    simp only [Adjunction.compCounit]
    bicategory
  rw [Finset.sum_congr rfl fun j _ => key j, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hsum,
    Category.id_comp, Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp, hs']

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {K : Type w} [Monoid K] (R : StepRelation (EndMonoidal MC.tensorUnit.unit) K) [R.IsAdditive]
  (hC : IsFusionTwoCategory k MC)

/-- **Separable monads on graded objects split.** -/
theorem separableMonadsSplit_graded : SeparableMonadsSplit (graded R hC.isLinear).Obj := by
  intro X p hp ⟨c, h₁, h₂, h₃⟩
  have := hC.isLinear.toLocallyLinear
  let := Restriction.monObjHom X p
  obtain ⟨b, l, r, D, hD⟩ := hC.isFiniteSemisimpleTwoCategory.separableMonadsSplit X.obj
    (Restriction.Hom.hom p) ⟨Restriction.Cell.val c, congrArg Restriction.Cell.val h₁,
      congrArg Restriction.Cell.val h₂, congrArg Restriction.Cell.val h₃⟩
  let t : GradedMark R X.obj := X.mark
  obtain ⟨adj, σ, hσ⟩ := t.exists_adjunctions
  have hl (i j) : R.IsStep (t.label i) (t.label j) (t.point i ≫ l ≫ r ≫ t.back j) :=
    GradedMark.isStep_of_homMk_eq (p.mem i j) (Ho.homMk_congr
      (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso D.ψ _)))
  have hr (i j) : R.IsStep (t.label i) (t.label j) ((t.point i ≫ l) ≫ r ≫ t.back j) :=
    GradedMark.isStep_of_homMk_eq (hl i j) (Ho.homMk_congr (α_ _ _ _))
  let Y : (graded R hC.isLinear).Obj := ⟨b,
    { index := t.index
      label := t.label
      point := fun i => t.point i ≫ l
      back := fun i => r ≫ t.back i
      isStep := hr
      exists_adjunctions :=
        exists_adjunctions_comp k adj σ hσ D.adj (IsSplitEpi.id D.adj.counit) }⟩
  let L : X ⟶ Y := ⟨l, hl⟩
  let S : Y ⟶ X := ⟨r, hr⟩
  refine ⟨Y, L, S, ⟨⟨⟨D.adj.unit⟩, ⟨D.adj.counit⟩, Restriction.Cell.ext D.adj.left_triangle,
    Restriction.Cell.ext D.adj.right_triangle⟩, Restriction.iso D.ψ, Restriction.Cell.ext D.unit_ψ,
    Restriction.Cell.ext D.mul_ψ⟩, ?_⟩
  exact IsSplitEpi.mk' ⟨⟨section_ D.adj.counit⟩, Restriction.Cell.ext (IsSplitEpi.id D.adj.counit)⟩

end FurtherProofs.EmergentFermions
