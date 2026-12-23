/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.OneStrand
import Canon.Lemmas.TensorCat.GCrossed.TwistDual

/-!
# The trace of a strand with a coupon and a kink

## Main results

* `FurtherTheory.GraphHQFT.scalarTrace_couponBraidHom_kink`: two strands with a coupon and a
  positive crossing have the trace of the twist followed by the colour of the coupon.
* `TensorCat.BraidedGCrossed.scalarTrace_crossedTwist_iso`: this trace does not change if the strand
  is moved by the group and its colour is replaced by an isomorphic one.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a b : G}

open FurtherTheory.GraphHQFT (transIso)

/-- An element and its inverse undo each other on the moved objects as on the others. -/
theorem compIso_unitIso_splitIso (h : a * b = 1) (h' : b * a = 1) (X : C) :
    T.compIso h (Iso.refl ((T.F a).obj X)) ((T.unitIso.app X).symm ≪≫ T.splitIso h' X) =
      (T.unitIso.app ((T.F a).obj X)).symm := by
  refine T.compIso_left_inj (one_mul a) (Z := X) (Iso.refl _) ?_
  have h₁ : T.compIso h' ((T.unitIso.app X).symm ≪≫ T.splitIso h' X) (Iso.refl _) =
      (T.unitIso.app X).symm := by
    exact (Iso.trans_assoc _ _ _).trans ((congrArg ((T.unitIso.app X).symm ≪≫ ·)
      (T.compIso_splitIso h' X)).trans (Iso.trans_refl _))
  rw [T.unitIso_compIso, T.compIso_assoc _ _ _ h (one_mul a) h' (mul_one a), h₁,
    T.compIso_unitIso]

/-- A morphism to a moved object, moved on by the inverse element. -/
theorem map_unitIso_splitIso (h : a * b = 1) (h' : b * a = 1) {X Y : C} (j : (T.F a).obj X ⟶ Y) :
    (T.F a).map (T.unitIso.inv.app X ≫ (T.splitIso h' X).hom ≫ (T.F b).map j) ≫
      (T.splitIso h Y).inv ≫ T.unitIso.hom.app Y = j := by
  have h₁ := congrArg Iso.hom (T.compIso_unitIso_splitIso h h' X)
  have h₂ := (T.mulIso h).hom.naturality j
  have h₃ := T.unitIso.hom.naturality j
  simp only [compIso, transIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Iso.refl_hom, Category.id_comp, Functor.comp_map, Functor.id_map] at h₁ h₂ h₃
  simp only [splitIso, Functor.map_comp, Category.assoc, Iso.symm_inv, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv] at h₁ ⊢
  rw [reassoc_of% h₂, h₃, reassoc_of% h₁]
  simp

end TensorCat.GroupAction

namespace TensorCat.BraidedGCrossed

open PivotalCategoryB (scalarTrace)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] (S : BraidedGCrossed k G C)

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The trace of a kink is that of the twist. -/
theorem scalarTrace_braiding {g : G} {A Y : C} (hA : S.grading.component g A) (f : Y ⟶ A)
    (u : (S.action.F g).obj A ⟶ Y) :
    scalarTrace k (f ▷ A ≫ (S.braiding g A hA A).hom ≫ u ▷ A) =
      scalarTrace k (S.crossedTwist g A hA ≫ u ≫ f) := by
  rw [PivotalCategoryB.scalarTrace_comp_comm, Category.assoc, ← comp_whiskerRight, scalarTrace,
    scalarTrace, IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
    PivotalCategoryB.rightTrace_tensor, Pivotal.rightPartialTrace_comp_right,
    crossedTwist_eq_rightPartialTrace]

omit [IsSpherical C] in
/-- The trace of the twist of a moved object is that of the twist of the object. -/
theorem scalarTrace_crossedTwist_move {g a : G} (h : g * a = 1) (h' : a * g = 1) {V : C}
    (hV : S.grading.component g V) (hA : S.grading.component g ((S.action.F a).obj V))
    (j : (S.action.F g).obj V ⟶ V) :
    scalarTrace k (S.crossedTwist g ((S.action.F a).obj V) hA ≫ (S.action.splitIso h V).inv ≫
        (S.action.splitIso h' V).hom ≫ (S.action.F a).map j) =
      scalarTrace k (S.crossedTwist g V hV ≫ j) := by
  have h₁ := S.crossedTwist_naturality g hV hA
    (S.action.unitIso.inv.app V ≫ (S.action.splitIso h' V).hom ≫ (S.action.F a).map j)
  refine Eq.trans ?_ ((PivotalCategoryB.scalarTrace_comp_comm k
    (S.crossedTwist g _ hA ≫ (S.action.splitIso h V).inv ≫ S.action.unitIso.hom.app V)
    (S.action.unitIso.inv.app V ≫ (S.action.splitIso h' V).hom ≫ (S.action.F a).map j)).trans ?_)
  · simp
  · rw [← Category.assoc, h₁, Category.assoc, S.action.map_unitIso_splitIso]

omit [IsSpherical C] in
/-- The trace of a coupon and a kink on a moved strand with an isomorphic colour. -/
theorem scalarTrace_crossedTwist_iso {g g' a : G} (hg : g' = g) (h : g' * a = 1) (h' : a * g = 1)
    {V W : C} (hV : S.grading.component g V) (hW : S.grading.component g W)
    (hA : S.grading.component g' ((S.action.F a).obj W)) (z : W ≅ V)
    (j : (S.action.F g).obj V ⟶ V) :
    scalarTrace k (S.crossedTwist g' ((S.action.F a).obj W) hA ≫ (S.action.splitIso h W).inv ≫
        (S.action.F 1).map z.hom ≫ ((S.action.splitIso h' V).hom ≫ (S.action.F a).map j) ≫
          (S.action.F a).map z.inv) =
      scalarTrace k (S.crossedTwist g V hV ≫ j) := by
  subst hg
  have h₁ := (S.action.mulIso h').inv.naturality z.hom
  simp only [Functor.comp_map] at h₁
  refine Eq.trans ?_ ((S.scalarTrace_crossedTwist_move h h' hW hA
    ((S.action.F _).map z.hom ≫ j ≫ z.inv)).trans ?_)
  · simp [GroupAction.splitIso, reassoc_of% h₁]
  · rw [← reassoc_of% S.crossedTwist_naturality _ hW hV z.hom,
      PivotalCategoryB.scalarTrace_comp_comm]
    simp

end TensorCat.BraidedGCrossed

namespace FurtherTheory.GraphHQFT

open PivotalCategoryB (scalarTrace)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] {S : BraidedGCrossed k G C} {ι : Type} {V : ι → C} {d : ι → G}
  (hV : ∀ c, S.grading.component (d c) (V c))

/-- The trace of a strand with a coupon and a kink is that of the twist and the coupon. -/
theorem scalarTrace_couponBraidHom_kink {κ : Type*} {inputs outputs : κ → List (G × ι)}
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) {c : κ} {i : ι} {a b : G}
    (hb : strandDegree d (a, i) * a = b) (h₁ : inputs c = [(b, i)]) (h₂ : outputs c = [(a, i)])
    {g : (S.action.F b).obj (V i) ⟶ (S.action.F a).obj (V i)}
    (hf : f c = (rowStrand S h₁).hom ≫ g ≫ (rowStrand S h₂).inv) (label : Fin 2 → G × ι) (h h') :
    scalarTrace k (couponBraidHom hV f [(⟨0, one_pos⟩, true)] [.inl c, .inr (a, i)] label h h') =
      scalarTrace k (S.crossedTwist (strandDegree d (a, i)) ((S.action.F a).obj (V i))
        (S.map_component a (d i) _ (hV i)) ≫ (S.action.splitIso hb (V i)).inv ≫ g) := by
  subst hb
  have key₁ : ∀ {A B D : C} (g : B ⟶ A) (c : A ⊗ A ⟶ D ⊗ A) (u : D ⟶ B),
      𝟙 _ ≫ ((B ◁ (λ_ (A ⊗ 𝟙_ C)).inv ≫ (α_ B (𝟙_ C) (A ⊗ 𝟙_ C)).inv) ≫
        (((𝟙 _ ≫ (ρ_ B).hom) ≫ g ≫ ((ρ_ A).inv ≫ 𝟙 _)) ⊗ₘ (A ◁ 𝟙 (𝟙_ C))) ≫
          ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom)) ≫
            (𝟙 _ ≫ (α_ A A (𝟙_ C)).inv ≫ (c ≫ u ▷ A) ▷ 𝟙_ C ≫ (α_ B A (𝟙_ C)).hom) ≫ 𝟙 _ =
      B ◁ (ρ_ A).hom ≫ (g ▷ A ≫ c ≫ u ▷ A) ≫ B ◁ (ρ_ A).inv := by
    intro A B D g c u
    simp [MonoidalCategory.tensorHom_def]
  have key : ∀ {r r' l : List (G × ι)} (h₁ : r = [(strandDegree d (a, i) * a, i)])
      (h₂ : r' = [(a, i)]) {f : rowObj S V r ⟶ rowObj S V r'}
      (_ : f = (rowStrand S h₁).hom ≫ g ≫ (rowStrand S h₂).inv) (h : r ++ [(a, i)] = l)
      (h' : wordRow d [((0 : Fin (2 - 1)), true)] (r' ++ [(a, i)]) = l),
      scalarTrace k (eqToHom (congrArg (rowObj S V) h.symm) ≫
        ((FieldTheoryResults.SurgeryHQFT.rowAppendIso S V r [(a, i)]).hom ≫
          (f ⊗ₘ ((S.action.F a).obj (V i) ◁ 𝟙 (𝟙_ C))) ≫
            (FieldTheoryResults.SurgeryHQFT.rowAppendIso S V r' [(a, i)]).inv) ≫
          wordHom S d V hV [((0 : Fin (2 - 1)), true)] (r' ++ [(a, i)]) ≫
            eqToHom (congrArg (rowObj S V) h')) =
        scalarTrace k (S.crossedTwist (strandDegree d (a, i)) ((S.action.F a).obj (V i))
          (S.map_component a (d i) _ (hV i)) ≫ (S.action.splitIso rfl (V i)).inv ≫ g) := by
    rintro _ _ _ rfl rfl _ rfl rfl h'
    have hu : (S.action.splitIso (rfl : strandDegree d (a, i) * a = _) (V i)).inv =
        (S.action.γ (strandDegree d (a, i)) a).hom.app (V i) := by
      simp [GroupAction.splitIso, GroupAction.mulIso, GroupAction.congrIso]
    have key₂ : ∀ {A B : C} (x : A ≅ B) (m : B ⟶ B),
        scalarTrace k (x.hom ≫ m ≫ x.inv) = scalarTrace k m := fun x m => by
      rw [PivotalCategoryB.scalarTrace_comp_comm]
      simp
    exact ((congrArg (scalarTrace k) (key₁ g _ _)).trans (key₂ (whiskerLeftIso _ (ρ_ _)) _)).trans
      ((S.scalarTrace_braiding _ g _).trans
        (congrArg (fun u => scalarTrace k (S.crossedTwist _ _ _ ≫ u ≫ g)) hu.symm))
  exact key h₁ h₂ hf h h'

end FurtherTheory.GraphHQFT
