/-
The second indicator of an object that is isomorphic to its dual.
-/
import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.FurtherTheory.RelativeModular.BasicData
import Canon.Lemmas.Semisimple.Fusion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The sign of a self-dual object

Let `V` be an object of a linear pivotal category whose endomorphisms are the scalars. When `V` is
isomorphic to its dual, every isomorphism `u : V ≅ Vᘁ` gives two pairings of `V` with itself, one
from each side, and they differ by the second Frobenius–Schur indicator of `V`, which is `1` or
`-1`. So the two pairings agree, for one or for all isomorphisms, exactly when the indicator is `1`,
and a family of simple objects has basic data exactly when the indicators of its members are `0` or
`1`.

## Main results

* `FurtherTheorems.RelativeSpherical.rightAdjointMate_comp_pivotalIso_inv`: the transpose of a morphism
  `Vᘁ ⟶ V` is the indicator times the morphism.
* `FurtherTheorems.RelativeSpherical.indicator_two_mul_self`: the square of the indicator is one.
* `FurtherTheorems.RelativeSpherical.pairing_eq_iff_indicator`: the two pairings agree exactly when the
  indicator is one.
* `FurtherTheorems.RelativeSpherical.nonempty_basicData_iff`: when a family has basic data.
-/

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur

universe w v u

namespace FurtherTheorems.RelativeSpherical

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A morphism `g : Vᘁ ⟶ W` is recovered from the morphism `𝟙 ⟶ V ⊗ W` that it gives with the
coevaluation of `V`. -/
theorem mate_coevaluation_comp (V W : C) (g : (Vᘁ : C) ⟶ W) :
    (ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ≫ V ◁ g) ≫ (α_ (Vᘁ : C) V W).inv ≫
      ε_ V (Vᘁ : C) ▷ W ≫ (λ_ W).hom = g := by
  calc
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫
          (((Vᘁ : C) ⊗ V) ◁ g ≫ ε_ V (Vᘁ : C) ▷ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ⊗≫ g := by
      rw [whisker_exchange]; monoidal
    _ = g := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable [PivotalCategoryB C]

/-- Turning the morphism `𝟙 ⟶ V ⊗ (V ⊗ 𝟙)` that a morphism `g : Vᘁ ⟶ V` gives amounts to
transposing `g`. -/
theorem rotate_coevaluation_comp (V : C) (g : (Vᘁ : C) ⟶ V) :
    rotate (η_ V (Vᘁ : C) ≫ V ◁ (g ≫ (ρ_ V).inv)) ≫ (tensorPowShift V 1).hom =
      η_ V (Vᘁ : C) ≫ V ◁ (((gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv) ≫ (ρ_ V).inv) := by
  rw [rotate, mate_coevaluation_comp]
  calc
    _ = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
          ((Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv ≫ g ▷ V) ≫ V ◁ (ρ_ V).inv := by
      simp only [tensorPowShift, tensorPow, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
      monoidal
    _ = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
          (g ▷ ((Vᘁ : C)ᘁ : C) ≫ V ◁ (PivotalCategoryB.pivotalIso V).inv) ≫
            V ◁ (ρ_ V).inv := by
      rw [whisker_exchange]
    _ = (η_ V (Vᘁ : C) ≫ V ◁ (gᘁ)) ≫ V ◁ (PivotalCategoryB.pivotalIso V).inv ≫
          V ◁ (ρ_ V).inv := by
      rw [coevaluation_comp_rightAdjointMate, Category.assoc, Category.assoc]
    _ = _ := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Transposing a morphism `g : Vᘁ ⟶ V` twice gives it back. -/
theorem rightAdjointMate_comp_pivotalIso_inv_twice (V : C) (g : (Vᘁ : C) ⟶ V) :
    (((gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv)ᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv = g := by
  have h1 : (((PivotalCategoryB.pivotalIso V).hom)ᘁ) ≫ (((PivotalCategoryB.pivotalIso V).inv)ᘁ) =
      𝟙 _ := by
    rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  have h2 : (((PivotalCategoryB.pivotalIso V).inv)ᘁ) =
      (PivotalCategoryB.pivotalIso (Vᘁ : C)).hom := by
    rw [← Category.id_comp (((PivotalCategoryB.pivotalIso V).inv)ᘁ),
      ← PivotalCategoryB.pivotalIso_rightDual_hom_comp, Category.assoc, h1, Category.comp_id]
  rw [comp_rightAdjointMate, h2, ← PivotalCategoryB.pivotalIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Rotate

section Indicator

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {V : C}

/-- When the endomorphisms of `V` are the scalars and `V` is isomorphic to its dual, the morphisms
`𝟙 ⟶ V ⊗ V` form a space of dimension one, on which the rotation is the second indicator. -/
theorem rotation_two_eq_indicator_smul (hV : ModifiedTrace.IsSimple k V) (e : V ≅ (Vᘁ : C)) :
    Module.finrank k (𝟙_ C ⟶ tensorPow V 2) = 1 ∧
      rotation k V 2 = indicator k 2 V • LinearMap.id := by
  have hrank : Module.finrank k (𝟙_ C ⟶ tensorPow V 2) = 1 := by
    change Module.finrank k (𝟙_ C ⟶ V ⊗ (V ⊗ 𝟙_ C)) = 1
    rw [← (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) V (Vᘁ : C) (V ⊗ 𝟙_ C)).finrank_eq,
      (Linear.homCongr k (ρ_ (Vᘁ : C) ≪≫ e.symm) (ρ_ V)).finrank_eq,
      ← (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (V ⟶ V) (𝟙 V)) hV).finrank_eq,
      Module.finrank_self]
  obtain ⟨v, -, hspan⟩ := finrank_eq_one_iff'.mp hrank
  obtain ⟨c, hc⟩ := hspan (rotation k V 2 v)
  have hE : rotation k V 2 = c • LinearMap.id := by
    ext w
    obtain ⟨d, rfl⟩ := hspan w
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  have := Module.finite_of_finrank_eq_succ hrank
  have hν : indicator k 2 V = c := by
    rw [indicator, hE, map_smul, LinearMap.trace_id, hrank, Nat.cast_one, smul_eq_mul, mul_one]
  exact ⟨hrank, by rw [hν, hE]⟩

/-- The transpose of a morphism `g : Vᘁ ⟶ V` is the second indicator times `g` when the
endomorphisms of `V` are the scalars and `V` is isomorphic to its dual. -/
theorem rightAdjointMate_comp_pivotalIso_inv (hV : ModifiedTrace.IsSimple k V) (e : V ≅ (Vᘁ : C))
    (g : (Vᘁ : C) ⟶ V) :
    (gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv = indicator k 2 V • g := by
  have h := LinearMap.congr_fun (rotation_two_eq_indicator_smul hV e).2
    (η_ V (Vᘁ : C) ≫ V ◁ (g ≫ (ρ_ V).inv))
  have h' : η_ V (Vᘁ : C) ≫ V ◁ (((gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv) ≫ (ρ_ V).inv) =
      η_ V (Vᘁ : C) ≫ V ◁ ((indicator k 2 V • g) ≫ (ρ_ V).inv) := by
    rw [← rotate_coevaluation_comp, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
    exact h
  have h1 := mate_coevaluation_comp V (V ⊗ 𝟙_ C)
    (((gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv) ≫ (ρ_ V).inv)
  rw [h', mate_coevaluation_comp] at h1
  exact ((cancel_mono (ρ_ V).inv).mp h1).symm

/-- The square of the second indicator is one for an object that is isomorphic to its dual and whose
endomorphisms are the scalars. -/
theorem indicator_two_mul_self (hV : ModifiedTrace.IsSimple k V) (e : V ≅ (Vᘁ : C)) :
    indicator k 2 V * indicator k 2 V = 1 := by
  have h := rightAdjointMate_comp_pivotalIso_inv_twice V e.inv
  rw [rightAdjointMate_comp_pivotalIso_inv hV e (((e.inv)ᘁ) ≫ _),
    rightAdjointMate_comp_pivotalIso_inv hV e, smul_smul] at h
  refine hV.1 ?_
  change (indicator k 2 V * indicator k 2 V) • 𝟙 V = (1 : k) • 𝟙 V
  rw [← e.hom_inv_id, ← Linear.comp_smul, h, one_smul]

/-- An isomorphism of `V` with its dual gives the same pairing of `V` with itself from both sides
exactly when the second indicator of `V` is one. -/
theorem pairing_eq_iff_indicator (hV : ModifiedTrace.IsSimple k V) (u : V ≅ (Vᘁ : C)) :
    u.hom ▷ V ≫ ε_ V (Vᘁ : C) = V ◁ u.hom ≫ (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫
        ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ↔ indicator k 2 V = 1 := by
  have hinv : ((u.hom)ᘁ) ≫ ((u.inv)ᘁ) = 𝟙 _ := by
    rw [← comp_rightAdjointMate, u.inv_hom_id, rightAdjointMate_id]
  have h : indicator k 2 V • ((PivotalCategoryB.pivotalIso V).hom ≫ ((u.hom)ᘁ)) = u.hom := by
    rw [← cancel_mono u.inv, u.hom_inv_id, Linear.smul_comp, ← Linear.comp_smul,
      ← rightAdjointMate_comp_pivotalIso_inv hV u, Category.assoc, reassoc_of% hinv, Iso.hom_inv_id]
  rw [FurtherTheory.familyIso_iff]
  refine ⟨fun h1 => hV.1 ?_, fun h1 => by rwa [h1, one_smul, eq_comm] at h⟩
  rw [← h1] at h
  change indicator k 2 V • 𝟙 V = (1 : k) • 𝟙 V
  rw [← u.hom_inv_id, ← Linear.smul_comp, h, one_smul]

/-- The second indicator is zero when there is no non-zero morphism from the dual. -/
theorem indicator_two_eq_zero (hV : ∀ f : (Vᘁ : C) ⟶ V, f = 0) : indicator k 2 V = 0 := by
  have : Subsingleton ((Vᘁ : C) ⟶ V) := ⟨fun f g => (hV f).trans (hV g).symm⟩
  have : Subsingleton (𝟙_ C ⟶ tensorPow V 2) :=
    ((Linear.homCongr k (ρ_ (Vᘁ : C)) (ρ_ V)).symm.trans
      (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) V (Vᘁ : C)
        (V ⊗ 𝟙_ C))).toEquiv.symm.subsingleton
  rw [indicator, Subsingleton.elim (rotation k V 2) 0, map_zero]

/-- A family of simple objects that is closed under duals, without non-zero morphisms between
different members, has basic data exactly when the second indicators of its members are `0` or
`1`. -/
theorem nonempty_basicData_iff {I : Type*} {V : I → C} (hs : ∀ i, ModifiedTrace.IsSimple k (V i))
    (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) (hd : ∀ i, ∃ j, Nonempty (V i ≅ ((V j)ᘁ : C))) :
    Nonempty (FurtherTheory.BasicData k V) ↔
      ∀ i, indicator k 2 (V i) = 0 ∨ indicator k 2 (V i) = 1 := by
  rw [FurtherTheory.nonempty_basicData_iff hs h0 hd]
  refine ⟨fun h i => ?_, fun h i ⟨e⟩ =>
    ⟨e, (pairing_eq_iff_indicator (hs i) e).2 ((h i).resolve_left fun hi => ?_)⟩⟩
  · by_cases hi : Nonempty (V i ≅ ((V i)ᘁ : C))
    · obtain ⟨u, hu⟩ := h i hi
      exact .inr ((pairing_eq_iff_indicator (hs i) u).1 hu)
    · obtain ⟨j, ⟨e⟩⟩ := hd i
      obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso e
      refine .inl (indicator_two_eq_zero fun f => ?_)
      rw [← cancel_epi w.hom, Limits.comp_zero]
      exact h0 j i (fun hij => hi ⟨hij ▸ e⟩) _
  · have := indicator_two_mul_self (hs i) e
    rw [hi, zero_mul] at this
    exact zero_ne_one this

end Indicator

end FurtherTheorems.RelativeSpherical
