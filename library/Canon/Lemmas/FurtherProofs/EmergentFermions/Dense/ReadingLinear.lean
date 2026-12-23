/-
The functors of a covered reading are linear.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Reading

/-!
# Covered readings are linear

2-morphisms into a covered object are determined after the 1-morphisms back to the given objects. So
the functors of a covered reading are linear if those between the given objects are.

## Main results

* `FurtherProofs.EmergentFermions.ObjectCover.eq_of_whiskerRight_back`: 2-morphisms into a covered
  object.
* `FurtherProofs.EmergentFermions.Reading.additive_point`,
  `FurtherProofs.EmergentFermions.Reading.linear_point`: the functors of a covered reading are
  additive and linear if the given pseudofunctor is.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {ι : Type u₃} {R : ι → M} (k : Type w) [Field k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

include k in
/-- 2-morphisms into a value agree if they agree after the 1-morphisms of a cover. -/
theorem ObjectCover.eq_of_whiskerRight_back {F : M ⥤ᵖ D} {X : M} (c : ObjectCover R X)
    (hc : c.Splits F) {T : D} {x y : T ⟶ F.obj X} {u v : x ⟶ y}
    (h : ∀ n, u ▷ F.map (c.back n) = v ▷ F.map (c.back n)) : u = v := by
  have e (u : x ⟶ y) : u ▷ F.map (𝟙 X) = ∑ n, x ◁ F.map₂ (c.sec n) ≫
      u ▷ F.map (c.back n ≫ c.point n) ≫ y ◁ F.map₂ (c.ret n) := by
    have hs : ∑ n, F.map₂ (c.sec n ≫ c.ret n) = 𝟙 _ := hc
    rw [← Category.comp_id (u ▷ _), ← Bicategory.whiskerLeft_id, ← hs, whiskerLeft_sum (k := k),
      Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [PrelaxFunctor.map₂_comp, Bicategory.whiskerLeft_comp, ← whisker_exchange_assoc]
  have e' (u : x ⟶ y) (n : c.index) : u ▷ F.map (c.back n ≫ c.point n) =
      x ◁ (F.mapComp _ _).hom ≫ (α_ _ _ _).inv ≫ u ▷ F.map (c.back n) ▷ F.map (c.point n) ≫
        (α_ _ _ _).hom ≫ y ◁ (F.mapComp _ _).inv := by
    have h' := whisker_exchange u (F.mapComp (c.back n) (c.point n)).hom
    rw [whiskerRight_comp] at h'
    rw [reassoc_of% h', whiskerLeft_hom_inv, Category.comp_id]
  have e₀ : u ▷ F.map (𝟙 X) = v ▷ F.map (𝟙 X) := by simp only [e, e', h]
  rw [← whiskerRight_iff, ← cancel_epi (x ◁ (F.mapId X).hom), whisker_exchange, e₀,
    whisker_exchange]

namespace Reading

variable {K : ObjectFunctor R D} {P : Reading K} (c : ObjectCover (ofObject K) P)
  (hc : c.Splits (target K))

omit [∀ a b : D, Preadditive (a ⟶ b)] in
/-- The value of a functor of a reading, after a 1-morphism of readings. -/
theorem point_map_whiskerRight {Q : Reading K} (f : P ⟶ Q) {i : ι} {x y : R i ⟶ P.obj}
    (η : x ⟶ y) : (P.point i).map η ▷ Hom.image f =
      (Hom.square f x).hom ≫ (Q.point i).map (η ▷ Hom.map f) ≫ (Hom.square f y).inv := by
  rw [← Hom.square_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

variable [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

include hc k

/-- The functors of a covered reading are additive. -/
theorem additive_point (hK : ∀ i j, (K.map i j).Additive) (i : ι) : (P.point i).Additive where
  map_add {x y η θ} := c.eq_of_whiskerRight_back k hc fun n => by
    have := hK i (c.obj n)
    change (P.point i).map (η + θ) ▷ Hom.image (c.back n) =
      ((P.point i).map η + (P.point i).map θ) ▷ Hom.image (c.back n)
    rw [LocallyLinear.add_whiskerRight (k := k), point_map_whiskerRight, point_map_whiskerRight,
      point_map_whiskerRight, LocallyLinear.add_whiskerRight (k := k),
      CategoryTheory.Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The functors of a covered reading are linear. -/
theorem linear_point (hK : ∀ i j, (K.map i j).Linear k) (i : ι) : (P.point i).Linear k where
  map_smul {x y} η r := c.eq_of_whiskerRight_back k hc fun n => by
    have := hK i (c.obj n)
    change (P.point i).map (r • η) ▷ Hom.image (c.back n) =
      (r • (P.point i).map η) ▷ Hom.image (c.back n)
    rw [LocallyLinear.smul_whiskerRight, point_map_whiskerRight, point_map_whiskerRight,
      LocallyLinear.smul_whiskerRight, CategoryTheory.Functor.map_smul, Linear.smul_comp,
      Linear.comp_smul]

end Reading

end FurtherProofs.EmergentFermions

end
