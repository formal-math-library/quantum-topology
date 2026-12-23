import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.MultiplicativeBundle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Classes of sheaves along maps into a product

Classes of sheaves on a product of prestacks, pulled back along pairs of maps.

## Main results

* `DerivedGeometry.Prestack.pullbackClass_lift_map`: pullback along pairs and products of maps.
* `DerivedGeometry.Prestack.pullbackClass_lift_point_eq_one`: triviality over a point of the second
  factor, moved along maps to the first.
-/

universe u

open CategoryTheory DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Q R S S' V V' : Prestack k}

omit [CharZero k] in
/-- Composition with a pair of maps. -/
theorem prod.comp_lift (h : R ⟶ Q) (f : Q ⟶ S) (g : Q ⟶ V) :
    h ≫ Prestack.prod.lift f g = Prestack.prod.lift (h ≫ f) (h ≫ g) :=
  Prestack.prod.hom_ext
    (by rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst])
    (by rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd])

/-- Pullback along a product of maps, then along a pair of maps. -/
theorem pullbackClass_lift_map (f : Q ⟶ S) (g : Q ⟶ V) (p : S ⟶ S') (q : V ⟶ V')
    (c : SheafClasses (Prestack.prod S' V')) :
    pullbackClass (Prestack.prod.lift f g) (pullbackClass (Prestack.prod.map p q) c) =
      pullbackClass (Prestack.prod.lift (f ≫ p) (g ≫ q)) c := by
  rw [pullbackClass_pullbackClass, prod.lift_map]

/-- A class that is trivial over a point of the second factor stays so along maps to the first. -/
theorem pullbackClass_lift_point_eq_one {f : Q ⟶ S} {v : Prestack.point k ⟶ V}
    {c : SheafClasses (Prestack.prod S V)}
    (h : pullbackClass (Prestack.prod.lift f (toPoint Q ≫ v)) c = 1) (g : R ⟶ Q) :
    pullbackClass (Prestack.prod.lift (g ≫ f) (toPoint R ≫ v)) c = 1 := by
  have e := congrArg (pullbackClass g) h
  rwa [map_one, pullbackClass_pullbackClass, prod.comp_lift, ← Category.assoc g,
    toPoint_ext (g ≫ toPoint Q) (toPoint R)] at e

/-- Pullback along a map of the first factor, then along a product of maps. -/
theorem pullbackClass_map_id (u : Q ⟶ S) (v : R ⟶ V) (c : SheafClasses (Prestack.prod S V)) :
    pullbackClass (Prestack.prod.map (𝟙 Q) v) (pullbackClass (Prestack.prod.map u (𝟙 V)) c) =
      pullbackClass (Prestack.prod.map u v) c := by
  rw [pullbackClass_pullbackClass, prod.map_map, Category.id_comp, Category.comp_id]

/-- Pullback along two maps of the second factor. -/
theorem pullbackClass_id_map (v : R ⟶ V) (α : V ⟶ V') (c : SheafClasses (Prestack.prod S V')) :
    pullbackClass (Prestack.prod.map (𝟙 S) v) (pullbackClass (Prestack.prod.map (𝟙 S) α) c) =
      pullbackClass (Prestack.prod.map (𝟙 S) (v ≫ α)) c := by
  rw [pullbackClass_pullbackClass, prod.map_map, Category.id_comp]

/-- Pullback along a map of the second factor, then along one of the first. -/
theorem pullbackClass_map_left (u : Q ⟶ S) (α : V ⟶ V') (c : SheafClasses (Prestack.prod S V')) :
    pullbackClass (Prestack.prod.map u (𝟙 V)) (pullbackClass (Prestack.prod.map (𝟙 S) α) c) =
      pullbackClass (Prestack.prod.map u α) c := by
  rw [pullbackClass_pullbackClass, prod.map_map, Category.id_comp, Category.comp_id]

section Trivial

variable {α : V ⟶ V'} {c : SheafClasses (Prestack.prod S V')}
  (h : pullbackClass (Prestack.prod.map (𝟙 S) α) c = 1)

include h

/-- A class that is trivial along `α` is trivial along products of maps that factor through `α`. -/
theorem pullbackClass_map_eq_one (u : Q ⟶ S) (v : R ⟶ V) :
    pullbackClass (Prestack.prod.map u (v ≫ α)) c = 1 := by
  have e := congrArg (pullbackClass (Prestack.prod.map u v)) h
  rwa [map_one, pullbackClass_pullbackClass, prod.map_map, Category.comp_id] at e

/-- A class that is trivial along `α` is trivial along pairs of maps that factor through `α`. -/
theorem pullbackClass_lift_eq_one (u : Q ⟶ S) (v : Q ⟶ V) : pullbackClass
    (Prestack.prod.lift (𝟙 Q) (v ≫ α)) (pullbackClass (Prestack.prod.map u (𝟙 V')) c) = 1 := by
  have e := congrArg (pullbackClass (Prestack.prod.lift u v)) h
  rwa [map_one, pullbackClass_lift_map, Category.comp_id, ← Category.id_comp u,
    ← Category.comp_id (v ≫ α), ← pullbackClass_lift_map] at e

end Trivial

/-- Classes over a point of the first factor, pulled back along a map to the second. -/
theorem pullbackClass_lift_point (σ : Prestack.point k ⟶ Q) (u : Q ⟶ S) (b : R ⟶ V) (α : V ⟶ V')
    (c : SheafClasses (Prestack.prod S V')) :
    pullbackClass b (pullbackClass (Prestack.prod.lift (toPoint V ≫ σ ≫ u) α) c) =
      pullbackClass (Prestack.prod.lift (toPoint R ≫ σ) (𝟙 R))
        (pullbackClass (Prestack.prod.map u (b ≫ α)) c) := by
  rw [pullbackClass_pullbackClass, prod.comp_lift, pullbackClass_lift_map, Category.id_comp,
    Category.assoc, ← Category.assoc b, toPoint_ext (b ≫ toPoint V) (toPoint R)]

omit [CharZero k] in
/-- A point of a product, through the first factor. -/
theorem prod.point_lift (σ : Prestack.point k ⟶ Prestack.prod Q R) (π : Prestack.point k ⟶ S) :
    (σ ≫ Prestack.prod.fst Q R) ≫ Prestack.prod.lift
      (Prestack.prod.lift (𝟙 Q) (toPoint Q ≫ σ ≫ Prestack.prod.snd Q R)) (toPoint Q ≫ π) =
        Prestack.prod.lift σ π := by
  rw [prod.comp_lift, prod.comp_lift, ← Category.assoc _ (toPoint Q),
    ← Category.assoc _ (toPoint Q), toPoint_ext (_ ≫ toPoint Q) (𝟙 _), Category.id_comp,
    Category.id_comp, Category.comp_id]
  exact congrArg (Prestack.prod.lift · π) (Prestack.prod.hom_ext (Prestack.prod.lift_fst _ _)
    (Prestack.prod.lift_snd _ _))

/-- The order of the factors does not matter for triviality. -/
theorem pullbackClass_eq_one_of_swap {Ψ : Prestack.prod Q R ⟶ S} {α : V ⟶ V'}
    {c : SheafClasses (Prestack.prod S V')}
    (h : pullbackClass (Prestack.prod.map
      (Prestack.prod.lift (Prestack.prod.snd R Q) (Prestack.prod.fst R Q) ≫ Ψ) α) c = 1) :
    pullbackClass (Prestack.prod.map Ψ α) c = 1 := by
  have e := congrArg (pullbackClass (Prestack.prod.map
    (Prestack.prod.lift (Prestack.prod.snd Q R) (Prestack.prod.fst Q R)) (𝟙 V))) h
  rwa [map_one, pullbackClass_pullbackClass, prod.map_map, Category.id_comp, ← Category.assoc,
    prod.comp_lift, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
    show Prestack.prod.lift (Prestack.prod.fst Q R) (Prestack.prod.snd Q R) = 𝟙 _ from
      Prestack.prod.hom_ext ((Prestack.prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((Prestack.prod.lift_snd _ _).trans (Category.id_comp _).symm), Category.id_comp] at e

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
