import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ProductMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.TestSeesaw

/-!
# Triviality over a product with a derived point

Let functions on the stacks `J` and `Z` be constant, and let `O` have a point that detects
isomorphisms.  By the seesaw principle a sheaf on `((J × O) × Z) × E` is trivial if it is so over
that point of `O` and over one point of `J × Z`.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7 and Tag 0BF4, for schemes.

## Main results

* `LanglandsSpectral.RK1.eq_one_of_models`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open SatakeTheory.RankOne.LanglandsSpectral (hoPullback)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

section Maps

variable {k : Type u} [Field k] {W X Y V : Prestack k}

/-- A product of maps as a pair. -/
theorem map_eq_lift (f : W ⟶ X) (g : Y ⟶ V) : Prestack.prod.map f g =
    Prestack.prod.lift (Prestack.prod.fst W Y ≫ f) (Prestack.prod.snd W Y ≫ g) := rfl

/-- The first component of a pair, followed by a map. -/
theorem lift_fst_comp (f : W ⟶ X) (g : W ⟶ Y) (h : X ⟶ V) :
    Prestack.prod.lift f g ≫ Prestack.prod.fst X Y ≫ h = f ≫ h := by
  rw [← Category.assoc, Prestack.prod.lift_fst]

/-- The second component of a pair, followed by a map. -/
theorem lift_snd_comp (f : W ⟶ X) (g : W ⟶ Y) (h : Y ⟶ V) :
    Prestack.prod.lift f g ≫ Prestack.prod.snd X Y ≫ h = g ≫ h := by
  rw [← Category.assoc, Prestack.prod.lift_snd]

/-- Composition with a pair, followed by a map. -/
theorem comp_lift_comp {U : Prestack k} (e : U ⟶ W) (f : W ⟶ X) (g : W ⟶ Y)
    (h : Prestack.prod X Y ⟶ V) :
    e ≫ Prestack.prod.lift f g ≫ h = Prestack.prod.lift (e ≫ f) (e ≫ g) ≫ h := by
  rw [← Category.assoc, prod.comp_lift]

/-- A map to a product is the pair of its components. -/
theorem lift_components (f : W ⟶ Prestack.prod X Y) :
    Prestack.prod.lift (f ≫ Prestack.prod.fst X Y) (f ≫ Prestack.prod.snd X Y) = f :=
  Prestack.prod.hom_ext (Prestack.prod.lift_fst _ _) (Prestack.prod.lift_snd _ _)

/-- A composite to a product is the pair of its components. -/
theorem lift_components_comp {U : Prestack k} (e : U ⟶ W) (f : W ⟶ Prestack.prod X Y) :
    Prestack.prod.lift (e ≫ f ≫ Prestack.prod.fst X Y) (e ≫ f ≫ Prestack.prod.snd X Y) =
      e ≫ f := by
  rw [← Category.assoc, ← Category.assoc, lift_components]

/-- Constant maps stay constant. -/
theorem comp_toPoint_comp (f : W ⟶ X) (h : Prestack.point k ⟶ V) :
    f ≫ toPoint X ≫ h = toPoint W ≫ h := by
  rw [← Category.assoc, toPoint_ext (f ≫ toPoint X) (toPoint W)]

end Maps

attribute [local instance] DivisionRing.toRatAlgebra

attribute [local simp] map_eq_lift prod.comp_lift lift_fst_comp lift_snd_comp comp_toPoint_comp
  comp_lift_comp lift_components lift_components_comp Prestack.prod.lift_fst Prestack.prod.lift_snd

variable {k : Type u} [Field k] [CharZero k] {J O Z E S : Prestack k}

/-- **Triviality over the models.** -/
theorem eq_one_of_models (hJ : IsPerfectArtinStack J) [(hoPullback (toPoint J)).Full]
    [(hoPullback (toPoint J)).Faithful] (u : Prestack.point k ⟶ J)
    (hZ : IsPerfectArtinStack Z) [(hoPullback (toPoint Z)).Full]
    [(hoPullback (toPoint Z)).Faithful] (z : Prestack.point k ⟶ Z) {o : Prestack.point k ⟶ O}
    (ho : (hoPullback (Prestack.prod.lift (toPoint E ≫ o) (𝟙 E))).ReflectsIsomorphisms)
    (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ S) {c : SheafClasses (Prestack.prod S E)}
    (h : pullbackClass (Prestack.prod.map (Prestack.prod.lift (Prestack.prod.lift
      (Prestack.prod.fst J Z) (toPoint _ ≫ o)) (Prestack.prod.snd J Z) ≫ Ψ) (𝟙 E)) c = 1)
    (h' : pullbackClass (Prestack.prod.map (Prestack.prod.lift (Prestack.prod.lift
      (toPoint O ≫ u) (𝟙 O)) (toPoint O ≫ z) ≫ Ψ) (𝟙 E)) c = 1) :
    pullbackClass (Prestack.prod.map Ψ (𝟙 E)) c = 1 := by
  let σ : Prestack.prod (Prestack.prod J Z) (Prestack.prod O E) ⟶ Prestack.prod S E :=
    Prestack.prod.lift (Prestack.prod.lift (Prestack.prod.lift
      (Prestack.prod.fst _ _ ≫ Prestack.prod.fst J Z)
      (Prestack.prod.snd _ _ ≫ Prestack.prod.fst O E))
      (Prestack.prod.fst _ _ ≫ Prestack.prod.snd J Z) ≫ Ψ)
      (Prestack.prod.snd _ _ ≫ Prestack.prod.snd O E)
  let τ : Prestack.prod (Prestack.prod (Prestack.prod J O) Z) E ⟶
      Prestack.prod (Prestack.prod J Z) (Prestack.prod O E) :=
    Prestack.prod.lift (Prestack.prod.lift
      (Prestack.prod.fst _ _ ≫ Prestack.prod.fst _ _ ≫ Prestack.prod.fst J O)
      (Prestack.prod.fst _ _ ≫ Prestack.prod.snd _ _))
      (Prestack.prod.lift (Prestack.prod.fst _ _ ≫ Prestack.prod.fst _ _ ≫ Prestack.prod.snd J O)
        (Prestack.prod.snd _ _))
  have hτ : τ ≫ σ = Prestack.prod.map Ψ (𝟙 E) := by
    simp [σ, τ]
  have h₁ : pullbackClass (Prestack.prod.map (𝟙 (Prestack.prod J Z))
      (Prestack.prod.lift (toPoint E ≫ o) (𝟙 E))) (pullbackClass σ c) = 1 := by
    rw [pullbackClass_pullbackClass, ← h]
    refine congrArg (fun f => pullbackClass f c) ?_
    simp [σ]
  have h₂ : pullbackClass (Prestack.prod.map (Prestack.prod.lift (toPoint Z ≫ u) (𝟙 Z))
      (𝟙 (Prestack.prod O E))) (pullbackClass σ c) = 1 := by
    have e := eq_pullbackClass_snd_of_eq_one hZ z ho (c := pullbackClass (Prestack.prod.map
      (Prestack.prod.lift (toPoint Z ≫ u) (𝟙 Z)) (𝟙 (Prestack.prod O E))) (pullbackClass σ c)) (by
        rw [← map_one (pullbackClass (Prestack.prod.map
          (Prestack.prod.lift (toPoint Z ≫ u) (𝟙 Z)) (𝟙 E))), ← h₁]
        simp only [pullbackClass_pullbackClass]
        refine congrArg (fun f => pullbackClass f c) ?_
        simp [σ])
    rw [e, ← map_one (pullbackClass (Prestack.prod.snd Z (Prestack.prod O E))), ← h']
    refine congrArg _ ?_
    simp only [pullbackClass_pullbackClass]
    refine congrArg (fun f => pullbackClass f c) ?_
    simp [σ]
  rw [← hτ, ← pullbackClass_pullbackClass, eq_one_of_test hJ u ho hZ h₁ h₂, map_one]

/-- A class that splits over the models is trivial over `O × {y}` if its factors are. -/
theorem pullbackClass_lift_models_eq_one {Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ S} {uJ : J ⟶ S}
    {uO : O ⟶ S} {c : SheafClasses (Prestack.prod S E)} {b : SheafClasses Z}
    (hc : pullbackClass (Prestack.prod.map Ψ (𝟙 E)) c =
      pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
          Prestack.prod.fst J O ≫ uJ) (𝟙 E)) c *
        pullbackClass (Prestack.prod.map (Prestack.prod.fst (Prestack.prod J O) Z ≫
          Prestack.prod.snd J O ≫ uO) (𝟙 E)) c *
        pullbackClass (Prestack.prod.fst (Prestack.prod (Prestack.prod J O) Z) E ≫
          Prestack.prod.snd (Prestack.prod J O) Z) b)
    {y : Prestack.point k ⟶ E} (hJ : pullbackClass (Prestack.prod.lift uJ (toPoint J ≫ y)) c = 1)
    (hO : pullbackClass (Prestack.prod.lift uO (toPoint O ≫ y)) c = 1) {z : Prestack.point k ⟶ Z}
    (hz : pullbackClass z b = 1) (u : Prestack.point k ⟶ J) :
    pullbackClass (Prestack.prod.lift (Prestack.prod.lift (Prestack.prod.lift (toPoint O ≫ u) (𝟙 O))
      (toPoint O ≫ z) ≫ Ψ) (toPoint O ≫ y)) c = 1 := by
  have h := congrArg (pullbackClass (Prestack.prod.lift (Prestack.prod.lift (Prestack.prod.lift
    (toPoint O ≫ u) (𝟙 O)) (toPoint O ≫ z)) (toPoint O ≫ y))) hc
  have h₁ := pullbackClass_lift_point_eq_one hJ (toPoint O ≫ u)
  have h₂ := congrArg (pullbackClass (toPoint O)) hz
  rw [pullbackClass_pullbackClass, map_one] at h₂
  rw [Category.assoc] at h₁
  simpa [pullbackClass_pullbackClass, h₁, h₂, hO] using h

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
