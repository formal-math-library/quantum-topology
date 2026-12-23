import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ProductMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.TestSeesaw

/-!
# An atlas of one degree of the Picard stack detects triviality over a derived point

The line bundles of one degree on a curve are the product of a scheme and `pt/𝔾ₘ`, on which
functions are constant.  So by the seesaw principle a sheaf on the product of a derived point with
them is trivial if it is so at the closed point and along the scheme.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7, for the seesaw principle.

## Main results

* `LanglandsSpectral.RK1.eq_one_of_coordinates`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass
  pullbackClass_pullbackClass pullbackClass_sheafClass exists_sheafClass_eq
  eq_pullbackClass_snd_of_eq_one toPoint_ext prod.comp_lift pullbackClass_lift_map)
open DerivedGeometry.Prestack (toPoint IsPerfectArtinStack isLocalAlong_prodMap
  underlyingPullback_id)
open SatakeTheory.RankOne.LanglandsSpectral (hoPullback)
open LanglandsSpectral.RankOne (bijective_pullbackClass_of_isLocalAlong)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {O Z E F A : Prestack k}

/-- Pullback of classes along a map for which all derived stacks are local is bijective. -/
theorem bijective_pullbackClass {Y W : Prestack k} {f : Y ⟶ W}
    (h : ∀ V : Over (animatedAlgebras k), IsDerivedStack V → IsLocalAlong f.hom V) :
    Function.Bijective (pullbackClass f) :=
  bijective_pullbackClass_of_isLocalAlong h

/-- **Triviality over a derived point** of a sheaf on its product with a prestack `E` that has the
derived stack `F × Z`, where functions on `Z` are constant. -/
theorem eq_one_of_coordinates (hZ : IsPerfectArtinStack Z) [(hoPullback (toPoint Z)).Full]
    [(hoPullback (toPoint Z)).Faithful] (z : Prestack.point k ⟶ Z) {o : Prestack.point k ⟶ O}
    (ho : (hoPullback (Prestack.prod.lift (toPoint F ≫ o) (𝟙 F))).ReflectsIsomorphisms)
    {κ : E ⟶ Prestack.prod F Z}
    (hκ : ∀ V : Over (animatedAlgebras k), IsDerivedStack V → IsLocalAlong κ.hom V) {α : A ⟶ E}
    (hα : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsLocalAlong (α ≫ κ ≫ Prestack.prod.fst F Z).hom V)
    {c : SheafClasses (Prestack.prod O E)}
    (h₀ : pullbackClass (Prestack.prod.lift (toPoint E ≫ o) (𝟙 E)) c = 1)
    (h₁ : pullbackClass (Prestack.prod.map (𝟙 O) α) c = 1) : c = 1 := by
  obtain ⟨c, rfl⟩ := (bijective_pullbackClass (f := Prestack.prod.map (𝟙 O) κ)
    fun V hV => isLocalAlong_prodMap O hκ hV).2 c
  let σ : Prestack.prod Z (Prestack.prod O F) ⟶ Prestack.prod O (Prestack.prod F Z) :=
    Prestack.prod.lift (Prestack.prod.snd _ _ ≫ Prestack.prod.fst O F)
      (Prestack.prod.lift (Prestack.prod.snd _ _ ≫ Prestack.prod.snd O F) (Prestack.prod.fst _ _))
  let τ : Prestack.prod O (Prestack.prod F Z) ⟶ Prestack.prod Z (Prestack.prod O F) :=
    Prestack.prod.lift (Prestack.prod.snd _ _ ≫ Prestack.prod.snd F Z)
      (Prestack.prod.lift (Prestack.prod.fst _ _) (Prestack.prod.snd _ _ ≫ Prestack.prod.fst F Z))
  have hτ : τ ≫ σ = 𝟙 _ := by
    refine Prestack.prod.hom_ext ?_ (Prestack.prod.hom_ext ?_ ?_)
    all_goals simp only [σ, τ, prod.comp_lift, ← Category.assoc, Prestack.prod.lift_fst,
      Prestack.prod.lift_snd, Category.id_comp]
  have hf : pullbackClass (Prestack.prod.lift (toPoint (Prestack.prod F Z) ≫ o) (𝟙 _)) c = 1 := by
    refine (bijective_pullbackClass hκ).1 ?_
    rw [map_one, ← h₀, pullbackClass_pullbackClass, pullbackClass_lift_map, prod.comp_lift,
      ← Category.assoc, toPoint_ext (κ ≫ toPoint _) (toPoint E), Category.comp_id,
      Category.comp_id, Category.id_comp]
  have e := eq_pullbackClass_snd_of_eq_one hZ z ho (c := pullbackClass σ c) (by
    have h := congrArg (pullbackClass (Prestack.prod.lift (Prestack.prod.snd Z F)
      (Prestack.prod.fst Z F))) hf
    rw [map_one, pullbackClass_pullbackClass] at h
    rw [← h, pullbackClass_pullbackClass]
    refine congrArg (fun f => pullbackClass f c)
      (Prestack.prod.hom_ext ?_ (Prestack.prod.hom_ext ?_ ?_))
    all_goals
      simp only [σ, prod.comp_lift, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
        Category.comp_id]
      simp only [← Category.assoc, Prestack.prod.map_snd, Prestack.prod.map_fst]
      simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, toPoint_ext (_ ≫ toPoint F)])
  have hb : pullbackClass (Prestack.prod.lift (toPoint (Prestack.prod O F) ≫ z) (𝟙 _))
      (pullbackClass σ c) = 1 := by
    refine (bijective_pullbackClass fun V hV => isLocalAlong_prodMap O hα hV).1 ?_
    let ν : Prestack.prod O A ⟶ Prestack.prod Z (Prestack.prod O F) := Prestack.prod.lift
      (Prestack.prod.snd O A ≫ α ≫ κ ≫ Prestack.prod.snd F Z)
      (Prestack.prod.map (𝟙 O) (α ≫ κ ≫ Prestack.prod.fst F Z))
    have h := congrArg (pullbackClass ν) e
    rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass ν, Prestack.prod.lift_snd] at h
    rw [map_one, ← h, ← h₁, pullbackClass_pullbackClass]
    have hν₁ : ν ≫ Prestack.prod.fst Z _ = Prestack.prod.snd O A ≫ α ≫ κ ≫ Prestack.prod.snd F Z :=
      Prestack.prod.lift_fst _ _
    have hν₂ : ν ≫ Prestack.prod.snd Z _ =
        Prestack.prod.map (𝟙 O) (α ≫ κ ≫ Prestack.prod.fst F Z) := Prestack.prod.lift_snd _ _
    have hσ : σ ≫ Prestack.prod.snd O _ = Prestack.prod.lift (Prestack.prod.snd Z _ ≫
      Prestack.prod.snd O F) (Prestack.prod.fst Z _) := Prestack.prod.lift_snd _ _
    rw [Prestack.prod.map_map, Category.id_comp]
    refine congrArg (fun f => pullbackClass f c)
      (Prestack.prod.hom_ext ?_ (Prestack.prod.hom_ext ?_ ?_))
    · rw [Category.assoc, show σ ≫ Prestack.prod.fst O _ = Prestack.prod.snd Z _ ≫
        Prestack.prod.fst O F from Prestack.prod.lift_fst _ _, ← Category.assoc, hν₂,
        Prestack.prod.map_fst, Prestack.prod.map_fst]
    · rw [Prestack.prod.map_snd, Category.assoc ν, hσ, Category.assoc, Prestack.prod.lift_fst,
        ← Category.assoc, hν₂, Prestack.prod.map_snd, Category.assoc, Category.assoc]
    · rw [Prestack.prod.map_snd, Category.assoc ν, hσ, Category.assoc, Prestack.prod.lift_snd, hν₁,
        Category.assoc, Category.assoc]
  rw [hb, map_one] at e
  have h := congrArg (pullbackClass τ) e
  rw [pullbackClass_pullbackClass, hτ, map_one] at h
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, underlyingPullback_id] at h
  exact (congrArg _ h).trans (map_one _)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
