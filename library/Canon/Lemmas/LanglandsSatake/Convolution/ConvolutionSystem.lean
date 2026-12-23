/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.Convolution
import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.SatakeTheory.CohomologyNotions.SpreadMap

/-!
# The convolution of two members as a module on the affine Grassmannian

Natural isomorphisms of the members of the products with the convolutions of the members are
isomorphisms of the products with the convolutions as modules on the affine Grassmannian.

## Main results

* `LanglandsSatake.exists_convolutionSystem_isos`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedCategory LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [MonoidalCategory (ρ.SatakeCategory P)]
  {e : ∀ (A B : ρ.SatakeCategory P) (a b : ℕ),
    (singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ⟶
      ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)}

/-- **The members of the products as modules on the affine Grassmannian.** -/
theorem exists_convolutionSystem_isos
    {S : ∀ a b : ℕ, SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤
        StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)}
    (hS : ∀ [∀ n, Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))]
      (a b : ℕ), S a b = convolution ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj
        (homologyFunctor _ 0 ⋙
          StableSystemCat.ofLevel k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) b))
    (he : ∀ A B, ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ → IsIso (e A B a b))
    (hn : ∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
      (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
      (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
      (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
      StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
      StableSystem.Hom.mk hs = (f ⊗ₘ g).hom → ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ →
        (singleFunctor _ 0).map (hs.1 b) ≫ e A' B' a b =
          e A B a b ≫ ((convolution ρ a b).map (fs.1 b)).app _ ≫
            ((convolution ρ a b).obj _).map (gs.1 a)) :
    ∃ p : ∀ (A B : ρ.SatakeCategory P) (a b : ℕ), (A ⊗ B).obj ⟶
        ((S a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a),
      (∀ A B, ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ →
        (singleFunctor _ 0).essImage
            (((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)) ∧
          IsIso (p A B a b)) ∧
      (∀ {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B')
        (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
        (gs : StableSystem.compatibleFamilies k B.obj B'.obj),
        StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
        ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ →
          (f ⊗ₘ g).hom ≫ p A' B' a b =
            p A B a b ≫ ((S a b).map (fs.1 b)).app _ ≫
              ((S a b).obj _).map (gs.1 a)) ∧
      ∀ {A A' B B' : ρ.SatakeCategory P} (h : A ⊗ B ⟶ A' ⊗ B')
        (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
        StableSystem.Hom.mk hs = h.hom → ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ → ∀ u v,
          h.hom ≫ p A' B' a b =
            p A B a b ≫ ((S a b).map u).app _ ≫
              ((S a b).obj _).map v →
          (singleFunctor _ 0).map (hs.1 b) ≫ e A' B' a b =
            e A B a b ≫ ((convolution ρ a b).map u).app _ ≫ ((convolution ρ a b).obj _).map v := by
  have (n : ℕ) : (pushforwardDModule (ρ.ambientInclusion n k)).Faithful :=
    have := ρ.isClosedImmersion_ambientInclusion n k
    ⟨fun {A B} _ _ h => (bijective_map_pushforwardDModule _ A B).1 h⟩
  have (n : ℕ) : Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :=
    ⟨SheafOfModules.unit _⟩
  obtain rfl : S = fun a b => convolution ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj
      (homologyFunctor _ 0 ⋙
        StableSystemCat.ofLevel k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) b) :=
    funext₂ fun a b => hS a b
  have hmap : ∀ (A A' B B' : ρ.SatakeCategory P) (a b : ℕ)
      (u : StableSystem.obj A.obj b ⟶ StableSystem.obj A'.obj b)
      (v : StableSystem.obj B.obj a ⟶ StableSystem.obj B'.obj a),
      ((convolution ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj (homologyFunctor _ 0 ⋙
          StableSystemCat.ofLevel k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) b)).map
            u).app (StableSystem.obj B.obj a) ≫
          ((convolution ρ a b ⋙ (Functor.whiskeringRight _ _ _).obj (homologyFunctor _ 0 ⋙
            StableSystemCat.ofLevel k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) b)).obj
              (StableSystem.obj A'.obj b)).map v =
        (StableSystemCat.ofLevel k (fun n => pushforwardDModule (ρ.ambientInclusion n k)) b).map
          ((homologyFunctor _ 0).map (((convolution ρ a b).map u).app (StableSystem.obj B.obj a) ≫
            ((convolution ρ a b).obj (StableSystem.obj A'.obj b)).map v)) := fun _ _ _ _ a b u v =>
    ((StableSystemCat.ofLevel k _ b).congr_map (Functor.map_comp _ _ _)).trans
      (Functor.map_comp _ _ _) |>.symm
  choose N hN using he
  choose N' hN' using hn
  exact ⟨fun A B a b => StableSystemCat.spreadMap (singleFunctorCompHomologyFunctorIso _ 0)
    (e A B a b), fun A B => ⟨N A B + StableSystem.start (A ⊗ B).obj, fun a b ha hb =>
      have := hN A B a b (by omega) (by omega)
      ⟨⟨_, ⟨asIso (e A B a b)⟩⟩, StableSystemCat.isIso_spreadMap _ _ (by omega)⟩⟩,
    fun {A A' B B'} f g fs gs hf hg =>
      (StableSystem.Hom.mk_surjective (f ⊗ₘ g).hom).elim fun hs hh => hs.2.elim fun m hm =>
        ⟨N' A A' B B' f g fs gs hs hf hg hh + m + StableSystem.start (A ⊗ B).obj +
          StableSystem.start (A' ⊗ B').obj, fun a b ha hb =>
            (StableSystemCat.comp_spreadMap _ (by omega) (by omega) hh (fun i hi => hm i (by omega))
              (hN' A A' B B' f g fs gs hs hf hg hh a b (by omega) (by omega))).trans
                (congrArg (_ ≫ ·) (hmap A A' B B' a b _ _).symm)⟩,
    fun {A A' B B'} h hs hh => hs.2.elim fun m hm =>
      ⟨N A' B' + m + StableSystem.start (A ⊗ B).obj + StableSystem.start (A' ⊗ B').obj,
        fun a b ha hb u v huv =>
          have := hN A' B' a b (by omega) (by omega)
          StableSystemCat.map_comp_eq_of_comp_spreadMap _ (by omega) (by omega) hh
            (fun i hi => hm i (by omega))
              (huv.trans (congrArg (_ ≫ ·) (hmap A A' B B' a b _ _)))⟩⟩

end LanglandsSatake

end
