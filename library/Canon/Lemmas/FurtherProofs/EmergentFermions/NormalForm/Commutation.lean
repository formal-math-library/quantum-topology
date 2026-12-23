import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Sign
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SumNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Passes

/-!
# 2-morphisms that commute with fermions

A 2-morphism between the components of two transformations commutes with an endomorphism if their
naturality squares correspond along it. In a semisimple category of endomorphisms it is enough that
it commutes with the simple ones. So a 2-morphism between transformations of the threefold tensor
product of the delooping over an Ising category commutes with everything if it does with the
fermions of the three variables.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.commutes_of_loops`: the statement for three
  variables.
* `FurtherProofs.EmergentFermions.Passes.commutes`: morphisms that pass two objects with the same
  scalar commute with all morphisms between them.
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

section General

open Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {a : M}

/-- A 2-morphism between the components of two transformations at an object commutes with an
endomorphism of it. -/
abbrev Commutes (A : θ.app a ⟶ θ'.app a) (f : a ⟶ a) : Prop :=
  F.map f ◁ A ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f

variable [∀ a b : D, Preadditive (a ⟶ b)] {A : θ.app a ⟶ θ'.app a}

/-- The values of an additive functor on a semisimple category commute with a 2-morphism if those
at simple objects do. -/
theorem commutes_of_simple {C : Type*} [Category* C] [Preadditive C] [IsPresemisimple C]
    (j : C ⥤ (a ⟶ a)) [(j ⋙ F.mapFunctor a a ⋙ postcomp _ (θ.app a)).Additive]
    (h : ∀ S, Simple S → Commutes A (j.obj S)) (X : C) : Commutes A (j.obj X) := by
  obtain ⟨n, S, β, hS, ⟨hβ⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  refine commutes_of_sum (s := Finset.univ) (fun i => j.map (e.inv ≫ β.π i))
    (fun i => j.map (β.ι i ≫ e.hom)) ?_ fun i _ => h _ (hS i)
  have h : ∑ i, (e.inv ≫ β.π i) ≫ β.ι i ≫ e.hom = 𝟙 X := by
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using
      congrArg (e.inv ≫ · ≫ e.hom) (IsBilimit.total hβ)
  have h' := congrArg (j ⋙ F.mapFunctor a a ⋙ postcomp _ (θ.app a)).map h
  rw [Functor.map_sum, Functor.map_id] at h'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
  rw [← j.map_comp]
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans

end General

namespace FurtherProofs.EmergentFermions

section Monoidal

open MonoidalCategory

variable {M : Type u} [Category.{v} M] [Preadditive M] [MonoidalCategory M]

/-- Morphisms that pass two objects with the same scalar commute with all morphisms between
them. -/
theorem Passes.commutes [Linear ℂ M] [BraidedCategory M] {s : ℂ} {X Y Z A B : M} {u : X ⟶ Z}
    {v : Y ≅ Z} {n : X ⊗ A ⟶ A ⊗ Y} {n' : X ⊗ B ⟶ B ⊗ Y} (h : Passes s u v.hom n)
    (h' : Passes s u v.hom n') (e : A ⟶ B) : X ◁ e ≫ n' = n ≫ e ▷ Y := by
  unfold Passes at *
  rw [← cancel_mono (B ◁ v.hom), Category.assoc, Category.assoc, h', ← whisker_exchange,
    reassoc_of% h, Linear.smul_comp, Linear.comp_smul, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc]

variable [MonoidalPreadditive M] {X Y Z W V : M} (p q : X ⟶ Y)

theorem add_tensor_tensor : (((p + q) ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ▷ V =
    ((p ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ▷ V + ((q ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ▷ V := by
  simp

theorem tensor_add_tensor : ((𝟙 Z ⊗ₘ (p + q)) ⊗ₘ 𝟙 W) ▷ V =
    ((𝟙 Z ⊗ₘ p) ⊗ₘ 𝟙 W) ▷ V + ((𝟙 Z ⊗ₘ q) ⊗ₘ 𝟙 W) ▷ V := by
  simp

theorem tensor_tensor_add : ((𝟙 Z ⊗ₘ 𝟙 W) ⊗ₘ (p + q)) ▷ V =
    ((𝟙 Z ⊗ₘ 𝟙 W) ⊗ₘ p) ▷ V + ((𝟙 Z ⊗ₘ 𝟙 W) ⊗ₘ q) ▷ V := by
  simp

end Monoidal

namespace FermionDelooping

open Bicategory Pseudofunctor.StrongTrans StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}
  {x y z : FermionDelooping F c}

/-- All endomorphisms of a variable commute with a 2-morphism if the fermion does. -/
theorem commutes_of_loop (hF : F.IsIsing) (hc : c.elt ≠ 1) {N : Type u₁} [Bicategory.{w₁, v₁} N]
    {G G' : N ⥤ᵖ FermionDelooping F c} {θ θ' : G ⟶ G'} {a : N} {A : θ.app a ⟶ θ'.app a}
    (j : (x ⟶ x) ⥤ (a ⟶ a)) [(j ⋙ G.mapFunctor a a ⋙ postcomp _ (θ.app a)).Additive]
    (i : j.obj (𝟙 x) ≅ 𝟙 a) (h : Commutes A (j.obj (loop F x))) (f : x ⟶ x) :
    Commutes A (j.obj f) := by
  have := (isFiniteSemisimple_hom hc x x).1.toIsPresemisimple
  refine commutes_of_simple j (fun S hS => ?_) f
  obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := (isFermion_loop hF hc x).iso_of_simple S hS
  · exact commutes_of_iso (j.mapIso e ≪≫ i).symm (commutes_id A)
  · exact commutes_of_iso (j.mapIso e).symm h

variable (F c) in
/-- The tensor product of three variables. -/
abbrev tensorTriple : (FermionDelooping F c × FermionDelooping F c) × FermionDelooping F c ⥤ᵖ
    FermionDelooping F c :=
  (((Pseudofunctor.id _).prod (Pseudofunctor.id _)).prod (Pseudofunctor.id _)).comp
    (tensorLeftAssoc (tensor (F.steps c)))

/-- **All endomorphisms of three variables commute with a 2-morphism if the fermions do.** -/
theorem commutes_of_loops (hF : F.IsIsing) (hc : c.elt ≠ 1) {G' : (FermionDelooping F c ×
      FermionDelooping F c) × FermionDelooping F c ⥤ᵖ FermionDelooping F c}
    {θ θ' : tensorTriple F c ⟶ G'} {A : θ.app ((x, y), z) ⟶ θ'.app ((x, y), z)}
    (h₁ : Commutes A ((loop F x ×ₘ 𝟙 y) ×ₘ 𝟙 z)) (h₂ : Commutes A ((𝟙 x ×ₘ loop F y) ×ₘ 𝟙 z))
    (h₃ : Commutes A ((𝟙 x ×ₘ 𝟙 y) ×ₘ loop F z)) (f : ((x, y), z) ⟶ ((x, y), z)) :
    Commutes A f := by
  let j₁ : (x ⟶ x) ⥤ (((x, y), z) ⟶ ((x, y), z)) :=
    { obj f := (f ×ₘ 𝟙 y) ×ₘ 𝟙 z
      map η := (η ×ₘ 𝟙 _) ×ₘ 𝟙 _ }
  let j₂ : (y ⟶ y) ⥤ (((x, y), z) ⟶ ((x, y), z)) :=
    { obj f := (𝟙 x ×ₘ f) ×ₘ 𝟙 z
      map η := (𝟙 _ ×ₘ η) ×ₘ 𝟙 _ }
  let j₃ : (z ⟶ z) ⥤ (((x, y), z) ⟶ ((x, y), z)) :=
    { obj f := (𝟙 x ×ₘ 𝟙 y) ×ₘ f
      map η := (𝟙 _ ×ₘ 𝟙 _) ×ₘ η }
  have hj₁ : (j₁ ⋙ (tensorTriple F c).mapFunctor _ _ ⋙ postcomp _ (θ.app _)).Additive :=
    ⟨add_tensor_tensor _ _⟩
  have hj₂ : (j₂ ⋙ (tensorTriple F c).mapFunctor _ _ ⋙ postcomp _ (θ.app _)).Additive :=
    ⟨tensor_add_tensor _ _⟩
  have hj₃ : (j₃ ⋙ (tensorTriple F c).mapFunctor _ _ ⋙ postcomp _ (θ.app _)).Additive :=
    ⟨tensor_tensor_add _ _⟩
  refine commutes_of_iso (f := j₁.obj f.1.1 ≫ j₂.obj f.1.2 ≫ j₃.obj f.2) ?_
    (commutes_comp _ _ (commutes_of_loop hF hc j₁ (Iso.refl _) h₁ _)
      (commutes_comp _ _ (commutes_of_loop hF hc j₂ (Iso.refl _) h₂ _)
        (commutes_of_loop hF hc j₃ (Iso.refl _) h₃ _)))
  exact Iso.prod (Iso.prod (whiskerLeftIso _ (λ_ _) ≪≫ ρ_ _) (λ_ _ ≪≫ ρ_ _)) (λ_ _ ≪≫ λ_ _)

end FermionDelooping

end FurtherProofs.EmergentFermions
