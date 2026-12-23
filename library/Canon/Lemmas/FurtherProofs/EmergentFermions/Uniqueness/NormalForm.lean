import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Associator

/-!
# Comparisons of tensor products with the same signs

Automorphisms of the tensor product of the delooping over an Ising category pass the fermions of
both variables as the braiding does, up to signs. Automorphisms with the same signs are isomorphic
if their components at the points are.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.commutes_of_pairLoops`: all endomorphisms
  commute with a 2-morphism if the fermions do.
* `FurtherProofs.EmergentFermions.FermionDelooping.exists_isoFamily_of_tensorSigns`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}

namespace FermionDelooping

open Bicategory Pseudofunctor.StrongTrans StepDelooping TensorComparison

variable (F c) in
/-- The tensor product of two variables. -/
abbrev tensorPair : FermionDelooping F c × FermionDelooping F c ⥤ᵖ FermionDelooping F c :=
  ((Pseudofunctor.id _).prod (Pseudofunctor.id _)).comp (tensor (F.steps c))

/-- **All endomorphisms of two variables commute with a 2-morphism if the fermions do.** -/
theorem commutes_of_pairLoops (hF : F.IsIsing) (hc : c.elt ≠ 1) {x y : FermionDelooping F c}
    {G' : FermionDelooping F c × FermionDelooping F c ⥤ᵖ FermionDelooping F c}
    {θ θ' : tensorPair F c ⟶ G'} {A : θ.app (x, y) ⟶ θ'.app (x, y)}
    (h₁ : Commutes A (loop F x ×ₘ 𝟙 y)) (h₂ : Commutes A (𝟙 x ×ₘ loop F y)) (f : (x, y) ⟶ (x, y)) :
    Commutes A f := by
  let j₁ : (x ⟶ x) ⥤ ((x, y) ⟶ (x, y)) :=
    { obj f := f ×ₘ 𝟙 y
      map η := η ×ₘ 𝟙 _ }
  let j₂ : (y ⟶ y) ⥤ ((x, y) ⟶ (x, y)) :=
    { obj f := 𝟙 x ×ₘ f
      map η := 𝟙 _ ×ₘ η }
  have hj₁ : (j₁ ⋙ (tensorPair F c).mapFunctor _ _ ⋙ Bicategory.postcomp _ (θ.app _)).Additive :=
    ⟨fun {X Y} p q => by
      change ((mor p + mor q) ⊗ₘ 𝟙 (𝟙_ M)) ▷ Hom.obj (θ.app (x, y)) =
        (mor p ⊗ₘ 𝟙 (𝟙_ M)) ▷ Hom.obj (θ.app (x, y)) + (mor q ⊗ₘ 𝟙 (𝟙_ M)) ▷ Hom.obj (θ.app (x, y))
      simp⟩
  have hj₂ : (j₂ ⋙ (tensorPair F c).mapFunctor _ _ ⋙ Bicategory.postcomp _ (θ.app _)).Additive :=
    ⟨fun {X Y} p q => by
      change (𝟙 (𝟙_ M) ⊗ₘ (mor p + mor q)) ▷ Hom.obj (θ.app (x, y)) =
        (𝟙 (𝟙_ M) ⊗ₘ mor p) ▷ Hom.obj (θ.app (x, y)) + (𝟙 (𝟙_ M) ⊗ₘ mor q) ▷ Hom.obj (θ.app (x, y))
      simp⟩
  refine commutes_of_iso (f := j₁.obj f.1 ≫ j₂.obj f.2) ?_
    (commutes_comp _ _ (commutes_of_loop hF hc j₁ (Iso.refl _) h₁ _)
      (commutes_of_loop hF hc j₂ (Iso.refl _) h₂ _))
  exact Iso.prod (Bicategory.rightUnitor _) (Bicategory.leftUnitor _)

omit [TensorCat.IsFusion ℂ M] in
/-- The tensor product sends 1-morphisms between different classes to zero. -/
theorem isZero_tensorPair {X Y : FermionDelooping F c × FermionDelooping F c} (f : X ⟶ Y)
    (h : (cls X.1, cls X.2) ≠ (cls Y.1, cls Y.2)) : IsZero (Hom.obj ((tensorPair F c).map f)) := by
  by_cases h₁ : cls X.1 = cls Y.1
  · refine isZero_tensor_right _ ((isZero_iff _).1 (isZero_of_cls_ne f.2 fun h₂ => h ?_))
    rw [h₁, h₂]
  · exact isZero_tensor_left ((isZero_iff _).1 (isZero_of_cls_ne f.1 h₁)) _

/-- **Comparisons of the tensor product with the same signs are isomorphic** if their components at
the points are. -/
theorem exists_isoFamily_of_tensorSigns (hF : F.IsIsing) (hc : c.elt ≠ 1)
    {θ θ' : tensorPair F c ⟶ (tensor (F.steps c)).comp (Pseudofunctor.id _)}
    {l₁ l₂ l₁' l₂' : K → K → ZMod 2} (h : TensorSigns θ l₁ l₂) (h' : TensorSigns θ' l₁' l₂')
    (h₁ : ∀ k l, l₁ k l = l₁' k l) (h₂ : ∀ k l, l₂ k l = l₂' k l)
    (e : ∀ γ δ : K ⧸ c.subgroup, Nonempty (θ.app (point F γ, point F δ) ≅
      θ'.app (point F γ, point F δ))) :
    ∃ m : ∀ X, θ.app X ≅ θ'.app X, ∀ {X Y : FermionDelooping F c × FermionDelooping F c}
      (f : X ⟶ Y), (tensorPair F c).map f ◁ (m Y).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (m X).hom ▷ _ := by
  obtain rfl := funext₂ h₁
  obtain rfl := funext₂ h₂
  choose r _ _ using fun y => exists_pointRetraction hF (c := c) y
  refine Exists.imp (fun m hm => hm.1) (exists_isoFamily_of_points (θ := θ) (θ' := θ')
    (cls := fun X => (cls X.1, cls X.2)) (R := fun γ => (point F γ.1, point F γ.2))
    (fun γ => by simp [cls_point]) (fun X => (r X.1).prod (r X.2))
    (fun f hf _ g => (isZero_iff _).2 (isZero_tensor_left (isZero_tensorPair f hf) _))
    (fun γ => (e γ.1 γ.2).some) fun γ => commutes_of_pairLoops hF hc ?_ ?_)
  · exact Passes.commutes (u := (ρ_ (F.line 1)).hom) (v := ρ_ (F.line 1)) (h.first _ _)
      (h'.first _ _) _
  · exact Passes.commutes (u := (λ_ (F.line 1)).hom) (v := λ_ (F.line 1)) (h.second _ _)
      (h'.second _ _) _

end FermionDelooping

end FurtherProofs.EmergentFermions
