/-
Finite free modules over power series with an action, as official topologically free modules.
-/
import Mathlib.CategoryTheory.Iso
import Canon.Hadic.Module
import Canon.Lemmas.FormalHom.Coordinates
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.Hadic.ModuleRestrict

/-!
# Actions on free modules of finite rank over power series

An official topologically free module over an algebra `A` is given by a module `V` of constant terms
and stands for the module `V[[h]]` of formal series. The proofs take any free module `M` of finite
rank over `k⟦X⟧` with an action of `A`. A basis identifies `M` with such a module `V[[h]]`.

## Main definitions

* `Published2.Links.SeriesModule.basis`: a basis of `V` as a basis of `V[[h]]`.
* `Published2.Links.SeriesModule.coordinates`: a finite free module as a module `V[[h]]`.
* `Published2.Links.SeriesModule.ofLinear`: the official morphism of a linear map of the modules of
  formal series.
* `Published2.Links.SeriesModule.ofAction`: the official module of an action.
* `Published2.Links.SeriesModule.mapHom`: the morphism of a linear map that commutes with actions.
-/

noncomputable section

universe u v

open CategoryTheory PowerSeries
open FormalHom (Series)
open Hadic (TopologicallyFreeModule)

namespace Published2.Links.SeriesModule

section Basis

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] {ι : Type*} [Finite ι]

/-- A finite basis of `V` is a basis of `V[[h]]`, as constant series. -/
def basis (b : Module.Basis ι k V) : Module.Basis ι k⟦X⟧ (Series V) :=
  .ofEquivFun (.ofBijective (Series.coord b)
    ⟨Series.coord_injective b, fun _ => Series.exists_coord_eq b fun _ => Set.toFinite _⟩)

/-- The vectors of the basis. -/
theorem basis_apply (b : Module.Basis ι k V) (i : ι) :
    basis b i = Series.mk (Pi.single 0 (b i)) := by
  classical
  rw [basis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
  exact (Series.coord_single b i).symm

variable (k) in
/-- A free module of finite rank over `k⟦X⟧` is the module of formal series over the free module on
a basis. -/
def coordinates (M : Type*) [AddCommGroup M] [Module k⟦X⟧ M] [Module.Free k⟦X⟧ M]
    [Module.Finite k⟦X⟧ M] :
    M ≃ₗ[k⟦X⟧] Series (Module.Free.ChooseBasisIndex k⟦X⟧ M →₀ k) :=
  (Module.Free.chooseBasis k⟦X⟧ M).equiv (basis (.ofRepr (.refl k _))) (.refl _)

end Basis

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

section Linear

/-- A series of linear maps commutes with two series of endomorphisms when its map does. -/
theorem intertwines_iff {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : ℕ → (V →ₗ[k] W)} {x : Hadic.FormalSeries (Module.End k V)}
    {y : Hadic.FormalSeries (Module.End k W)} :
    Hadic.Intertwines f x y ↔
      Series.ofHom f ∘ₗ Series.endAlgEquiv x = Series.endAlgEquiv y ∘ₗ Series.ofHom f := by
  rw [Hadic.Intertwines, ← Series.ofHom_injective.eq_iff, Series.ofHom_comp, Series.ofHom_comp]
  rfl

variable {X Y : TopologicallyFreeModule k A}

/-- A morphism is determined by its map of the modules of formal series. -/
theorem hom_ext {f g : X ⟶ Y} (h : Series.ofHom f.1 = Series.ofHom g.1) : f = g :=
  Subtype.ext (Series.ofHom_injective h)

/-- The morphism of a linear map of the modules of formal series that commutes with the actions. -/
def ofLinear (f : Series X.V →ₗ[k⟦X⟧] Series Y.V)
    (hf : ∀ a, f ∘ₗ Series.endAlgEquiv (X.ρ a) = Series.endAlgEquiv (Y.ρ a) ∘ₗ f) : X ⟶ Y :=
  ⟨(Series.ofHom_surjective f).choose, fun a => intertwines_iff.2 <| by
    rw [(Series.ofHom_surjective f).choose_spec, hf]⟩

/-- The map of the morphism. -/
theorem ofHom_ofLinear (f : Series X.V →ₗ[k⟦X⟧] Series Y.V)
    (hf : ∀ a, f ∘ₗ Series.endAlgEquiv (X.ρ a) = Series.endAlgEquiv (Y.ρ a) ∘ₗ f) :
    Series.ofHom (ofLinear f hf).1 = f :=
  (Series.ofHom_surjective f).choose_spec

/-- The isomorphism of a linear equivalence that commutes with the actions. -/
def isoOfLinear (f : Series X.V ≃ₗ[k⟦X⟧] Series Y.V)
    (hf : ∀ a v, f (Series.endAlgEquiv (X.ρ a) v) = Series.endAlgEquiv (Y.ρ a) (f v)) : X ≅ Y where
  hom := ofLinear f.toLinearMap fun a => LinearMap.ext (hf a)
  inv := ofLinear f.symm.toLinearMap fun a => LinearMap.ext fun v => f.injective <| by
    simp [hf]
  hom_inv_id := hom_ext <| by
    refine (Series.ofHom_comp _ _).trans ?_
    rw [ofHom_ofLinear, ofHom_ofLinear]
    exact f.symm_comp.trans Series.ofHom_const_id.symm
  inv_hom_id := hom_ext <| by
    refine (Series.ofHom_comp _ _).trans ?_
    rw [ofHom_ofLinear, ofHom_ofLinear]
    exact f.comp_symm.trans Series.ofHom_const_id.symm

/-- A square of morphisms commutes when the square of linear maps does. -/
theorem comp_isoOfLinear {X' Y' : TopologicallyFreeModule k A}
    {f : Series X.V ≃ₗ[k⟦X⟧] Series Y.V}
    (hf : ∀ a v, f (Series.endAlgEquiv (X.ρ a) v) = Series.endAlgEquiv (Y.ρ a) (f v))
    {f' : Series X'.V ≃ₗ[k⟦X⟧] Series Y'.V}
    (hf' : ∀ a v, f' (Series.endAlgEquiv (X'.ρ a) v) = Series.endAlgEquiv (Y'.ρ a) (f' v))
    {g : X ⟶ X'} {h : Y ⟶ Y'} (H : ∀ v, f' (Series.ofHom g.1 v) = Series.ofHom h.1 (f v)) :
    g ≫ (isoOfLinear f' hf').hom = (isoOfLinear f hf).hom ≫ h := by
  refine hom_ext ((Series.ofHom_comp _ _).trans (Eq.trans ?_ (Series.ofHom_comp _ _).symm))
  rw [isoOfLinear, isoOfLinear, ofHom_ofLinear, ofHom_ofLinear]
  exact LinearMap.ext H

end Linear

section Action

variable {M N P : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [AddCommGroup N] [Module k⟦X⟧ N]
  [AddCommGroup P] [Module k⟦X⟧ P] {V W Z : Type u} [AddCommGroup V] [Module k V] [Module.Free k V]
  [AddCommGroup W] [Module k W] [Module.Free k W] [AddCommGroup Z] [Module k Z] [Module.Free k Z]
  (e : M ≃ₗ[k⟦X⟧] Series V) (e' : N ≃ₗ[k⟦X⟧] Series W) (e'' : P ≃ₗ[k⟦X⟧] Series Z)
  (ρ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ M) (ρ' : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ N)
  (ρ'' : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ P)

/-- An action of `A` on a module `M` over `k⟦X⟧` as an official topologically free module, by an
identification of `M` with a module of formal series. -/
def ofAction : TopologicallyFreeModule k A where
  V := V
  ρ := (Series.endAlgEquiv.symm.toAlgHom.comp (e.conjAlgEquiv k⟦X⟧).toAlgHom).comp ρ

/-- The action of `A` on the official module. -/
theorem endAlgEquiv_ofAction (a : A) :
    Series.endAlgEquiv ((ofAction e ρ).ρ a) = e.conjAlgEquiv k⟦X⟧ (ρ a) :=
  Series.endAlgEquiv.apply_symm_apply _

/-- A linear map that commutes with the actions of `A`, as a morphism of official topologically free
modules. -/
def mapHom (f : M →ₗ[k⟦X⟧] N) (hf : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f) :
    ofAction e ρ ⟶ ofAction e' ρ' :=
  ofLinear (e'.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) fun a => LinearMap.ext fun v => by
    rw [endAlgEquiv_ofAction, endAlgEquiv_ofAction]
    change e' (f (e.symm (e (ρ a (e.symm v))))) = e' (ρ' a (e'.symm (e' (f (e.symm v)))))
    rw [e.symm_apply_apply, e'.symm_apply_apply]
    exact congrArg e' (LinearMap.congr_fun (hf a) (e.symm v))

variable {ρ ρ'} in
/-- The map of the morphism on the modules of formal series. -/
theorem ofHom_mapHom {f : M →ₗ[k⟦X⟧] N} (hf : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f) :
    Series.ofHom (mapHom e e' ρ ρ' f hf).1 = e'.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap :=
  ofHom_ofLinear _ _

/-- The morphism of the identity. -/
theorem mapHom_id : mapHom e e ρ ρ .id (fun _ => rfl) = 𝟙 _ :=
  hom_ext ((ofHom_mapHom _ _ _).trans (e.comp_symm.trans Series.ofHom_const_id.symm))

/-- The morphism of a composite. -/
theorem mapHom_comp (f : M →ₗ[k⟦X⟧] N) (g : N →ₗ[k⟦X⟧] P) (hf : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f)
    (hg : ∀ a, g ∘ₗ ρ' a = ρ'' a ∘ₗ g) (h : ∀ a, (g ∘ₗ f) ∘ₗ ρ a = ρ'' a ∘ₗ g ∘ₗ f) :
    mapHom e e'' ρ ρ'' (g ∘ₗ f) h = mapHom e e' ρ ρ' f hf ≫ mapHom e' e'' ρ' ρ'' g hg := by
  refine hom_ext ((ofHom_mapHom _ _ _).trans (Eq.trans ?_ (Series.ofHom_comp _ _).symm))
  rw [ofHom_mapHom, ofHom_mapHom]
  exact LinearMap.ext fun v =>
    congrArg (fun y => e'' (g y)) (e'.symm_apply_apply (f (e.symm v))).symm

variable {ρ ρ'} {X X' : TopologicallyFreeModule k A} {φ : Series X.V ≃ₗ[k⟦X⟧] M}
  {φ' : Series X'.V ≃ₗ[k⟦X⟧] N}

/-- An official module is the one of an action that corresponds to its own. -/
def isoOfAction (h : ∀ a v, φ (Series.endAlgEquiv (X.ρ a) v) = ρ a (φ v)) : X ≅ ofAction e ρ :=
  isoOfLinear (Y := ofAction e ρ) (φ.trans e) fun a v => by
    rw [endAlgEquiv_ofAction]
    exact congrArg e ((h a v).trans (congrArg (ρ a) (e.symm_apply_apply (φ v)).symm))

/-- A square of a morphism and a linear map that commutes with the actions. -/
theorem comp_isoOfAction (h : ∀ a v, φ (Series.endAlgEquiv (X.ρ a) v) = ρ a (φ v))
    (h' : ∀ a v, φ' (Series.endAlgEquiv (X'.ρ a) v) = ρ' a (φ' v)) {g : X ⟶ X'} {f : M →ₗ[k⟦X⟧] N}
    (hf : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f) (H : ∀ v, φ' (Series.ofHom g.1 v) = f (φ v)) :
    g ≫ (isoOfAction e' h').hom = (isoOfAction e h).hom ≫ mapHom e e' ρ ρ' f hf :=
  comp_isoOfLinear _ _ fun v => by
    rw [ofHom_mapHom]
    exact congrArg e' ((H v).trans (congrArg f (e.symm_apply_apply (φ v)).symm))

variable (ρ ρ') {A' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] (ψ : A' →ₐ[k⟦X⟧] A)
  {ρ₁ : A' →ₐ[k⟦X⟧] Module.End k⟦X⟧ M} {ρ₁' : A' →ₐ[k⟦X⟧] Module.End k⟦X⟧ N}

/-- The restriction of the official module of an action along a map of algebras is the official
module of the restricted action, by the identity. -/
def restrictIso (h : ρ.comp ψ = ρ₁) :
    (TopologicallyFreeModule.restrict ψ).obj (ofAction e ρ) ≅ ofAction e ρ₁ :=
  isoOfAction (X := (TopologicallyFreeModule.restrict ψ).obj (ofAction e ρ)) e (φ := e.symm)
    fun a v => by
      subst h
      exact (congrArg (fun f => e.symm (f v)) (endAlgEquiv_ofAction e ρ (ψ a))).trans
        (e.symm_apply_apply _)

variable {ρ ρ'} in
/-- A map that commutes with the actions gives the same morphism after restriction. -/
theorem restrict_mapHom (h : ρ.comp ψ = ρ₁) (h' : ρ'.comp ψ = ρ₁') (f : M →ₗ[k⟦X⟧] N)
    (hf : ∀ a, f ∘ₗ ρ a = ρ' a ∘ₗ f) (hf' : ∀ a, f ∘ₗ ρ₁ a = ρ₁' a ∘ₗ f) :
    (TopologicallyFreeModule.restrict ψ).map (mapHom e e' ρ ρ' f hf) ≫
        (restrictIso e' ρ' ψ h').hom =
      (restrictIso e ρ ψ h).hom ≫ mapHom e e' ρ₁ ρ₁' f hf' :=
  comp_isoOfAction _ _ _ _ _ fun v =>
    (congrArg e'.symm (LinearMap.congr_fun (ofHom_mapHom e e' hf) v)).trans (e'.symm_apply_apply _)

end Action

end Published2.Links.SeriesModule

end
