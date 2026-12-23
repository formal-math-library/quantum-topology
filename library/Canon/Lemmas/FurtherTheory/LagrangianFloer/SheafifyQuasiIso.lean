/-
Sheafification of maps of complexes of presheaves which are quasi-isomorphisms on a basis.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Homology
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Quasi-isomorphisms on a basis

A map of complexes of presheaves which is a quasi-isomorphism over arbitrarily small neighbourhoods
of every point is a quasi-isomorphism after sheafification.  So is a map from a sheafified complex
to a complex of sheaves which is one on the values over such neighbourhoods.

## Main results

* `FurtherTheory.LagrangianFloer.quasiIso_sheafify_map`.
* `FurtherTheory.LagrangianFloer.quasiIso_of_sections`.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer

variable {k : Type} [Field k] {X : TopCat.{0}}

/-- A map of presheaves which is bijective over arbitrarily small neighbourhoods of every point is
an isomorphism after sheafification. -/
theorem isIso_sheafify_map {F F' : X.Presheaf (ModuleCat.{0} k)} (f : F ⟶ F')
    (h : ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧ Function.Bijective (f.app (op W))) :
    IsIso ((sheafify k X).map f) := by
  refine ((Opens.grothendieckTopology X).W_iff f).1
    (((Opens.grothendieckTopology X).W_iff_isLocallyBijective f).2 ⟨⟨fun {V} a b hab x hx => ?_⟩,
      ⟨fun {V} s x hx => ?_⟩⟩)
  · obtain ⟨W, hW, hxW, hb⟩ := h x V.unop hx
    refine ⟨W, homOfLE hW, hb.1 ?_, hxW⟩
    have e := fun a => ConcreteCategory.congr_hom (f.naturality (homOfLE hW).op) a
    exact (e a).trans ((congrArg _ hab).trans (e b).symm)
  · obtain ⟨W, hW, hxW, hb⟩ := h x V hx
    obtain ⟨a, ha⟩ := hb.2 (F'.map (homOfLE hW).op s)
    exact ⟨W, homOfLE hW, ⟨a, ha⟩, hxW⟩

/-- An exact functor carries the map on homology of a map of complexes to that of its image, up to
isomorphism. -/
theorem isIso_homologyMap_map_iff {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {P Q : CochainComplex C ℤ} (f : P ⟶ Q) (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map f) i) ↔
      IsIso (F.map (HomologicalComplex.homologyMap f i)) := by
  have e := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ i).map f) F
  exact ⟨fun h => (Iso.inv_comp_eq _).2 e ▸
      IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' h (Iso.isIso_hom _)),
    fun h => (iff_of_eq (congrArg IsIso ((Iso.eq_comp_inv _).2 e))).2
      (IsIso.comp_isIso' (IsIso.comp_isIso' (Iso.isIso_hom _) h) (Iso.isIso_inv _))⟩

/-- A map of complexes of presheaves which is a quasi-isomorphism over arbitrarily small
neighbourhoods of every point is one after sheafification. -/
theorem quasiIso_sheafify_map {P Q : CochainComplex (X.Presheaf (ModuleCat.{0} k)) ℤ} (f : P ⟶ Q)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧
      QuasiIso (((valueAt k W).mapHomologicalComplex _).map f)) :
    QuasiIso (((sheafify k X).mapHomologicalComplex _).map f) := by
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, isIso_homologyMap_map_iff]
  refine isIso_sheafify_map _ fun x V hx => ?_
  obtain ⟨W, hW, hxW, hq⟩ := h x V hx
  refine ⟨W, hW, hxW, (ConcreteCategory.isIso_iff_bijective _).1 ?_⟩
  exact (isIso_homologyMap_map_iff (valueAt k W) f i).1
    ((quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance)

/-- Forgetting that presheaves of modules are sheaves is additive. -/
instance forget_additive : (TopCat.Sheaf.forget (ModuleCat.{0} k) X).Additive where
  map_add := by intros; rfl

/-- A map from a sheafified complex to a complex of sheaves is a quasi-isomorphism if it is one on
the values over arbitrarily small neighbourhoods of every point. -/
theorem quasiIso_of_sections {P : CochainComplex (X.Presheaf (ModuleCat.{0} k)) ℤ}
    {D : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}
    (g : ((sheafify k X).mapHomologicalComplex _).obj P ⟶ D)
    (h : ∀ (x : X) (V : Opens X), x ∈ V → ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧
      QuasiIso (((valueAt k W).mapHomologicalComplex _).map
        ((sheafifyAdjunction k X).mapComplexes.homEquiv P D g))) : QuasiIso g := by
  have := quasiIso_sheafify_map _ h
  have hc : IsIso ((sheafifyAdjunction k X).mapComplexes.counit.app D) := by
    have : ∀ i, IsIso (((sheafifyAdjunction k X).mapComplexes.counit.app D).f i) := fun i =>
      isIso_sheafificationAdjunction_counit (D.X i)
    exact HomologicalComplex.Hom.isIso_of_components _
  rw [← ((sheafifyAdjunction k X).mapComplexes.homEquiv P D).symm_apply_apply g,
    Adjunction.homEquiv_counit]
  exact quasiIso_comp _ _

end FurtherTheory.LagrangianFloer

end
