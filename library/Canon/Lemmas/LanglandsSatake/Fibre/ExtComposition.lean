import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Classes that compose bijectively

Two pieces of algebra used for fundamental classes. If composing an image under an additive functor
with a map between sums is bijective and the matrix of that map has one entry in a row and in its
column, composing with that entry is bijective. If composing with a map `B[-a] ⟶ F(A[-b])` is
bijective in the derived category, some class in `Ext^c(B, F A)`, `a = b + c`, composes bijectively
from each `Ext^l(A, M)` to `Ext^(c+l)(B, F M)`, and the latter vanishes below degree `c`.

## Main results

* `LanglandsSatake.bijective_component`
* `LanglandsSatake.exists_ext_comp_bijective`
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits Abelian DerivedCategory

namespace LanglandsSatake

/-- An isolated entry of a map that composes bijectively composes bijectively. -/
theorem bijective_component {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'}
    [Category.{v'} D] [Preadditive D] {ι κ : Type*} [Finite ι] [Finite κ] {A : ι → C} {B : κ → D}
    [HasBiproduct A] [HasBiproduct B] (F : C ⥤ D) [F.Additive] (G : ⨁ B ⟶ F.obj (⨁ A))
    (P : ObjectProperty C)
    (hG : ∀ K, P K → Function.Bijective fun f : ⨁ A ⟶ K => G ≫ F.map f) (i : ι) (q : κ)
    (hrow : ∀ i', i' ≠ i → biproduct.ι B q ≫ G ≫ F.map (biproduct.π A i') = 0)
    (hcol : ∀ q', q' ≠ q → biproduct.ι B q' ≫ G ≫ F.map (biproduct.π A i) = 0) {K : C}
    (hK : P K) :
    Function.Bijective fun f : A i ⟶ K =>
      (biproduct.ι B q ≫ G ≫ F.map (biproduct.π A i)) ≫ F.map f := by
  constructor
  · intro f f' h
    have hp : biproduct.π A i ≫ f = biproduct.π A i ≫ f' := by
      refine (hG K hK).1 (biproduct.hom_ext' _ _ fun q' => ?_)
      dsimp only
      by_cases hq : q' = q
      · subst hq
        simpa only [Functor.map_comp, Category.assoc] using h
      · have h0 := hcol q' hq
        simp only [Functor.map_comp, reassoc_of% h0, zero_comp]
    simpa using biproduct.ι A i ≫= hp
  · intro u
    obtain ⟨f, hf⟩ := (hG K hK).2 (biproduct.π B q ≫ u)
    refine ⟨biproduct.ι A i ≫ f, ?_⟩
    classical
    have := Fintype.ofFinite ι
    have htot : ∑ i', biproduct.π A i' ≫ biproduct.ι A i' = 𝟙 (⨁ A) :=
      IsBilimit.total (biproduct.isBilimit A)
    have h : u = biproduct.ι B q ≫ G ≫ F.map f := by
      simpa using (biproduct.ι B q ≫= hf).symm
    have hf' : f = ∑ i', biproduct.π A i' ≫ biproduct.ι A i' ≫ f := by
      simp only [← Category.assoc, ← Preadditive.sum_comp, htot, Category.id_comp]
    rw [h]
    conv_rhs => rw [hf', Functor.map_sum, Preadditive.comp_sum, Preadditive.comp_sum]
    rw [Finset.sum_eq_single i]
    · simp [Category.assoc]
    · intro i' _ hi'
      have h0 := hrow i' hi'
      simp only [Functor.map_comp, reassoc_of% h0, zero_comp]
    · exact fun h => absurd (Finset.mem_univ i) h

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D] [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A map of shifted objects that composes bijectively gives a class that composes bijectively. -/
theorem exists_ext_comp_bijective {A : C} {B : D} (a b : ℤ) (c : ℕ) (hab : a = b + c)
    (γ' : ((singleFunctor D 0).obj B)⟦-a⟧ ⟶
      F.mapDerivedCategory.obj (((singleFunctor C 0).obj A)⟦-b⟧))
    (hγ : ∀ (M : C) (m : ℤ), Function.Bijective
      fun f : ((singleFunctor C 0).obj A)⟦-b⟧ ⟶ ((singleFunctor C 0).obj M)⟦m⟧⟦-b⟧ =>
        γ' ≫ F.mapDerivedCategory.map f) :
    ∃ γ : Ext B (F.obj A) c, ∀ M : C,
      (∀ (l q : ℕ) (h : c + l = q),
        Function.Bijective fun x : Ext A M l => γ.comp (x.mapExactFunctor F) h) ∧
      ∀ j, j < c → Subsingleton (Ext B (F.obj M) j) := by
  let G := F.mapDerivedCategory
  let σ := (shiftFunctorAdd' (DerivedCategory D) (c : ℤ) (-a) (-b) (by omega)).symm
  let SA := (singleFunctor C 0).obj A
  let SB := (singleFunctor D 0).obj B
  let cA : G.obj (SA⟦-b⟧) ≅ (G.obj SA)⟦-b⟧ := (G.commShiftIso (-b)).app SA
  obtain ⟨s, hs⟩ : ∃ s : SB ⟶ (G.obj SA)⟦(c : ℤ)⟧,
      s⟦-a⟧' = γ' ≫ cA.hom ≫ σ.inv.app (G.obj SA) :=
    (shiftFunctor (DerivedCategory D) (-a)).map_surjective _
  have hbij : ∀ (M : C) (m : ℤ), Function.Bijective
      fun f : SA ⟶ ((singleFunctor C 0).obj M)⟦m⟧ => s ≫ (G.map f)⟦(c : ℤ)⟧' := by
    intro M m
    let K := ((singleFunctor C 0).obj M)⟦m⟧
    let e₁ : (SA ⟶ K) ≃ (SA⟦-b⟧ ⟶ K⟦-b⟧) :=
      (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (DerivedCategory C) (-b))).homEquiv
    let e₂ : (SB ⟶ (G.obj K)⟦(c : ℤ)⟧) ≃ (SB⟦-a⟧ ⟶ G.obj (K⟦-b⟧)) :=
      (Functor.FullyFaithful.ofFullyFaithful
        (shiftFunctor (DerivedCategory D) (-a))).homEquiv.trans
        ((Iso.refl _).homCongr (σ.app (G.obj K) ≪≫ ((G.commShiftIso (-b)).app K).symm))
    refine (Function.Bijective.of_comp_iff' e₂.bijective _).1 ?_
    have heq : (e₂ ∘ fun f : SA ⟶ K => s ≫ (G.map f)⟦(c : ℤ)⟧' ) =
        (fun f : SA⟦-b⟧ ⟶ K⟦-b⟧ => γ' ≫ G.map f) ∘ e₁ := funext fun f => by
      have hσ := σ.hom.naturality (G.map f)
      have hc := G.commShiftIso_hom_naturality f (-b)
      simp only [Functor.comp_map] at hσ
      change 𝟙 _ ≫ (s ≫ (G.map f)⟦(c : ℤ)⟧' )⟦-a⟧' ≫ σ.hom.app (G.obj K) ≫
        (G.commShiftIso (-b)).inv.app K = γ' ≫ G.map (f⟦-b⟧' )
      rw [Category.id_comp, Functor.map_comp, Category.assoc, reassoc_of% hσ, hs]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
      have : cA.hom ≫ (G.map f)⟦-b⟧' = G.map (f⟦-b⟧' ) ≫ (G.commShiftIso (-b)).hom.app K :=
        hc.symm
      rw [reassoc_of% this]
      simp
    rw [heq]
    exact (hγ M m).comp e₁.bijective
  let sA : G.obj SA ≅ (singleFunctor D 0).obj (F.obj A) :=
    (F.mapDerivedCategorySingleFunctor 0).app A
  refine ⟨Ext.homEquiv.symm (s ≫ sA.hom⟦(c : ℤ)⟧' ), fun M => ?_⟩
  let SM := (singleFunctor C 0).obj M
  let t (m j : ℤ) (h : m + c = j) :
      (G.obj (SM⟦m⟧))⟦(c : ℤ)⟧ ≅ ((singleFunctor D 0).obj (F.obj M))⟦j⟧ :=
    (shiftFunctor _ (c : ℤ)).mapIso ((G.commShiftIso m).app SM ≪≫
      (shiftFunctor _ m).mapIso ((F.mapDerivedCategorySingleFunctor 0).app M)) ≪≫
      ((shiftFunctorAdd' (DerivedCategory D) m c j h).app _).symm
  refine ⟨fun l q h => ?_, fun j hj => ?_⟩
  · refine (Function.Bijective.of_comp_iff' Ext.homEquiv.bijective _).1 ?_
    have heq : (Ext.homEquiv (C := D) ∘ fun x : Ext A M l =>
        (Ext.homEquiv.symm (s ≫ sA.hom⟦(c : ℤ)⟧' )).comp (x.mapExactFunctor F) h) =
        ((Iso.refl SB).homCongr (t l q (by omega))) ∘
          ((fun f : SA ⟶ SM⟦(l : ℤ)⟧ => s ≫ (G.map f)⟦(c : ℤ)⟧' ) ∘
            Ext.homEquiv) := funext fun x => by
      change ((Ext.homEquiv.symm (s ≫ sA.hom⟦(c : ℤ)⟧' )).comp (x.mapExactFunctor F) h).hom =
        𝟙 _ ≫ (s ≫ (G.map x.hom)⟦(c : ℤ)⟧' ) ≫ (t l q (by omega)).hom
      rw [Ext.comp_hom, Ext.mapExactFunctor_hom, Category.id_comp]
      change ((Ext.homEquiv (Ext.homEquiv.symm (s ≫ sA.hom⟦(c : ℤ)⟧' ))).comp _ _) = _
      rw [Equiv.apply_symm_apply]
      have h0 : (sA.hom)⟦(c : ℤ)⟧' ≫
          ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦(c : ℤ)⟧' = 𝟙 _ :=
        ((shiftFunctor _ (c : ℤ)).mapIso sA).hom_inv_id
      simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc, t,
        Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, G,
        reassoc_of% h0]
      rfl
    rw [heq]
    exact (Equiv.bijective _).comp ((hbij M l).comp Ext.homEquiv.bijective)
  · have h0 : Subsingleton (SA ⟶ SM⟦(j : ℤ) - c⟧) := by
      have := (TStructure.t (C := C)).isGE_shift SM 0 ((j : ℤ) - c) (c - j) (by omega)
      exact subsingleton_of_forall_eq 0 fun f =>
        TStructure.t.zero_of_isLE_of_isGE f 0 (c - j) (by omega) inferInstance this
    have := (hbij M ((j : ℤ) - c)).2.subsingleton
    exact (Ext.homEquiv.trans ((Iso.refl SB).homCongr
      (t ((j : ℤ) - c) j (by omega)).symm)).injective.subsingleton

end LanglandsSatake

end
