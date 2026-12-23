/-
Morphisms between inverse images of complexes of sheaves: restriction and gluing.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso
import Canon.Lemmas.MicrolocalSheaf.Derived.FibreSegments
import Canon.Lemmas.FurtherNotions.PerverseDescent.Morphisms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval

/-!
# Morphisms between inverse images of two complexes

Morphisms of the derived category between the inverse images of two complexes of sheaves are
restricted along maps of spaces, glued, and compared on the slices of a cylinder.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Restriction of morphisms between inverse images

Let `K` and `L` be complexes of sheaves on `X` and `x : S ⟶ X` a map. A morphism `x^* K ⟶ x^* L` of
the derived category restricts along every map `c : S' ⟶ S` to one between the inverse images along
`c ≫ x`. Restriction respects composition of morphisms and of maps.
-/

section Restriction

open CategoryTheory Limits TopologicalSpace Topology
open FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [Ring k] {X S S' S'' : TopCat.{0}} {x : S ⟶ X} {x' : S' ⟶ X} {x'' : S'' ⟶ X}

/-- The inverse image along `x' = c ≫ x`, in two steps. -/
abbrev inverseImageOver (c : S' ⟶ S) (hc : c ≫ x = x')
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) :
    inverseImage k c (inverseImage k x K) ≅ inverseImage k x' K :=
  (NatIso.mapHomologicalComplex (sheafPullbackComp k c x ≪≫ eqToIso (by rw [hc]))
    (ComplexShape.up ℤ)).app K

variable {K L M : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ}

/-- The restriction, along a map of spaces over `X`, of a morphism between inverse images from
`X`. -/
def restrictOver (c : S' ⟶ S) (hc : c ≫ x = x')
    (α : DerivedCategory.Q.obj (inverseImage k x K) ⟶ DerivedCategory.Q.obj (inverseImage k x L)) :
    DerivedCategory.Q.obj (inverseImage k x' K) ⟶ DerivedCategory.Q.obj (inverseImage k x' L) :=
  DerivedCategory.Q.map (inverseImageOver c hc K).inv ≫
    derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) α ≫
      DerivedCategory.Q.map (inverseImageOver c hc L).hom

/-- A morphism is the restriction of `α` exactly when it agrees with the inverse image of `α` after
the comparisons of the inverse images in two steps. -/
theorem restrictOver_eq_iff {c : S' ⟶ S} {hc : c ≫ x = x'}
    {α : DerivedCategory.Q.obj (inverseImage k x K) ⟶ DerivedCategory.Q.obj (inverseImage k x L)}
    {β : DerivedCategory.Q.obj (inverseImage k x' K) ⟶
      DerivedCategory.Q.obj (inverseImage k x' L)} :
    restrictOver c hc α = β ↔
      derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) α ≫
          DerivedCategory.Q.map (inverseImageOver c hc L).hom =
        DerivedCategory.Q.map (inverseImageOver c hc K).hom ≫ β := by
  exact Iso.inv_comp_eq (DerivedCategory.Q.mapIso (inverseImageOver c hc K))

/-- Restriction along two maps one after the other. -/
theorem restrictOver_restrictOver (c : S' ⟶ S) (hc : c ≫ x = x') (c' : S'' ⟶ S')
    (hc' : c' ≫ x' = x'') (hcc : (c' ≫ c) ≫ x = x'')
    (α : DerivedCategory.Q.obj (inverseImage k x K) ⟶
      DerivedCategory.Q.obj (inverseImage k x L)) :
    restrictOver c' hc' (restrictOver c hc α) = restrictOver (c' ≫ c) hcc α := by
  subst hc hc'
  let P {Y Z : TopCat.{0}} (f : Y ⟶ Z) := TopCat.Sheaf.pullback (ModuleCat.{0} k) f
  refine restrictOver_eq_iff.2 ?_
  have assoc (N : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) :
      DerivedCategory.Q.map (((P c').mapHomologicalComplex (ComplexShape.up ℤ)).map
          (inverseImageOver c rfl N).hom) ≫
          DerivedCategory.Q.map (inverseImageOver c' rfl N).hom =
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (sheafPullbackComp k c' c)
          (ComplexShape.up ℤ)).hom.app (inverseImage k x N)) ≫
          DerivedCategory.Q.map (inverseImageOver (c' ≫ c) hcc N).hom := by
    refine (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map ?_).trans (DerivedCategory.Q.map_comp _ _))
    refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
    exact (congrArg₂ (· ≫ ·) (congrArg (P c').map (Category.comp_id _)) (Category.comp_id _)).trans
      ((sheafPullbackComp_assoc k c' c x (N.X n)).trans
        (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
  have h₁ := derivedMap_natural (sheafPullbackComp k c' c).hom α
  have h₂ := restrictOver_eq_iff.1 (rfl : restrictOver (c' ≫ c) hcc α = _)
  have h₃ := restrictOver_eq_iff.1 (rfl : restrictOver c rfl α = _)
  have aux {C : Type _} [Category C] {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C} {f : A₁ ⟶ A₂} {a : A₁ ≅ B₁}
      {b : A₂ ⟶ B₂} {g : B₁ ⟶ B₂} {d : B₁ ⟶ D₁} {e : B₂ ⟶ D₂} {h : D₁ ⟶ D₂} {r : A₁ ⟶ E₁}
      {r' : A₂ ⟶ E₂} {f' : E₁ ⟶ E₂} {t : E₁ ⟶ D₁} {t' : E₂ ⟶ D₂} (e₁ : f ≫ b = a.hom ≫ g)
      (e₂ : a.hom ≫ d = r ≫ t) (e₃ : b ≫ e = r' ≫ t') (e₄ : r ≫ f' = f ≫ r')
      (e₅ : f' ≫ t' = t ≫ h) : g ≫ e = d ≫ h := by
    rw [← cancel_epi a.hom, ← reassoc_of% e₁, e₃, reassoc_of% e₂, ← e₅, reassoc_of% e₄]
  refine aux (f := derivedMap (P c') (derivedMap (P c) α))
    (a := derivedIso (P c') (DerivedCategory.Q.mapIso (inverseImageOver c rfl K)))
    (b := derivedMap (P c') (DerivedCategory.Q.map (inverseImageOver c rfl L).hom))
    (r := DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (sheafPullbackComp k c' c)
      (ComplexShape.up ℤ)).hom.app (inverseImage k x K)))
    (r' := DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (sheafPullbackComp k c' c)
      (ComplexShape.up ℤ)).hom.app (inverseImage k x L))) ?_ ?_ ?_ ?_ h₂
  · exact (derivedMap_comp _ _ _).symm.trans ((congrArg (derivedMap (P c')) h₃).trans
      (derivedMap_comp _ _ _))
  · exact (congrArg (· ≫ _) (derivedMap_map _ _)).trans (assoc K)
  · exact (congrArg (· ≫ _) (derivedMap_map _ _)).trans (assoc L)
  · exact h₁.trans (congrArg (· ≫ _) (derivedMap_derivedMap (P c) (P c') α).symm)

/-- Restriction along a map does not see how the map is presented. -/
theorem restrictOver_congr {c c' : S' ⟶ S} (e : c = c') (hc : c ≫ x = x') (hc' : c' ≫ x = x')
    (α : DerivedCategory.Q.obj (inverseImage k x K) ⟶
      DerivedCategory.Q.obj (inverseImage k x L)) :
    restrictOver c hc α = restrictOver c' hc' α := by
  subst e
  rfl

/-- The comparison of two complexes `K` and `L` whose inverse images are identified with the same
complexes, compatibly along a map, restricts to the comparison along this map. -/
theorem restrictOver_of_isCompatible {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
    {V' : CochainComplex (S'.Sheaf (ModuleCat.{0} k)) ℤ} {c : S' ⟶ S} {hc : c ≫ x = x'}
    {p : inverseImage k c V ⟶ V'} {θ : InverseImageIso k x K V} {θ' : InverseImageIso k x' K V'}
    {η : InverseImageIso k x L V} {η' : InverseImageIso k x' L V'}
    (hθ : θ.IsCompatible θ' c hc p) (hη : η.IsCompatible η' c hc p) :
    restrictOver c hc (Iso.hom θ ≫ Iso.inv η) = Iso.hom θ' ≫ Iso.inv η' := by
  refine restrictOver_eq_iff.2 ?_
  have h₁ := InverseImageIso.isCompatible_iff_derivedMap.1 hθ
  have h₂ := InverseImageIso.isCompatible_iff_derivedMap.1 hη
  have aux {C : Type _} [Category C] {A B A' B' D E : C} {a : A ⟶ A'} {b : B ⟶ B'} {t : A' ≅ E}
      {t' : B' ≅ E} {f : A ⟶ D} {g : B ≅ D} {p : D ⟶ E} (e₁ : a ≫ t.hom = f ≫ p)
      (e₂ : b ≫ t'.hom = g.hom ≫ p) : (f ≫ g.inv) ≫ b = a ≫ t.hom ≫ t'.inv := by
    rw [reassoc_of% e₁, ← cancel_mono t'.hom]
    simp [e₂]
  exact (congrArg (· ≫ _) (derivedMap_comp _ _ _)).trans
    (aux (g := derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) η) h₁ h₂)

end Restriction

/-!
### Gluing morphisms between complexes in terms of restrictions

Morphisms between the inverse images of two complexes of sheaves, along open embeddings that cover
the space, come from one morphism of the derived category if their restrictions agree near every
common point.
-/

section RestrictionGlue

open CategoryTheory Limits TopologicalSpace Topology
open TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer StatementNotions.WebsterWilliamson

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {R : Type} [Ring R] {X S S' : TopCat.{0}} {x : S ⟶ X} {x' : S' ⟶ X}

/-- The inverse image on derived categories along `x' = c ≫ x`, in two steps, on a complex. -/
def derivedPullbackOver (c : S' ⟶ S) (hc : c ≫ x = x')
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ) :
    (derivedPullback R c).obj ((derivedPullback R x).obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj (inverseImage R x' K) :=
  (derivedPullback R c).mapIso
      ((TopCat.Sheaf.pullback (ModuleCat.{0} R) x).mapDerivedCategoryFactors.app K) ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) c).mapDerivedCategoryFactors.app
      (inverseImage R x K) ≪≫ DerivedCategory.Q.mapIso (inverseImageOver c hc K)

/-- The comparison of the inverse image in two steps is that for the composite map, followed by the
identification of the composite with `x'`. -/
theorem derivedPullbackOver_hom (c : S' ⟶ S) (hc : c ≫ x = x')
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ) :
    (derivedPullbackOver c hc K).hom =
      ((derivedPullbackCompIso (R := R) c x).hom.app (DerivedCategory.Q.obj K) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{0} R) (c ≫ x)).mapDerivedCategoryFactors.hom.app K) ≫
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (eqToIso (congrArg
            (TopCat.Sheaf.pullback (ModuleCat.{0} R)) hc)).hom (ComplexShape.up ℤ)).app K) := by
  have h := derivedCompIso_hom_app (pullbackCompIso R c x) K
  have aux {C : Type _} [Category C] {A₁ A₂ A₃ A₄ A₅ A₆ : C} {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₃}
      {d : A₃ ⟶ A₄} (e : A₅ ≅ A₄) {f : A₄ ⟶ A₆} {g : A₃ ⟶ A₆} {p : A₁ ⟶ A₅}
      (h : p = a ≫ b ≫ d ≫ e.inv) (hg : g = d ≫ f) :
      a ≫ b ≫ g = (p ≫ e.hom) ≫ f := by
    simp [h, hg]
  refine aux ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (c ≫ x)).mapDerivedCategoryFactors.app K) h
    ?_
  refine Eq.trans (congrArg DerivedCategory.Q.map ?_) (DerivedCategory.Q.map_comp _ _)
  rfl

/-- The comparison of the inverse images along the two sides of a commutative square, on a
complex. -/
theorem derivedPullbackSquareIso_hom_app {S₁ S₂ : TopCat.{0}} {l : S ⟶ S₁} {x₁ : S₁ ⟶ X}
    {l' : S ⟶ S₂} {x₂ : S₂ ⟶ X} (w : l ≫ x₁ = l' ≫ x₂)
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ) :
    (derivedPullbackSquareIso (R := R) w).hom.app (DerivedCategory.Q.obj K) =
      (derivedPullbackOver l w K).hom ≫ (derivedPullbackOver l' rfl K).inv := by
  rw [Iso.eq_comp_inv]
  have h₃ : (NatIso.mapDerived (eqToIso (congrArg (TopCat.Sheaf.pullback (ModuleCat.{0} R))
      w))).hom.app (DerivedCategory.Q.obj K) =
      (TopCat.Sheaf.pullback (ModuleCat.{0} R) (l ≫ x₁)).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (eqToIso (congrArg
          (TopCat.Sheaf.pullback (ModuleCat.{0} R)) w)).hom (ComplexShape.up ℤ)).app K) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{0} R)
            (l' ≫ x₂)).mapDerivedCategoryFactors.inv.app K :=
    Localization.liftNatTrans_app ..
  have aux {C : Type _} [Category C] {A₁ A₂ A₃ A₄ B₁ B₂ : C} {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₃}
      (e : A₄ ≅ A₃) {f : A₂ ⟶ B₂} {g : B₂ ⟶ B₁} (r : A₃ ≅ B₁) {q : A₄ ⟶ B₁}
      {s : B₁ ⟶ B₁} (hs : s = 𝟙 _) (hb : b = f ≫ g ≫ r.inv) (hq : q = (e.hom ≫ r.hom) ≫ s) :
      (a ≫ b ≫ e.inv) ≫ q = (a ≫ f) ≫ g := by
    simp [hb, hq, hs]
  rw [derivedPullbackOver_hom l w K]
  exact aux ((derivedPullbackCompIso (R := R) l' x₂).app (DerivedCategory.Q.obj K))
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (l' ≫ x₂)).mapDerivedCategoryFactors.app K)
    (DerivedCategory.Q.map_id _) h₃ (derivedPullbackOver_hom l' rfl K)

variable {K L : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ}

/-- Restriction is the inverse image, in terms of derived categories. -/
@[reassoc]
theorem derivedPullbackOver_comp_restrictOver (c : S' ⟶ S) (hc : c ≫ x = x')
    (α : DerivedCategory.Q.obj (inverseImage R x K) ⟶ DerivedCategory.Q.obj (inverseImage R x L)) :
    (derivedPullbackOver c hc K).hom ≫ restrictOver c hc α =
      (derivedPullback R c).map
          ((TopCat.Sheaf.pullback (ModuleCat.{0} R) x).mapDerivedCategoryFactors.hom.app K ≫ α ≫
            (TopCat.Sheaf.pullback (ModuleCat.{0} R) x).mapDerivedCategoryFactors.inv.app L) ≫
        (derivedPullbackOver c hc L).hom := by
  have aux {C D : Type _} [Category C] [Category D] (P : C ⥤ D) {A B A' B' : C} {A₁ A₂ B₁ B₂ : D}
      (f : A ≅ A') (g : B ≅ B') (α : A' ⟶ B') (a : P.obj A' ≅ A₁) (b : P.obj B' ≅ B₁) (e : A₁ ≅ A₂)
      (e' : B₁ ⟶ B₂) : (P.map f.hom ≫ a.hom ≫ e.hom) ≫ e.inv ≫ (a.inv ≫ P.map α ≫ b.hom) ≫ e' =
        P.map (f.hom ≫ α ≫ g.inv) ≫ P.map g.hom ≫ b.hom ≫ e' := by
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← P.map_comp_assoc g.inv, g.inv_hom_id, P.map_id, Category.id_comp]
  exact aux (derivedPullback R c)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) x).mapDerivedCategoryFactors.app K)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) x).mapDerivedCategoryFactors.app L) α
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) c).mapDerivedCategoryFactors.app _)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) c).mapDerivedCategoryFactors.app _)
    (DerivedCategory.Q.mapIso (inverseImageOver c hc K))
    (DerivedCategory.Q.map (inverseImageOver c hc L).hom)

/-- **Gluing of morphisms.** Morphisms between the inverse images along open embeddings that cover
the space, whose restrictions agree near every common point, come from one morphism. -/
theorem exists_glue_restrictOver [SecondCountableTopology X] {ι : Type*} {S : ι → TopCat.{0}}
    {x : ∀ a, S a ⟶ X} (hx : ∀ a, IsOpenEmbedding (x a)) (hcov : ∀ p, ∃ a, p ∈ Set.range (x a))
    (hneg : ∀ (W : Opens X) (f : ((derivedCut R W).obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ ⟶
      DerivedCategory.Q.obj L), f = 0)
    (α : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) K) ⟶
      DerivedCategory.Q.obj (inverseImage R (x a) L))
    (h : ∀ a b s t, x a s = x b t → ∃ (W : TopCat.{0}) (w : W ⟶ X) (l : W ⟶ S a) (l' : W ⟶ S b)
      (e : l ≫ x a = w) (e' : l' ≫ x b = w), IsOpenEmbedding l ∧ s ∈ Set.range l ∧
        restrictOver l e (α a) = restrictOver l' e' (α b)) :
    ∃ φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L,
      ∀ a, derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)) φ = α a := by
  obtain ⟨φ, hφ⟩ := exists_glue_pullback hx hcov hneg (fun a ↦
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)).mapDerivedCategoryFactors.hom.app K ≫ α a ≫
      (TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)).mapDerivedCategoryFactors.inv.app L) (by
    intro a b s t hst
    obtain ⟨W, w, l, l', e, rfl, hl, hs, he⟩ := h a b s t hst
    refine ⟨W, l, l', e, hl, hs, ?_⟩
    rw [derivedPullbackSquareIso_hom_app, derivedPullbackSquareIso_hom_app,
      ← derivedPullbackOver_comp_restrictOver_assoc, he, Category.assoc, Iso.cancel_iso_hom_left,
      Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact derivedPullbackOver_comp_restrictOver l' rfl (α b))
  refine ⟨φ, fun a ↦ ?_⟩
  have aux {C : Type _} [Category C] {A A' B B' : C} (f : A ≅ A') (g : B ≅ B') (β : A' ⟶ B') :
      f.inv ≫ (f.hom ≫ β ≫ g.inv) ≫ g.hom = β := by simp
  rw [derivedMap, hφ]
  exact aux ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)).mapDerivedCategoryFactors.app K)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)).mapDerivedCategoryFactors.app L) (α a)

/-- **Gluing of isomorphisms.** Isomorphisms between the inverse images along open embeddings that
cover the space, whose restrictions agree near every common point, come from one isomorphism. -/
theorem exists_iso_restrictOver [SecondCountableTopology X] {ι : Type*} {S : ι → TopCat.{0}}
    {x : ∀ a, S a ⟶ X} (hx : ∀ a, IsOpenEmbedding (x a)) (hcov : ∀ p, ∃ a, p ∈ Set.range (x a))
    (hneg : ∀ (W : Opens X) (f : ((derivedCut R W).obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ ⟶
      DerivedCategory.Q.obj L), f = 0)
    (α : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) K) ≅
      DerivedCategory.Q.obj (inverseImage R (x a) L))
    (h : ∀ a b s t, x a s = x b t → ∃ (W : TopCat.{0}) (w : W ⟶ X) (l : W ⟶ S a) (l' : W ⟶ S b)
      (e : l ≫ x a = w) (e' : l' ≫ x b = w), IsOpenEmbedding l ∧ s ∈ Set.range l ∧
        restrictOver l e (α a).hom = restrictOver l' e' (α b).hom) :
    ∃ φ : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L,
      ∀ a, derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)) φ = α a := by
  obtain ⟨φ, hφ⟩ := exists_glue_restrictOver hx hcov hneg (fun a ↦ (α a).hom) h
  have aux {C : Type _} [Category C] {A A' B B' : C} (f : A ≅ A') (g : B ≅ B') (β : A' ≅ B')
      {ψ : A ⟶ B} (h : f.inv ≫ ψ ≫ g.hom = β.hom) : IsIso ψ := by
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
    exact h ▸ inferInstance
  have : IsIso φ := isIso_of_pullback hcov φ fun a ↦
    aux ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)).mapDerivedCategoryFactors.app K)
      ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)).mapDerivedCategoryFactors.app L) (α a) (hφ a)
  exact ⟨asIso φ, fun a ↦ Iso.ext (hφ a)⟩

/-- If two complexes have inverse images on a cover without morphisms of negative degree, then they
have none. -/
theorem eq_zero_of_inverseImage_iso [SecondCountableTopology X] {ι : Type*} {S : ι → TopCat.{0}}
    {x : ∀ a, S a ⟶ X} (hx : ∀ a, IsOpenEmbedding (x a)) (hcov : ∀ p, ∃ a, p ∈ Set.range (x a))
    {V V' : ∀ a, SheafDerived R (S a)}
    (θ : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) K) ≅ V a)
    (θ' : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) L) ≅ V' a)
    (h : ∀ a (W : Opens (S a)) (n : ℤ), n < 0 → ∀ f : (derivedCut R W).obj (V a) ⟶ (V' a)⟦n⟧, f = 0)
    (W : Opens X) (f : ((derivedCut R W).obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ ⟶
      DerivedCategory.Q.obj L) : f = 0 := by
  have h' (f : (derivedCut R W).obj (DerivedCategory.Q.obj K) ⟶
      (DerivedCategory.Q.obj L)⟦(-1 : ℤ)⟧) : f = 0 := by
    refine eq_zero_of_cover hx hcov (fun a V n hn f ↦ ?_) (by omega) f
    let P := TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)
    let e := P.mapDerivedCategoryFactors.app K ≪≫ θ a
    let e' := P.mapDerivedCategoryFactors.app L ≪≫ θ' a
    rw [← cancel_mono ((shiftFunctor _ n).mapIso e').hom,
      ← cancel_epi ((derivedCut R V).mapIso e).inv, zero_comp, comp_zero]
    exact h a V n hn _
  rw [← cancel_mono ((shiftFunctorZero (SheafDerived R X) ℤ).inv.app _), zero_comp]
  exact eq_zero_of_shift (by omega) h' _

end RestrictionGlue

/-!
### Agreement of morphisms between inverse images near a point

Morphisms between the inverse images of two complexes of sheaves, along open embeddings, agree near
a point if their restrictions to the open subsets of a neighbourhood do. Agreement at all common
points is what gluing needs.
-/

section Agreement

open CategoryTheory Limits TopologicalSpace Topology
open TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- A map into the image of an embedding lifts. -/
theorem exists_lift_of_isEmbedding {X S W : TopCat.{0}} {x : S ⟶ X} (hx : IsEmbedding x)
    (w : W ⟶ X) (hw : Set.range w ⊆ Set.range x) : ∃ l : W ⟶ S, l ≫ x = w := by
  refine ⟨TopCat.ofHom ⟨fun y ↦ hx.toHomeomorph.symm ⟨w y, hw (Set.mem_range_self y)⟩,
    hx.toHomeomorph.symm.continuous.comp (w.hom.continuous.subtype_mk _)⟩, ?_⟩
  ext y
  exact congrArg Subtype.val (hx.toHomeomorph.apply_symm_apply ⟨w y, _⟩)

variable {R : Type} [Ring R] {X : TopCat.{0}} {K L : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ}
  {ι : Type*} {S : ι → TopCat.{0}} {x : ∀ a, S a ⟶ X}

/-- The morphisms `α a` and `α b` between inverse images agree near the point `p`. -/
def AgreeAt (α : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) K) ⟶
    DerivedCategory.Q.obj (inverseImage R (x a) L)) (p : X) (a b : ι) : Prop :=
  ∃ U : Opens X, p ∈ U ∧ ∀ (W : TopCat.{0}) (w : W ⟶ X) (l : W ⟶ S a) (l' : W ⟶ S b)
    (e : l ≫ x a = w) (e' : l' ≫ x b = w), IsOpenEmbedding w → Set.range w ⊆ U →
      restrictOver l e (α a) = restrictOver l' e' (α b)

variable {α : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) K) ⟶
    DerivedCategory.Q.obj (inverseImage R (x a) L)} {p : X} {a b c : ι}

/-- If `α a` agrees with `α b` near a point, then `α b` agrees with `α a` there. -/
theorem AgreeAt.symm (h : AgreeAt α p a b) : AgreeAt α p b a := by
  obtain ⟨U, hp, h⟩ := h
  exact ⟨U, hp, fun W w l l' e e' hw hU ↦ (h W w l' l e' e hw hU).symm⟩

/-- Every morphism agrees with itself. -/
theorem AgreeAt.refl (ha : IsEmbedding (x a)) : AgreeAt α p a a := by
  refine ⟨⊤, trivial, fun W w l l' e e' _ _ ↦ restrictOver_congr ?_ e e' _⟩
  ext y
  exact ha.injective ((ConcreteCategory.congr_hom e y).trans (ConcreteCategory.congr_hom e' y).symm)

/-- Agreement near a point in the image of an open embedding `x b` passes on from `α a` over `α b`
to `α c`. -/
theorem AgreeAt.trans (hb : IsOpenEmbedding (x b)) (hp : p ∈ Set.range (x b))
    (h : AgreeAt α p a b) (h' : AgreeAt α p b c) : AgreeAt α p a c := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨U', hU', h'⟩ := h'
  refine ⟨U ⊓ U' ⊓ imageOpens hb, ⟨⟨hU, hU'⟩, hp⟩, fun W w l l' e e' hw hW ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_lift_of_isEmbedding hb.isEmbedding w fun y hy ↦ (hW hy).2
  exact (h W w l m e hm hw fun y hy ↦ (hW hy).1.1).trans
    (h' W w m l' hm e' hw fun y hy ↦ (hW hy).1.2)

/-- **Gluing of isomorphisms** that agree near all common points. -/
theorem exists_iso_of_agreeAt [SecondCountableTopology X] (hx : ∀ a, IsOpenEmbedding (x a))
    (hcov : ∀ p, ∃ a, p ∈ Set.range (x a))
    (hneg : ∀ (W : Opens X) (f : ((derivedCut R W).obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧ ⟶
      DerivedCategory.Q.obj L), f = 0)
    (α : ∀ a, DerivedCategory.Q.obj (inverseImage R (x a) K) ≅
      DerivedCategory.Q.obj (inverseImage R (x a) L))
    (h : ∀ p a b, p ∈ Set.range (x a) → p ∈ Set.range (x b) → AgreeAt (fun a ↦ (α a).hom) p a b) :
    ∃ φ : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L,
      ∀ a, derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} R) (x a)) φ = α a := by
  refine exists_iso_restrictOver hx hcov hneg α fun a b s t hst ↦ ?_
  obtain ⟨U, hU, h⟩ := h (x a s) a b ⟨s, rfl⟩ ⟨t, hst.symm⟩
  let V := U ⊓ imageOpens (hx a) ⊓ imageOpens (hx b)
  have hw : IsOpenEmbedding (Opens.inclusion' V) := V.isOpenEmbedding
  have hV : Set.range (Opens.inclusion' V) = V := Subtype.range_coe
  obtain ⟨l, hl⟩ := exists_lift_of_isEmbedding (hx a).isEmbedding (Opens.inclusion' V)
    (hV.trans_subset fun y hy ↦ hy.1.2)
  obtain ⟨l', hl'⟩ := exists_lift_of_isEmbedding (hx b).isEmbedding (Opens.inclusion' V)
    (hV.trans_subset fun y hy ↦ hy.2)
  refine ⟨_, _, l, l', hl, hl', ?_, ?_, h _ _ l l' hl hl' hw (hV.trans_subset fun y hy ↦ hy.1.1)⟩
  · exact IsOpenEmbedding.of_comp _ (hx a) (by rw [← TopCat.coe_comp, hl]; exact hw)
  · refine ⟨⟨x a s, ⟨hU, s, rfl⟩, t, hst.symm⟩, (hx a).injective ?_⟩
    exact ConcreteCategory.congr_hom hl _

end Agreement

/-!
### Slices of a morphism on a cylinder

Inverse image along the projection of a cylinder is fully faithful on objects that are bounded
below. Therefore the restrictions of a morphism between inverse images along homotopic maps agree,
if the homotopy is one of maps over the base.
-/

section Slices

universe w

open CategoryTheory Limits TopologicalSpace Topology
open TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer

/-- The projection of a cylinder. -/
def cylinderProj (Y : TopCat.{0}) : TopCat.of (unitInterval × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

variable {R : Type} [Ring R]

section Cylinder

variable {Y : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)]

/-- The direct image of an inverse image along the projection of a cylinder is the object itself. -/
theorem isIso_unit_cylinderProj [T2Space Y] (A : DPlus R Y) :
    IsIso ((directImageAdjunction R (cylinderProj Y)).unit.app A) := by
  rw [← Adjunction.homEquiv_id]
  refine isIso_homEquiv_of_segments (S := Set.univ) isClosed_univ ?_ (fun y ↦ ?_) _
    (fun _ _ h ↦ (h trivial).elim) fun _ _ _ ↦ ?_
  · exact (isClosedMap_snd_of_compactSpace (X := unitInterval) (Y := Y)).comp
      isClosed_univ.isClosedEmbedding_subtypeVal.isClosedMap
  · refine ⟨⟨fun t ↦ (Set.projIcc 0 1 zero_le_one t, y), by fun_prop⟩, 0, 1, zero_le_one,
      fun _ ↦ rfl, fun t ht t' ht' h ↦ ?_, ?_⟩
    · have h' := congrArg (fun z : unitInterval × Y ↦ (z.1 : ℝ)) h
      simpa [Set.projIcc_of_mem zero_le_one ht, Set.projIcc_of_mem zero_le_one ht'] using h'
    · ext ⟨t, y'⟩
      refine ⟨fun h ↦ ⟨t, t.2, ?_⟩, ?_⟩
      · obtain rfl : y' = y := h.2
        exact Prod.ext (Set.projIcc_val zero_le_one t) rfl
      · rintro ⟨t', -, h⟩
        exact ⟨trivial, (congrArg Prod.snd h).symm⟩
  · have h : IsIso (𝟙 ((inverseImagePlus R (cylinderProj Y)).obj A)) := IsIso.id _
    have := Functor.map_isIso (DerivedCategory.Plus.homologyFunctor _ ‹ℤ›)
      (𝟙 ((inverseImagePlus R (cylinderProj Y)).obj A))
    exact Functor.map_isIso (moduleStalk R _) _

/-- **Inverse image along the projection of a cylinder is fully faithful** on objects bounded
below. -/
theorem cylinderProj_map_bijective [T2Space Y] (A B : DPlus R Y) :
    Function.Bijective ((inverseImagePlus R (cylinderProj Y)).map : (A ⟶ B) → _) := by
  have := isIso_unit_cylinderProj B
  let adj := directImageAdjunction R (cylinderProj Y)
  have e : (adj.homEquiv A ((inverseImagePlus R (cylinderProj Y)).obj B)) ∘
      (inverseImagePlus R (cylinderProj Y)).map = fun f ↦ f ≫ adj.unit.app B := by
    funext f
    simp [Adjunction.homEquiv_unit]
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv _ _).bijective _).1 ?_
  rw [e]
  exact (asIso (adj.unit.app B)).homToEquiv.bijective

/-- **Inverse image along the projection of a cylinder is fully faithful** on objects of the derived
category that are bounded below. -/
theorem derivedPullback_cylinderProj_map_bijective [T2Space Y] (A B : SheafDerived R Y) (a b : ℤ)
    [hA : A.IsGE a] [hB : B.IsGE b] :
    Function.Bijective ((derivedPullback R (cylinderProj Y)).map : (A ⟶ B) → _) := by
  let A' : DPlus R Y := ⟨A, a, hA⟩
  let B' : DPlus R Y := ⟨B, b, hB⟩
  have h := cylinderProj_map_bijective (R := R) A' B'
  constructor
  · intro f g e
    exact congrArg InducedCategory.Hom.hom (@h.1 (ObjectProperty.homMk f) (ObjectProperty.homMk g)
      (ObjectProperty.hom_ext _ e))
  · intro g
    obtain ⟨f, hf⟩ := h.2 (ObjectProperty.homMk g)
    exact ⟨f.hom, congrArg (fun φ : (inverseImagePlus R (cylinderProj Y)).obj A' ⟶
      (inverseImagePlus R (cylinderProj Y)).obj B' ↦ φ.hom) hf⟩

end Cylinder

section Homotopy

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {X S W : TopCat.{0}} [T2Space W] {x : S ⟶ X} {w : W ⟶ X}
  {K L : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ}

/-- The slice of a cylinder at a time. -/
def cylinderSlice (W : TopCat.{0}) (t : unitInterval) : W ⟶ TopCat.of (unitInterval × W) :=
  TopCat.ofHom ⟨fun y ↦ (t, y), by fun_prop⟩

/-- **The restrictions of a morphism along homotopic maps over the base agree.** -/
theorem restrictOver_slice_eq (a b : ℤ) [K.IsStrictlyGE a] [L.IsStrictlyGE b]
    (H : TopCat.of (unitInterval × W) ⟶ S) (hH : H ≫ x = cylinderProj W ≫ w)
    (α : DerivedCategory.Q.obj (inverseImage R x K) ⟶ DerivedCategory.Q.obj (inverseImage R x L))
    (t t' : unitInterval) (h : (cylinderSlice W t ≫ H) ≫ x = w)
    (h' : (cylinderSlice W t' ≫ H) ≫ x = w) :
    restrictOver (cylinderSlice W t ≫ H) h α = restrictOver (cylinderSlice W t' ≫ H) h' α := by
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} R) (cylinderProj W)
  have : (inverseImage R w K).IsStrictlyGE a := inferInstanceAs (CochainComplex.IsStrictlyGE
    (((TopCat.Sheaf.pullback (ModuleCat.{0} R) w).mapHomologicalComplex _).obj K) a)
  have : (inverseImage R w L).IsStrictlyGE b := inferInstanceAs (CochainComplex.IsStrictlyGE
    (((TopCat.Sheaf.pullback (ModuleCat.{0} R) w).mapHomologicalComplex _).obj L) b)
  obtain ⟨γ, hγ⟩ : ∃ γ, restrictOver (x := w) (cylinderProj W) rfl γ = restrictOver H hH α := by
    obtain ⟨γ, hγ⟩ := (derivedPullback_cylinderProj_map_bijective
      (DerivedCategory.Q.obj (inverseImage R w K)) (DerivedCategory.Q.obj (inverseImage R w L))
        a b).2 (P.mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map (inverseImageOver (cylinderProj W) rfl K).hom ≫
          restrictOver H hH α ≫
          DerivedCategory.Q.map (inverseImageOver (cylinderProj W) rfl L).inv ≫
          P.mapDerivedCategoryFactors.inv.app _)
    refine ⟨γ, restrictOver_eq_iff.2 ?_⟩
    have aux {C : Type _} [Category C] {A A' B B' D D' : C} (a : A ≅ A') (b : B ≅ B')
        (d : A' ⟶ D) (e : D' ≅ B') {f : A ⟶ B} {r : D ⟶ D'}
        (h : f = a.hom ≫ d ≫ r ≫ e.hom ≫ b.inv) :
        (a.inv ≫ f ≫ b.hom) ≫ e.inv = d ≫ r := by
      simp [h]
    exact aux (P.mapDerivedCategoryFactors.app _) (P.mapDerivedCategoryFactors.app _) _
      (DerivedCategory.Q.mapIso (inverseImageOver (cylinderProj W) rfl L).symm) hγ
  have key (s : unitInterval) (hs : (cylinderSlice W s ≫ H) ≫ x = w) :
      restrictOver (cylinderSlice W s ≫ H) hs α = restrictOver (𝟙 W) (Category.id_comp w) γ :=
    (restrictOver_restrictOver H hH (cylinderSlice W s) (x'' := w) rfl hs α).symm.trans
      ((congrArg (restrictOver (cylinderSlice W s) rfl) hγ.symm).trans
        (restrictOver_restrictOver (cylinderProj W) rfl (cylinderSlice W s) rfl rfl γ))
  rw [key, key]

end Homotopy

end Slices

end FurtherNotions.PerverseDescent

end
