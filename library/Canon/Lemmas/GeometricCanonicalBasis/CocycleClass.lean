import Canon.Lemmas.StatementNotions.EtaleCohomology.FunctorComplex
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Cohomology classes of cocycles

The cohomology of a complex of functors to abelian groups is described by cocycles and boundaries.

## Main definitions

* `cocycles`: the functor of the cocycles.
* `cocycleClass`: the natural map to the cohomology.
* `IsClassMapAt`: the property that the cohomology consists of the cocycles modulo boundaries.

## Main results

* `isClassMapAt_cocycleClass`: the natural map to the cohomology has this property.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory Limits StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section

variable (G : FunctorComplex.{u} C) (n : ℤ)

/-- The cocycles of a complex of functors. -/
def cocycles : C ⥤ AddCommGrpCat.{u} where
  obj E := .of (G.d n E).ker
  map f := AddCommGrpCat.ofHom (((G.map n f).comp (G.d n _).ker.subtype).codRestrict _ fun x ↦
    (G.d_map n f x.1).trans ((congr_arg _ x.2).trans (map_zero _)))
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ Subtype.ext (G.map_id n x.1)
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    Subtype.ext (G.map_comp n f g x.1)

/-- The inclusion of the cocycles. -/
def cocyclesι : cocycles G n ⟶ G.X n where
  app E := AddCommGrpCat.ofHom (G.d n E).ker.subtype

/-- The differential is zero on cocycles. -/
lemma cocyclesι_differential : cocyclesι G n ≫ G.differential n = 0 := by
  ext E x
  exact x.2

end

variable {G : FunctorComplex.{u} C} {Φ : D ⥤ C} {L : CochainComplex (D ⥤ AddCommGrpCat.{u + 1}) ℤ}
  {τ : ∀ n, Φ ⋙ G.X n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ L.X n}
  (hτ : ∀ n, τ n ≫ L.d n (n + 1) =
    Functor.whiskerLeft Φ (Functor.whiskerRight (G.differential n) _) ≫ τ (n + 1)) (n : ℤ)

/-- The map of cocycles for a map of complexes. -/
def toCycles : Φ ⋙ cocycles G n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ L.cycles n :=
  L.liftCycles (Functor.whiskerLeft Φ (Functor.whiskerRight (cocyclesι G n) _) ≫ τ n) (n + 1)
    (by simp) (by
      rw [Category.assoc, hτ, ← Category.assoc, ← Functor.whiskerLeft_comp,
        ← Functor.whiskerRight_comp, cocyclesι_differential, Functor.whiskerRight_zero]
      exact zero_comp)

/-- The cohomology class of a cocycle. -/
def cocycleClass : Φ ⋙ cocycles G n ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ L.homology n :=
  toCycles hτ n ≫ L.homologyπ n

/-- A natural map `γ` from the cocycles in degree `n + 1` to a functor `N` makes `N` the cohomology
at the object `E`: it is surjective, and the cocycles that go to zero are the boundaries. -/
structure IsClassMapAt {n : ℤ} {N : D ⥤ AddCommGrpCat.{u + 1}}
    (γ : Φ ⋙ cocycles G (n + 1) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ N) (E : D) : Prop where
  surjective : Function.Surjective (γ.app E)
  eq_zero_iff {x : G.obj (n + 1) (Φ.obj E)} (hx : G.d (n + 1) _ x = 0) :
    γ.app E (ULift.up ⟨x, hx⟩) = 0 ↔ ∃ y, G.d n _ y = x

/-- The property of class maps does not change under isomorphisms of the target. -/
theorem IsClassMapAt.comp {n : ℤ} {N N' : D ⥤ AddCommGrpCat.{u + 1}}
    {γ : Φ ⋙ cocycles G (n + 1) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ N} {E : D}
    (h : IsClassMapAt γ E) {δ : N ⟶ N'} (hδ : Function.Bijective (δ.app E)) :
    IsClassMapAt (γ ≫ δ) E where
  surjective := hδ.2.comp h.surjective
  eq_zero_iff hx := (map_eq_zero_iff (δ.app E).hom hδ.1).trans (h.eq_zero_iff hx)

variable {E : D}

/-- The values of the map of cocycles. -/
lemma iCycles_toCycles {x : G.obj n (Φ.obj E)} (hx : G.d n _ x = 0) : (L.iCycles n).app E
    ((toCycles hτ n).app E (ULift.up ⟨x, hx⟩)) = (τ n).app E (ULift.up x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (L.liftCycles_i _ _ _ _) E) _

/-- Cocycles with values in a functor category are determined by their values. -/
lemma injective_iCycles_app : Function.Injective ((L.iCycles n).app E) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- The cohomology of a complex of functors consists of the classes of cocycles modulo
boundaries. -/
theorem isClassMapAt_cocycleClass (h : ∀ n, Function.Bijective ((τ n).app E)) :
    IsClassMapAt (cocycleClass hτ (n + 1)) E where
  surjective c := by
    obtain ⟨z, rfl⟩ :=
      (AddCommGrpCat.epi_iff_surjective ((L.homologyπ (n + 1)).app E)).1 inferInstance c
    obtain ⟨x, hx⟩ := (h (n + 1)).2 ((L.iCycles (n + 1)).app E z)
    have hx' : G.d (n + 1) _ x.down = 0 := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hτ (n + 1)) E) x
      have h₂ : (L.d (n + 1) (n + 1 + 1)).app E ((τ (n + 1)).app E x) = 0 := by
        rw [hx]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (L.iCycles_d (n + 1) (n + 1 + 1)) E) z
      exact congr_arg ULift.down ((h (n + 1 + 1)).1 ((h₁.symm.trans h₂).trans (map_zero _).symm))
    refine ⟨ULift.up ⟨x.down, hx'⟩, ?_⟩
    refine congr_arg ((L.homologyπ (n + 1)).app E) (injective_iCycles_app (n + 1) ?_)
    exact (iCycles_toCycles hτ (n + 1) hx').trans hx
  eq_zero_iff {x} hx := by
    have key (y : G.obj n (Φ.obj E)) : (L.iCycles (n + 1)).app E ((L.toCycles n (n + 1)).app E
        ((τ n).app E (ULift.up y))) = (τ (n + 1)).app E (ULift.up (G.d n _ y)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (L.toCycles_i n (n + 1)) E) _).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hτ n) E) _)
    constructor
    · intro hx'
      have h₁ : (ShortComplex.mk _ _ (L.toCycles_comp_homologyπ n (n + 1))).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel n (n + 1) (by simp))
      obtain ⟨z, hz⟩ := (ShortComplex.ab_exact_iff _).1 (h₁.map ((evaluation _ _).obj E)) _ hx'
      obtain ⟨⟨y⟩, rfl⟩ := (h n).2 z
      refine ⟨y, congr_arg ULift.down ((h (n + 1)).1 ?_)⟩
      exact (key y).symm.trans ((congr_arg _ hz).trans (iCycles_toCycles hτ (n + 1) hx))
    · rintro ⟨y, rfl⟩
      refine Eq.trans (congr_arg ((L.homologyπ (n + 1)).app E) ?_)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (L.toCycles_comp_homologyπ n (n + 1)) E)
          ((τ n).app E (ULift.up y)))
      exact injective_iCycles_app (n + 1) ((iCycles_toCycles hτ (n + 1) hx).trans (key y).symm)

section Map

variable {C' : Type*} [Category* C'] {G' : FunctorComplex.{u} C'} {Φ' : D ⥤ C'}
  {m : ∀ n, Φ ⋙ G.X n ⟶ Φ' ⋙ G'.X n} (hm : ∀ n, m n ≫ Functor.whiskerLeft Φ' (G'.differential n) =
    Functor.whiskerLeft Φ (G.differential n) ≫ m (n + 1))

/-- The map of cocycles for a map of complexes of functors. -/
def cocyclesMap : Φ ⋙ cocycles G n ⟶ Φ' ⋙ cocycles G' n where
  app E := AddCommGrpCat.ofHom ((((m n).app E).hom.comp (G.d n _).ker.subtype).codRestrict _
    fun x ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (hm n) E) x.1).trans
      ((congr_arg ((m (n + 1)).app E) x.2).trans (map_zero _)))
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom ((m n).naturality f) x.1)

variable {n} {E : D}

/-- The property of class maps does not change under isomorphisms of complexes. -/
theorem IsClassMapAt.cocyclesMap_comp {N : D ⥤ AddCommGrpCat.{u + 1}}
    {γ : Φ' ⋙ cocycles G' (n + 1) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ N}
    (h : IsClassMapAt γ E) (hE : ∀ n, Function.Bijective ((m n).app E)) :
    IsClassMapAt (G := G) (Φ := Φ) (Functor.whiskerRight (cocyclesMap (n + 1) hm)
      AddCommGrpCat.uliftFunctor.{u + 1, u} ≫ γ) E where
  surjective c := by
    obtain ⟨⟨y, hy⟩, rfl⟩ := h.surjective c
    obtain ⟨x, rfl⟩ := (hE (n + 1)).2 y
    have hx : G.d (n + 1) _ x = 0 := (hE (n + 1 + 1)).1
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hm (n + 1)) E) x).symm.trans
        (hy.trans (map_zero _).symm))
    exact ⟨ULift.up ⟨x, hx⟩, rfl⟩
  eq_zero_iff {x} hx := by
    refine (h.eq_zero_iff (x := (m (n + 1)).app E x) _).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := (hE n).2 y
      exact ⟨y, (hE (n + 1)).1
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (hm n) E) y).symm.trans hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(m n).app E y, ConcreteCategory.congr_hom (NatTrans.congr_app (hm n) E) y⟩

end Map

end ComparisonTheorems.GeometricCanonicalBasis
