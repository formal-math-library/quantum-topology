import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedRings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.SquareImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# Closed substacks of locally equivalent presentations

Let a smooth map of quotient stacks have affine fibre products with charts. Their closed subschemes
determine the cohomology of a closed substack of the source. This stays true for a locally
equivalent presentation of the source, although its fibre products with charts may not be affine.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.bijective_mapExactFunctor_comp_of_isLocalEquivalence`
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} A]
  [HasExt.{w'} B] {U : A ⥤ B} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  {X X₁ Y : A} {X' X₁' Y' : B} (i : U.obj X ≅ X') (i₁ : U.obj X₁ ≅ X₁') (e : U.obj Y ≅ Y') (n : ℕ)

/-- The images of extensions under an exact functor, for isomorphic objects. -/
def mapExtIso : Ext X Y n →+ Ext X' Y' n :=
  ((Ext.mk₀ i.inv).precomp Y' (zero_add n)).comp
    (((Ext.mk₀ e.hom).postcomp _ (add_zero n)).comp (U.mapExtAddHom X Y n))

variable {n}

theorem mapExtIso_apply (y : Ext X Y n) : mapExtIso i e n y = (Ext.mk₀ i.inv).comp
    ((y.mapExactFunctor U).comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n) := rfl

theorem mapExtIso_eq_iff {y : Ext X Y n} {x : Ext X' Y' n} : mapExtIso i e n y = x ↔
    (y.mapExactFunctor U).comp (Ext.mk₀ e.hom) (add_zero n) =
      (Ext.mk₀ i.hom).comp x (zero_add n) := by
  rw [mapExtIso_apply]
  constructor
  · rintro rfl
    simp
  · intro h
    simp [h]

theorem bijective_mapExtIso (h : Function.Bijective (U.mapExtAddHom X Y n)) :
    Function.Bijective (mapExtIso i e n) := by
  have h₁ : Function.Bijective ((Ext.mk₀ e.hom).postcomp (U.obj X) (add_zero n)) :=
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ e.inv).postcomp _ (add_zero n), fun x ↦ by simp,
      fun x ↦ by simp⟩
  have h₂ : Function.Bijective ((Ext.mk₀ i.inv).precomp Y' (zero_add n)) :=
    Function.bijective_iff_has_inverse.2 ⟨(Ext.mk₀ i.hom).precomp _ (zero_add n),
      fun x ↦ by simp, fun x ↦ by simp⟩
  exact h₂.comp (h₁.comp h)

variable {i i₁} in
theorem comp_mapExtIso {g : X₁ ⟶ X} {g' : X₁' ⟶ X'} (h : i₁.hom ≫ g' = U.map g ≫ i.hom)
    (y : Ext X Y n) : (Ext.mk₀ g').comp (mapExtIso i e n y) (zero_add n) =
      mapExtIso i₁ e n ((Ext.mk₀ g).comp y (zero_add n)) := by
  have h' : g' ≫ i.inv = i₁.inv ≫ U.map g := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  rw [mapExtIso_apply, mapExtIso_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp [← Ext.comp_assoc_of_third_deg_zero, h']

variable {e} in
theorem mapExtIso_comp_comp {C D : A} {C' D' : B} {y : Ext C D n} {x : Ext C' D' n}
    {γ : U.obj C ⟶ C'} {δ : U.obj D ⟶ D'} {r : D ⟶ Y} {s : D' ⟶ Y'} {g : X ⟶ C} {g' : X' ⟶ C'}
    (h : i.hom ≫ g' = U.map g ≫ γ) (hr : U.map r ≫ e.hom = δ ≫ s)
    (hx : (y.mapExactFunctor U).comp (Ext.mk₀ δ) (add_zero n) =
      (Ext.mk₀ γ).comp x (zero_add n)) :
    mapExtIso i e n (((Ext.mk₀ g).comp y (zero_add n)).comp (Ext.mk₀ r) (add_zero n)) =
      (Ext.mk₀ g').comp (x.comp (Ext.mk₀ s) (add_zero n)) (zero_add n) := by
  rw [mapExtIso_eq_iff]
  simpa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hr, h] using
    congrArg (fun x ↦ (Ext.mk₀ (U.map g)).comp (x.comp (Ext.mk₀ s) (add_zero n)) (zero_add n)) hx

end

/-- If an exact functor does not change extensions, up to a map, and another one does not change the
extensions of the images, then their composite does not change extensions, up to a map. -/
theorem bijective_mapExactFunctor_comp_of_iso {A : Type u}
    [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A] {B : Type u'} [Category.{v'} B]
    [Abelian B] [HasExt.{w'} B] {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{w''} C]
    {U : A ⥤ B} {V : B ⥤ C} {Q : A ⥤ C} [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q] (α : Q ≅ U ⋙ V) {X Y : A}
    {Y₁ : B} {Y₂ : C} {r₁ : U.obj Y ⟶ Y₁} {e : V.obj Y₁ ≅ Y₂} {r : Q.obj Y ⟶ Y₂}
    (hr : α.hom.app Y ≫ V.map r₁ ≫ e.hom = r) {n : ℕ}
    (h : Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor U).comp (Ext.mk₀ r₁) (add_zero n))
    (h' : Function.Bijective (V.mapExtAddHom (U.obj X) Y₁ n)) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor Q).comp (Ext.mk₀ r) (add_zero n) := by
  convert (bijective_mapExtIso (U := V) (α.app X).symm e h').comp h using 2 with x
  have h₃ := mapExactFunctor_comp_mk₀_app α.hom x
  rw [mapExactFunctor_functor_comp] at h₃
  have h₄ := congrArg (Ext.comp · (Ext.mk₀ (V.map r₁ ≫ e.hom)) (add_zero n)) h₃
  simpa [mapExtIso_apply, ← hr, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using h₄

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.Equations

open Charts

variable {k : Type} [Field k] [Fintype k] {S P T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {φ : Map P T} {hφ : φ.IsSmooth} {ψ : Map S P} (hψ : ψ.IsLocalEquivalence)
  {v : Chart T F ⥤ Chart P F} {adj : chartMap hφ ⊣ v} {E : Equations T} {E' : Equations P}
  {h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : P.Points A),
    E.ideal (φ.onPoints x) ≤ E'.ideal x}
  {hp : ∀ q, (adj.counit.app q).power = 0} {hl : ∀ q, (v.obj q).level = q.level}
  {J : UnitsResolution.{0, 0} k} {U : OpenPart S}
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    x ∈ U.1 A ↔ E'.ideal (ψ.onPoints x) = ⊤)

include hψ hU in
/-- The inverse image for the composite of a smooth map and a local equivalence preserves the
cohomology of closed substacks, if the closed subschemes of the fibre products of the smooth map
have the same cohomology as those of the charts. -/
theorem bijective_mapExactFunctor_comp_of_isLocalEquivalence
    [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
    (hJ : ∀ q : Chart T F, J.IsTorsionEquiv (ℓ ^ q.level) ((fibreHom adj h hp hl).algHom q)) (b : ℤ)
    {Y : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {s : constantSheaf F ℓ ∅ b ⟶ Y}
    (hs : IsOpenQuotient (openSubstack_of_hom F E.openPart) s)
    {Y' : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s' : constantSheaf F ℓ ∅ b ⟶ Y'}
    (hs' : IsOpenQuotient (openSubstack_of_hom F U) s') (hf : (φ.comp ψ).IsSmooth)
    {r : (inverseImage hf ℤ_[ℓ]).obj Y ⟶ Y'}
    (hr : (inverseImage hf ℤ_[ℓ]).map s ≫ r = (constantIso F hf ℓ b).hom ≫ s')
    (X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X Y n ↦
      (x.mapExactFunctor (inverseImage hf ℤ_[ℓ])).comp (Ext.mk₀ r) (add_zero n) := by
  have := HasExt.standard (Sheaf (etaleTopology P F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨Y₁, s₁, hs₁⟩ := exists_isOpenQuotient (openSubstack_of_hom F E'.openPart)
    (constantSheaf F ℓ ∅ b)
  obtain ⟨r₁, hr₁⟩ := (hs.inverseImage hφ).exists_comp_eq hs₁
    (fun p hq ↦ top_le_iff.1 (Eq.trans_le (Eq.symm hq) (h p.point))) (constantIso F hφ ℓ b).hom
  obtain ⟨e, he⟩ := (IsOpenQuotient.iso_comp (constantIso F hψ.isSmooth ℓ b).inv
    ((hs₁.inverseImage hψ.isSmooth).congr fun p ↦ (hU _ p.point).symm)).exists_iso hs'
  let α := (inverseImageCompNatIso F ℓ hψ.isSmooth hφ).symm
  have := hs.epi
  have := (inverseImage (F := F) hf ℤ_[ℓ]).map_epi s
  refine bijective_mapExactFunctor_comp_of_iso α (r₁ := r₁) (e := e) ?_
    (bijective_mapExactFunctor_comp b hs hs₁ hr₁ hJ X n) (hψ.bijective_mapExtAddHom _ _ n)
  have h₁ := α.hom.naturality s
  have h₂ : (inverseImage hψ.isSmooth ℤ_[ℓ]).map ((inverseImage hφ ℤ_[ℓ]).map s) ≫
      (inverseImage hψ.isSmooth ℤ_[ℓ]).map r₁ =
        (inverseImage hψ.isSmooth ℤ_[ℓ]).map (constantIso F hφ ℓ b).hom ≫
          (inverseImage hψ.isSmooth ℤ_[ℓ]).map s₁ := by
    rw [← Functor.map_comp, hr₁, Functor.map_comp]
  rw [← cancel_epi ((inverseImage hf ℤ_[ℓ]).map s), hr, reassoc_of% h₁, reassoc_of% h₂,
    ← inverseImageCompNatIso_inv_comp_constantIso hψ.isSmooth hφ b, ← he]
  simp [α]

end WebsterWilliamson.QuotientStack.Equations
