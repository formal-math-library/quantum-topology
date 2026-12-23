import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.DirectResolutions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.SmoothBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChartSquares
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DerivedMates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# Smooth base change of direct images

Let a map of quotient stacks have fibre products with the charts of the target. In a square of
smooth maps in which these fibre products agree, the canonical map from the inverse image of a
derived direct image to the derived direct image of the inverse image is an isomorphism. It is
enough that this is so after local equivalences of the sources.

## Main definitions

* `FurtherNotions.WebsterWilliamson.squareCompositeIso`: the inverse image along one side of a square.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_mateEquiv_adjointSections`,
  `FurtherNotions.WebsterWilliamson.isIso_mateEquiv_of_isLocalEquivalence`: direct images of sheaves.
* `FurtherNotions.WebsterWilliamson.isIso_mateEquiv_derivedPlus_of_isLocalEquivalence`: derived direct
  images.
-/

universe w

open CategoryTheory Opposite Functor Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] {S T X Y : QuotientStack k}

section Charts

variable {ψ : Map T S} (hψ : ψ.IsSmooth) {δ' : Map Y T} {hδ' : δ'.IsSmooth} {δ : Map X S}
  {hδ : δ.IsSmooth} {κ : Map Y X} (hκ : κ.IsSmooth) (u : (δ.comp κ).Translation (ψ.comp δ'))
  {v' : Chart T F ⥤ Chart Y F} (adj' : chartMap hδ' ⊣ v') {v : Chart S F ⥤ Chart X F}
  (adj : chartMap hδ ⊣ v)

/-- The sections over the fibre products with the charts commute with inverse images, if the fibre
products do so. -/
theorem isIso_mateEquiv_adjointSections
    [IsIso (mateEquiv adj' adj (.mk _ _ _ _ (squareTrans hψ hδ' hδ hκ u))).natTrans] :
    IsIso (mateEquiv (adjointSectionsAdjunction ℤ_[ℓ] adj) (adjointSectionsAdjunction ℤ_[ℓ] adj')
      (.mk _ _ _ _ (squareIso F ℓ hψ hδ' hδ hκ u).hom)).natTrans := by
  have (M : Sheaf (etaleTopology X F) (ModuleCat.{0} ℤ_[ℓ])) :
      IsIso ((mateEquiv (adjointSectionsAdjunction ℤ_[ℓ] adj) (adjointSectionsAdjunction ℤ_[ℓ] adj')
        (.mk _ _ _ _ (squareIso F ℓ hψ hδ' hδ hκ u).hom)).natTrans.app M) := by
    let m := (mateEquiv (adjointSectionsAdjunction ℤ_[ℓ] adj) (adjointSectionsAdjunction ℤ_[ℓ] adj')
      (.mk _ _ _ _ (squareIso F ℓ hψ hδ' hδ hκ u).hom)).natTrans.app M
    let c := (mateEquiv adj' adj (.mk _ _ _ _ (squareTrans hψ hδ' hδ hκ u))).natTrans
    have h (p : (Chart T F)ᵒᵖ) : m.hom.app p = M.obj.map (c.app p.unop).op := by
      rw [show m = _ from mateEquiv_app_eq_homEquiv .., show c.app p.unop = _ from
        mateEquiv_app_eq_homEquiv .., Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
        v.map_comp, op_comp, op_comp, M.obj.map_comp, M.obj.map_comp]
      exact (Category.assoc _ _ _).symm
    have (p : (Chart T F)ᵒᵖ) : IsIso (((sheafToPresheaf _ _).map m).app p) := by
      have := NatIso.isIso_app_of_isIso c p.unop
      exact (h p).symm ▸ Functor.map_isIso M.obj _
    have := NatIso.isIso_of_isIso_app ((sheafToPresheaf _ _).map m)
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  exact NatIso.isIso_of_isIso_app _

end Charts

section LocalEquivalence

variable {X' Y' : QuotientStack k} {φ : Map X' S} (hφ : φ.IsSmooth) {π : Map Y' T}
  (hπ : π.IsSmooth) {χ : Map Y' X'} (hχ : χ.IsSmooth) {ψ : Map T S} (hψ : ψ.IsSmooth)
  (s : (ψ.comp π).Translation (φ.comp χ))

/-- In a square of quotient stacks, the inverse image along the one side is the one for the
composite of the other side. -/
def squareCompositeIso : inverseImage (F := F) hψ ℤ_[ℓ] ⋙ inverseImage hπ ℤ_[ℓ] ≅
    inverseImage (φ := φ.comp χ) (hφ.comp hχ) ℤ_[ℓ] :=
  compositeIso F ℓ hψ hπ (hψ.comp hπ) rfl ≪≫
    (s.inverseImageIso F (hψ.comp hπ) (hφ.comp hχ) ℤ_[ℓ]).symm

variable {δ : Map X S} {hδ : δ.IsSmooth} {δ' : Map Y T} {hδ' : δ'.IsSmooth} {κ : Map Y X}
  (hκ : κ.IsSmooth) {a : Map X' X} (ha : a.IsLocalEquivalence) {b : Map Y' Y}
  (hb : b.IsLocalEquivalence) (h : δ.comp a = φ) (h' : δ'.comp b = π)
  (t : (a.comp χ).Translation (κ.comp b)) (u : (δ.comp κ).Translation (ψ.comp δ'))
  {v : Chart S F ⥤ Chart X F} (adj : chartMap hδ ⊣ v) {v' : Chart T F ⥤ Chart Y F}
  (adj' : chartMap hδ' ⊣ v')

include ha hb hκ h' t adj' in
/-- The inverse image of an injective sheaf is acyclic for the direct image. -/
theorem extAcyclic_inverseImage [HasExt.{w} (Sheaf (etaleTopology Y' F) (ModuleCat.{0} ℤ_[ℓ]))]
    (I : Sheaf (etaleTopology X' F) (ModuleCat.{0} ℤ_[ℓ])) [Injective I] :
    extAcyclic (.ofObj fun q : Chart T F ↦ (inverseImage hπ ℤ_[ℓ]).obj
      (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])))
        ((inverseImage hχ ℤ_[ℓ]).obj I) := by
  rintro _ ⟨q⟩ n x
  let _ := HasExt.standard (Sheaf (etaleTopology Y F) (ModuleCat.{0} ℤ_[ℓ]))
  have := ha.isEquivalence_inverseImage (F := F) ℤ_[ℓ]
  let e := (inverseImage (F := F) ha.isSmooth ℤ_[ℓ]).asEquivalence
  let J := e.inverse.obj I
  have : Injective J := e.toAdjunction.map_injective I inferInstance
  let i₁ : (inverseImage hb.isSmooth ℤ_[ℓ]).obj
      (Sheaf.freeYoneda (etaleTopology Y F) (v'.obj q) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ≅
        (inverseImage hπ ℤ_[ℓ]).obj
          (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) :=
    (inverseImage hb.isSmooth ℤ_[ℓ]).mapIso (inverseImageFreeIso ℤ_[ℓ] adj' q) ≪≫
      (compositeIso F ℓ hδ' hb.isSmooth hπ h').app _
  let i₂ : (inverseImage hb.isSmooth ℤ_[ℓ]).obj ((inverseImage hκ ℤ_[ℓ]).obj J) ≅
      (inverseImage hχ ℤ_[ℓ]).obj I :=
    (squareIso F ℓ hκ hb.isSmooth ha.isSmooth hχ t).app J ≪≫
      (inverseImage hχ ℤ_[ℓ]).mapIso (e.counitIso.app I)
  obtain ⟨y, hy⟩ := (hb.bijective_mapExtAddHom _ _ (n + 1)).2
    ((Ext.mk₀ i₁.hom).comp (x.comp (Ext.mk₀ i₂.inv) (add_zero _)) (zero_add _))
  rw [(isFlabby_inverseImage hκ J).ext_eq_zero y, map_zero] at hy
  have h₁ : x.comp (Ext.mk₀ i₂.inv) (add_zero _) = 0 := by
    simpa using (congrArg ((Ext.mk₀ i₁.inv).comp · (zero_add _)) hy.symm).trans (Ext.comp_zero ..)
  simpa using (congrArg (Ext.comp · (Ext.mk₀ i₂.hom) (add_zero _)) h₁).trans (Ext.zero_comp ..)

/-- The sections over the charts in a square of quotient stacks, up to local equivalences. -/
theorem map_chartMapIso_inv {h₁ : (ψ.comp (δ'.comp b)).IsSmooth}
    {h₂ : ((δ.comp a).comp χ).IsSmooth} {s : (ψ.comp (δ'.comp b)).Translation ((δ.comp a).comp χ)}
    (hs : ∀ {A : Type} [CommRing A] [Algebra k A] (z : Y'.Points A),
      s.elem z * (u.elem (b.onPoints z) * δ.onGroup A (t.elem z)) = 1)
    (P : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]) (r : Chart Y' F) :
    P.map ((s.chartMapIso F h₁ h₂).inv.app r).op =
      P.map ((u.chartMapIso F (hδ.comp hκ) (hψ.comp hδ')).hom.app
        ((chartMap hb.isSmooth).obj r)).op ≫
          P.map ((chartMap hδ).map ((t.chartMapIso F (ha.isSmooth.comp hχ)
            (hκ.comp hb.isSmooth)).hom.app r)).op := by
  have h : (s.chartMapIso F h₁ h₂).inv.app r =
      (chartMap hδ).map ((t.chartMapIso F (ha.isSmooth.comp hχ) (hκ.comp hb.isSmooth)).hom.app r) ≫
        (u.chartMapIso F (hδ.comp hκ) (hψ.comp hδ')).hom.app ((chartMap hb.isSmooth).obj r) := by
    refine Chart.Hom.ext rfl rfl ?_
    change (s.elem r.point)⁻¹ = mapGroup (AlgHom.id k _) (u.elem (b.onPoints r.point)) *
      δ.onGroup _ (t.elem r.point)
    rw [mapGroup_id]
    exact inv_eq_of_mul_eq_one_right (hs _)
  exact (congrArg (fun f ↦ P.map f.op) h).trans (P.map_comp _ _)

variable (hs : ∀ {A : Type} [CommRing A] [Algebra k A] (z : Y'.Points A),
  s.elem z * (u.elem (b.onPoints z) * δ.onGroup A (t.elem z)) = 1)

include hs in
/-- The inverse images in a square of quotient stacks are those in the square of the images under
local equivalences. -/
theorem squareCompositeIso_coherence (M : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    (compositeIso F ℓ hδ' hb.isSmooth hπ h').hom.app ((inverseImage hψ ℤ_[ℓ]).obj M) ≫
        (squareCompositeIso ℓ hφ hπ hχ hψ s ≪≫ (compositeIso F ℓ hφ hχ _ rfl).symm).hom.app M =
      (inverseImage hb.isSmooth ℤ_[ℓ]).map ((squareIso F ℓ hψ hδ' hδ hκ u).hom.app M) ≫
        (squareIso F ℓ hκ hb.isSmooth ha.isSmooth hχ t).hom.app ((inverseImage hδ ℤ_[ℓ]).obj M) ≫
          (inverseImage hχ ℤ_[ℓ]).map ((compositeIso F ℓ hδ ha.isSmooth hφ h).hom.app M) := by
  subst h h'
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r ↦ ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact congr(($(map_chartMapIso_inv (hδ := hδ) (hδ' := hδ') ℓ hχ hψ hκ ha hb t u
    (h₁ := hψ.comp hπ) (h₂ := hφ.comp hχ) hs M.obj r.unop)).hom x)

include ha hb hκ h h' t hs in
/-- Direct images of sheaves commute with smooth inverse images, if the fibre products with charts
do so after a local equivalence. -/
theorem isIso_mateEquiv_of_isLocalEquivalence
    [IsIso (mateEquiv adj' adj (.mk _ _ _ _ (squareTrans hψ hδ' hδ hκ u))).natTrans] :
    IsIso (mateEquiv (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ ℤ_[ℓ]))
      (Adjunction.ofIsLeftAdjoint (inverseImage hπ ℤ_[ℓ]))
        (squareOfIso (squareCompositeIso ℓ hφ hπ hχ hψ s)
          (compositeIso F ℓ hφ hχ _ rfl))).natTrans := by
  have := isIso_mateEquiv_adjointSections ℓ hψ hκ u adj' adj
  have := ha.isEquivalence_inverseImage (F := F) ℤ_[ℓ]
  have := hb.isEquivalence_inverseImage (F := F) ℤ_[ℓ]
  exact isIso_mateEquiv_of_isEquivalence (adjointSectionsAdjunction ℤ_[ℓ] adj) _
    (adjointSectionsAdjunction ℤ_[ℓ] adj') _ (compositeIso F ℓ hδ ha.isSmooth hφ h)
    (compositeIso F ℓ hδ' hb.isSmooth hπ h') (squareIso F ℓ hκ hb.isSmooth ha.isSmooth hχ t)
    (squareCompositeIso_coherence ℓ hφ hπ hχ hψ s hκ ha hb h h' t u hs)

include ha hb hκ h h' t hs in
/-- Derived direct images commute with smooth inverse images, if the fibre products with charts do
so after a local equivalence. -/
theorem isIso_mateEquiv_derivedPlus_of_isLocalEquivalence
    [IsIso (mateEquiv adj' adj (.mk _ _ _ _ (squareTrans hψ hδ' hδ hκ u))).natTrans] :
    IsIso (mateEquiv (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hφ ℤ_[ℓ])).derivedPlus
      (Adjunction.ofIsLeftAdjoint (inverseImage hπ ℤ_[ℓ])).derivedPlus
        (squareOfIso (derivedPlusCompIso (squareCompositeIso ℓ hφ hπ hχ hψ s))
          (derivedPlusCompIso (compositeIso F ℓ hφ hχ _ rfl)))).natTrans := by
  have := isIso_mateEquiv_of_isLocalEquivalence ℓ hφ hπ hχ hψ s hκ ha hb h h' t u adj adj' hs
  have := (Adjunction.ofIsLeftAdjoint (inverseImage (F := F) hπ ℤ_[ℓ])).rightAdjoint_preservesLimits
  let _ := HasExt.standard (Sheaf (etaleTopology Y' F) (ModuleCat.{0} ℤ_[ℓ]))
  exact isIso_mateEquiv_derivedPlus _ _ _ _ (isAcyclicClass_of_adjunction (.ofIsLeftAdjoint _))
    fun I _ ↦ extAcyclic_inverseImage ℓ hπ hχ hκ ha hb h' t adj' I

end LocalEquivalence

end FurtherNotions.WebsterWilliamson
