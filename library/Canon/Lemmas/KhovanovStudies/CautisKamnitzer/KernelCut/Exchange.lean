/-
Squares of endofunctors that correspond under comparisons.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelShift.Exchange
import Mathlib.CategoryTheory.Functor.TwoSquare

/-!
# Squares of endofunctors that correspond under comparisons

Let a functor induce another along two functors, each of which carries an endofunctor to one.  A
square of endofunctors on the one side corresponds to one on the other if the comparisons carry
the one to the other at every object.  Corresponding squares are pasted, squares of functors of
complexes correspond to those they induce on derived categories, and so a square of the four
steps of a transform corresponds to the square of the transform.

## Main definitions and results

* `KhovanovStudies.KernelCut.Corresponds`, `KhovanovStudies.KernelCut.Corresponds.vComp`
* `KhovanovStudies.KernelCut.corresponds_descend`
* `KhovanovStudies.KernelCut.corresponds_transform`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace KhovanovStudies.KernelCut

section Squares

variable {W W' U U' Z Z' : Type*} [Category* W] [Category* W'] [Category* U] [Category* U']
  [Category* Z] [Category* Z'] {LW : W ⥤ W'} {LU : U ⥤ U'} {LZ : Z ⥤ Z'} {TW : W ⥤ W}
  {TW' : W' ⥤ W'} {TU : U ⥤ U} {TU' : U' ⥤ U'} {TZ : Z ⥤ Z} {TZ' : Z' ⥤ Z'} {G : W ⥤ U}
  {G' : W' ⥤ U'} {H : U ⥤ Z} {H' : U' ⥤ Z'}

/-- The comparison `e` carries the square `d` of endofunctors to the square `d'`. -/
def Corresponds (σ : LW ⋙ TW' ≅ TW ⋙ LW) (ρ : LU ⋙ TU' ≅ TU ⋙ LU) (e : TwoSquare LW G G' LU)
    (d : TwoSquare TW G G TU) (d' : TwoSquare TW' G' G' TU') : Prop :=
  ∀ z, G'.map (σ.inv.app z) ≫ d'.natTrans.app (LW.obj z) ≫ TU'.map (e.natTrans.app z) =
    e.natTrans.app (TW.obj z) ≫ LU.map (d.natTrans.app z) ≫ ρ.inv.app (G.obj z)

/-- Squares that correspond are pasted to squares that correspond. -/
theorem Corresponds.vComp {σ : LW ⋙ TW' ≅ TW ⋙ LW} {ρ : LU ⋙ TU' ≅ TU ⋙ LU}
    {π : LZ ⋙ TZ' ≅ TZ ⋙ LZ} {e : TwoSquare LW G G' LU} {e₁ : TwoSquare LU H H' LZ}
    {d : TwoSquare TW G G TU} {d' : TwoSquare TW' G' G' TU'} {c : TwoSquare TU H H TZ}
    {c' : TwoSquare TU' H' H' TZ'} (h : Corresponds σ ρ e d d') (h₁ : Corresponds ρ π e₁ c c') :
    Corresponds σ π (e.vComp e₁) (d.vComp c) (d'.vComp c') := fun z => by
  have hc := c'.natTrans.naturality (e.natTrans.app z)
  have he := e₁.natTrans.naturality (d.natTrans.app z)
  have h' := congrArg H'.map (h z)
  have h₁' := h₁ (G.obj z)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at hc he h' h₁'
  simp only [TwoSquare.vComp, Functor.comp_obj, Functor.comp_map, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, id_comp, comp_id, Functor.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% hc, reassoc_of% h', h₁', ← reassoc_of% he]

/-- Correspondence is kept by isomorphisms of the functor upstairs. -/
theorem Corresponds.conj {σ : LW ⋙ TW' ≅ TW ⋙ LW} {ρ : LU ⋙ TU' ≅ TU ⋙ LU}
    {e : TwoSquare LW G G' LU} {d : TwoSquare TW G G TU} {d' : TwoSquare TW' G' G' TU'}
    {G₀ : W ⥤ U} (b : G₀ ≅ G) {e₀ : TwoSquare LW G₀ G' LU}
    (he : ∀ z, e₀.natTrans.app z ≫ LU.map (b.hom.app z) = e.natTrans.app z)
    (h : Corresponds σ ρ e d d') : Corresponds σ ρ e₀
      ((d.whiskerLeft b.inv).whiskerRight b.hom) d' := fun z => by
  have h' := h z
  have hn := ρ.inv.naturality (b.inv.app z)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  have he' : e₀.natTrans.app z = e.natTrans.app z ≫ LU.map (b.inv.app z) := by
    rw [← he, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    simp
  rw [he', Functor.map_comp, reassoc_of% h', ← hn, ← he]
  simp [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.natTrans]
  change _ = _ ≫ LU.map (b.hom.app _) ≫ LU.map (d.natTrans.app z ≫ TU.map (b.inv.app z)) ≫ _
  simp

end Squares

section Descend

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {D : Type*} [Category* D]
  [Abelian D] [HasDerivedCategory D] (T : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
  [CochainComplex.MapsQuasiIsos T] (H : C ⥤ C) [H.Additive] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H] (H' : D ⥤ D) [H'.Additive] [PreservesFiniteLimits H']
  [PreservesFiniteColimits H']

open CochainComplex in
/-- A square of a functor of complexes and exact functors corresponds to the induced one. -/
theorem corresponds_descend
    (e : H.mapHomologicalComplex (up ℤ) ⋙ T ≅ T ⋙ H'.mapHomologicalComplex (up ℤ)) :
    Corresponds H.mapDerivedCategoryFactors H'.mapDerivedCategoryFactors (descendFactors T).hom
      e.hom
      (Functor.isoWhiskerRight (descendMapIso H).symm _ ≪≫ (descendComp _ T).symm ≪≫
        descendNatIso e ≪≫ descendComp T _ ≪≫
          Functor.isoWhiskerLeft _ (descendMapIso H')).hom := fun K => by
  have hn := (descendMapIso H').hom.naturality ((descendFactors T).hom.app K)
  simp [descendNatIso, descendComp, descendMapIso, Localization.Lifting.iso] at hn ⊢

end Descend

section Bifunctor

variable {C₁ C₂ D C₁' C₂' D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* C₁']
  [Category* C₂'] [Category* D'] {Q₁ : C₁ ⥤ C₁'} {Q₂ : C₂ ⥤ C₂'} {Q₃ : D ⥤ D'}
  {G : C₁ ⥤ C₂ ⥤ D} {G' : C₁' ⥤ C₂' ⥤ D'} {S : C₁ ⥤ C₁} {S' : C₁' ⥤ C₁'} {T : D ⥤ D}
  {T' : D' ⥤ D'}

/-- A square of a bifunctor at a fixed second variable.  Named, so that two spellings of the
categories are compared on their own rather than through its components. -/
def atSecond (d : S ⋙ G ⟶ G ⋙ (Functor.whiskeringRight _ _ _).obj T) (y : C₂) :
    TwoSquare S (G.flip.obj y) (G.flip.obj y) T :=
  ((flipFunctor _ _ _).map d).app y

/-- A square of a bifunctor at a fixed second variable corresponds to the one it induces. -/
theorem corresponds_bifunctor (σ : Q₁ ⋙ S' ≅ S ⋙ Q₁) (ρ : Q₃ ⋙ T' ≅ T ⋙ Q₃)
    (l : (((Functor.whiskeringLeft₂ D').obj Q₁).obj Q₂).obj G' ≅
      G ⋙ (Functor.whiskeringRight _ _ _).obj Q₃)
    (d : S ⋙ G ≅ G ⋙ (Functor.whiskeringRight _ _ _).obj T)
    (d' : S' ⋙ G' ≅ G' ⋙ (Functor.whiskeringRight _ _ _).obj T') (y : C₂)
    (hd : ∀ x, (d'.hom.app (Q₁.obj x)).app (Q₂.obj y) =
      ((Functor.whiskeringLeft₂CommIso σ.symm l d ρ.symm).hom.app x).app y)
    (e : TwoSquare Q₁ (G.flip.obj y) (G'.flip.obj (Q₂.obj y)) Q₃)
    (he : ∀ x, e.natTrans.app x = (l.hom.app x).app y) :
    Corresponds σ ρ e (atSecond d.hom y)
      (((flipFunctor _ _ _).map d'.hom).app (Q₂.obj y)) := fun x => by
  simp [hd, he, atSecond, Functor.whiskeringLeft₂CommIso, TwoSquare.natTrans]

end Bifunctor

section Transform

variable {A W V B : Type*} [Category* A] [Category* W] [Category* V] [Category* B]
  {A' W' Y B' : Type*} [Category* A'] [Category* W'] [Category* Y] [Category* B']
  {LA : A ⥤ A'} {LW : W ⥤ W'} {LV : V ⥤ Y} {LB : B ⥤ B'} {q : A ⥤ W} {Ea : W ⥤ V} {Δ : V ⥤ W}
  {π : W ⥤ B} {q' : A' ⥤ W'} {E' : W' ⥤ W' ⥤ Y} {Δ' : Y ⥤ W'} {π' : W' ⥤ B'} {a : W'}
  {TA : A ⥤ A} {TW : W ⥤ W} {TV : V ⥤ V} {TB : B ⥤ B} {TA' : A' ⥤ A'} {TW' : W' ⥤ W'}
  {TY : Y ⥤ Y} {TB' : B' ⥤ B'}

/-- **A square of the four steps of a transform corresponds to the square of the transform.** -/
theorem corresponds_transform {σA : LA ⋙ TA' ≅ TA ⋙ LA} {σW : LW ⋙ TW' ≅ TW ⋙ LW}
    {σV : LV ⋙ TY ≅ TV ⋙ LV} {σB : LB ⋙ TB' ≅ TB ⋙ LB} {e₁ : TwoSquare LA q q' LW}
    {e₂ : TwoSquare LW Ea (E'.flip.obj a) LV} {e₃ : TwoSquare LV Δ Δ' LW}
    {e₄ : TwoSquare LW π π' LB} {d₁ : TwoSquare TA q q TW} {d₂ : TwoSquare TW Ea Ea TV}
    {d₃ : TwoSquare TV Δ Δ TW} {d₄ : TwoSquare TW π π TB} (p : TA' ⋙ q' ≅ q' ⋙ TW')
    (l : TW' ⋙ E' ≅ E' ⋙ (Functor.whiskeringRight _ _ _).obj TY) (k : TY ⋙ Δ' ≅ Δ' ⋙ TW')
    (r : TW' ⋙ π' ≅ π' ⋙ TB')
    (t : TW' ⋙ E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ' ≅
      (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') ⋙ (Functor.whiskeringRight _ _ _).obj TW')
    (ht : ∀ x, (t.hom.app x).app a =
      Δ'.map ((l.hom.app x).app a) ≫ k.hom.app ((E'.obj x).obj a))
    (h₁ : Corresponds σA σW e₁ d₁ p.hom)
    (h₂ : Corresponds σW σV e₂ d₂ (((flipFunctor _ _ _).map l.hom).app a))
    (h₃ : Corresponds σV σW e₃ d₃ k.hom) (h₄ : Corresponds σW σB e₄ d₄ r.hom) :
    Corresponds σA σB (e₁.vComp ((e₂.vComp e₃).vComp e₄))
      (d₁.vComp ((d₂.vComp d₃).vComp d₄))
      (G' := q' ⋙ (E'.flip.obj a ⋙ Δ') ⋙ π')
      ((Functor.transformCommIso (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') p t r).hom.app a) :=
  fun z => by
  have h := (h₁.vComp ((h₂.vComp h₃).vComp h₄)) z
  refine Eq.trans ?_ h
  congr 2
  simp [Functor.transformCommIso, ht, TwoSquare.vComp]

end Transform

end KhovanovStudies.KernelCut

end
