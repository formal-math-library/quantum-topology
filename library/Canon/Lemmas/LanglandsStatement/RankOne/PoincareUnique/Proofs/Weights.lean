import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.AnimatedLocality
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.AtlasCocycle
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.EtaleAtlas
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.UnitCocycle
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassifyingTorsors

/-!
# The weights of a class on `Y × B𝔾ₘ`

The automorphisms of the trivial line bundle act by units on a class of sheaves on `Y × B𝔾ₘ` that is
trivial along the atlas `Y ⟶ Y × B𝔾ₘ`.  These weights are natural in the point of `Y`, and the class
is trivial if they are.

## Main results

* `LanglandsSpectral.RankOne.bijective_pullbackClass_toPrestackMap`: étale local surjections.
* `LanglandsSpectral.RankOne.UnitPoint.exists_weights`: the weights over a pointed prestack.
* `LanglandsSpectral.RankOne.exists_weights`: the weights of a class on `Y × B𝔾ₘ`.
-/

universe u

open CategoryTheory SSet DerivedGeometry
open DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsSpectral.RK1 (classifyingGm trivialPointGm prodAtlas)
open SatakeTheory.DerivedFoundations (exists_isAugmentedCechConerve_conerveDiagram)

noncomputable section

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

section Locality

variable {k : Type u} [Field k] [CharZero k] {X V : ClassicalPrestack k}

/-- **Pullback of classes along a fully faithful étale local surjection** of prestacks on ordinary
algebras is bijective. -/
theorem bijective_pullbackClass_toPrestackMap (F : V.toBasedCategory ⥤ᵇ X.toBasedCategory)
    [F.toFunctor.Full] [F.toFunctor.Faithful]
    (hF : ∀ x : X.obj, ∃ (v : V.obj) (m : x ⟶ F.obj v), (X.p.map m).hom.toRingHom.Etale ∧
      (X.p.map m).hom.toRingHom.FaithfullyFlat) :
    Function.Bijective (pullbackClass (toPrestackMap F)) := by
  refine bijective_pullbackClass_of_isLocalAlong fun U hU => ?_
  have h := (isLocalAlong_animatedPointsMap exists_isAugmentedCechConerve_conerveDiagram F hF
    hU).comp (X.isLocalAlong_toPrestackUnit hU.1)
  rw [← toPrestackUnit_naturality] at h
  exact IsLocalAlong.of_comp_left (V.isLocalAlong_toPrestackUnit hU.1) h

end Locality

section Weights

/-- The automorphisms of the point given by units are natural. -/
theorem UnitPoint.map_comp_symm {k : Type u} [CommRing k] {B : ClassicalPrestack k}
    {G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ B.toBasedCategory} (e : UnitPoint G₀)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (t : Rˣ) :
    G₀.map f ≫ ((e.equiv S).symm (Units.map f.hom.toRingHom.toMonoidHom t)).1 =
      ((e.equiv R).symm t).1 ≫ G₀.map f := by
  obtain ⟨g', ⟨hg', h⟩, -⟩ := B.existsUnique_factor (G₀.map f)
    (((e.equiv R).symm t).1 ≫ G₀.map f) (𝟙 _)
      (by rw [Functor.map_comp, ((e.equiv R).symm t).2, Category.comp_id, Category.id_comp])
  have h' := e.equiv_natural f _ ((e.equiv R).symm t).2 g' hg' h
  rw [Subtype.coe_eta, Equiv.apply_symm_apply] at h'
  rw [← h', Equiv.symm_apply_apply]
  exact h

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k}

/-- **The weights of a class on `Y × B`** that is trivial along the atlas `Y ⟶ Y × B` of a point of
`B` whose automorphisms are the units. -/
theorem UnitPoint.exists_weights {B : ClassicalPrestack k}
    {G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ B.toBasedCategory} (e : UnitPoint G₀)
    {c : SheafClasses (Y.prod B).toPrestack}
    (hc : pullbackClass (toPrestackMap (prodAtlas Y G₀)) c = 1) :
    ∃ δ : ∀ y : Y.obj, (Y.p.obj y)ˣ → (Y.p.obj y)ˣ,
      (∀ {y z : Y.obj} (φ : y ⟶ z) (t : (Y.p.obj y)ˣ),
        δ z (Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom t) =
          Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom (δ y t)) ∧
      ((∀ y t, δ y t = 1) → c = 1) ∧
      ∀ {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ Y.toBasedCategory),
        pullbackClass (toPrestackMap (prodLift ((fiberProductFst T.toFinal B.toFinal).comp g)
          (fiberProductSnd T.toFinal B.toFinal))) c = 1 → ∀ x t, δ (g.obj x) t = 1 := by
  let P : ObjectProperty (Y.prod B).obj := fun x =>
    Nonempty ((prodAtlas Y G₀).obj (FiberProductPoint.fst x) ⟶ x)
  have hP : ∀ {a b : (Y.prod B).obj}, (a ⟶ b) → P a → P b := fun f ⟨m⟩ =>
    ⟨(exists_prodAtlas_factor G₀ (m ≫ f)).choose⟩
  have hs : ∀ y, P ((prodAtlas Y G₀).obj y) := fun y => ⟨𝟙 _⟩
  let ρ := restrictPointsι (Y.prod B) P hP
  have : ρ.toFunctor.Full := inferInstanceAs P.ι.Full
  have : ρ.toFunctor.Faithful := inferInstanceAs P.ι.Faithful
  have hρ := bijective_pullbackClass_toPrestackMap ρ fun x => by
    obtain ⟨x', m, h, h'⟩ := e.exists_reach_prodAtlas x
    exact ⟨⟨x', h⟩, m, h'⟩
  let s' : Y.toBasedCategory ⥤ᵇ (restrictPoints (Y.prod B) P hP).toBasedCategory :=
    restrictPointsLift (prodAtlas Y G₀) hs
  have hc' : pullbackClass (toPrestackMap s') (pullbackClass (toPrestackMap ρ) c) = 1 :=
    (pullbackClass_pullbackClass _ _ c).trans
      ((congrArg (fun f => pullbackClass f c) (toPrestackMap_comp s' ρ).symm).trans hc)
  obtain ⟨u, hu, htriv⟩ := exists_unitCocycle s'
    (fun v => ⟨FiberProductPoint.fst v.obj, v.property.map P.homMk⟩) hc'
  refine ⟨fun y t => u (P.homMk (prodAtlasEnd G₀ y ((e.equiv _).symm t)) :
    prodAtlasPoint (hP := hP) hs y ⟶ prodAtlasPoint hs y), fun {y z} φ t => ?_, fun h => ?_, ?_⟩
  · exact unitCocycle_prodAtlasEnd hs hu φ _ _ (e.map_comp_symm (Y.p.map φ) t)
  · obtain ⟨w, hw⟩ := (htriv s').1 hc'
    have h₁ : ∀ y g, u (P.homMk (prodAtlasEnd G₀ y g) :
        prodAtlasPoint (hP := hP) hs y ⟶ prodAtlasPoint hs y) = 1 := fun y g => by
      obtain ⟨t, rfl⟩ := (e.equiv _).symm.surjective g
      exact h y t
    have h₂ := (htriv (𝟙 (restrictPoints (Y.prod B) P hP).toBasedCategory)).2
      (exists_coboundary_of_prodAtlas hs hu
        (fun v => ⟨FiberProductPoint.fst v.obj, v.property.map P.homMk⟩) h₁ hw)
    rw [toPrestackMap_id, pullbackClass_pullbackClass, Category.id_comp] at h₂
    exact hρ.1 (h₂.trans (map_one _).symm)
  · rintro ⟨⟨To, _, Tp⟩, hT, hT'⟩ ⟨(G : To ⥤ Y.obj), (hG : G ⋙ Y.p = Tp)⟩ h x t
    subst hG
    let T : ClassicalPrestack k := ⟨⟨To, inferInstance, G ⋙ Y.p⟩, hT, hT'⟩
    let g : T.toBasedCategory ⥤ᵇ Y.toBasedCategory := ⟨G, rfl⟩
    let g' : (T.prod B).toBasedCategory ⥤ᵇ (Y.prod B).toBasedCategory :=
      prodLift ((fiberProductFst T.toFinal B.toFinal).comp g) (fiberProductSnd T.toFinal B.toFinal)
    let Q : ObjectProperty (T.prod B).obj := fun z => P (g'.obj z)
    have hQ : ∀ {a b : (T.prod B).obj}, (a ⟶ b) → Q a → Q b := fun f => hP (g'.map f)
    let r : (restrictPoints (T.prod B) Q hQ).toBasedCategory ⥤ᵇ
        (restrictPoints (Y.prod B) P hP).toBasedCategory :=
      restrictPointsLift ((restrictPointsι (T.prod B) Q hQ).comp g') fun z => z.property
    have hr : pullbackClass (toPrestackMap r) (pullbackClass (toPrestackMap ρ) c) = 1 := by
      refine (pullbackClass_pullbackClass _ _ c).trans ?_
      refine (congrArg (fun f => pullbackClass f c) ((toPrestackMap_comp r ρ).symm.trans
        (toPrestackMap_comp (restrictPointsι (T.prod B) Q hQ) g'))).trans ?_
      refine (pullbackClass_pullbackClass _ _ c).symm.trans ?_
      exact (congrArg _ h).trans (map_one _)
    obtain ⟨w, hw⟩ := (htriv r).1 hr
    let a := (e.equiv (Y.p.obj (G.obj x))).symm t
    let v : (restrictPoints (T.prod B) Q hQ).obj := ⟨(prodAtlas T G₀).obj x, hs (G.obj x)⟩
    let φ : v ⟶ v := Q.homMk (prodAtlasEnd (Y := T) G₀ x a)
    have hφ : r.map φ = (P.homMk (prodAtlasEnd G₀ (G.obj x) a) :
        prodAtlasPoint (hP := hP) hs (G.obj x) ⟶ prodAtlasPoint hs (G.obj x)) :=
      P.hom_ext (FiberProductPoint.Hom.ext (G.map_id x) rfl)
    have h₁ : Units.map ((restrictPoints (Y.prod B) P hP).p.map (r.map φ)).hom.toRingHom.toMonoidHom
        (w v) = w v := unitsMap_eq_self (R := Y.p.obj (G.obj x))
      ((congrArg Y.p.map (G.map_id x)).trans (Y.p.map_id _)) _
    have h₂ : w v = u (r.map φ) * w v := (hw φ).trans (congrArg (u (r.map φ) * ·) h₁)
    exact (congrArg u hφ).symm.trans (right_eq_mul.1 h₂)

/-- **The weights of a class** on `Y × pt/𝔾ₘ` that is trivial along the trivial line: the
automorphisms of the trivial line act on it by units, and it is trivial if they act trivially. -/
theorem exists_weights {c : SheafClasses (Y.prod (classifyingGm (CommRingCat.of k))).toPrestack}
    (hc : pullbackClass (toPrestackMap (prodLift (BasedFunctor.id _)
      (Y.toFinal.comp (trivialPointGm (CommRingCat.of k))))) c = 1) :
    ∃ δ : ∀ y : Y.obj, (Y.p.obj y)ˣ → (Y.p.obj y)ˣ,
      (∀ {y z : Y.obj} (φ : y ⟶ z) (t : (Y.p.obj y)ˣ),
        δ z (Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom t) =
          Units.map (Y.p.map φ).hom.toRingHom.toMonoidHom (δ y t)) ∧
      ((∀ y t, δ y t = 1) → c = 1) ∧
      ∀ {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ Y.toBasedCategory),
        pullbackClass (toPrestackMap (prodLift ((fiberProductFst T.toFinal
          (classifyingGm (CommRingCat.of k)).toFinal).comp g) (fiberProductSnd T.toFinal
            (classifyingGm (CommRingCat.of k)).toFinal))) c = 1 →
          ∀ x t, δ (g.obj x) t = 1 :=
  (unitPointGm (CommRingCat.of k)).exists_weights hc

end Weights

end LanglandsSpectral.RankOne

end
