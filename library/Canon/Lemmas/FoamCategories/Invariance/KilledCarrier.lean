/-
Complexes without unbounded weights and their images under a foamation.
-/
import Canon.FoamCategories.FoamComplex
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Invariance.ImageComposite
import Canon.Lemmas.FoamCategories.Invariance.KilledGl

/-!
# Images of complexes of `gl_m` without unbounded weights

A foamation carries bounded complexes of the 2-category without unbounded weights to bounded
complexes of the completed target, identities to identities, horizontal composites to horizontal
composites and homotopy equivalences to homotopy equivalences.

## Main results

* `FoamCat.IsFoamation.killedImage`: the image of a complex.
* `FoamCat.IsFoamation.nonempty_killedImage_hcompComplex`: composites.
* `FoamCat.IsFoamation.nonempty_killedImage_identity`: identities.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory Limits Idempotents HomologicalComplex

noncomputable section

namespace FoamCat

/-- The 2-morphisms between the composite of images and the image of a composite of idempotents
are natural. -/
theorem mapComp_hcomp₂_natural {B C : Type*} [Bicategory B] [Bicategory C] (F : Pseudofunctor B C)
    {a b c : B} {P P' : Karoubi (a ⟶ b)} {Q Q' : Karoubi (b ⟶ c)} (η : P ⟶ P') (θ : Q ⟶ Q') :
    hcomp₂ (F.map₂ η.f) (F.map₂ θ.f) ≫
        hcomp₂ (F.map₂ P'.p) (F.map₂ Q'.p) ≫ (F.mapComp P'.X Q'.X).inv =
      (hcomp₂ (F.map₂ P.p) (F.map₂ Q.p) ≫ (F.mapComp P.X Q.X).inv) ≫
        F.map₂ (hcomp₂ η.f θ.f) := by
  simp [map₂_hcomp₂, hcomp₂_comp_hcomp₂_assoc, ← F.map₂_comp]

variable {k : Type u} [Field k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The functor of a foamation on a hom category without unbounded weights. -/
abbrev IsFoamation.killedHomFunctor (h : IsFoamation n Φ) (lam mu : Fin m → ℤ) :
    (killedWeight (k := k) n lam ⟶ killedWeight n mu) ⥤
      (completedObj Φ lam ⟶ completedObj Φ mu) :=
  h.killedLift lam mu

/-- The functor on killed 1-morphisms is additive. -/
theorem IsFoamation.killedHomFunctor_additive (h : IsFoamation n Φ) (lam mu : Fin m → ℤ) :
    (h.killedHomFunctor lam mu).Additive := by
  have := completedFunctor_additive Φ h.additive lam mu
  exact liftObjectQuotient_additive (completedFunctor Φ lam mu)
    fun _ hz => h.id_completedFunctor_eq_zero hz

/-- The image of a bounded complex. -/
def IsFoamation.killedImage (h : IsFoamation n Φ) {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) :
    BoundedHomComplex (completedObj Φ lam) (completedObj Φ mu) :=
  haveI := h.killedHomFunctor_additive lam mu
  ⟨((h.killedHomFunctor lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1,
    K.2.subset fun _ hp hz => hp ((h.killedHomFunctor lam mu).map_isZero hz)⟩

/-- Homotopy equivalent complexes have homotopy equivalent images. -/
def IsFoamation.killedImageHomotopyEquiv (h : IsFoamation n Φ) {lam mu : Fin m → ℤ}
    {K L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)}
    (e : HomotopyEquiv K.1 L.1) : HomotopyEquiv (h.killedImage K).1 (h.killedImage L).1 :=
  haveI := h.killedHomFunctor_additive lam mu
  (h.killedHomFunctor lam mu).mapHomotopyEquiv e

/-- The comparison of the composites of 1-morphisms. -/
def IsFoamation.killedCompIso (h : IsFoamation n Φ) (lam mu nu : Fin m → ℤ) :
    restrictBifunctor (h.killedHomFunctor lam mu) (h.killedHomFunctor mu nu)
        (precomposing (completedObj Φ lam) (completedObj Φ mu) (completedObj Φ nu)) ≅
      postBifunctor (precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
        (killedWeight n nu)) (h.killedHomFunctor lam nu) :=
  NatIso.ofComponents
    (fun P => NatIso.ofComponents (fun Q => (completedFunctorCompIso Φ P.as Q.as).symm)
      (by
        intro Q Q' θ
        obtain ⟨θ, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = θ :=
          (objectQuotientFunctor _).map_surjective θ
        refine Karoubi.hom_ext _ _ ?_
        exact mapComp_hcomp₂_natural Φ (𝟙 P.as) θ))
    (by
      intro P P' η
      obtain ⟨η, rfl⟩ : ∃ t, (objectQuotientFunctor _).map t = η :=
        (objectQuotientFunctor _).map_surjective η
      ext Q
      refine Karoubi.hom_ext _ _ ?_
      exact mapComp_hcomp₂_natural Φ η (𝟙 Q.as))

/-- The image of a composite is the composite of the images. -/
theorem IsFoamation.nonempty_killedImage_hcompComplex (h : IsFoamation n Φ)
    {lam mu nu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu))
    (L : BoundedHomComplex (killedWeight (k := k) n mu) (killedWeight n nu)) :
    Nonempty ((hcompComplex (h.killedImage K) (h.killedImage L)).1 ≅
      (h.killedImage (hcompComplex K L)).1) := by
  have := h.killedHomFunctor_additive lam mu
  have := h.killedHomFunctor_additive mu nu
  have := h.killedHomFunctor_additive lam nu
  have := precomposing_additive (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)
  have : ∀ f, ((precomposing (killedWeight (k := k) n lam) (killedWeight n mu)
    (killedWeight n nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have := precomposing_additive (completedObj Φ lam) (completedObj Φ mu) (completedObj Φ nu)
  have : ∀ f, ((precomposing (completedObj Φ lam) (completedObj Φ mu)
    (completedObj Φ nu)).obj f).Additive := precomposing_obj_additive _ _ _
  have := hasMapBifunctor_of_isBounded (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) K.2 L.2
  have := hasMapBifunctor_of_isBounded (postBifunctor (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) (h.killedHomFunctor lam nu)) K.2 L.2
  have := hasMapBifunctor_of_isBounded (restrictBifunctor (h.killedHomFunctor lam mu)
    (h.killedHomFunctor mu nu)
    (precomposing (completedObj Φ lam) (completedObj Φ mu) (completedObj Φ nu))) K.2 L.2
  have : HasMapBifunctor
      (((h.killedHomFunctor lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.1)
      (((h.killedHomFunctor mu nu).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.1)
      (precomposing (completedObj Φ lam) (completedObj Φ mu) (completedObj Φ nu))
      (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded _ (h.killedImage K).2 (h.killedImage L).2
  obtain ⟨e⟩ := nonempty_mapBifunctorPostIso (precomposing (killedWeight (k := k) n lam)
    (killedWeight n mu) (killedWeight n nu)) (h.killedHomFunctor lam nu) (L := L.1) K.2
  exact ⟨mapBifunctorMapComplexIso (ComplexShape.up ℤ) _ _ _ K.1 L.1 ≪≫
    mapBifunctorIsoOfNatIso (ComplexShape.up ℤ) (h.killedCompIso lam mu nu) K.1 L.1 ≪≫ e⟩

/-- The image of the identity is the identity. -/
theorem IsFoamation.nonempty_killedImage_identity (h : IsFoamation n Φ) (lam : Fin m → ℤ) :
    Nonempty ((h.killedImage (identityComplex (killedWeight (k := k) n lam))).1 ≅
      (identityComplex (completedObj Φ lam)).1) := by
  have := h.killedHomFunctor_additive lam lam
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n lam) :=
    hasZeroObject_of_hasFiniteBiproducts _
  have : HasZeroObject (completedObj Φ lam ⟶ completedObj Φ lam) :=
    hasZeroObject_of_hasFiniteBiproducts _
  let e : (h.killedHomFunctor lam lam).obj (𝟙 (killedWeight n lam)) ≅ 𝟙 (completedObj Φ lam) :=
    { hom := ⟨(Φ.mapId (glWeight k lam)).hom, by
        change Φ.map₂ (𝟙 _) ≫ _ ≫ 𝟙 _ = _
        rw [Φ.map₂_id]
        exact (Category.id_comp _).trans (Category.comp_id _)⟩
      inv := ⟨(Φ.mapId (glWeight k lam)).inv, by
        change 𝟙 _ ≫ _ ≫ Φ.map₂ (𝟙 _) = _
        rw [Φ.map₂_id]
        exact (Category.id_comp _).trans (Category.comp_id _)⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        change (Φ.mapId _).hom ≫ (Φ.mapId _).inv = Φ.map₂ (𝟙 _)
        simp)
      inv_hom_id := Karoubi.hom_ext _ _ (by
        change (Φ.mapId _).inv ≫ (Φ.mapId _).hom = 𝟙 _
        simp) }
  exact ⟨(singleMapHomologicalComplex (h.killedHomFunctor lam lam) (ComplexShape.up ℤ) 0).app _ ≪≫
    (single _ (ComplexShape.up ℤ) 0).mapIso e⟩

end FoamCat

end
