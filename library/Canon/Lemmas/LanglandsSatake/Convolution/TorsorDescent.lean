import Canon.Lemmas.LanglandsSatake.Convolution.ExchangeRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.SupportedExchange

/-!
# Descent of an invariant module along a torsor

Let `q : Z ⟶ B` be a map whose fibre square is, over a closed set `E` of `Z`, a closed subvariety
`γ : W ⟶ Z ×_B Z` with projections `f` and `a`: for a torsor under a group `J`, `W = Z × J`, `f`
the projection and `a` the action. Base change computes `q^! q_* M` as `f_* f^! M`, up to what lies
off `E`, when `M` is supported on `E` and has one inverse image along `f` and `a`. So an invariant
module is the inverse image, with support on `E`, of the lowest cohomology of its direct image.

## Main results

* `LanglandsSatake.nonempty_supportedSections_pull_push_torsor_iso`: the exchange for an invariant
  complex.
* `LanglandsSatake.nonempty_supportedSections_pull_lowest_push_iso`: an invariant module is the
  inverse image of the lowest cohomology of its direct image.
* `LanglandsSatake.nonempty_supportedSections_pull_closed_comp_iso`: the same on a closed
  subvariety that carries the module.
-/

noncomputable section

universe w u v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Exchange

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {B Z T W : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z} {γ : W ⟶ T} {f a : W ⟶ Z}
  {U : Z.obj.left.Opens}

/-- **The exchange at an invariant object.** If `M` vanishes on `U` and has one inverse image along
`a` and `f`, the part supported off `U` of `q^! q_* M` is `f_* f^! M`. -/
theorem nonempty_supportFunctor_pull_push_iso
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a) (adj : O.push γ ⊣ O.pull γ)
    (hcounit : ∀ M, O.vanishesOn T (toSchemeHom p₁ ⁻¹ᵁ U ⊔ toSchemeHom p₂ ⁻¹ᵁ U) M →
      IsIso (adj.counit.app M)) {M : H Z} (hM : O.vanishesOn Z U M)
    (hinv : Nonempty ((O.pull a).obj M ≅ (O.pull f).obj M)) :
    Nonempty ((supportFunctor O U).obj ((O.pull q).obj ((O.push q).obj M)) ≅
      (O.push f).obj ((O.pull f).obj M)) := by
  subst hf ha
  obtain ⟨bc⟩ := O.baseChange p₂ p₁ q q h
  obtain ⟨ef⟩ := O.pushComp γ p₁
  obtain ⟨ea⟩ := O.pullComp γ p₂
  obtain ⟨i⟩ := hinv
  let N := (O.pull p₂).obj M
  let N₁ := (supportFunctor O (toSchemeHom p₁ ⁻¹ᵁ U)).obj N
  have : IsIso (adj.counit.app N₁) := hcounit _ <| vanishesOn_sup O
    (isSupportPart_supportι O _ _).vanishesOn
      (vanishesOn_supportFunctor_obj O (O.vanishesOn_pull p₂ hM))
  have hvan := (isSupportPart_supportι O (toSchemeHom γ ⁻¹ᵁ (toSchemeHom p₁ ⁻¹ᵁ U))
    ((O.pull (γ ≫ p₁)).obj M)).isIso_of_vanishesOn (O.vanishesOn_pull (γ ≫ p₁) hM)
  exact ⟨(supportFunctor O U).mapIso (bc.app M) ≪≫ ((supportPushIso O p₁ U).app N).symm ≪≫
    (O.push p₁).mapIso (asIso (adj.counit.app N₁)).symm ≪≫ ef.app _ ≪≫
    (O.push (γ ≫ p₁)).mapIso ((supportPullIso O γ (toSchemeHom p₁ ⁻¹ᵁ U)).app N ≪≫
      (supportFunctor O _).mapIso (ea.app M ≪≫ i) ≪≫ asIso ((supportι O _).app _))⟩

end Exchange

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {B Z T W : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z} {γ : W ⟶ T} {f a : W ⟶ Z}
  (E : Closeds Z.obj.left.toTopCat)

include I in
/-- The exchange for the sections with support at an invariant holonomic complex. -/
theorem nonempty_supportedSections_pull_push_torsor_iso
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a) [IsClosedImmersion (toSchemeHom γ)]
    (hcover : ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ))
    {M : Hol.{w} Z} (hM : I.operations.vanishesOn Z E.compl M)
    (hinv : Nonempty ((P.holPull a).obj M ≅ (P.holPull f).obj M)) :
    Nonempty ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((directImage q.hom).obj M.obj)) ≅
      (directImage f.hom).obj ((shriekPullback f.hom).obj M.obj)) := by
  obtain ⟨adj, hu⟩ := I.closedAdj γ ‹_›
  let U : Z.obj.left.Opens := E.compl
  obtain ⟨e⟩ := nonempty_supportFunctor_pull_push_iso (H := fun X : SmoothVariety k => Hol.{w} X)
    (U := U) I.operations h hf ha adj
    (isIso_counit_of_vanishesOn I γ adj (toSchemeHom p₁ ⁻¹ᵁ U ⊔ toSchemeHom p₂ ⁻¹ᵁ U) fun p => by
      by_cases hp : p ∈ toSchemeHom p₁ ⁻¹ᵁ U ⊔ toSchemeHom p₂ ⁻¹ᵁ U
      · exact Or.inl hp
      · exact Or.inr
          (hcover p (not_not.1 fun h => hp (Or.inl h)) (not_not.1 fun h => hp (Or.inr h))))
    hM hinv
  obtain ⟨s⟩ := nonempty_supportFunctor_iso I E U rfl
  exact ⟨(s.app ((P.holPull q).obj ((P.holPush q).obj M))).symm ≪≫
    (holonomicComplexes Z.obj).ι.mapIso e⟩

include I in
/-- **Descent of an invariant module along a torsor.** Let `M` be a holonomic module supported on
`E` with one inverse image along `f` and `a`. If its direct image is in degrees at least `-d` with
cohomology in a class of modules `A` for which the sections of `q^! A` with support on `E` are in
degree `-d`, then for the lowest cohomology of the direct image these sections are `M`. -/
theorem nonempty_supportedSections_pull_lowest_push_iso
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a) [IsClosedImmersion (toSchemeHom γ)]
    (hcover : ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ))
    (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom f)]
    (Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf B.obj)))
    [Q.IsClosedUnderIsomorphisms] (hzero : ∀ A, IsZero A → Q A)
    (hdeg : ∀ A, Q A → ∀ i, i ≠ -(d : ℤ) → IsZero ((homologyFunctor _ i).obj
      ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj A)))))
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (hM : haveI := Z.property.1; IsHolonomicDModule M) (hM₀ : IsZeroOn M E.compl)
    (hinv : Nonempty ((shriekPullback a.hom).obj ((singleFunctor _ 0).obj M) ≅
      (shriekPullback f.hom).obj ((singleFunctor _ 0).obj M)))
    (hdesc : Nonempty ((homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))
      (-(d : ℤ))).obj ((directImage f.hom).obj
        ((singleFunctor _ 0).obj ((transferBimodule f.hom).sheafTensorOnSheaves.obj M))) ≅ M))
    (hlow : ((directImage q.hom).obj ((singleFunctor _ 0).obj M)).IsGE (-(d : ℤ)))
    (hpush : ∀ i, Q ((homologyFunctor _ i).obj
      ((directImage q.hom).obj ((singleFunctor _ 0).obj M)))) :
    Nonempty ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor
          (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ))).obj
            ((directImage q.hom).obj ((singleFunctor _ 0).obj M))))) ≅
      (singleFunctor _ (-(d : ℤ))).obj M) := by
  have := B.property.1
  have := Z.property.1
  have := W.property.1
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  let M₀ : Hol.{w} Z := ⟨_, holonomicComplexes_single Z.obj hM⟩
  let X := (directImage q.hom).obj ((singleFunctor _ 0).obj M)
  obtain ⟨e⟩ := nonempty_supportedSections_pull_push_torsor_iso I E h hf ha hcover (M := M₀)
    ((vanishesOn_single_iff I E.compl M₀ hM.1.1 (Iso.refl _)).2 hM₀)
    (hinv.map fun i => (holonomicComplexes W.obj).fullyFaithfulι.preimageIso i)
  obtain ⟨b, hb⟩ : ∃ b, X.IsLE b := ((P.holPush q).obj M₀).property.1.2
  obtain ⟨l⟩ := nonempty_lowest_image_iso_of_degree (supportedShriekPullback E q) Q (-(d : ℤ))
    (fun A hA => (isGE_iff _ _).2 fun i hi => hdeg A hA i hi.ne) hzero
    (Functor.fromPUnit.{0} X) (-(d : ℤ)) (fun _ => hlow) (fun _ => ⟨b, hb⟩) fun _ i _ => hpush i
  obtain ⟨s⟩ := nonempty_singleFunctor_shriekPullback_iso f d 0 (-(d : ℤ)) (by omega)
  obtain ⟨t⟩ := nonempty_single_homology_iso (directImage f.hom) (-(d : ℤ)) (-(d : ℤ) + -(d : ℤ))
    (-(d : ℤ)) rfl
  obtain ⟨r⟩ := hdesc
  obtain ⟨c⟩ := nonempty_iso_homology_comp_singleFunctor
    (Functor.fromPUnit.{0} ((supportedShriekPullback E q).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ (-(d : ℤ))).obj X)))) (-(d : ℤ)) fun _ i hi => hdeg _ (hpush _) i hi
  exact ⟨c.app ⟨⟨⟩⟩ ≪≫ (singleFunctor _ (-(d : ℤ))).mapIso (l.app ⟨⟨⟩⟩ ≪≫
    (homologyFunctor _ _).mapIso (e ≪≫ (directImage f.hom).mapIso (s.app M)) ≪≫ t.app _ ≪≫ r)⟩

include I in
/-- **Sections with support on a closed subvariety.** If the sections of `q^! C` with support on
`E` are a module in one degree which is the direct image of a module `N` along a closed immersion
`i`, then those of the inverse image of `C` along `i ≫ q` are `N` in this degree. -/
theorem nonempty_supportedSections_pull_closed_comp_iso {Y : SmoothVariety k} (i : Y ⟶ Z)
    [IsClosedImmersion (toSchemeHom i)] (E' : Closeds Y.obj.left.toTopCat)
    (hE : ∀ p, p ∈ E' ↔ toSchemeHom i p ∈ E) (n : ℤ)
    {C : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf B.obj))}
    (hC : holonomicComplexes B.obj C)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (e : Nonempty ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback q.hom).obj C) ≅ (singleFunctor _ n).obj M))
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (hN : haveI := Y.property.1; IsHolonomicDModule N)
    (t : Nonempty ((directImage i.hom).obj ((singleFunctor _ 0).obj N) ≅
      (singleFunctor _ 0).obj M)) :
    Nonempty ((derivedSupportedSections E' (differentialOperatorSheaf Y.obj)).obj
      ((shriekPullback (i ≫ q).hom).obj C) ≅ (singleFunctor _ n).obj N) := by
  have := B.property.1
  have := Z.property.1
  have := Y.property.1
  have := Y.property.2.2
  let C₀ : Hol.{w} B := ⟨C, hC⟩
  let N₀ : Hol.{w} Y := ⟨_, holonomicComplexes_single Y.obj hN⟩
  obtain ⟨adj, _⟩ := I.closedAdj i ‹_›
  obtain ⟨c⟩ := I.operations.pullComp i q
  obtain ⟨s⟩ := nonempty_shriekPullback_supportedSections_iso P I i E E' hE
    ((P.holPull q).obj C₀).property
  obtain ⟨e⟩ := e
  obtain ⟨t⟩ := t
  let σ (X : SmoothVariety k) := (singleFunctors
    (SheafOfModules.{u} (differentialOperatorSheaf X.obj))).shiftIso (-n) n 0 (by omega)
  exact ⟨(derivedSupportedSections E' (differentialOperatorSheaf Y.obj)).mapIso
      ((holonomicComplexes Y.obj).ι.mapIso (c.app C₀).symm) ≪≫ s.symm ≪≫
    (shriekPullback i.hom).mapIso (e ≪≫ ((σ Z).app M).symm) ≪≫
    ((shriekPullback i.hom).commShiftIso (-n)).app _ ≪≫
    (shiftFunctor _ (-n)).mapIso ((shriekPullback i.hom).mapIso t.symm ≪≫
      (holonomicComplexes Y.obj).ι.mapIso (asIso (adj.unit.app N₀)).symm) ≪≫ (σ Y).app N⟩

end LanglandsSatake
end
