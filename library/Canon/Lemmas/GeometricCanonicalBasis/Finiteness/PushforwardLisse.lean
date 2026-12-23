/-
The complexes on a scheme over a domain whose direct images over large normal rings are lisse.
-/
import Canon.Lemmas.GeometricCanonicalBasis.CurveModel.SpreadingOut
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.DisjointSections
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.TwoCharts
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero

/-!
# Direct images over large normal rings

Let `f` be a morphism to the spectrum of a domain `A` and `Ω` an algebraically closed field over
`A`. We consider the complexes on the source of `f` whose direct images over all large normal rings
between `A` and `Ω` are lisse.

## Main definitions

* `AdicComplex.pushforwardLisse Ω f`: these complexes. They are a triangulated subcategory.

## Main results

* `AdicComplex.pushforwardLisse_of_cover`: the condition may be checked on two open subschemes and
  their intersection.
-/

universe u

open CategoryTheory Limits ZeroObject AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type u} (Ω : Type u) [CommRing A] [Field Ω] [Algebra A Ω]
  {X : Scheme.{u}}

namespace AdicComplex

/-- The complexes on `X` whose direct images to the large normal subrings of `Ω` are lisse. -/
def pushforwardLisse (f : X ⟶ Spec (.of A)) : ObjectProperty (AdicComplex ℓ X) := fun K ↦
  ∀ᶠ V : Subalgebra A Ω in largeSubalgebras A Ω, IsIntegrallyClosedIn V Ω →
    ∀ {X' : Scheme.{u}} {p : X' ⟶ X} {q : X' ⟶ Spec (.of V)},
      IsPullback p q f (Spec.map (CommRingCat.ofHom (algebraMap A V))) →
        ((pushforward ℓ q).obj ((pullback ℓ p).obj K)).IsLisse

variable {Ω} {f : X ⟶ Spec (.of A)}

instance : (pushforwardLisse (ℓ := ℓ) Ω f).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ h.mono fun _ h hV _ p q sq ↦ ObjectProperty.prop_of_iso IsLisse
    ((pushforward ℓ q).mapIso ((pullback ℓ p).mapIso e)) (h hV sq)⟩

instance : (pushforwardLisse (ℓ := ℓ) Ω f).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, .of_forall fun V _ _ p q _ ↦
    ObjectProperty.prop_of_isZero IsLisse (((pushforward ℓ q).map_isZero
      ((pullback ℓ p).map_isZero (isZero_zero _))))⟩
  isStableUnderShiftBy n := ⟨fun K h ↦ h.mono fun V h hV _ p q sq ↦
    ObjectProperty.prop_of_iso IsLisse (((pushforward ℓ q).commShiftIso n).symm.app _ ≪≫
      (pushforward ℓ q).mapIso (((pullback ℓ p).commShiftIso n).symm.app K))
        (ObjectProperty.le_shift IsLisse n _ (h hV sq))⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (by
    filter_upwards [h₁, h₃] with V h₁ h₃ hV X' p q sq
    exact ObjectProperty.ext_of_isTriangulatedClosed₂ IsLisse _
      ((pushforward ℓ q).map_distinguished _ ((pullback ℓ p).map_distinguished _ hT)) (h₁ hV sq)
        (h₃ hV sq))

/-- The condition may be checked on two open subschemes and their intersection. -/
theorem pushforwardLisse_of_cover {U V W : Scheme.{u}} {a : W ⟶ U} {b : W ⟶ V} {i : U ⟶ X}
    {j : V ⟶ X} [IsOpenImmersion i] [QuasiCompact i] [IsOpenImmersion j] [QuasiCompact j]
    (sq : IsPullback a b i j) (hX : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) {K : AdicComplex ℓ X}
    (hi : pushforwardLisse Ω (i ≫ f) ((pullback ℓ i).obj K))
    (hj : pushforwardLisse Ω (j ≫ f) ((pullback ℓ j).obj K))
    (hij : pushforwardLisse Ω ((a ≫ i) ≫ f) ((pullback ℓ (a ≫ i)).obj K)) :
    pushforwardLisse Ω f K := by
  filter_upwards [hi, hj, hij] with R hi hj hij hR X' p q sq'
  have sqi := IsPullback.of_hasPullback i p
  have sqj := IsPullback.of_hasPullback j p
  have sqa := IsPullback.of_hasPullback a (pullback.fst i p)
  let b' : Limits.pullback a (pullback.fst i p) ⟶ Limits.pullback j p :=
    sqj.lift (pullback.fst _ _ ≫ b) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← sq.w, ← Category.assoc, sqa.w, Category.assoc, sqi.w, Category.assoc])
  have hb' : b' ≫ pullback.snd j p = pullback.snd a (pullback.fst i p) ≫ pullback.snd i p :=
    sqj.lift_snd _ _ _
  have sqb : IsPullback (pullback.fst a (pullback.fst i p)) b' b (pullback.fst j p) := by
    refine IsPullback.of_bot ?_ (sqj.lift_fst _ _ _).symm sqj
    rw [hb', ← sq.w]
    exact sqa.paste_vert sqi
  have sq'' : IsPullback (pullback.snd a (pullback.fst i p)) b' (pullback.snd i p)
      (pullback.snd j p) := by
    refine IsPullback.of_right ?_ hb'.symm sqi
    rw [← sqa.w, ← sqj.w]
    exact sqb.paste_horiz sq
  refine prop_pushforward_of_cover sq'' rfl (fun x ↦ ?_) q ?_ ?_ ?_
  · rw [range_eq_preimage_of_isPullback sqi, range_eq_preimage_of_isPullback sqj]
    exact hX (p x)
  · exact ObjectProperty.prop_of_iso IsLisse ((pushforward ℓ _).mapIso
      ((pullbackSquareIso sqi.w).app K)) (hi hR (sqi.paste_vert sq'))
  · exact ObjectProperty.prop_of_iso IsLisse ((pushforward ℓ _).mapIso
      ((pullbackSquareIso sqj.w).app K)) (hj hR (sqj.paste_vert sq'))
  · have sqk := sqa.paste_vert sqi
    exact ObjectProperty.prop_of_iso IsLisse ((pushforward ℓ _).mapIso
      ((pullbackSquareIso sqk.w).app K)) (hij hR (sqk.paste_vert sq'))

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
