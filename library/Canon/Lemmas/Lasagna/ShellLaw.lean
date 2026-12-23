/-
`gl₂` Khovanov–Rozansky homology over a flat ring, in terms of the integral Khovanov homology.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.BarNatan.HomologyBaseChange
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The law of shells with integral Khovanov homology

Over a ring `k` that is flat over the integers, the Khovanov homology over `k` of a diagram is the
integral one with coefficients extended, and the maps of movies correspond.  So the isomorphisms of
a lasagna algebra of `gl₂` Khovanov–Rozansky homology with Khovanov homology over `k`, and its law
for cobordisms in a shell, are the same as isomorphisms with `H^{h, -q-w}(D) ⊗ k` and that law for
the integral maps with coefficients extended.

## Main results

* `Lasagna.khRTwoPartBaseChange`: the two modules of a diagram and a bidegree are isomorphic.
* `Lasagna.khRTwoPartBaseChange_shell`: the two forms of the law are the same.
* `Lasagna.Theory.exists_isFunctorial_iff`: the two kinds of isomorphisms are the same.
* `Lasagna.Theory.IsKhRTwo.shellLaw`: `KhR₂` by integral Khovanov homology.
* `Lasagna.Theory.IsKhRTwo.bijective_totalEvaluate`: products on split unions, over a field.
-/

open BarNatan CategoryTheory
open scoped Manifold ContDiff DirectSum TensorProduct

noncomputable section

namespace Lasagna

variable {k : Type} [CommRing k] [Module.Flat ℤ k]

variable (k) in
/-- The Khovanov homology over `k` in the bidegree that belongs to `p` is the integral one with
coefficients extended. -/
def khRTwoPartBaseChange (so : StateOrders) (D : OrientedTangleDiagram []) (p : ℤ × ℤ) :
    (khRTwoPart so D p).baseChange k ≃ₗ[k] khRTwoPartOver k so D p :=
  (tqftHomologyBaseChange k _ p.1).submoduleMap ((khRTwoPart so D p).baseChange k) ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_tqftHomologyBaseChange_homologyPart k _ p.1 _)

/-- The two modules of a diagram and a bidegree are isomorphic. -/
instance (so : StateOrders) (D : OrientedTangleDiagram []) (p : ℤ × ℤ) :
    Nonempty (khRTwoPartOver k so D p ≃ₗ[k] (khRTwoPart so D p).baseChange k) :=
  ⟨(khRTwoPartBaseChange k so D p).symm⟩

/-- The map of a movie on homologies over `k` is the integral one with coefficients extended. -/
theorem khRTwoPartBaseChange_homologyMap (so : StateOrders) {D D' : OrientedTangleDiagram []}
    (m : Movie D D') (p : ℤ × ℤ) (x : (khRTwoPart so D p).baseChange k) :
    tqftHomologyBaseChange k _ p.1 ((m.homologyMap khFunctor so p.1).hom.baseChange k x.val) =
      (m.homologyMap (khFunctorOver k) so p.1).hom (khRTwoPartBaseChange k so D p x).val :=
  tqftHomologyBaseChange_naturality k _ p.1 x.val

/-- The two forms of the law of shells: the value `y` is up to the factor `s` the image of `x` under
the map of the movie `m` with integral coefficients extended if and only if it is over `k`. -/
theorem khRTwoPartBaseChange_shell (so : StateOrders) {D D' : OrientedTangleDiagram []}
    (m : Movie D D') (p q : ℤ × ℤ) (s : k) (x : (khRTwoPart so D p).baseChange k)
    (y : (khRTwoPart so D' q).baseChange k) :
    DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) q.1 y.val =
        s • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) p.1
          ((m.homologyMap khFunctor so p.1).hom.baseChange k x.val) ↔
      DirectSum.of (fun h => khTotalOver k so D' h) q.1 (khRTwoPartBaseChange k so D' q y).val =
        s • DirectSum.of (fun h => khTotalOver k so D' h) p.1
          ((m.homologyMap (khFunctorOver k) so p.1).hom (khRTwoPartBaseChange k so D p x).val) := by
  let Φ (h : ℤ) : k ⊗[ℤ] khTotal so D' h ≃ₗ[k] khTotalOver k so D' h :=
    tqftHomologyBaseChange k _ h
  have hΦ : Function.Injective (DirectSum.lmap fun h => (Φ h).toLinearMap) :=
    (DirectSum.lmap_injective fun h => (Φ h).toLinearMap).2 fun h => (Φ h).injective
  have e (h : ℤ) (z : k ⊗[ℤ] khTotal so D' h) :
      DirectSum.lmap (fun h => (Φ h).toLinearMap)
        (DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) h z) =
      DirectSum.of (fun h => khTotalOver k so D' h) h (Φ h z) :=
    DirectSum.lmap_lof _ _ _
  rw [← hΦ.eq_iff, map_smul, e, e]
  rw [← khRTwoPartBaseChange_homologyMap]
  rfl

namespace Theory

variable {A : Theory.{0} k 2} {so : StateOrders}

variable (A so) in
/-- Isomorphisms of `A` with renormalised integral Khovanov homology, coefficients extended: on the
mirror image, vertically framed, of the link of a diagram `D` it has `H^{h, -q-w}(D) ⊗ k` in
bidegree `(h, q)`. -/
abbrev IntegralReading : Type :=
  ∀ (D : OrientedTangleDiagram []) (F : Knot.Frame D.toCode), D.IsPlaneRecord F →
    ∀ K : SphereLink, IsVerticalMirror K F.link → ∀ p,
      A.space K p ≃ₗ[k] (khRTwoPart so D p).baseChange k

/-- Under the isomorphisms `e` the diagram made in a shell from the mirror image of a cobordism
acts, up to a sign, by the integral map of every movie that presents the cobordism, coefficients
extended. -/
abbrev IntegralReading.IsFunctorial (e : A.IntegralReading so) : Prop :=
  ∀ (D D' : OrientedTangleDiagram []) (F : Knot.Frame D.toCode) (F' : Knot.Frame D'.toCode)
    (hF : D.IsPlaneRecord F) (hF' : D'.IsPlaneRecord F') (K K' : SphereLink)
    (hK : IsVerticalMirror K F.link) (hK' : IsVerticalMirror K' F'.link)
    (S S' : Knot.LinkCobordism F.link F'.link) (m : Movie D D')
    (J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z))
    (E : Diagram (fun _ : Unit => K) K'),
    m.HasPlaneFrames J → m.toKnot.Represents F J F' S' → S'.IsotopicB S → E.IsShellOf S →
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ p (x : A.space K p),
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) (E.surface.degree 2 fun _ => p).1
          (e D' F' hF' K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).val =
        s • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) p.1
          ((m.homologyMap khFunctor so p.1).hom.baseChange k (e D F hF K hK p x).val)

/-- **The two readings of Khovanov–Rozansky homology**: a lasagna algebra over a flat ring has a
functorial reading by Khovanov homology over the ring if and only if it has one by integral Khovanov
homology with coefficients extended. -/
theorem exists_isFunctorial_iff :
    (∃ e : A.KhovanovReading so, e.IsFunctorial) ↔
      ∃ e : A.IntegralReading so, e.IsFunctorial := by
  constructor <;> rintro ⟨e, he⟩
  · refine ⟨fun D F hF K hK p => e D F hF K hK p ≪≫ₗ (khRTwoPartBaseChange k so D p).symm,
      fun D D' F F' hF hF' K K' hK hK' S S' m J E hJ hm hS hE => ?_⟩
    obtain ⟨s, hs, h⟩ := he D D' F F' hF hF' K K' hK hK' S S' m J E hJ hm hS hE
    refine ⟨s, hs, fun p x => (khRTwoPartBaseChange_shell so m p _ s _ _).2 ?_⟩
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using h p x
  · refine ⟨fun D F hF K hK p => e D F hF K hK p ≪≫ₗ khRTwoPartBaseChange k so D p,
      fun D D' F F' hF hF' K K' hK hK' S S' m J E hJ hm hS hE => ?_⟩
    obtain ⟨s, hs, h⟩ := he D D' F F' hF hF' K K' hK hK' S S' m J E hJ hm hS hE
    exact ⟨s, hs, fun p x => (khRTwoPartBaseChange_shell so m p _ s _ _).1 (h p x)⟩

/-- Khovanov–Rozansky homology over a flat ring has a functorial reading by integral Khovanov
homology. -/
theorem IsKhRTwo.shellLaw (hA : A.IsKhRTwo) (so : StateOrders) :
    ∃ e : A.IntegralReading so, e.IsFunctorial :=
  exists_isFunctorial_iff.1 (hA.2.1 so)

/-- Over a field the product of a split diagram is an isomorphism on the tensor product. -/
theorem IsKhRTwo.bijective_totalEvaluate {k : Type} [Field k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {L : Bool → SphereLink} {T : SphereLink} {E : Diagram L T}
    (hE : E.IsSplit) : Function.Bijective (A.totalEvaluate E) :=
  hA.2.2.2 L T E hE fun _ _ => inferInstance

end Theory

end Lasagna

end
