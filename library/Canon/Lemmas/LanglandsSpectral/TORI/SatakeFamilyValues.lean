import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsSpectral.TORI.EmptyTarget

/-!
# Values of Hecke functors in the family over the sources of a Satake functor

An operation into a module alone forgets all colours of the factorisation part, and over the empty
tuple the representations and the half-twisted crystals are a point.  So a locally coCartesian edge
of the automorphic family over such an operation lifts to one of its pullback along a Satake
functor, and the values of the actions exist in the pullback as soon as they exist in the family.

## Main results

* `LanglandsSpectral.exists_satakeFamily_edge`: the lift of an edge with target a module.
* `LanglandsSpectral.hasActionValues_satakeFamily`: the values of the actions in the pullback.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet DerivedGeometry InfinityCat
  ClassicalLanglands

noncomputable section

namespace LanglandsSpectral

open LanglandsStatement

/-- Being determined at the start passes to simplicial subsets. -/
theorem IsDeterminedAtStart.subcomplex {R T : SSet.{u}} {p : R ⟶ T} {E : T _⦋0⦌ → Prop}
    (h : IsDeterminedAtStart p E) (R' : R.Subcomplex) : IsDeterminedAtStart (R'.ι ≫ p) E := by
  intro m z z' e hσ hv
  refine (cancel_mono R'.ι).1 (h (z ≫ R'.ι) (z' ≫ R'.ι) ?_ ?_ ?_)
  · simpa only [Category.assoc] using e
  · simpa only [Category.assoc] using hσ
  · exact hv.imp (fun h' => by simpa only [Category.assoc] using h') (congrArg (R'.ι.app _))

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- The tuples of the factorisation operad without colours. -/
abbrev IsEmptyTuple (t : (nerve FactorisationOperad.{u + 1}) _⦋0⦌) : Prop :=
  (FactorisationOperad.toFinPtd.obj (t.obj 0)).card = 0

/-- The factorisation part of a module alone has no colours. -/
theorem isEmptyTuple_moduleObject (m : ℕ) :
    IsEmptyTuple ((nerveMap HeckeActionOperad.algebraPart).app _
      (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} m))) :=
  rfl

/-- An edge of the automorphic family over an operation whose target has no colours lifts, from
any object over its source of the pullback along the Satake functor, to an edge which is locally
coCartesian there if it is one in the family. -/
theorem exists_satakeFamily_edge
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    (x : (satakeFamily hχ S) _⦋0⦌) (e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌)
    (hx : (globalAutomorphicFamily χ hχ : SSet.{u + 1}).δ 1 e =
      (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ x)
    (hend : IsEmptyTuple ((nerveMap HeckeActionOperad.algebraPart).app _
      ((nerve HeckeActionOperad.{u + 1}).δ 0 ((globalAutomorphicFamily.proj χ hχ).app _ e))))
    (he : IsLocallyCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :
    ∃ y : (satakeFamily hχ S) _⦋1⦌, (satakeFamily hχ S).δ 1 y = x ∧
      (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ y = e ∧
      IsLocallyCoCartesianEdge (satakeFamily.proj hχ S) y :=
  exists_locallyCoCartesianEdge_pullback (globalAutomorphicFamily.keepColours_proj χ hχ) hS
    (IsDeterminedAtStart.subcomplex correspondenceFamily_isDeterminedAtStart _)
    correspondenceFamily_isDeterminedAtStart correspondenceFamily_hasExtensionsFromStart
    x e hx hend he

/-- **The values of the actions in the family over the sources of a Satake functor** exist if
those in the automorphic family do. -/
theorem hasActionValues_satakeFamily
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    (h : HasActionValues (globalAutomorphicFamily.proj χ hχ)) :
    HasActionValues (satakeFamily.proj hχ S) := by
  intro x f m hx hf hm
  obtain ⟨e, he₁, he₂, he⟩ :=
    h ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S).app _ x) f m hx hf hm
  obtain ⟨y, hy₁, hy₂, hy⟩ := exists_satakeFamily_edge hχ hS x e he₁ (by
    rw [he₂, hm]
    exact isEmptyTuple_moduleObject.{u} m) he
  exact ⟨y, hy₁, (congrArg _ hy₂).trans he₂, hy⟩

end LanglandsSpectral
