import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Creation
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.InfinityCat.LocalObjects.ReflectionEdges
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.FullReflection

/-!
# Localisation at a function as a functor

A function `r` on the points of a left fibration `T` has a locus of invertibility.  A localisation
at the value of `r` at a point is a universal arrow to the locus, so the inclusion of the locus has
a left adjoint, and the unit is a family of arrows out of the points of `T` that are localisations.

## Main results

* `FurtherNotions.LocallyFiniteScheme.exists_isUniversalArrow_unitLocus`: localisations are universal
  arrows.
* `FurtherNotions.LocallyFiniteScheme.exists_localisation_unitLocus`: the family of localisations, and
  its values preserve colimits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  InfinityCat InfinityCat.LeftLocalization DerivedGeometry
open SSet (ι₀ ι₁)

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {k : Type u} [CommRing k] {B T : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}

/-- **Localisations are universal arrows** to the points at which a function is invertible. -/
theorem exists_isUniversalArrow_unitLocus [SSet.Quasicategory T] {E : Set (B _⦋1⦌)}
    (hE : ∀ (s : B _⦋0⦌) (a : pointRing π (𝟙 B) s),
      ∃ (t : B _⦋0⦌) (e : SSet.Edge s t), e.edge ∈ E ∧ IsLocalisationAt π e a)
    {q : T ⟶ B} (hq : SSet.leftFibrations q) {r : ∀ x, pointRing π q x}
    (hr : IsNaturalElement π q r) (a : T _⦋0⦌) :
    ∃ (d : (fullSubcomplex T (unitLocus π q r) : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge a ((fullSubcomplex T (unitLocus π q r)).ι.app _ d)),
      IsUniversalArrow (fullSubcomplex T (unitLocus π q r)).ι e ∧
        (e.map q).edge ∈ E ∧ IsLocalisationAt π (e.map q) (r a) := by
  obtain ⟨i, hi, hia⟩ := exists_isStronglyInitial_sliceEnd a
  have hp : SSet.leftFibrations (sliceEnd a ≫ q) :=
    SSet.leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_sliceEnd a) hq
  let r' : ∀ z : (slice a) _⦋0⦌, pointRing π (sliceEnd a ≫ q) z := fun z => r ((sliceEnd a).app _ z)
  have hr' : IsNaturalElement π (sliceEnd a ≫ q) r' := fun e => hr (e.map (sliceEnd a))
  obtain ⟨t, e₀, he₀, hloc⟩ := hE ((sliceEnd a ≫ q).app _ i) (r' i)
  obtain ⟨e₁, hx₁, hpe⟩ := hp.exists_lift_edge i e₀.edge e₀.src_eq
  let e : SSet.Edge i ((slice a).δ 0 e₁) := SSet.Edge.mk e₁ hx₁ rfl
  obtain rfl : (sliceEnd a ≫ q).app _ ((slice a).δ 0 e₁) = t := by
    rw [SSet.δ_naturality_apply (sliceEnd a ≫ q) 0 e₁, hpe, e₀.tgt_eq]
  obtain rfl : e.map (sliceEnd a ≫ q) = e₀ := SSet.Edge.ext hpe
  have hy : (slice a).δ 0 e₁ ∈ Set.univ ∩ unitLocus π (sliceEnd a ≫ q) r' :=
    ⟨Set.mem_univ _, by
      change IsUnit (r' _)
      rw [← hr' e]
      exact hloc.isUnit⟩
  have hc := hloc.isStronglyInitial_push hp hr' (hx := Set.mem_univ i) (isStronglyInitial_univ hi)
    e hy
  have key : ∀ P : Set ((slice a) _⦋0⦌), P = {b | (sliceEnd a).app _ b ∈ unitLocus π q r} →
      ∀ h : (slice a).δ 0 e₁ ∈ P,
        IsStronglyInitial (X := (fullSubcomplex (slice a) P : SSet.{u + 1}))
          ⟨(slice a).δ 0 e₁, (vertex_mem_fullSubcomplex_iff _).2 h⟩ →
      ∃ (d : (fullSubcomplex T (unitLocus π q r) : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge ((sliceEnd a).app _ i) ((fullSubcomplex T (unitLocus π q r)).ι.app _ d)),
        IsUniversalArrow (fullSubcomplex T (unitLocus π q r)).ι e ∧
          (e.map q).edge ∈ E ∧ IsLocalisationAt π (e.map q) (r ((sliceEnd a).app _ i)) := by
    rintro _ rfl h hc
    exact ⟨_, _, isUniversalArrow_map_sliceEnd hi h hc e, he₀, hloc⟩
  have := key _ (Set.univ_inter _) hy hc
  rwa [hia] at this

/-- **Localisation as a functor.** The arrows of a family out of the points are localisations at
the values of a function, equivalent to ones of a chosen kind, and their ends preserve colimits. -/
theorem exists_localisation_unitLocus [SSet.Quasicategory B] [SSet.Quasicategory T]
    {E : Set (B _⦋1⦌)}
    (hE : ∀ (s : B _⦋0⦌) (a : pointRing π (𝟙 B) s),
      ∃ (t : B _⦋0⦌) (e : SSet.Edge s t), e.edge ∈ E ∧ IsLocalisationAt π e a)
    {q : T ⟶ B} (hq : SSet.leftFibrations q) {r : ∀ x, pointRing π q x}
    (hr : IsNaturalElement π q r) :
    ∃ u : T ⊗ Δ[1] ⟶ T, ι₀ ≫ u = 𝟙 T ∧ (∀ x, (ι₁ ≫ u).app _ x ∈ unitLocus π q r) ∧
      (∀ {x y : T _⦋0⦌} (e : SSet.Edge x y),
        e.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ u) →
          IsLocalisationAt π (e.map q) (r x)) ∧
      (∀ x : T _⦋0⦌, ∃ (y : T _⦋0⦌) (e : SSet.Edge x y) (m : SSet.Edge y ((ι₁ ≫ u).app _ x)),
        (e.map q).edge ∈ E ∧ T.IsInvertibleEdge m.edge) ∧
      ∀ (K : SSet.{u + 1}) (v : K _⦋0⦌), IsStronglyInitial v → HasColimitsOfShape K B →
        PreservesColimitsOfShape K (ι₁ ≫ u) := by
  have hP : SSet.Quasicategory (fullSubcomplex T (unitLocus π q r) : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex _
  have huniv := exists_isUniversalArrow_unitLocus hE hq hr
  obtain ⟨θ, u, hu₀, hu₁, hu⟩ := exists_isLeftAdjoint_of_isUniversalArrow
    (fullSubcomplex T (unitLocus π q r)).ι fun a => by
      obtain ⟨d, e, he, -⟩ := huniv a
      exact ⟨d, e, he⟩
  have key : ∀ x : T _⦋0⦌, ∃ (y : T _⦋0⦌) (e : SSet.Edge x y)
      (m : SSet.Edge y ((ι₁ ≫ u).app _ x)) (e' : SSet.Edge x ((ι₁ ≫ u).app _ x)),
      (e.map q).edge ∈ E ∧ T.IsInvertibleEdge m.edge ∧
        e'.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ u) ∧
          IsLocalisationAt π (e'.map q) (r x) := fun x => by
    obtain ⟨e', he', hue⟩ := hu x
    obtain ⟨d, e, he, heE, hloc⟩ := huniv x
    obtain ⟨m, hm, ⟨σ⟩⟩ := he.isReflectionEdge.exists_comparison hue.isReflectionEdge
      ((vertex_mem_fullSubcomplex_iff _).1 d.2) ((vertex_mem_fullSubcomplex_iff _).1 (θ.app _ x).2)
    rw [hu₁]
    exact ⟨_, e, m, e', heE, hm, he', hloc.comp_isInvertibleEdge
      (((InfinityCat.isInvertibleEdge_iff_edge m).2 hm).map q) (σ.map q)⟩
  refine ⟨u, hu₀, fun x => ?_, fun {x y} e he => ?_, fun x => ?_, fun K v hv hB h x hh => ?_⟩
  · rw [hu₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (θ.app _ x).2
  · obtain ⟨-, -, -, e', -, -, he', hloc⟩ := key x
    obtain rfl : (ι₁ ≫ u).app _ x = y := by rw [← e.tgt_eq, he, ← he', e'.tgt_eq]
    rwa [SSet.Edge.ext (he.trans he'.symm)]
  · obtain ⟨y, e, m, -, he, hm, -⟩ := key x
    exact ⟨y, e, m, he, hm⟩
  · have hqc := SSet.leftFibrations.isCoCartesianFibration hq
    have hqe := SSet.leftFibrations.isCoCartesianEdge hq
    obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction
      (C := (⟨T, ‹_›⟩ : SSet.QCat.{u + 1})) (D := (⟨_, hP⟩ : SSet.QCat.{u + 1}))
      (F := ObjectProperty.homMk θ)
      (G := ObjectProperty.homMk (fullSubcomplex T (unitLocus π q r)).ι) ⟨u, hu₀, hu₁, hu⟩
    have h₁ : IsColimitCocone (h ≫ θ) (θ.app _ x) := adj.isColimitCocone_comp hh
    have h₂ := preservesColimitsOfShape_fullSubcomplex_ι
      (hasColimitsOfShape_of_leftFibration hqc hqe hv hB) (P := unitLocus π q r)
      (fun g y hg hgP => hr.mem_unitLocus_of_edge
        ((homotopyEdge g v).ofEq rfl (by rw [hg.1]; exact SSet.const_app_vertex _ _)) (hgP v))
      _ _ h₁
    rw [hu₁]
    exact h₂

end FurtherNotions.LocallyFiniteScheme
