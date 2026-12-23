/-
Maps of the disjoint union of a family of surfaces.
-/
import Canon.Lemmas.FurtherTheory.Disorientation.DisjointUnion
import Canon.TopologicalFour.Immersion.GenericImmersion
import Canon.Manifold.ImmersedSurface

/-!
# Maps of the disjoint union of a family of surfaces

A family of maps of surfaces is one map of their disjoint union.  Its smoothness, its differentials
and its boundary points are those of the members, and its double points are the double points of the
members and the common points of two of them.

## Main results

* `Published3.Links.FourManifold.mfderiv_sigma`, `Published3.Links.FourManifold.contMDiff_sigma_iff`
* `Published3.Links.FourManifold.hasTransverseDoublePointsOn_sigma_iff`
* `Published3.Links.FourManifold.isGenericImmersion_iff`: generic immersions in terms of their
  double points.
-/

open Set Function Topology FieldTheoryResults.RTDefect FurtherTheory.Disorientation
open scoped Manifold ContDiff

namespace Published3.Links.FourManifold

attribute [local instance] sigmaChartedSpace

variable {ι : Type*} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
  [∀ i, ChartedSpace H (A i)]

/-- The boundary points of a disjoint union are those of its members. -/
theorem isBoundaryPoint_sigma_iff {i : ι} {x : A i} :
    I.IsBoundaryPoint (⟨i, x⟩ : Σ i, A i) ↔ I.IsBoundaryPoint x := by
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_sigmaMk]

section General

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : ∀ i, A i → N}

theorem continuousAt_sigma_iff {i : ι} {x : A i} :
    ContinuousAt (fun z : Σ i, A i => f z.1 z.2) ⟨i, x⟩ ↔ ContinuousAt (f i) x :=
  (IsOpenEmbedding.sigmaMk.continuousAt_iff (g := fun z : Σ i, A i => f z.1 z.2)).symm

theorem hasMFDerivAt_sigma_iff {i : ι} {x : A i} {L : E →L[ℝ] E'} :
    HasMFDerivAt I J (fun z : Σ i, A i => f z.1 z.2) ⟨i, x⟩ L ↔ HasMFDerivAt I J (f i) x L := by
  refine and_congr continuousAt_sigma_iff ?_
  rw [extChartAt_sigmaMk]
  rfl

/-- The differential of a family of maps is that of the members. -/
theorem mfderiv_sigma (i : ι) (x : A i) :
    mfderiv I J (fun z : Σ i, A i => f z.1 z.2) ⟨i, x⟩ = mfderiv I J (f i) x := by
  by_cases h : MDifferentiableAt I J (f i) x
  · exact (hasMFDerivAt_sigma_iff.2 h.hasMFDerivAt).mfderiv
  · have h' : ¬ MDifferentiableAt I J (fun z : Σ i, A i => f z.1 z.2) ⟨i, x⟩ := fun h' =>
      h (hasMFDerivAt_sigma_iff.1 h'.hasMFDerivAt).mdifferentiableAt
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

/-- A family of maps is smooth when its members are. -/
theorem contMDiff_sigma_iff {n : WithTop ℕ∞} :
    ContMDiff I J n (fun z : Σ i, A i => f z.1 z.2) ↔ ∀ i, ContMDiff I J n (f i) := by
  have h : ∀ i (x : A i), ContMDiffAt I J n (fun z : Σ i, A i => f z.1 z.2) ⟨i, x⟩ ↔
      ContMDiffAt I J n (f i) x := fun i x => by
    rw [contMDiffAt_iff, contMDiffAt_iff, extChartAt_sigmaMk]
    exact and_congr_left fun _ => continuousAt_sigma_iff
  exact ⟨fun h' i x => (h i x).1 (h' _), fun h' x => (h x.1 x.2).2 (h' x.1 x.2)⟩

end General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The double points of a family of surfaces are transverse when any two sheets are. -/
theorem hasTransverseDoublePointsOn_sigma_iff {f : ∀ i, A i → M} {T : Set (Σ i, A i)} :
    Manifold.HasTransverseDoublePointsOn I (fun z : Σ i, A i => f z.1 z.2) T ↔
      (∀ p, {x ∈ T | f x.1 x.2 = p}.encard ≤ 2) ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x.1 x.2 = f y.1 y.2 →
          Surjective (Manifold.sumDeriv I I (𝓡∂ 4) (f x.1) (f y.1) x.2 y.2) := by
  have h : ∀ x y : Σ i, A i, Manifold.sumDeriv I I (𝓡∂ 4) (fun z : Σ i, A i => f z.1 z.2)
      (fun z : Σ i, A i => f z.1 z.2) x y =
        Manifold.sumDeriv I I (𝓡∂ 4) (f x.1) (f y.1) x.2 y.2 := fun x y => by
    refine LinearMap.ext fun v => ?_
    exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a + b)
      (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v.1) (mfderiv_sigma x.1 x.2))
      (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v.2) (mfderiv_sigma y.1 y.2))
  simp only [Manifold.HasTransverseDoublePointsOn, h]
  rfl

/-- A generic immersion in terms of its double points. -/
theorem isGenericImmersion_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} {B : Type*} [TopologicalSpace B]
    [ChartedSpace H B] {f : B → M} :
    TopologicalFour.IsGenericImmersion I f ↔
      IsProperMap f ∧ ContMDiff I (𝓡∂ 4) ∞ f ∧ (∀ a, Injective (mfderiv I (𝓡∂ 4) f a)) ∧
        (∀ a, (𝓡∂ 4).IsBoundaryPoint (f a) ↔ I.IsBoundaryPoint a) ∧
        (∀ a, I.IsBoundaryPoint a →
          ∃ u, (show EuclideanSpace ℝ (Fin 4) from mfderiv I (𝓡∂ 4) f a u) 0 ≠ 0) ∧
        (∀ a b, I.IsBoundaryPoint a → f a = f b → a = b) ∧
        Manifold.HasTransverseDoublePointsOn I f univ := by
  constructor
  · refine fun h => ⟨h.isProperMap, h.contMDiff, h.injective_mfderiv, h.isBoundaryPoint_iff,
      h.transverse_boundary, h.boundary_injective, fun p => ?_,
      fun x _ y _ => h.transverse_of_eq x y⟩
    by_contra hlt
    obtain ⟨t, ht, h3⟩ := exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt (not_le.1 hlt))
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.1 h3
    have hp : ∀ x ∈ ({a, b, c} : Set B), f x = p := fun x hx => (ht hx).2
    have ha := hp a (by simp)
    rcases h.no_triple a b c (ha.trans (hp b (by simp)).symm) (ha.trans (hp c (by simp)).symm) with
      h1 | h1 | h1
    exacts [hab h1, hac h1, hbc h1]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun a b => h8 a trivial b trivial, fun a b c hab hac => ?_⟩
    by_contra hne
    push Not at hne
    have hsub : ({a, b, c} : Set B) ⊆ univ ∩ f ⁻¹' {f a} := by
      rintro x (rfl | rfl | rfl)
      exacts [⟨trivial, rfl⟩, ⟨trivial, hab.symm⟩, ⟨trivial, hac.symm⟩]
    have h9 := (encard_le_encard hsub).trans (h7 _)
    rw [encard_eq_three.2 ⟨a, b, c, hne.1, hne.2.1, hne.2.2, rfl⟩] at h9
    exact absurd h9 (by decide)

end Published3.Links.FourManifold
