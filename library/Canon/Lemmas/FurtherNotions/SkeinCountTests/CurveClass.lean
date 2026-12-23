/-
The class of a curve with boundary on a brane.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.FurtherNotions.SkeinCountTests.FundamentalClass
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass

/-!
# The class of a curve

The class of a curve, given by the small holomorphic discs of its domain, is that of the image of a
fundamental cycle.  So every curve with boundary on the brane has exactly one class.

## Main results

* `FurtherNotions.SkeinCountTests.hasClass_iff_hasClass`: the two notions of the class of a curve.
* `FurtherNotions.SkeinCountTests.hasClass_const_iff`: the class for one pair `(X, L)`.
* `FurtherNotions.SkeinCountTests.hasClass_const_iff_exists_isFundamentalCycle`: that class is
  `u_* [Σ]`, for the fundamental class `[Σ]` of the domain.
* `FurtherNotions.SkeinCountTests.existsUnique_hasClass`: a curve has exactly one class.
-/

noncomputable section

open Set AlgebraicTopology SkeinsOnBranes SkeinCount
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The class of a map by discs and by fundamental cycles**, for any family of pairs. -/
theorem hasClass_iff_hasClass_track {u : NodalMap E X} {P N : Type} [TopologicalSpace P]
    {Y : P → SymplecticForm 𝓘(ℝ, E) X × (N → X)} {t : P}
    {A : relativeHomology ℤ (univ : Set (X × P)) (track fun t => (Y t).2) (subset_univ _) 2} :
    u.HasClass Y t A ↔
      SkeinCount.HasClass (track fun t => (Y t).2) (fun p => (u.toFun p, t)) A := by
  constructor
  · rintro ⟨z, h, hz, rfl⟩
    obtain ⟨c, hc⟩ := Manifold.exists_isFundamentalCycle_surface
      (BorderedRiemannSurface.orientation u.carrier)
    obtain rfl := eq_of_isLocallyDisc hz (isLocallyDisc_relChainClass hc)
    refine SkeinCount.hasClass_iff.2 ⟨_, h, c, hc, map_relChainClass _ h hc.2.1⟩
  · intro hA
    obtain ⟨hu, h, c, hc, rfl⟩ := SkeinCount.hasClass_iff.1 hA
    exact ⟨_, h, isLocallyDisc_relChainClass hc, map_relChainClass _ h hc.2.1⟩

/-- **The class of a curve by discs and by fundamental cycles.** -/
theorem hasClass_iff_hasClass {u : NodalMap E X} {A : B.RelativeClass} : u.HasClass B s A ↔
    SkeinCount.HasClass (track B.map) (fun p => (u.toFun p, s)) A :=
  hasClass_iff_hasClass_track

omit [FiniteDimensional ℝ E] in
/-- For one pair `(X, L)`, with `L` the image of `i`, the class is `u_* [Σ]` in `H₂(X, L)`. -/
theorem hasClass_const_iff {u : NodalMap E X} {τ : SymplecticForm 𝓘(ℝ, E) X} {N : Type} {i : N → X}
    {A : relativeHomology ℤ (univ : Set (X × Unit)) (track fun _ => i) (subset_univ _) 2} :
    u.HasClass (fun _ : Unit => (τ, i)) () A ↔ SkeinCount.HasClass (range i) u.toFun
      ((relativeHomology.map ℤ ContinuousMap.fst (subset_univ _) (subset_univ (range i))
        (mapsTo_univ _ _) (fun _ h => h) 2).hom A) := by
  refine hasClass_iff_hasClass_track.trans ⟨fun h => h.map ContinuousMap.fst fun _ h => h,
    fun h => ?_⟩
  have key := h.map (K := track fun _ : Unit => i) ⟨fun x => (x, ()), by fun_prop⟩ fun _ h => h
  have e := congrArg (fun φ => φ.hom A) ((relativeHomology.map_comp ℤ ContinuousMap.fst
    (⟨fun x => (x, ()), by fun_prop⟩ : C(X, X × Unit)) (subset_univ (track fun _ : Unit => i))
    (subset_univ (range i)) (subset_univ _) (mapsTo_univ _ _) (fun _ h => h) (mapsTo_univ _ _)
    (fun _ h => h) 2).symm.trans (relativeHomology.map_id ℤ _ _ _ 2))
  exact (iff_of_eq (congrArg (SkeinCount.HasClass _ _) e)).1 key

omit [FiniteDimensional ℝ E] in
/-- For one pair `(X, L)`, with `L` the image of `i`, a map `u` of a surface `Σ` that takes `∂Σ` to
`L` has the class `A` exactly if `A = u_* [Σ]` in `H₂(X, L)`, for the fundamental class of `Σ`. -/
theorem hasClass_const_iff_exists_isFundamentalCycle {u : NodalMap E X}
    {τ : SymplecticForm 𝓘(ℝ, E) X} {N : Type} {i : N → X}
    {A : relativeHomology ℤ (univ : Set (X × Unit)) (track fun _ => i) (subset_univ _) 2} :
    u.HasClass (fun _ : Unit => (τ, i)) () A ↔
      MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range i) ∧
        ∃ z, Manifold.IsFundamentalCycle u.orientation z ∧
          (relativeHomology.map ℤ ContinuousMap.fst (subset_univ _) (subset_univ (range i))
            (mapsTo_univ _ _) (fun _ h => h) 2).hom A =
              relChainClass (range i) 2
                (singularChainPush 2 ⟨u.toFun, u.contMDiff_toFun.continuous⟩ z) := by
  have ho : u.orientation = BorderedRiemannSurface.orientation u.carrier :=
    Manifold.Orientation.ext u.orientation_eq
  rw [hasClass_const_iff, SkeinCount.hasClass_iff, ho]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.contMDiff_toFun.continuous, h⟩⟩

/-- **A curve with boundary on the brane has exactly one class.** -/
theorem existsUnique_hasClass {u : NodalMap E X}
    (hu : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s))) :
    ∃! A, u.HasClass B s A := by
  obtain ⟨A, hA, h⟩ := SkeinCount.existsUnique_hasClass (L := track B.map)
    (u.contMDiff_toFun.continuous.prodMk (continuous_const (y := s))) hu
  exact ⟨A, hasClass_iff_hasClass.2 hA, fun A' h' => h A' (hasClass_iff_hasClass.1 h')⟩

end FurtherNotions.SkeinCountTests

end
