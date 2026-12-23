/-
The homology of a family of branes is that of each of its members.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# The homology of a family of branes at one time

The track of a family of Lagrangians is homeomorphic to the line times the Lagrangian, so the
inclusion at one time is a homotopy equivalence, and the groups of the family are those of the
Lagrangian at that time.

## Main definitions

* `FurtherNotions.SkeinCountTests.timeSlice`: the inclusion of the manifold at one time.

## Main results

* `FurtherNotions.SkeinCountTests.bijective_boundaryGroup`: `H₁(L_s)` is the boundary group.
* `FurtherNotions.SkeinCountTests.bijective_relativeClass`: `H₂(X, L_s)` is the group of relative
  classes.
* `FurtherNotions.SkeinCountTests.map_timeSlice_motion`: the classes at two times correspond by every
  motion of the manifold that follows the Lagrangians.
* `FurtherNotions.SkeinCountTests.injective_boundaryClass`: if `H₂(X)` is zero, classes are determined
  by their boundary.
-/

noncomputable section

open Set Topology AlgebraicTopology CategoryTheory SkeinsOnBranes
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : P → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M)

/-- The inclusion at the time `s`. -/
def timeSlice (X : Type) [TopologicalSpace X] (s : P) : C(X, X × P) :=
  ⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩

/-- The Lagrangian at the time `s` lies in the track. -/
theorem mapsTo_timeSlice (s : P) : MapsTo (timeSlice X s) (range (B.map s)) (track B.map) :=
  fun _ hx => hx

/-- The track is the parameter space times the Lagrangian. -/
theorem exists_trackHomeomorph :
    ∃ h : P × M ≃ₜ track B.map, ∀ s m, (h (s, m)).1 = (B.map s m, s) := by
  have hf : IsEmbedding fun q : P × M => (B.map q.1 q.2, q.1) :=
    (Homeomorph.prodComm P X).isEmbedding.comp B.isClosedEmbedding_map.isEmbedding
  have hr : range (fun q : P × M => (B.map q.1 q.2, q.1)) = track B.map := by
    ext ⟨x, s⟩
    exact ⟨fun ⟨⟨s', m⟩, h⟩ => ⟨m, by rw [← congrArg Prod.snd h]; exact congrArg Prod.fst h⟩,
      fun ⟨m, hm⟩ => ⟨(s, m), Prod.ext hm rfl⟩⟩
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ _ => rfl⟩

/-- The inclusion of the Lagrangian at one time is a homotopy equivalence. -/
theorem exists_homotopyEquiv (s : P) : ∃ e : ContinuousMap.HomotopyEquiv (range (B.map s))
    (track B.map), ∀ x, e x = restrictPair (timeSlice X s) (mapsTo_timeSlice B s) x := by
  obtain ⟨h, hh⟩ := exists_trackHomeomorph B
  have hc : Continuous (B.map s) := (B.isClosedEmbedding_map.continuous.comp
    (continuous_const.prodMk continuous_id : Continuous fun m : M => (s, m))).snd
  let r : C(track B.map, range (B.map s)) :=
    ⟨fun q => ⟨B.map s (h.symm q).2, mem_range_self _⟩,
      (hc.comp (continuous_snd.comp h.symm.continuous)).subtype_mk _⟩
  have hr : ∀ t m, r (h (t, m)) = ⟨B.map s m, mem_range_self m⟩ := fun t m =>
    Subtype.ext (by simp [r])
  refine ⟨⟨restrictPair (timeSlice X s) (mapsTo_timeSlice B s), r, ?_, ?_⟩, fun _ => rfl⟩
  · have e : r.comp (restrictPair (timeSlice X s) (mapsTo_timeSlice B s)) = .id _ := by
      refine ContinuousMap.ext fun ⟨x, m, hm⟩ => ?_
      have : restrictPair (timeSlice X s) (mapsTo_timeSlice B s) ⟨x, m, hm⟩ = h (s, m) :=
        Subtype.ext ((hh s m).trans (by rw [hm]; rfl)).symm
      exact (congrArg r this).trans ((hr s m).trans (Subtype.ext hm))
    rw [e]
  · refine ⟨⟨⟨fun p => h ((1 - (p.1 : ℝ)) • s + (p.1 : ℝ) • (h.symm p.2).1, (h.symm p.2).2),
      by fun_prop⟩, fun q => ?_, fun q => ?_⟩⟩
    · obtain ⟨⟨t, m⟩, rfl⟩ := h.surjective q
      have h0 : ((1 - ((0 : unitInterval) : ℝ)) • s + ((0 : unitInterval) : ℝ) •
          (h.symm (h (t, m))).1, (h.symm (h (t, m))).2) = (s, m) := by simp
      refine Subtype.ext (((congrArg (fun q => (h q).1) h0).trans (hh s m)).trans ?_)
      exact (congrArg (fun x : range (B.map s) => (x.1, s)) (hr t m)).symm
    · simp

/-- The inclusion of the manifold at one time is a homotopy equivalence. -/
theorem exists_homotopyEquiv_univ (s : P) :
    ∃ e : ContinuousMap.HomotopyEquiv (univ : Set X) (univ : Set (X × P)),
      ∀ x, e x = restrictPair (timeSlice X s) (mapsTo_univ _ _) x := by
  refine ⟨⟨restrictPair (timeSlice X s) (mapsTo_univ _ _),
    restrictPair ContinuousMap.fst (mapsTo_univ _ _), .refl _,
    ⟨⟨⟨fun p => ⟨(p.2.1.1, (1 - (p.1 : ℝ)) • s + (p.1 : ℝ) • p.2.1.2), mem_univ _⟩, by fun_prop⟩,
      fun q => Subtype.ext (Prod.ext rfl ?_), fun q => Subtype.ext (Prod.ext rfl ?_)⟩⟩⟩,
    fun _ => rfl⟩
  · exact (by simp : (1 - ((0 : unitInterval) : ℝ)) • s + ((0 : unitInterval) : ℝ) • q.1.2 = s)
  · simp

/-- The first homology of the Lagrangian at the time `s` is the boundary group of the family. -/
theorem bijective_boundaryGroup (s : P) : Function.Bijective
    (HomologicalComplex.homologyMap (singularChainMap ℤ
      (restrictPair (timeSlice X s) (mapsTo_timeSlice B s))) 1 :
        (singularChainComplexB ℤ (range (B.map s))).homology 1 ⟶ B.BoundaryGroup).hom := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv B s
  have := quasiIso_singularChainMap_of_homotopyEquiv ℤ _ e he
  exact ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap (singularChainMap ℤ
      (restrictPair (timeSlice X s) (mapsTo_timeSlice B s))) 1)

/-- The second homology of the manifold relative to the Lagrangian at the time `s` is the group of
relative classes of the family. -/
theorem bijective_relativeClass (s : P) : Function.Bijective
    (relativeHomology.map ℤ (timeSlice X s) (subset_univ (range (B.map s)))
      (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_timeSlice B s) 2 :
        relativeHomology ℤ (univ : Set X) (range (B.map s)) (subset_univ _) 2 →
          B.RelativeClass) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv B s
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_univ (X := X) s
  have := relativeHomology.isIso_map_of_quasiIso ℤ (timeSlice X s)
    (subset_univ (range (B.map s))) (subset_univ (track B.map)) (mapsTo_univ _ _)
    (mapsTo_timeSlice B s) (quasiIso_singularChainMap_of_homotopyEquiv ℤ _ e' he')
    (quasiIso_singularChainMap_of_homotopyEquiv ℤ _ e he) 2
  exact ConcreteCategory.bijective_of_isIso (relativeHomology.map ℤ (timeSlice X s)
    (subset_univ (range (B.map s))) (subset_univ (track B.map)) (mapsTo_univ _ _)
    (mapsTo_timeSlice B s) 2)

/-- The relative classes at two times correspond by every motion of the manifold that follows the
Lagrangians from one time to the other. -/
theorem map_timeSlice_motion {s t : P} (γ : Path s t) (Φ : C(X × unitInterval, X))
    (h0 : ∀ x, Φ (x, 0) = x) (hΦ : ∀ m u, Φ (B.map s m, u) ∈ range (B.map (γ u))) (f : C(X, X))
    (hf : ∀ x, f x = Φ (x, 1)) (hfB : MapsTo f (range (B.map s)) (range (B.map t)))
    (c : relativeHomology ℤ (univ : Set X) (range (B.map s)) (subset_univ _) 2) :
    (relativeHomology.map ℤ (timeSlice X t) (subset_univ (range (B.map t)))
        (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_timeSlice B t) 2
        (relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hfB 2 c) :
          B.RelativeClass) =
      relativeHomology.map ℤ (timeSlice X s) (subset_univ (range (B.map s)))
        (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_timeSlice B s) 2 c := by
  have h := relativeHomology.map_eq_of_homotopy ℤ (f := timeSlice X s)
    (g := (timeSlice X t).comp f) (mapsTo_timeSlice B s) ((mapsTo_timeSlice B t).comp hfB)
    ⟨fun q => (Φ q, γ q.2), by fun_prop⟩ (fun x => Prod.ext (h0 x) γ.source)
    (fun x => Prod.ext (hf x).symm γ.target) (by rintro _ ⟨m, rfl⟩ u; exact hΦ m u) 2
  exact (congrArg (fun φ => φ.hom c) (h.trans (relativeHomology.map_comp ℤ f (timeSlice X t)
    (subset_univ _) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hfB (mapsTo_univ _ _)
    (mapsTo_timeSlice B t) 2))).symm

/-- If the manifold has no second homology, a relative class is determined by its boundary. -/
theorem injective_boundaryClass
    [Subsingleton (relativeHomology ℤ (univ : Set X) ∅ (subset_univ ∅) 2)] :
    Function.Injective B.boundaryClass := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_univ (X := X) (0 : P)
  have := quasiIso_singularChainMap_of_homotopyEquiv ℤ _ e he
  have hs := (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    (singularChainMap ℤ (restrictPair (timeSlice X (0 : P)) (mapsTo_univ _ univ))) 2)).2
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ := (relativeHomology.boundary_eq_zero_iff ℤ _ _ _ 1 z).1 hz
  obtain ⟨w, rfl⟩ := hs w
  have : w = 0 := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
    (subset_univ (∅ : Set X)) 2).1 (Subsingleton.elim _ _)
  rw [this, map_zero]
  exact map_zero _

end FurtherNotions.SkeinCountTests
