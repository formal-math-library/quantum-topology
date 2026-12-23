/-
The class of a curve with boundary on a Lagrangian: existence, uniqueness and naturality.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.CurveClass
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryHomologous
import Canon.Lemmas.FurtherTheory.Lasagna.RelativeClass
import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicOrientation
import Canon.Lemmas.RiemannSurface.Bordered

/-!
# The class of a curve

Every continuous map of a compact Riemann surface with boundary to `(X, L)` has exactly one class
in `H₂(X, L; ℤ)`.  The class is natural in `(X, L)` and additive on disjoint unions.

## Main results

* `SkeinCount.existsUnique_hasClass`: existence and uniqueness.
* `SkeinCount.HasClass.map`: naturality.
* `SkeinCount.HasClass.sumElim`: disjoint unions.
-/

open AlgebraicTopology CategoryTheory Opposite Set Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {X : Type} [TopologicalSpace X] {L : Set X} {u : S → X}
  {A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}

/-- The class of a curve by the class of its chains. -/
theorem hasClass_iff : HasClass L u A ↔ ∃ hu : Continuous u,
    MapsTo u ((𝓡∂ 2).boundary S) L ∧
      ∃ z, Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z ∧
        A = relChainClass L 2 (singularChainPush 2 ⟨u, hu⟩ z) := by
  simp only [← Lasagna.relativeClass_eq]
  rfl

/-- The image of a fundamental cycle is a cycle modulo `L`. -/
theorem push_mem (hu : Continuous u) (hL : MapsTo u ((𝓡∂ 2).boundary S) L)
    {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z) :
    singularChainBoundary X 2 (singularChainPush 2 ⟨u, hu⟩ z) ∈ singularChainsIn X L 1 := by
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn _ (⟨u, hu⟩ : C(S, X)) (fun _ hp => hL hp) hz.2.1

/-- **A curve has exactly one class.** -/
theorem existsUnique_hasClass [CompactSpace S] (hu : Continuous u)
    (hL : MapsTo u ((𝓡∂ 2).boundary S) L) : ∃! A, HasClass L u A := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface
    (BorderedRiemannSurface.orientation S)
  refine ⟨_, hasClass_iff.2 ⟨hu, hL, z, hz, rfl⟩, fun A hA => ?_⟩
  obtain ⟨_, _, w, hw, rfl⟩ := hasClass_iff.1 hA
  have : IsManifold (𝓡∂ 2) ∞ S := inferInstance
  exact relChainClass_eq_of_homologousRel (push_mem hu hL hw)
    ((hw.homologousRel_boundary (m := 1) hz).push ⟨u, hu⟩ hL)

/-- The class is natural. -/
theorem HasClass.map {Y : Type} [TopologicalSpace Y] {K : Set Y} (h : HasClass L u A) (f : C(X, Y))
    (hf : MapsTo f L K) : HasClass K (f ∘ u) ((relativeHomology.map ℤ f (subset_univ L)
      (subset_univ K) (mapsTo_univ f univ) hf 2).hom A) := by
  obtain ⟨hu, hL, z, hz, rfl⟩ := hasClass_iff.1 h
  refine hasClass_iff.2 ⟨f.continuous.comp hu, hf.comp hL, z, hz, ?_⟩
  refine (map_relChainClass (n := 2) f hf (push_mem hu hL hz)).trans ?_
  rw [← singularChainPush_comp]
  rfl

/-- The complex orientation of a disjoint union. -/
theorem orientation_sum {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    [BorderedRiemannSurface T] : BorderedRiemannSurface.orientation (S ⊕ T) =
      (BorderedRiemannSurface.orientation S).sum (BorderedRiemannSurface.orientation T) :=
  Manifold.Orientation.ext fun p => by cases p <;> rfl

/-- The class of a disjoint union is the sum of the classes. -/
theorem HasClass.sumElim {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
    [BorderedRiemannSurface T] {v : T → X}
    {B : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2} (h : HasClass L u A)
    (h' : HasClass L v B) : HasClass L (Sum.elim u v) (A + B) := by
  obtain ⟨hu, hL, z, hz, rfl⟩ := hasClass_iff.1 h
  obtain ⟨hv, hL', w, hw, rfl⟩ := hasClass_iff.1 h'
  refine hasClass_iff.2 ⟨hu.sumElim hv, ?_, _, orientation_sum (S := S) (T := T) ▸ hz.sum hw, ?_⟩
  · rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [hL hp, hL' hp]
  · rw [map_add, ← singularChainPush_comp, ← singularChainPush_comp]
    exact (relChainClass_add (n := 2) (push_mem hu hL hz) (push_mem hv hL' hw)).symm

/-- A curve in `L` has the class zero. -/
theorem hasClass_zero [CompactSpace S] (hu : Continuous u) (hL : ∀ p, u p ∈ L) :
    HasClass L u (0 : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2) := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface
    (BorderedRiemannSurface.orientation S)
  exact hasClass_iff.2 ⟨hu, fun p _ => hL p, z, hz, ((relChainClass_eq_of_homologousRel (n := 2)
    (push_mem hu (fun p _ => hL p) hz) (HomologousRel.of_mem
      (singularChainPush_mem_singularChainsIn_of_forall 2 ⟨u, hu⟩ hL z))).trans
        relChainClass_zero).symm⟩

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- Diffeomorphisms that preserve the orientation at the interior points carry fundamental cycles to
fundamental cycles. -/
theorem isFundamentalCycle_push {o : Manifold.Orientation (𝓡∂ 2) T}
    {o' : Manifold.Orientation (𝓡∂ 2) S} {e : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (he : ∀ p, (𝓡∂ 2).IsInteriorPoint p → o.PreservesAt o' e p) {z : singularChain T 2}
    (hz : Manifold.IsFundamentalCycle o z) :
    Manifold.IsFundamentalCycle o' (singularChainPush 2 ⟨e, e.continuous⟩ z) := by
  obtain ⟨hn, hb, hl⟩ := Manifold.isFundamentalCycle_iff.1 hz
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Manifold.isFundamentalCycle_iff.2 ⟨hn, ?_, fun q hq => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ (⟨e, e.continuous⟩ : C(T, S))
      (fun p hp => ((e.isLocalDiffeomorph p).isBoundaryPoint_iff h0).1 hp) hb
  · obtain ⟨p, rfl⟩ := e.surjective q
    have hp := ((e.isLocalDiffeomorph p).isInteriorPoint_iff h0).2 hq
    exact Manifold.IsLocalCycleAt.push hn (⟨e, e.continuous⟩ : C(T, S)) hp hq
      (e.mdifferentiable h0 p) (he p hp) (fun _ h => e.injective h) (hl p hp)

/-- A diffeomorphism that preserves the complex orientation at the interior points does not change
the class. -/
theorem HasClass.of_comp {e : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (h : HasClass L (u ∘ e) A)
    (he : ∀ p, (𝓡∂ 2).IsInteriorPoint p → (BorderedRiemannSurface.orientation T).PreservesAt
      (BorderedRiemannSurface.orientation S) e p) : HasClass L u A := by
  obtain ⟨hu, hL, z, hz, rfl⟩ := hasClass_iff.1 h
  refine hasClass_iff.2 ⟨e.toHomeomorph.comp_continuous_iff'.1 hu, fun q hq => ?_, _,
    isFundamentalCycle_push he hz, ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective q
    exact hL (((e.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).2 hq)
  · rw [← singularChainPush_comp]
    rfl

/-- **Biholomorphisms do not change the class.** -/
theorem hasClass_comp_iff {e : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (he : BorderedRiemannSurface.IsBiholomorphism e) : HasClass L (u ∘ e) A ↔ HasClass L u A := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨fun h => h.of_comp fun p hp => preservesAt_orientation he.1 hp (e.mdifferentiable h0 p)
    (e.mfderivToContinuousLinearEquiv h0 p).injective, fun h => ?_⟩
  have h' : HasClass L ((u ∘ e) ∘ e.symm) A := by
    rwa [Function.comp_assoc, show e ∘ e.symm = id from funext e.apply_symm_apply]
  exact h'.of_comp fun p hp => preservesAt_orientation he.2 hp (e.symm.mdifferentiable h0 p)
    (e.symm.mfderivToContinuousLinearEquiv h0 p).injective

end SkeinCount
