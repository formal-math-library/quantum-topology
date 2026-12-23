/-
Closed four-chains may be added to a chain with boundary twice a Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.TopologicalFour.Immersion.HalfPlanes

/-!
# Closed chains

The disjoint union of a four-chain with boundary `2L` and a closed chain that misses `L` is again a
chain with boundary `2L`.

## Main results

* `Manifold.Orientation.IsBoundary.inl_comp`: adding a manifold without boundary.
* `SkeinCount.IsFourChain.sumElim`: the disjoint union.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Orientation

variable {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W P : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W]
  [IsManifold (𝓡∂ m) 1 W] [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace m) P]
  [IsManifold (𝓡∂ m) 1 P]

/-- A component without boundary does not change the boundary. -/
theorem IsBoundary.inl_comp {o : Orientation I M} {w : Orientation (𝓡∂ m) W} {j : M → W}
    (h : o.IsBoundary j w) (hP : (𝓡∂ m).boundary P = ∅) (p : Orientation (𝓡∂ m) P) :
    o.IsBoundary (Sum.inl ∘ j : M → W ⊕ P) (w.sum p) := by
  obtain ⟨hj, hemb, hr, hinj, hd, hor⟩ := h
  have hl : ∀ x : M, mfderiv I (𝓡∂ m) (Sum.inl ∘ j : M → W ⊕ P) x = mfderiv I (𝓡∂ m) j x :=
    fun x => mfderiv_inl_comp j x
  refine ⟨ContMDiff.inl.comp hj, Topology.IsEmbedding.inl.comp hemb, ?_, fun x => ?_, hd,
    fun x b c hc0 hci => ?_⟩
  · rw [ModelWithCorners.boundary_disjointUnion, hP, image_empty, union_empty, ← hr, range_comp]
  · rw [hl]
    exact hinj x
  · have h0 := (isOutwardPointing_iff_apply_zero_neg (W := W ⊕ P) _ _).1 hc0
    exact hor x b c ((isOutwardPointing_iff_apply_zero_neg (j x) _).2
      ⟨(isBoundaryPoint_inl_iff (j x)).1 h0.1, h0.2⟩) fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin m) => L (b i)) (hl x))

end Manifold.Orientation

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {v : ∀ m : M, TangentSpace IM m}
  {W P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 4) P] [IsManifold (𝓡∂ 4) ∞ P]
  {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → X} {e : M ⊕ M → W}

/-- **A closed chain that misses `L` may be added to a chain with boundary `2L`.** -/
theorem IsFourChain.sumElim (h : IsFourChain J i o v w f e) (hP : (𝓡∂ 4).boundary P = ∅)
    (p : Manifold.Orientation (𝓡∂ 4) P) {g : P → X} (hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ g)
    (hg' : IsProperMap g) (hgi : ∀ q, g q ∉ range i) :
    IsFourChain J i o v (w.sum p) (Sum.elim f g) (Sum.inl ∘ e) where
  isAlmostComplexStructure := h.isAlmostComplexStructure
  exists_isLagrangianEmbedding := h.exists_isLagrangianEmbedding
  contMDiff_field := h.contMDiff_field
  field_ne_zero := h.field_ne_zero
  contMDiff := h.contMDiff.sumElim hg
  isProperMap := TopologicalFour.HalfSpaceModels.isProperMap_sumElim h.isProperMap hg'
  isBoundary := h.isBoundary.inl_comp hP p
  apply_edge := h.apply_edge
  mem_range := by
    rintro (q | q) hq
    · obtain ⟨m, rfl⟩ := h.mem_range q hq
      exact ⟨m, rfl⟩
    · exact absurd hq (hgi q)
  exists_ray m := by
    obtain ⟨ν, h1, h2⟩ := h.exists_ray m
    have h0 := (Manifold.isOutwardPointing_iff_apply_zero_neg _ ν).1 h1
    exact ⟨ν, (Manifold.isOutwardPointing_iff_apply_zero_neg (W := W ⊕ P) _ ν).2
      ⟨(Manifold.Orientation.isBoundaryPoint_inl_iff _).2 h0.1, h0.2⟩,
      (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (Sum.elim f g) _).symm ν).trans h2⟩

end SkeinCount
