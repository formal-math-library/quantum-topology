/-
A disc about the feet of a one-handle in the region of the basepoint.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.PointedHandle
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A disc about the feet

The finitely many feet of a one-handle lie in the open disc of a parametrisation by the plane
inside the region of the basepoint, off the basepoint, and the closed disc is joined to the
basepoint inside a closed connected set in the region.

## Main results

* `FloerTheory.AbsoluteGrading.IsPointedHandle.exists_footDisc`: the disc and the set.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology FloerAnalysis HeegaardFloer

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **The disc about the feet.** -/
theorem IsPointedHandle.exists_footDisc {E E' : PointedDiagram}
    {f : OpenPartialHomeomorph E.Surface E'.Surface} {P : Set E.Surface} {K : Set E'.Surface}
    {a b : Fin E'.d} (h : IsPointedHandle E E' f P K a b) (m : Fin E.k) :
    ∃ (e : OpenPartialHomeomorph ℂ E.Surface) (W : Set E.Surface), e.source = univ ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
      P ⊆ e '' ball 0 1 ∧ E.w m ∉ e '' closedBall 0 1 ∧ e '' closedBall 0 1 ⊆ W ∧ E.w m ∈ W ∧
      IsClosed W ∧ IsPreconnected W ∧
      Disjoint W (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper) := by
  classical
  have := SmoothEmbedding.isManifold_real E.Surface
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  have : LocallyPathConnectedSpace E.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ E.Surface
  set C := Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper
  have hC : IsClosed C :=
    (isClosed_iUnion_of_finite fun i => (E.isClosed_circles i).1).union
      (isClosed_iUnion_of_finite fun i => (E.isClosed_circles i).2)
  set R := connectedComponentIn Cᶜ (E.w m)
  have hRo : IsOpen R := hC.isOpen_compl.connectedComponentIn
  have hwR : E.w m ∈ R := mem_connectedComponentIn (E.w_notMem m)
  have hRw : IsOpen (R \ range E.w) := hRo.sdiff (finite_range E.w).isClosed
  have hrank : 1 < Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  have hRwc : IsPreconnected (R \ range E.w) := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hRo
    (isPreconnected_connectedComponentIn (x := E.w m))
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range E.w)
  have hPR : P ⊆ R \ range E.w := fun x hx =>
    ⟨h.mem_region x hx m, fun ⟨j, hj⟩ => h.notMem_w j (hj ▸ hx)⟩
  obtain ⟨p₀, hp₀⟩ : (R \ range E.w).Nonempty := by
    have : (𝓝[≠] E.w m).NeBot := by
      set κ := chartAt ℂ (E.w m)
      exact Filter.neBot_iff.2 fun h' => not_isOpen_singleton (κ (E.w m)) <|
        image_singleton ▸ κ.isOpen_image_of_subset_source
          ((isOpen_singleton_iff_punctured_nhds _).2 h')
          (singleton_subset_iff.2 (mem_chart_source _ _))
    exact ((infinite_of_mem_nhds (E.w m) (hRo.mem_nhds hwR)).sdiff (finite_range E.w)).nonempty
  obtain ⟨e₀, he₀, -, he₀t, he₀s, he₀s', -, -⟩ := Stab.exists_planeParametrisation
    (hRw.mem_nhds hp₀)
  have hmem : ∀ u, e₀ u ∈ R \ range E.w := fun u => he₀t (e₀.map_source (he₀ ▸ mem_univ u))
  have hinj : Injective e₀ := fun u v huv => e₀.injOn (he₀ ▸ mem_univ u) (he₀ ▸ mem_univ v) huv
  -- finitely many places in the disc for the feet
  have : Fintype P := h.isCarrier.finite.fintype
  have hball : (e₀ '' ball 0 1).Infinite :=
    (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).image hinj.injOn
  let ι : P ↪ (e₀ '' ball 0 1) :=
    ((Fintype.equivFin P).toEmbedding.trans Fin.valEmbedding).trans (hball.natEmbedding _)
  obtain ⟨φ, hφ, hφfix, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) hrank hRw hRwc (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (x := fun i : P => (i : E.Surface)) (y := fun i : P => (ι i : E.Surface))
    Subtype.val_injective (Subtype.val_injective.comp ι.injective) (fun i => hPR i.2)
    (fun i => by
      obtain ⟨u, -, hu⟩ := (ι i).2
      exact hu ▸ hmem u)
  set e := e₀.trans φ.symm.toHomeomorph.toOpenPartialHomeomorph
  have hes : ∀ u, e u = φ.symm (e₀ u) := fun u => rfl
  have heR : ∀ u, e u ∈ R \ range E.w := fun u => by
    by_contra hout
    have h2 := hφfix _ hout
    rw [hes, φ.apply_symm_apply] at h2
    exact hout (by rw [hes, ← h2]; exact hmem u)
  -- a path from the disc to the basepoint
  have hpc : IsPathConnected R := hRo.isConnected_iff_isPathConnected.1
    ⟨⟨_, hwR⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (heR 0).1 _ hwR
  refine ⟨e, e '' closedBall 0 1 ∪ range γ, by simp [e, he₀],
    φ.symm.contMDiff.comp he₀s, ?_, fun x hx => ?_, fun ⟨u, _, hu⟩ => (heR u).2 ⟨m, hu.symm⟩,
    subset_union_left, Or.inr ⟨1, γ.target⟩, ?_, ?_, disjoint_left.2 ?_⟩
  · exact he₀s'.comp φ.contMDiff.contMDiffOn fun x hx => hx.2
  · obtain ⟨u, hu, hue⟩ := (ι ⟨x, hx⟩).2
    refine ⟨u, hu, ?_⟩
    rw [hes, hue, ← hφ ⟨x, hx⟩]
    exact φ.symm_apply_apply x
  · exact ((isCompact_closedBall 0 1).image (φ.symm.continuous.comp he₀s.continuous)).isClosed.union
      (isCompact_range γ.continuous).isClosed
  · exact IsPreconnected.union (e 0) ⟨0, mem_closedBall_self zero_le_one, rfl⟩ ⟨0, γ.source⟩
      ((convex_closedBall 0 1).isPreconnected.image _
        (φ.symm.continuous.comp he₀s.continuous).continuousOn)
      (isPreconnected_range γ.continuous)
  · rintro x (⟨u, -, rfl⟩ | ⟨t, rfl⟩) hx
    · exact connectedComponentIn_subset _ _ (heR u).1 hx
    · exact connectedComponentIn_subset _ _ (hγ t) hx

end FloerTheory.AbsoluteGrading
