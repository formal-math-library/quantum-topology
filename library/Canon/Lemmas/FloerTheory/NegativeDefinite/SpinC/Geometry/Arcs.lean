/-
Finitely many interior points lie on a one-manifold.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.BallChart

/-!
# Arcs through finitely many interior points

Pairs are compared off one-manifolds with the punctures on them.  Finitely many interior points
are the first ends of disjoint short arcs in charts.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.exists_isEmbeddedOneManifold_superset`: the one-manifold.
-/

open Set Function Topology Module FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- An interior point is the centre of an embedded copy of the model space in a given open set. -/
theorem exists_centredChart {x : X} (hx : (𝓡∂ 4).IsInteriorPoint x) {O : Set X} (hO : IsOpen O)
    (hxO : x ∈ O) : ∃ T : EuclideanSpace ℝ (Fin 4) → X,
      IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ T ∧ Injective T ∧ T 0 = x ∧ range T ⊆ O := by
  let e := extChartAt (𝓡∂ 4) x
  have hU : IsOpen (interior e.target ∩ e.symm ⁻¹' O) :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior hO
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU (e x)
    ⟨ModelWithCorners.isInteriorPoint_iff.1 hx, by
      rw [mem_preimage, e.left_inv (mem_extChartAt_source x)]; exact hxO⟩
  let Φ : PartialDiffeomorph (𝓡 4) (𝓡∂ 4) (EuclideanSpace ℝ (Fin 4)) X ∞ :=
    { toFun := e.symm
      invFun := e
      source := interior e.target
      target := e.source ∩ e ⁻¹' interior e.target
      map_source' := fun y hy => ⟨e.map_target (interior_subset hy), by
        rw [mem_preimage, e.right_inv (interior_subset hy)]; exact hy⟩
      map_target' := fun _ hy => hy.2
      left_inv' := fun _ hy => e.right_inv (interior_subset hy)
      right_inv' := fun _ hy => e.left_inv hy.1
      open_source := isOpen_interior
      open_target := by
        show IsOpen ((extChartAt (𝓡∂ 4) x).source ∩ _)
        rw [extChartAt_source]
        exact isOpen_extChartAt_preimage x isOpen_interior
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x).mono interior_subset
      contMDiffOn_invFun := (contMDiffOn_extChartAt (n := ∞)).mono fun y hy => by
        rw [← extChartAt_source (𝓡∂ 4)]
        exact hy.1 }
  let φ := OpenPartialHomeomorph.univBall (e x) r
  have hmem : ∀ v, φ v ∈ interior e.target ∩ e.symm ⁻¹' O := fun v => hsub (by
    have := φ.map_source (x := v) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this)
  refine ⟨e.symm ∘ φ, fun v => IsLocalDiffeomorphAt.comp _ _
    ((Manifold.partialDiffeomorphUnivBall (e x) hr).isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (by simp [Manifold.partialDiffeomorphUnivBall]))
    (Φ.isLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ (hmem v).1), fun v w h => ?_, ?_, ?_⟩
  · exact φ.injOn (by simp [φ]) (by simp [φ])
      (e.symm.injOn (interior_subset (hmem v).1) (interior_subset (hmem w).1) h)
  · show e.symm (φ 0) = x
    rw [show φ 0 = e x from OpenPartialHomeomorph.univBall_apply_zero _ _,
      e.left_inv (mem_extChartAt_source x)]
  · rintro _ ⟨v, rfl⟩
    exact (hmem v).2

/-- **Finitely many interior points lie on a one-manifold.** -/
theorem exists_isEmbeddedOneManifold_superset [T2Space X] (P : Finset X)
    (hP : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) :
    ∃ C : Set X, IsEmbeddedOneManifold C ∧ (P : Set X) ⊆ C ∧ IsClosed C := by
  classical
  let p : Fin P.card → X := fun i => (P.equivFin.symm i).1
  have hpi : Injective p := Subtype.val_injective.comp P.equivFin.symm.injective
  have hpm : ∀ i, p i ∈ P := fun i => (P.equivFin.symm i).2
  obtain ⟨O, hO, hOd⟩ := P.finite_toSet.t2_separation
  choose T hT hTi hT0 hTO using fun i =>
    exists_centredChart (hP (p i) (hpm i)) (hO (p i)).2 (hO (p i)).1
  let a : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have ha : a ≠ 0 := fun h => by simpa [a] using congrArg (fun v => ‖v‖) h
  let γ : Fin P.card → ℝ → X := fun i s => T i (s • a)
  let c₀ : Fin 0 → Circle → X := fun q => q.elim0
  let g : Fin P.card × Icc (0 : ℝ) 1 ⊕ Fin 0 × Circle → X :=
    Sum.elim (fun q => γ q.1 q.2) fun q => c₀ q.1 q.2
  have hgi : Injective g := by
    rintro (⟨i, s, hs⟩ | q) (⟨j, u, hu⟩ | q') h
    · obtain rfl : i = j := by
        by_contra hij
        have h' : T i (s • a) = T j (u • a) := h
        exact Set.disjoint_left.1 (hOd (hpm i) (hpm j) (hpi.ne hij)) (hTO i ⟨s • a, rfl⟩)
          (h'.symm ▸ hTO j ⟨u • a, rfl⟩)
      obtain rfl := smul_left_injective ℝ ha (hTi i h)
      rfl
    all_goals first | exact q.1.elim0 | exact q'.1.elim0
  have hγc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i) := fun i =>
    (hT i).contMDiff.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  have hgc : Continuous g := Continuous.sumElim
    (continuous_prod_of_discrete_left.2 fun i => (hγc i).continuous.comp continuous_subtype_val)
    continuous_of_discreteTopology
  refine ⟨range g, ⟨P.card, 0, γ, c₀, fun i => ⟨(hγc i).contMDiffOn, fun s hs => ?_⟩,
    fun q => q.elim0, fun i s _ => ?_, fun q => q.elim0,
    (hgc.isClosedEmbedding hgi).isEmbedding, rfl⟩, fun x hx => ?_,
    (hgc.isClosedEmbedding hgi).isClosed_range⟩
  · have hd : HasFDerivAt (fun u : ℝ => u • a) ((ContinuousLinearMap.id ℝ ℝ).smulRight a) s :=
      (hasFDerivAt_id s).smul_const a
    show Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 4) (T i ∘ fun u : ℝ => u • a) (Icc 0 1) s)
    rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc zero_lt_one s hs))
      (((hT i).contMDiff.mdifferentiableAt (by simp)).comp s hd.hasMFDerivAt.mdifferentiableAt),
      ((((hT i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        hd.hasMFDerivAt).mfderiv)]
    exact ((hT i _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (f := fun u : ℝ => u • a) (smul_left_injective ℝ ha)
  · exact ((hT i _).contMDiffAt.mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv
      ((hT i _).mfderivToContinuousLinearEquiv (by simp)).surjective
      BoundarylessManifold.isInteriorPoint
  · exact ⟨.inl (P.equivFin ⟨x, hx⟩, ⟨0, left_mem_Icc.2 zero_le_one⟩), by simp [g, γ, hT0, p]⟩

end FloerTheory.NegativeDefinite.SpinC

end
