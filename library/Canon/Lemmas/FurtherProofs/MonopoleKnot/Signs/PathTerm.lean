/-
The linearised monopole equations along a flow line as an operator over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LinearPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# The linearised equations along a flow line

The linearised monopole equations with gauge fixing along a flow line are an operator over the
cylinder.  Its terms of order zero are those in the extended Hessians of the pairs on the flow line.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.operator_pathEquiv_eq`
-/

open Set Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open SeibergWitten (direction contMDiff_direction)
open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

open InstantonKnot

/-- **Evolution operators** whose operators over the slices are known on smooth sections. -/
private theorem InstantonKnot.IsParallelSymbol.evolution_eq {E H V : Type*} {N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {A : ℝ → SmoothSection F → SmoothSection F}
    (hB : ∀ t (v : SmoothSection F), B t v = (A t v - h.operator v : SmoothSection F))
    {J : F.cylinder.jets} {u w : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u)
    (hw : F.cylinder.IsSmooth w)
    (hwu : ∀ t, hw.path t = hJ.isSmooth.cylinder_deriv_zero.path t + A t (hJ.isSmooth.path t))
    {f : Lp V 2 T.cylinder.volume} (hf : f =ᵐ[T.cylinder.volume] w) : F.evolution β B J = f := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [h.coeFn_sliceEquiv_evolution hs hcl (B := B) hJ, hw.coeFn_sliceEquiv hf]
    with t h1 h2
  rw [h1, h2, hwu, hB, ← Completion.coe_add, add_add_sub_cancel]

namespace MonopoleKnot

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c : ℝ → Y → ℝ} {z κ : ℝ → MonopoleFloer.Field Y}
  (hκ : IsSmoothFamily κ)
  (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)

include hκ hc

/-- The velocity of a path of triples. -/
private theorem hasDerivAt_toPath_time (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (h0 : ∀ x, u x ≠ 0) (p : ℝ × Y) : HasDerivAt (fun s => toPath he hu h0 c κ (s, p.2))
      (toPath he hu h0 (fun t y => deriv (fun s => c s y) t) (timeDeriv 1 κ) p) p.1 := by
  let L : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →ₗ[ℝ] PairSpace :=
    { toFun := fun q => toPath he hu h0 (fun _ _ => q.1)
        (fun _ => (fun _ => q.2.1, fun _ => q.2.2)) p
      map_add' := fun q q' => toPath_add he hu h0 (fun _ _ => q.1) (fun _ _ => q'.1)
        (fun _ => (fun _ => q.2.1, fun _ => q.2.2)) (fun _ => (fun _ => q'.2.1, fun _ => q'.2.2)) p
      map_smul' := fun s q => toPath_smul he hu h0 (fun _ _ => q.1)
        (fun _ => (fun _ => q.2.1, fun _ => q.2.2)) p fun _ => s }
  have h1 : HasDerivAt (fun s => c s p.2) (deriv (fun s => c s p.2) p.1) p.1 :=
    ((hc.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) _).hasDerivAt
  have h2 := hasDerivAt_timeDeriv hκ p.1 p.2
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (h1.prodMk (h2.1.prodMk h2.2))

/-- The linearised equation along a smooth path is smooth. -/
private theorem isSmooth_linearised [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
    (hz : IsSmoothFamily z) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => deriv (fun s => c s p.2) p.1 +
      (pairHessian he u q (z p.1) (c p.1, κ p.1)).1 p.2) ∧
    IsSmoothFamily fun t => timeDeriv 1 κ t + (pairHessian he u q (z t) (c t, κ t)).2 := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have h1 := isSmoothFamily_fieldDerivative (isSmoothMap_gradient hn hq) (h := ![κ])
    (fun i => by simpa using hκ) hz
  have h2 (t : ℝ) : (fun i => ![κ] i t) = ![κ t] := funext fun i => by simp
  simp only [h2] at h1
  exact ⟨(FarTopology.InstantonClosed.contMDiff_timeDeriv hc).add
      (isSmoothFamily_orbitAdjoint hn hz hκ),
    isSmoothFamily_add (MonopoleFloer.isSmoothFamily_timeDeriv hκ 1)
      (isSmoothFamily_add h1 (isSmoothFamily_orbitDirection hn hz hc))⟩

end Paths

namespace SliceDatum

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice} {J : D.spinc.pairs.jets}

variable (D) in
/-- The linearised equation along the path `z` at the function `c` and the path `κ`. -/
private def linearised (z : ℝ → MonopoleFloer.Field D.Slice) (c : ℝ → D.Slice → ℝ)
    (κ : ℝ → MonopoleFloer.Field D.Slice) : ℝ × D.Slice → PairSpace :=
  D.pathEquiv
    (fun t y => deriv (fun s => c s y) t +
      (pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t)).1 y,
    fun t => timeDeriv 1 κ t +
      (pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t)).2)

/-- The linearised equations on smooth fields. -/
private theorem operator_ae_eq (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) :
    D.operator (D.pathEquiv (0, z)) J =ᵐ[D.metric.cylinder.volume] D.linearised z c κ := by
  have hv := isAsymptotic_flowLine hz hx hy
  obtain ⟨L, hL, -, -⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy hv
  have hs := isSmooth_path.1 hJ.isSmooth
  rw [← fst_linearization_apply hx hy hv hL]
  filter_upwards [(hL 0 J _ hJ).1] with p h2
  exact h2.unique (D.hasDerivAt_sliceEquation_pathEquiv _ () hz.smooth hs.1 hs.2 p)

/-- The slices of the linearised equation. -/
private theorem path_linearised (hz : IsSmoothFamily z)
    (hu : D.pairs.cylinder.IsSmooth fun p => slicePair (D.pathEquiv (c, κ) p))
    (hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)))
    (hw : D.pairs.cylinder.IsSmooth fun p => slicePair (D.linearised z c κ p)) (t : ℝ) :
    hw.path t = hu.cylinder_deriv_zero.path t +
      D.hessian (isSmoothField_slice hz t) (hu.path t) := by
  have hk := isSmooth_path.1 hs
  have h1 : IsSmoothExtended (c t, κ t) := ⟨hk.1.comp (contMDiff_const.prodMk contMDiff_id),
    isSmoothField_slice hk.2 t⟩
  have h2 : hu.path t = .mk D.pairs (D.toSection (c t, κ t)) (D.isSmooth_toSection h1) :=
    DFunLike.ext _ _ fun y => D.slicePair_pathEquiv c κ (t, y)
  refine DFunLike.ext _ _ fun y => ?_
  have h3 := (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt (t, y))).unique
    (slicePair.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_toPath_time D.isLocalFrameOn hk.2 hk.1 D.contMDiff_field D.field_ne_zero (t, y)))
  have h4 : D.hessian (isSmoothField_slice hz t) (hu.path t) y = D.toSection
      (pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t)) y := by
    rw [h2]
    exact hessian_mk (isSmoothField_slice hz t) h1 y
  refine Eq.trans ?_ (congrArg₂ (· + ·) h3.symm h4.symm)
  exact (congrArg slicePair (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (fun t y => deriv (fun s => c s y) t)
    (fun t => (pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t)).1)
    (timeDeriv 1 κ)
    (fun t => (pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t)).2)
      (t, y))).trans (map_add slicePair _ _)

variable {B : ℝ →ᵇ D.ZeroTerm}

/-- The operator over the cylinder at smooth fields. -/
private theorem evolution_pairJets_eq (hz : IsSmoothFamily z)
    (hB : ∀ t (v : SmoothSection D.pairs), B t v = (D.hessian (isSmoothField_slice hz t) v -
      D.isParallelSymbol_slicePairSymbol.operator v : SmoothSection D.pairs))
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)))
    {f : Lp SlicePair 2 D.metric.cylinder.volume}
    (hf : f =ᵐ[D.metric.cylinder.volume] fun p => slicePair (D.linearised z c κ p)) :
    D.pairs.evolution slicePairSymbol B (D.pairJets J) = f := by
  have hk := isSmooth_path.1 hJ.isSmooth
  have h1 := isSmooth_linearised D.isLocalFrameOn hk.2 hk.1 (contMDiff_direction D.isLocalFrameOn
    D.field D.contMDiff_field D.field_ne_zero) D.isTame.smooth hz
  exact D.isParallelSymbol_slicePairSymbol.evolution_eq inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol (A := fun t => D.hessian (isSmoothField_slice hz t)) hB
      (isJet_pairJets hJ) (D.isParallel_slicePair.isSmooth (isSmooth_path.2 h1))
        (path_linearised hz _ hJ.isSmooth _) hf

/-- The operators over the cylinder at smooth fields. -/
private theorem operator_apply (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hB : ∀ t (v : SmoothSection D.pairs), B t v =
      (D.hessian (isSmoothField_slice hz.smooth t) v -
        D.isParallelSymbol_slicePairSymbol.operator v : SmoothSection D.pairs))
    {w : ℝ × D.Slice → PairSpace} (hJ : D.spinc.pairs.IsJet J.1 w) :
    D.operator (D.pathEquiv (0, z)) J = D.line B J := by
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  refine D.pairLp.injective (Eq.trans (evolution_pairJets_eq hz.smooth hB hJ ?_).symm
    (evolution_pairJets B J))
  filter_upwards [slicePair.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (μ := D.metric.cylinder.volume) (D.operator (D.pathEquiv (0, z)) J),
    operator_ae_eq hx hy hz hJ] with p h1 h2
  exact h1.trans (congrArg slicePair h2)

/-- **The linearised equations along a flow line** as an operator over the cylinder. -/
theorem operator_pathEquiv_eq (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hB : ∀ t (v : SmoothSection D.pairs), B t v =
      (D.hessian (isSmoothField_slice hz.smooth t) v -
        D.isParallelSymbol_slicePairSymbol.operator v : SmoothSection D.pairs)) :
    D.operator (D.pathEquiv (0, z)) = D.line B :=
  ContinuousLinearMap.ext fun J => MetricBundle.jets_induction
    (isClosed_eq (D.operator (D.pathEquiv (0, z))).continuous (D.line B).continuous)
    (fun _ _ _ hJ => operator_apply hx hy hz hB hJ) J

end SliceDatum

end MonopoleKnot

end FurtherProofs
