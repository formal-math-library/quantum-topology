/-
Crossings on a smooth surface in a three-manifold, straightened together with space.
-/
import Canon.Bridge.Proofs.Kuperberg.NodeOrientation
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Skein.Curves

/-!
# Straightened crossings on a smooth surface

Two smooth curves cross on a surface which is only topologically embedded in a three-manifold.  The
straightening of space at the crossing gives a chart of the surface.  When a homeomorphism that
keeps orientation puts the surface into the manifold, the chart is positive, and the sign of the
crossing is that of the frame of the two velocities.

## Main definitions

* `Published3.Links.CodeDiagram.StraightCrossing`: the crossing with its straightening.

## Main results

* `StraightCrossing.span_velocity`: the curves are transverse there.
* `StraightCrossing.chart_positive`, `StraightCrossing.isPositiveFrame_iff`: the sign.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff Real

namespace Published3.Links.CodeDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {T : Canon.ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]

/-- Two curves `a` and `b` on a surface in a three-manifold, with the sides `H₁` and `H₂`, cross at
`a s = b t`, and a straightening of space carries the horizontal plane to the surface and the axes
along the curves, the second one forwards or backwards as `ε` says. -/
structure StraightCrossing (H₁ H₂ : Set T.carrier) (incl : S → T.carrier)
    (a b : Canon.SimpleClosedCurve (𝓡 2) S) (s t : ℝ) (ε : ℤˣ) where
  /-- The straightening of space. -/
  space : E3 → T.carrier
  space_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ space
  space_injective : Injective space
  space_preserves : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.ofOther T.orientation) space
  space_mem_fst : ∀ v, space v ∈ H₁ ↔ v 2 ≤ 0
  space_mem_snd : ∀ v, space v ∈ H₂ ↔ 0 ≤ v 2
  eq_point : a s = b t
  /-- The chart of the surface. -/
  chart : OpenPartialHomeomorph S E2
  mem_source : a s ∈ chart.source
  chart_point : chart (a s) = 0
  incl_symm : ∀ w : E2, w ∈ chart.target → incl (chart.symm w) =
    space (Canon.planeLineSplit.symm (w, 0))
  chart_smooth : ContMDiffAt (𝓡 2) (𝓡 2) ∞ chart (a s)
  chart_regular : Bijective (mfderiv (𝓡 2) (𝓡 2) chart (a s))
  chart_fst : mfderiv (𝓡 2) (𝓡 2) chart (a s) (a.velocity s) = EuclideanSpace.single 0 (1 : ℝ)
  chart_snd : mfderiv (𝓡 2) (𝓡 2) chart (a s) (b.velocity t) =
    EuclideanSpace.single 1 ((ε : ℤ) : ℝ)

namespace StraightCrossing

variable {H₁ H₂ : Set T.carrier} {s t : ℝ} {ε : ℤˣ}

section Surface

variable {incl : S → T.carrier} {a b : Canon.SimpleClosedCurve (𝓡 2) S}
  (K : StraightCrossing H₁ H₂ incl a b s t ε)

include K

/-- The velocities span the tangent plane. -/
theorem span_velocity : Submodule.span ℝ {a.velocity s, b.velocity t} = ⊤ := by
  set D : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) K.chart (a s)
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := by rcases Int.units_eq_one_or ε with e | e <;> simp [e]
  refine eq_top_iff.2 fun v _ => Submodule.mem_span_pair.2 ⟨D v 0, D v 1 / ((ε : ℤ) : ℝ), ?_⟩
  apply K.chart_regular.1
  show D _ = D v
  have h1 : D (a.velocity s) = EuclideanSpace.single 0 (1 : ℝ) := K.chart_fst
  have h2 : D (b.velocity t) = EuclideanSpace.single 1 ((ε : ℤ) : ℝ) := K.chart_snd
  rw [map_add, map_smul, map_smul, h1, h2]
  ext k
  fin_cases k <;> simp [hε]

/-- When the chart is positive, the velocities are a positive frame exactly when `ε = 1`. -/
theorem isPositiveFrame_iff {o : _root_.Orientation ℝ E2 (Fin (finrank ℝ E2))}
    (hpos : Canon.PreservesOrientation (Canon.differential (𝓡 2) (𝓡 2) K.chart (a s)).toLinearMap o
      (Canon.euclideanOrientation 2)) :
    Canon.IsPositiveFrame o
      (![a.velocity s, b.velocity t] ∘ Fin.cast finrank_euclideanSpace_fin) ↔ ε = 1 := by
  obtain ⟨hfin, hiff⟩ := hpos
  rw [hiff, Canon.euclideanOrientation, Canon.Basis.isPositiveFrame_orientation,
    Module.Basis.det_reindex]
  have hv : ∀ k : Fin 2, (Canon.frameMap (Canon.differential (𝓡 2) (𝓡 2) K.chart
      (a s)).toLinearMap hfin (![a.velocity s, b.velocity t] ∘
        Fin.cast finrank_euclideanSpace_fin)) (Fin.cast finrank_euclideanSpace_fin.symm k) =
      ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 ((ε : ℤ) : ℝ)] k := by
    intro k
    fin_cases k
    · exact K.chart_fst
    · exact K.chart_snd
  have key : ∀ w : Fin 2 → E2, w = ![EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 1 ((ε : ℤ) : ℝ)] →
      (0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det w ↔ ε = 1) := by
    rintro w rfl
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    rcases Int.units_eq_one_or ε with e | e <;> simp [e, Module.Basis.toMatrix_apply]
  exact key _ (funext hv)

end Surface

/-- A homeomorphism from the manifold of a node that keeps orientation, surfaces and sides makes the
chart positive. -/
theorem chart_positive [ConnectedSpace T.carrier] {F : Canon.ClosedOrientedManifold 2}
    {incl : F.carrier → T.carrier} {a b : Canon.SimpleClosedCurve (𝓡 2) F.carrier}
    (K : StraightCrossing H₁ H₂ incl a b s t ε) {M : Canon.ClosedOrientedManifold 3}
    {N : Canon.SplittingNode M} {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier}
    {Ψ : M.carrier ≃ₜ T.carrier}
    (hφ : Canon.IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = incl q) (hU : Ψ '' closure N.middle.lowSide = H₁)
    (hV : Ψ '' N.middle.lowSideᶜ = H₂)
    (hΨ : Canon.IsTopologicallyOrientationPreserving M.orientation T.orientation Ψ) :
    Canon.PreservesOrientation (Canon.differential (𝓡 2) (𝓡 2) K.chart (a s)).toLinearMap
      (F.orientation.orient (a s)) (Canon.euclideanOrientation 2) := by
  have : ConnectedSpace M.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  refine (Canon.preservesOrientation_or_neg (A := (Canon.differential (𝓡 2) (𝓡 2) K.chart
    (a s)).toLinearMap) K.chart_regular (F.orientation.orient (a s))
    (Canon.euclideanOrientation 2)).resolve_right fun hneg => ?_
  let T' : Canon.ClosedOrientedManifold 3 := { carrier := T.carrier, orientation := -T.orientation }
  have : ConnectedSpace T'.carrier := ‹ConnectedSpace T.carrier›
  set r := Canon.flipAt (0 : Fin 2)
  set R := Canon.flipAt (0 : Fin 3)
  let c : OpenPartialHomeomorph F.carrier E2 :=
    K.chart.trans r.toHomeomorph.toOpenPartialHomeomorph
  have hp : a s ∈ c.source := by simpa [c] using K.mem_source
  have hc0 : c (a s) = 0 := by
    show r (K.chart (a s)) = 0
    rw [K.chart_point, map_zero]
  have hcd : HasMFDerivAt (𝓡 2) (𝓡 2) c (a s)
      (r.toContinuousLinearMap.comp (mfderiv (𝓡 2) (𝓡 2) K.chart (a s))) :=
    r.toContinuousLinearMap.hasMFDerivAt.comp (a s)
      (K.chart_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have h0t : (0 : E2) ∈ c.target := hc0 ▸ c.map_source hp
  have hsp : c.symm 0 = a s := by rw [← hc0, c.left_inv hp]
  have hcs' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm 0 := by
    refine c.contMDiffAt_symm_of_bijective_mfderiv h0t (by simp) ?_ ?_ <;> rw [hsp]
    · exact r.toContinuousLinearMap.contMDiff.contMDiffAt.comp (a s) K.chart_smooth
    · rw [hcd.mfderiv]
      exact r.bijective.comp K.chart_regular
  have hopen : IsOpenEmbedding K.space :=
    .of_continuous_injective_isOpenMap K.space_smooth.continuous K.space_injective
      (Canon.isOpenMap_of_injective_interior (n := 3)
        (fun v => ⟨OpenPartialHomeomorph.refl _, mem_univ v⟩)
        (fun y => ⟨chartAt E3 y, mem_chart_source E3 y⟩) K.space_smooth.continuous
        K.space_injective)
  let L : OpenPartialHomeomorph E3 T'.carrier :=
    (R.toHomeomorph.toOpenPartialHomeomorph.trans
      (hopen.toOpenPartialHomeomorph K.space)).restrOpen
      ((fun v => (Canon.planeLineSplit v).1) ⁻¹' c.target) (c.open_target.preimage (by fun_prop))
  have hR : ∀ v, R v = Canon.planeLineSplit.symm (r.symm (Canon.planeLineSplit v).1, v 2) :=
    fun v => Canon.planeLineSplit.injective <| by
      rw [Canon.planeLineSplit.apply_symm_apply]
      refine Prod.ext (r.injective ?_) ?_
      · rw [r.apply_symm_apply]
        ext i
        fin_cases i <;> simp [Canon.planeLineSplit, R, r, Canon.flipAt_apply]
      · simp [R, Canon.flipAt_apply]
  have hside : ∀ v, (R v) 2 = v 2 := fun v => by simp [R, Canon.flipAt_apply]
  have hL0 : (0 : E3) ∈ L.source := by simpa [L] using h0t
  have hpres : Canon.IsTopologicallyOrientationPreserving M.orientation (-T.orientation) Ψ := by
    refine Canon.SplittingNode.isTopologicallyOrientationPreserving_of_chart (M := T')
      (ι := incl) hφ hι hU hV hp hc0 hcd.mdifferentiableAt (hcs'.mdifferentiableAt (by simp)) ?_ L
      hL0 (fun v hv hv2 => ?_) (fun v _ h => (hside v).symm.le.trans ((K.space_mem_fst (R v)).1 h))
      (fun v _ h => ((K.space_mem_snd (R v)).1 h).trans (hside v).le) ?_
    · rw [Canon.differential, hcd.mfderiv]
      exact hneg.comp (Canon.preservesOrientation_flipAt (0 : Fin 2))
    · show K.space (R v) = incl (K.chart.symm (r.symm (Canon.planeLineSplit v).1))
      rw [K.incl_symm _ (by simpa [c] using hv.2), hR, hv2]
    · have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (K.space ∘ R) 0
          ((mfderiv (𝓡 3) (𝓡 3) K.space (R 0)).comp R.toContinuousLinearMap) :=
        ((K.space_smooth (R 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
          R.toContinuousLinearMap.hasMFDerivAt
      refine Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
        (mem_univ _) ((hopen.continuous.comp R.continuous).continuousOn)
        ((hopen.injective.comp R.injective).injOn) hd.mdifferentiableAt ?_
      have hs : Canon.PreservesOrientation (Canon.differential (𝓡 3) (𝓡 3) K.space 0).toLinearMap
          (Canon.euclideanOrientation 3) (T.orientation.orient (K.space 0)) := by
        have h := (Manifold.Orientation.preserves_toOther_iff _ _ K.space).2 K.space_preserves 0
        rw [Manifold.Orientation.toOther_euclidean] at h
        exact h
      have hn : - -Canon.euclideanOrientation 3 = Canon.euclideanOrientation 3 :=
        neg_neg (Canon.euclideanOrientation 3)
      have hR3 := Canon.preservesOrientation_neg_iff.2
        (Canon.preservesOrientation_flipAt (0 : Fin 3))
      rw [hn] at hR3
      show Canon.PreservesOrientation
        (Canon.differential (𝓡 3) (𝓡 3) (K.space ∘ R) 0).toLinearMap (Canon.euclideanOrientation 3)
        (-T.orientation.orient (K.space (R 0)))
      rw [Canon.differential, hd.mfderiv, map_zero]
      exact hR3.comp (Canon.preservesOrientation_neg_iff.2 hs)
  obtain ⟨q⟩ := (inferInstance : Nonempty M.carrier)
  refine ((Canon.isTopologicallyOrientationPreserving_iff_forall_at.1 hΨ).2 q).not_neg_left
    hΨ.1.continuousAt ?_
  simpa using ((Canon.isTopologicallyOrientationPreserving_iff_forall_at.1 hpres).2 q).neg

end StraightCrossing

end Published3.Links.CodeDiagram
