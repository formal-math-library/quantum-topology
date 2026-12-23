/-
Fields of linear maps between the frames of two strips.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# Fields of linear maps between frames

The operators of the strip are written in frames along the strip.  A natural linear map between the
tangent spaces along two strips, such as the projection of a product to its second factor, becomes
a field of linear maps between the frames.  Since frames converge at the ends with all derivatives,
so do such fields, and their derivatives are bounded.

## Main definitions and results

* `SeidelSmith.contDiffOn_coframe`: smooth fields have smooth coordinates in a frame.
* `SeidelSmith.coframe_mem_realVectors`: tangent vectors of the edges have real coordinates.
* `SeidelSmith.frameProj`, `SeidelSmith.frameIncl`: the projection of a product to its second
  factor and the inclusion of the vectors of that factor, in frames.
* `SeidelSmith.hasBoundedDeriv_frameProj`: both have bounded derivatives.
-/

open Set Filter Metric HeegaardFloer FarFloer.Signs
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- The vectors of a smooth field along a strip have smooth coordinates in a frame. -/
theorem contDiffOn_coframe {N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin N → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {r : StripRep N X} (hr : r.IsOver φ) {V : ℝ × ℝ → Fin N → ℂ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin N → ℂ).tangent ∞
      (fun q => (⟨r.map q, V q⟩ : TangentBundle 𝓘(ℝ, Fin N → ℂ) X)) HeegaardFloer.strip) :
    ContDiffOn ℝ ∞ (fun q => r.coframe q (V q)) HeegaardFloer.strip := by
  intro p hp
  set z := r.map p with hz
  have hzs : r.map p ∈ (extChartAt 𝓘(ℝ, Fin N → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨h, hev⟩ := contDiffWithinAt_frameInChart hr hp hzs
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hzs
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q))
      HeegaardFloer.strip p :=
    (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
      |>.comp_contDiffWithinAt p h
  have h2 := ((trivializationAt (Fin N → ℂ) (TangentSpace 𝓘(ℝ, Fin N → ℂ))
      z).contMDiffWithinAt_iff (IM := 𝓘(ℝ, ℝ × ℝ)) (IB := 𝓘(ℝ, Fin N → ℂ)) (by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        rwa [extChartAt_source] at hzs)).1 (hV p hp)
  have h3 : ContDiffWithinAt ℝ ∞ (fun q => (trivializationAt (Fin N → ℂ)
        (TangentSpace 𝓘(ℝ, Fin N → ℂ)) z
        (⟨r.map q, V q⟩ : TangentBundle 𝓘(ℝ, Fin N → ℂ) X)).2) HeegaardFloer.strip p :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 h2.2
  have key : ∀ q ∈ HeegaardFloer.strip, r.map q ∈ (extChartAt 𝓘(ℝ, Fin N → ℂ) z).source →
      r.coframe q (V q) = Ring.inverse (r.frameInChart z q) (trivializationAt (Fin N → ℂ)
        (TangentSpace 𝓘(ℝ, Fin N → ℂ)) z
        (⟨r.map q, V q⟩ : TangentBundle 𝓘(ℝ, Fin N → ℂ) X)).2 := fun q hq hqz => by
    have h4 : r.frameInChart z q (r.coframe q (V q)) = (trivializationAt (Fin N → ℂ)
        (TangentSpace 𝓘(ℝ, Fin N → ℂ)) z
        (⟨r.map q, V q⟩ : TangentBundle 𝓘(ℝ, Fin N → ℂ) X)).2 := by
      rw [trivializationAt_snd_eq hqz]
      exact congrArg _ (DFunLike.congr_fun (hr.2.1 q hq).1 (V q))
    rw [← h4]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _
      (frameInChart_inverse (hr.2.1 q hq) hqz)) _).symm
  refine (hi.clm_apply h3).congr_of_eventuallyEq ?_ (key p hp hzs)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact key q hqs hq

/-- Along an edge the frame reads the tangent vectors of the boundary condition as real vectors. -/
theorem coframe_mem_realVectors {N : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin N → ℂ) X] {r : StripRep N X} {q : ℝ × ℝ} {T : Set X}
    (h : (r.coframe q).comp (r.frame q) = ContinuousLinearMap.id ℝ _)
    (hT : r.frame q '' realVectors N = tangentVectors T (r.map q)) {v : Fin N → ℂ}
    (hv : v ∈ tangentVectors T (r.map q)) : r.coframe q v ∈ realVectors N := by
  rw [← hT] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact (DFunLike.congr_fun h w).symm ▸ hw

/-- Along an edge the strip runs in the boundary condition. -/
theorem map_mem_of_image_realVectors {N : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin N → ℂ) X] {r : StripRep N X} {q : ℝ × ℝ} {T : Set X}
    (hT : r.frame q '' realVectors N = tangentVectors T (r.map q)) : r.map q ∈ T := by
  obtain ⟨c, -, hc, h0, -⟩ := hT ▸ mem_image_of_mem (r.frame q) (show 0 ∈ realVectors N from
    fun _ => rfl)
  exact h0 ▸ hc ⟨0, rfl⟩

/-- A field of linear maps between the frames of two strips that is constant in charts has bounded
derivatives. -/
theorem hasBoundedDeriv_of_charts {N N' : ℕ} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin N → ℂ) X] [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ X] [TopologicalSpace X']
    [ChartedSpace (Fin N' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin N' → ℂ) ∞ X'] {Tα Tβ : Set X}
    {Tα' Tβ' : Set X'} {x y : X} {x' y' : X'} {φ : WhitneyClass Tα Tβ x y}
    {φ' : WhitneyClass Tα' Tβ' x' y'} {r : StripRep N X} {r' : StripRep N' X'} (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {T : ℝ × ℝ → (Fin N' → ℂ) →L[ℝ] (Fin N → ℂ)}
    {C : (Fin N' → ℂ) →L[ℝ] (Fin N → ℂ)} {P : X → X' → Prop}
    (hP : ∀ q ∈ HeegaardFloer.strip, P (r.map q) (r'.map q)) (hx : P x x') (hy : P y y')
    (h : ∀ z z', P z z' → ∀ q ∈ HeegaardFloer.strip,
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin N → ℂ) z).source →
      r'.map q ∈ (extChartAt 𝓘(ℝ, Fin N' → ℂ) z').source →
      (r.frameInChart z q).comp (T q) = C.comp (r'.frameInChart z' q)) :
    HasBoundedDeriv T HeegaardFloer.strip := by
  have key : ∀ z z', P z z' → ∀ q ∈ HeegaardFloer.strip,
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin N → ℂ) z).source →
      r'.map q ∈ (extChartAt 𝓘(ℝ, Fin N' → ℂ) z').source →
      T q = (Ring.inverse (r.frameInChart z q)).comp (C.comp (r'.frameInChart z' q)) :=
    fun z z' hz q hq h1 h2 => by
      rw [← h z z' hz q hq h1 h2]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _
        (frameInChart_inverse (hr.2.1 q hq) h1)) (T q v)).symm
  have hend : ∀ z z' (σ : ℤˣ), P z z' → r.HasEnd z σ → r'.HasEnd z' σ → ∃ l, EndLimit T l σ := by
    intro z z' σ hz he he'
    obtain ⟨R, l, hR, hl, -, hf, -⟩ := exists_rep_end hr he
    obtain ⟨R', l', hR', -, -, hf', -⟩ := exists_rep_end hr' he'
    have h1 := ((hf.inverse hl).prodMk hf').comp_contDiff
      (Φ := fun q : ((Fin N → ℂ) →L[ℝ] (Fin N → ℂ)) × ((Fin N' → ℂ) →L[ℝ] (Fin N' → ℂ)) =>
        q.1.comp (C.comp q.2)) (contDiff_fst.clm_comp (contDiff_const.clm_comp contDiff_snd))
    exact ⟨_, h1.congr (T₀ := max R R') fun q hq ht => key z z' hz q hq
      (hR q hq ((le_max_left _ _).trans ht)) (hR' q hq ((le_max_right _ _).trans ht))⟩
  obtain ⟨l, hl⟩ := hend y y' 1 hy hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2
  obtain ⟨m, hm⟩ := hend x x' (-1) hx hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1
  refine hasBoundedDeriv_of_endLimits (fun p hp => ?_) hl hm
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin N → ℂ)) (r.map p)
  have hz' := mem_extChartAt_source (I := 𝓘(ℝ, Fin N' → ℂ)) (r'.map p)
  obtain ⟨h1, hev⟩ := contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨h2, hev'⟩ := contDiffWithinAt_frameInChart hr' hp hz'
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q))
      HeegaardFloer.strip p :=
    (hu ▸ contDiffAt_ringInverse ℝ u :
      ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart (r.map p) p)).comp_contDiffWithinAt p h1
  refine (hi.clm_comp (contDiffWithinAt_const.clm_comp h2)).congr_of_eventuallyEq ?_
    (key _ _ (hP p hp) p hp hz hz')
  filter_upwards [hev, hev', self_mem_nhdsWithin] with q hq hq' hqs
  exact key _ _ (hP p hp) q hqs hq hq'

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {Tα Tβ : Set (M × B)} {x y : M × B}
  {φ : WhitneyClass Tα Tβ x y} {Tα' Tβ' : Set B} {x' y' : B} {φ' : WhitneyClass Tα' Tβ' x' y'}
  {r : StripRep (d + n) (M × B)} {r' : StripRep n B}

/-- The projection to the second factor, in frames. -/
def frameProj (r : StripRep (d + n) (M × B)) (r' : StripRep n B) (q : ℝ × ℝ) :
    (Fin (d + n) → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (r'.coframe q).comp ((joinSplitting d n).snd.comp (r.frame q))

/-- The inclusion of the vectors of the second factor, in frames. -/
def frameIncl (r : StripRep (d + n) (M × B)) (r' : StripRep n B) (q : ℝ × ℝ) :
    (Fin n → ℂ) →L[ℝ] (Fin (d + n) → ℂ) :=
  (r.coframe q).comp (((joinEquiv d n : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
    (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin n → ℂ))).comp (r'.frame q))

/-- The derivative of a chart of the product, on joined tuples. -/
theorem chartDeriv_join {z q : M × B} (hq : q ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) z).source) :
    chartDeriv (d := d + n) z q =
      blockMap (joinSplitting d n) (chartDeriv (d := d) z.1 q.1) (chartDeriv (d := n) z.2 q.2) := by
  obtain ⟨h1, h2⟩ := mem_extChartAt_source_join.1 hq
  exact (hasMFDerivAt_extChartAt_join (x := z) (q := q)
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at h1)).hasMFDerivAt
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at h2)).hasMFDerivAt).mfderiv

/-- **Both fields have bounded derivatives.** -/
theorem hasBoundedDeriv_frameProj (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hm : ∀ q ∈ HeegaardFloer.strip, r'.map q = (r.map q).2) (hx : x' = x.2) (hy : y' = y.2) :
    HasBoundedDeriv (frameProj r r') HeegaardFloer.strip ∧
      HasBoundedDeriv (frameIncl r r') HeegaardFloer.strip := by
  constructor
  · refine hasBoundedDeriv_of_charts hr' hr (C := (joinSplitting d n).snd)
      (P := fun (b : B) (z : M × B) => b = z.2) hm hx hy fun b z hb q hq h1 h2 => ?_
    subst hb
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := congrArg (chartDeriv (d := n) z.2 (r'.map q))
      (DFunLike.congr_fun (hr'.2.1 q hq).1 ((joinSplitting d n).snd (r.frame q v)))
    refine e1.trans (Eq.trans ?_ (congrArg (fun A : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
      (joinSplitting d n).snd (A (r.frame q v))) (chartDeriv_join h2).symm))
    rw [hm q hq]
    exact (snd_blockMap _ _ _ _).symm
  · refine hasBoundedDeriv_of_charts hr hr' (C := (joinEquiv d n :
        (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] Fin (d + n) → ℂ).comp
      (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (Fin n → ℂ)))
      (P := fun (z : M × B) (b : B) => b = z.2) hm hx hy fun z b hb q hq h1 h2 => ?_
    subst hb
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := congrArg (chartDeriv (d := d + n) z (r.map q))
      (DFunLike.congr_fun (hr.2.1 q hq).1 (joinEquiv d n (0, r'.frame q v)))
    refine e1.trans ((congrArg (fun A : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
      A (joinEquiv d n (0, r'.frame q v))) (chartDeriv_join h1)).trans ?_)
    refine (blockMap_join _ _ _).trans ?_
    rw [← hm q hq, map_zero]
    rfl

end SeidelSmith
