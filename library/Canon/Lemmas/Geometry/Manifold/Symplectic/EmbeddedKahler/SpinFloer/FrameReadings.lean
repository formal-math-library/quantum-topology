/-
Frames of a submanifold with a spin structure, read in the frame of a strip along its edges.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Edges

/-!
# Frames read along the edges of a strip

A strip comes with a frame of the manifold that is real on the edges.  Frames of a submanifold along
an edge are read in it by invertible real matrices, which have limits at the ends.

## Main definitions

* `SpinFloer.realMatrix`: the matrix of a map on the real vectors.
* `SpinFloer.frameRead`: the frames of a submanifold in the frame of a strip.

## Main results

* `SpinFloer.SpinSubmanifold.exists_frames`
* `SpinFloer.exists_frameRead_end`
-/

open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open Manifold (OrientedFrameBundle)
open unitInterval (sigmoid continuous_sigmoid)
open Supplements (linePath linePath_sigmoid)
open SeidelSmith (realMap)
open SeidelSmith.StripIndex (tendsto_map tendsto_of_endLimit)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SpinFloer

variable {d : ℕ} {F K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The real matrix of a map that keeps the real vectors. -/
def realMatrix (K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Matrix (Fin d) (Fin d) ℝ :=
  (toMatrixC K).map Complex.re

/-- The matrix depends continuously on the map. -/
theorem continuous_realMatrix : Continuous (realMatrix (d := d)) :=
  continuous_matrix fun i j => Complex.continuous_re.comp
    ((continuous_apply i).comp (ContinuousLinearMap.apply ℝ _ (Pi.single j 1)).continuous)

section

variable (hr : ∀ v ∈ realVectors d, K v ∈ realVectors d)
include hr

/-- The matrix on the real vectors. -/
theorem realMap_realMatrix {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    realMap (realMatrix K) v = K v := by
  have h1 (j : Fin d) : K (Pi.single j 1) ∈ realVectors d := hr _ fun k => by
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  have h2 : v = ∑ j, (v j).re • (Pi.single j 1 : Fin d → ℂ) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ h => by simp [h.symm]) (by simp)]
    exact Complex.ext (by simp) (by simp [hv k])
  funext i
  conv_rhs => rw [h2, map_sum, Finset.sum_apply]
  show ∑ j, ((K (Pi.single j 1) i).re : ℂ) * v j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply]
  exact Complex.ext (by simp [h1 j i, hv j, mul_comm]) (by simp [h1 j i, hv j])

/-- A complex frame that keeps the real vectors is the edge gauge after its real matrix. -/
theorem edgeMap_realMap (hF : F * K = K * Gauge.mulI d) (v : Fin d → ℂ) :
    Gauge.edgeMap F (realMap (realMatrix K) v) = K v := by
  have hre : Gauge.realPart d v ∈ realVectors d := fun k => by simp
  have him : Gauge.imagPart d v ∈ realVectors d := fun k => by simp
  have hv : v = Gauge.realPart d v + Complex.I • Gauge.imagPart d v :=
    funext fun k => Complex.ext (by simp) (by simp)
  have h1 : realMap (realMatrix K) v =
      K (Gauge.realPart d v) + Complex.I • K (Gauge.imagPart d v) := by
    conv_lhs => rw [hv, map_add, map_smul, realMap_realMatrix hr hre, realMap_realMatrix hr him]
  have h2 : Gauge.realPart d (realMap (realMatrix K) v) = K (Gauge.realPart d v) := by
    rw [h1]
    exact funext fun k => Complex.ext (by simp [hr _ him k]) (by simp [hr _ hre k])
  have h3 : Gauge.imagPart d (realMap (realMatrix K) v) = K (Gauge.imagPart d v) := by
    rw [h1]
    exact funext fun k => Complex.ext (by simp [hr _ hre k]) (by simp [hr _ him k])
  show Gauge.realPart d _ + F (Gauge.imagPart d _) = K v
  rw [h2, h3, show F (K (Gauge.imagPart d v)) = K (Complex.I • Gauge.imagPart d v) from
    DFunLike.congr_fun hF _, ← map_add, ← hv]

/-- The matrix of an injective map is invertible. -/
theorem det_realMatrix_ne_zero (hK : Injective K) : (realMatrix K).det ≠ 0 := fun h => by
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hv' : (fun k => (v k : ℂ)) ∈ realVectors d := fun k => Complex.ofReal_im _
  have h1 : K (fun k => (v k : ℂ)) = 0 := by
    rw [← realMap_realMatrix hr hv']
    funext i
    have := congrFun h0 i
    show ∑ j, (realMatrix K i j : ℂ) * (v j : ℂ) = 0
    exact_mod_cast this
  exact hv (funext fun k =>
    Complex.ofReal_injective (congrFun (hK (h1.trans (map_zero K).symm)) k))

end

namespace SpinSubmanifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T : Set M}
  (A : SpinSubmanifold d T)

/-- Frames along a curve in a submanifold that has limits at both ends. -/
theorem exists_frames {m : ℝ → M} (hm : Continuous m) (hmT : ∀ t, m t ∈ T) {f g : A.Frame}
    (hf : Tendsto m atBot (𝓝 (A.incl f.1.1))) (hg : Tendsto m atTop (𝓝 (A.incl g.1.1))) :
    ∃ l : C(unitInterval, A.Frame), l 0 = f ∧ (l 1).1.1 = g.1.1 ∧
      ∀ t, A.incl (l (sigmoid t)).1.1 = m t := by
  choose c hc using fun t => A.range_eq.symm ▸ hmT t
  obtain rfl : A.incl ∘ c = m := funext hc
  have he := A.isSmoothEmbedding.isEmbedding
  have h1 := he.continuous_iff.2 hm
  have h2 := he.tendsto_nhds_iff.2 hf
  have h3 := he.tendsto_nhds_iff.2 hg
  obtain ⟨l, h0, hl⟩ := OrientedFrameBundle.exists_lift A.orientation (linePath h1 h2 h3) f
    (Path.source _).symm
  exact ⟨l, h0, (hl 1).trans (Path.target _), fun t => congrArg A.incl
    ((hl _).trans (linePath_sigmoid h1 h2 h3 t))⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The complex linear extension of a frame read in a chart depends continuously on the frame. -/
theorem continuousOn_chartDeriv_complexFrame [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] (z : M) :
    ContinuousOn (fun f : A.Frame =>
        chartDeriv (d := d) z (A.incl f.1.1) * (A.complexFrame f).restrictScalars ℝ)
      {f | A.incl f.1.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source} := by
  refine continuousOn_clm_apply.2 fun v => ?_
  have hc {q : M} (hq : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (c : ℂ) (w : Fin d → ℂ) :
      chartDeriv z q (c • w) = c • chartDeriv z q w := by
    have e (w : Fin d → ℂ) : c • w = c.re • w + c.im • (Complex.I • w) := by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
      rfl
    rw [e, e, map_add, map_smul, map_smul, chartDeriv_smul_I hq]
  have hi (i) : Continuous fun f : A.Frame =>
      tangentMap (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl (f.1.2 i) :=
    (A.isSmoothEmbedding.contMDiff.continuous_tangentMap (by simp)).comp
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have hs (f : A.Frame) (i) : tangentMap (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl (f.1.2 i) =
      ⟨A.incl f.1.1, A.deriv f.1.1 (f.vec i)⟩ := by
    rw [← OrientedFrameBundle.totalSpaceMk_vec f i]
    rfl
  have key : ContinuousOn (fun f : A.Frame => ∑ k : Fin d, v k •
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
        (tangentMap (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl (f.1.2 (Fin.cast (by simp) k)))).2)
      {f | A.incl f.1.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source} := by
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.fun_const_smul ?_ (v k)
    refine continuous_snd.comp_continuousOn ((trivializationAt (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).continuousOn.comp (hi _).continuousOn fun f hf => ?_)
    rw [Bundle.Trivialization.mem_source, hs]
    rwa [extChartAt_source] at hf
  refine key.congr fun f hf => ?_
  show chartDeriv z (A.incl f.1.1) (A.complexFrame f v) = _
  rw [complexFrame, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => (hc hf (v k) _).trans (congrArg (v k • ·) ?_)
  rw [hs, trivializationAt_snd_eq hf]
  rfl

end SpinSubmanifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T : Set M} (A : SpinSubmanifold d T)

variable {T₀ T₁ : Set M} {x y z : M} {φ : WhitneyClass T₀ T₁ x y} {r : StripRep d M}

/-- The frames `l` of a submanifold read in the frame of a strip, along the line `s = c`. -/
def frameRead (r : StripRep d M) (c : ℝ) (l : unitInterval → A.Frame) (t : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  r.coframe (c, t) * (A.complexFrame (l (sigmoid t))).restrictScalars ℝ

variable {A} {c : ℝ} {l : C(unitInterval, A.Frame)} (hr : r.IsOver φ) (hc : c ∈ Icc (0 : ℝ) 1)
  (hl : ∀ t, A.incl (l (sigmoid t)).1.1 = r.map (c, t))
include hr hc

/-- The frame of the strip carries the readings to the frames. -/
theorem frame_frameRead (l : unitInterval → A.Frame) (t : ℝ) (v : Fin d → ℂ) :
    r.frame (c, t) (frameRead A r c l t v) = A.complexFrame (l (sigmoid t)) v :=
  DFunLike.congr_fun (hr.2.1 (c, t) ⟨hc, mem_univ _⟩).1 _

/-- The readings are complex frames. -/
theorem frameStructure_mul_frameRead (l : unitInterval → A.Frame) (t : ℝ) :
    frameStructure r (c, t) * frameRead A r c l t = frameRead A r c l t * Gauge.mulI d := by
  ext v : 1
  show r.coframe (c, t) (Complex.I • r.frame (c, t) (frameRead A r c l t v)) =
    r.coframe (c, t) (A.complexFrame (l (sigmoid t)) (Complex.I • v))
  rw [frame_frameRead hr hc]
  exact congrArg _ (map_smul (A.complexFrame _) _ v).symm

include hl

/-- The readings keep the real vectors. -/
theorem frameRead_mem (hT : ∀ t, r.frame (c, t) '' realVectors d = tangentVectors T (r.map (c, t)))
    (t : ℝ) {v : Fin d → ℂ} (hv : v ∈ realVectors d) : frameRead A r c l t v ∈ realVectors d := by
  obtain ⟨u, hu, h⟩ : A.complexFrame (l (sigmoid t)) v ∈ r.frame (c, t) '' realVectors d := by
    rw [hT, ← hl, ← A.image_complexFrame]
    exact mem_image_of_mem _ hv
  show r.coframe (c, t) (A.complexFrame (l (sigmoid t)) v) ∈ _
  rw [← h]
  exact (DFunLike.congr_fun (hr.2.1 (c, t) ⟨hc, mem_univ _⟩).2 u).symm ▸ hu

/-- The readings in a chart. -/
theorem frameRead_eq {t : ℝ} (hz : r.map (c, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    frameRead A r c l t = Ring.inverse (r.frameInChart z (c, t)) *
      (chartDeriv z (A.incl (l (sigmoid t)).1.1) *
        (A.complexFrame (l (sigmoid t))).restrictScalars ℝ) := by
  have hp : (c, t) ∈ HeegaardFloer.strip := ⟨hc, mem_univ _⟩
  have h : chartDeriv (d := d) z (r.map (c, t)) = r.frameInChart z (c, t) * r.coframe (c, t) :=
    ContinuousLinearMap.ext fun v =>
      congrArg (chartDeriv z (r.map (c, t))) (DFunLike.congr_fun (hr.2.1 _ hp).1 v).symm
  rw [hl, h, mul_assoc, ← mul_assoc,
    Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 _ hp) hz), one_mul]
  rfl

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

/-- The readings are continuous. -/
theorem continuous_frameRead : Continuous (frameRead A r c l) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  set z := r.map (c, t)
  have hp : (c, t) ∈ HeegaardFloer.strip := ⟨hc, mem_univ _⟩
  have hz : r.map (c, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source _
  obtain ⟨h1, h2⟩ := contDiffWithinAt_frameInChart hr hp hz
  have hs : Tendsto (fun u : ℝ => (c, u)) (𝓝 t) (𝓝[HeegaardFloer.strip] (c, t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_right c).tendsto t, .of_forall fun u =>
      ⟨hc, mem_univ _⟩⟩
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 _ hp) hz
  have h3 : ContinuousAt (fun u => Ring.inverse (r.frameInChart z (c, u))) t := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ (h1.continuousWithinAt.tendsto.comp hs)
    exact hu ▸ u.contDiffAt_ringInverse (n := 0) |>.continuousAt
  have h4 : ContinuousAt (fun u => chartDeriv (d := d) z (A.incl (l (sigmoid u)).1.1) *
      (A.complexFrame (l (sigmoid u))).restrictScalars ℝ) t :=
    ((A.continuousOn_chartDeriv_complexFrame z).continuousAt
      (((isOpen_extChartAt_source z).preimage (A.isSmoothEmbedding.contMDiff.continuous.comp
        (continuous_fst.comp continuous_subtype_val))).mem_nhds
          (show A.incl (l (sigmoid t)).1.1 ∈ _ from (hl t).symm ▸ hz))).comp
          (f := fun u => l (sigmoid u)) (l.continuous.comp continuous_sigmoid).continuousAt
  exact (h3.mul h4).congr ((hs.eventually h2).mono fun u hu => (frameRead_eq hr hc hl hu).symm)

/-- **The readings at an end.** -/
theorem exists_frameRead_end
    (hT : ∀ t, r.frame (c, t) '' realVectors d = tangentVectors T (r.map (c, t)))
    {σ : ℤˣ} (he : r.HasEnd z σ) {s : unitInterval}
    (hs : Tendsto (fun t : ℝ => sigmoid (((σ : ℤ) : ℝ) * t)) atTop (𝓝 s))
    (hsz : A.incl (l s).1.1 = z) (hb : Bijective (A.complexFrame (l s))) :
    ∃ (N : Matrix (Fin d) (Fin d) ℝ) (E : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), N.det ≠ 0 ∧
      Tendsto (fun t => realMatrix (frameRead A r c l (((σ : ℤ) : ℝ) * t))) atTop (𝓝 N) ∧
      EndLimit (fun p => r.frameInChart z (c, p.2) * Gauge.edgeMap (frameStructure r (c, p.2)))
        (fun _ => E) σ ∧ ∀ v, E (realMap N v) = A.complexFrame (l s) v := by
  obtain ⟨R, m, hR, hu, hmap, hm, -⟩ := exists_rep_end hr he
  have hmu := hu c hc
  set C := (A.complexFrame (l s)).restrictScalars ℝ with hC
  set L := Ring.inverse (m c) * C with hL
  have hK : Tendsto (fun t => frameRead A r c l (((σ : ℤ) : ℝ) * t)) atTop (𝓝 L) := by
    obtain ⟨u, hu⟩ := hmu
    have h1 : Tendsto (fun t => Ring.inverse (r.frameInChart z (c, ((σ : ℤ) : ℝ) * t))) atTop
        (𝓝 (Ring.inverse (m c))) :=
      (hu ▸ u.contDiffAt_ringInverse (n := 0) |>.continuousAt).tendsto.comp
        (tendsto_of_endLimit hm hc)
    have h2 := ((A.continuousOn_chartDeriv_complexFrame z).continuousAt
      (((isOpen_extChartAt_source z).preimage (A.isSmoothEmbedding.contMDiff.continuous.comp
        (continuous_fst.comp continuous_subtype_val))).mem_nhds
          (show A.incl (l s).1.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source from
            hsz.symm ▸ mem_extChartAt_source z))).tendsto.comp ((l.continuous.tendsto s).comp hs)
    rw [hsz, chartDeriv_self, one_mul] at h2
    exact (h1.mul h2).congr' ((tendsto_map hc hmap ⟨R, hR⟩).2.mono fun t ht =>
      (frameRead_eq hr hc hl ht).symm)
  have hreal : ∀ v ∈ realVectors d, L v ∈ realVectors d := fun v hv k => by
    have h := ((Complex.continuous_im.comp ((continuous_apply k).comp
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).continuous)).tendsto L).comp hK
    exact tendsto_nhds_unique h
      (tendsto_const_nhds.congr fun t => (frameRead_mem hr hc hl hT _ hv k).symm)
  have hCI : Gauge.mulI d * C = C * Gauge.mulI d :=
    ContinuousLinearMap.ext fun v => (map_smul (A.complexFrame (l s)) Complex.I v).symm
  have hmL : m c * L = C := by rw [hL, ← mul_assoc, Ring.mul_inverse_cancel _ hmu, one_mul]
  refine ⟨realMatrix L, m c * Gauge.edgeMap (Ring.inverse (m c) * Gauge.mulI d * m c),
    det_realMatrix_ne_zero hreal ?_, (continuous_realMatrix.tendsto L).comp hK, ?_, fun v => ?_⟩
  · exact (ContinuousLinearMap.isUnit_iff_bijective.1
      (hmu.ringInverse.mul (ContinuousLinearMap.isUnit_iff_bijective.2 hb))).1
  · have hE : ContDiff ℝ ∞ (Gauge.edgeMap (d := d)) :=
      contDiff_const.add (contDiff_id.clm_comp contDiff_const)
    exact (hm.atEdge hc).mul ((((((hm.inverse hu).mul (EndLimit.const (Gauge.mulI d) σ)).mul
      hm).congr (T₀ := R) fun p hp hT => frameStructure_eq hr hp (hR p hp hT)).comp_contDiff
        hE).atEdge hc)
  · refine (congrArg (m c) (edgeMap_realMap hreal ?_ v)).trans (DFunLike.congr_fun hmL v)
    rw [mul_assoc, hmL, mul_assoc, hCI, ← mul_assoc]

end SpinFloer
