/-
Temporal frames of a connection on the product of the line with a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Slices
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Variations
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy

/-!
# Temporal frames

Let `C` be a connection on a bundle `Q` over the product of the line with a bifold, and `P` a
bundle over the bifold.  A temporal frame is an isomorphism to `Q` from the pull-back of `P` in
whose frames `C` has no time component.  In such frames `C` is a path of connections on `P`.

## Main definitions

* `GaugeAnalysis.WebTemporalGauge.IsTemporalFrame`: temporal frames.
* `GaugeAnalysis.WebTemporalGauge.gaugeForm`, `GaugeAnalysis.WebTemporalGauge.gaugePath`: the connection
  in a temporal frame, and its path.

## Main results

* `GaugeAnalysis.WebTemporalGauge.IsTemporalFrame.gaugeForm_eq`: the connection is that of its path.
* `GaugeAnalysis.WebTemporalGauge.IsTemporalFrame.isConnection_gaugePath`: its values.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {Q : BifoldBundle (atlas A)}
  {C : FrameOneForm (atlas A)} {K : FrameZeroForm (atlas A)}

/-- The far times of an end. -/
def farTimes : Bool → Set ℝ
  | false => Iic (-1)
  | true => Ici 2

/-- They lie in the window of the end. -/
theorem farTimes_subset : ∀ e : Bool, farTimes e ⊆ window (some e)
  | false => fun t (ht : t ≤ -1) => show t < 0 by linarith
  | true => fun t (ht : 2 ≤ t) => show 1 < t by linarith

/-- The rotations `K` are a frame of the bundle `Q` over the pull-back of `P`, parallel along time
for the connection `C`. -/
structure IsTemporalFrame (P : BifoldBundle A) (Q : BifoldBundle (atlas A))
    (C : FrameOneForm (atlas A)) (K : FrameZeroForm (atlas A)) : Prop where
  /-- An isomorphism of bundles. -/
  isBundleIso : (bundle P).IsBundleIso Q K
  /-- Parallel along time. -/
  pderiv_time : ∀ q, ∀ z ∈ (atlas A).domain q, pderiv 0 (K q) z = -(C q z 0 * K q z)

/-- The connection `C` in the frame `K`. -/
def gaugeForm (K : FrameZeroForm (atlas A)) (C : FrameOneForm (atlas A)) :
    FrameOneForm (atlas A) :=
  Marking.carriedForm (fun q z => star (K q z)) C

/-- The components of the connection in the frame. -/
theorem gaugeForm_apply {q : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain q)
    (μ : Fin 4) : gaugeForm K C q z μ =
      (star (K q z) * C q z μ - pderiv μ (fun y => star (K q y)) z) * K q z := by
  rw [gaugeForm, Marking.carriedForm, if_pos hz, star_star]

/-- The space part of the connection `C` in the frame `K`, as a path. -/
def gaugePath (K : FrameZeroForm (atlas A)) (C : FrameOneForm (atlas A)) (t : ℝ) :
    FrameOneForm A :=
  (timePath (gaugeForm K C) t).2

/-- A connection on a pulled-back bundle is over a window the one over all times. -/
theorem connection_window (hC : (bundle P).IsConnection C) {q : (atlas A).Index} {z : Coord 4}
    (hz : z ∈ (atlas A).domain q) : C q z = C (none, q.2) z := by
  obtain ⟨o, i⟩ := q
  funext μ
  have hl := isLift_window (A := A) o i
  refine BifoldConnection.eqOn_domain (A := atlas A) (i := (o, i)) (hC.1 (o, i) μ).continuousOn
    ((hC.1 (none, i) μ).continuousOn.comp continuousOn_id hl.2.2.1) (fun r hr => ?_) hz
  have h := hC.2.2.2 _ _ _ _ hl r hr.1 hr.2 μ
  have hev : (fun t => (bundle P).transition (o, i) (none, i) t (id t)) =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [((atlas A).isOpen_domain (o, i)).mem_nhds hr.1,
      (GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds hr.2] with y hy hy'
    exact transition_window ⟨hy, hy'⟩
  rw [jacobian_id_four, pderiv, hev.fderiv_eq, id_eq, transition_window hr] at h
  simpa [Matrix.one_apply, ite_smul, zero_smul_end] using h.symm

/-- At each time the space part of a connection on a pulled-back bundle is a connection. -/
theorem isConnection_timePath (hC : (bundle P).IsConnection C) (t : ℝ) :
    P.IsConnection (timePath C t).2 := by
  have hj : ContDiff ℝ ∞ fun x : Coord 3 => joinTime t x :=
    contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i μ => (hC.1 _ μ.succ).comp hj.contDiffOn fun x hx => ⟨trivial, by simpa using hx⟩,
    fun i x hx => funext fun μ => ?_, fun i x μ => hC.2.2.1 _ _ _,
    fun i j V φ hl x hx hf μ => ?_⟩
  · exact congrFun (hC.2.1 _ _ fun h => hx (by simpa using h.2)) μ.succ
  · have hd : DifferentiableAt ℝ φ x :=
      (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hx)).differentiableAt (by simp)
    have hP : DifferentiableAt ℝ (fun y => P.transition i j y (φ y)) x := by
      obtain ⟨F, hF, hFe⟩ := P.exists_extension _ _ _ _ hl
      refine ((hF.contDiffAt (hl.1.mem_nhds hx)).differentiableAt
        (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hl.1.mem_nhds hx, (GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds hf] with y hy hy'
        using (hFe y hy hy').symm
    have h := hC.2.2.2 _ _ _ _ (isLift_joinTime hl) (joinTime t x) (by simpa using hx)
      (isFree_map.2 (by simpa using hf)) μ.succ
    have e : pderiv μ.succ (fun z : Coord 4 => (bundle P).transition (none, i) (none, j) z
        (joinTime (z 0) (φ (spaceProj z)))) (joinTime t x) =
          pderiv μ (fun y => P.transition i j y (φ y)) x := by
      rw [show (fun z : Coord 4 => (bundle P).transition (none, i) (none, j) z
          (joinTime (z 0) (φ (spaceProj z)))) =
            fun z => P.transition i j (spaceProj z) (φ (spaceProj z)) from
          funext fun z => congrArg (P.transition i j (spaceProj z)) (spaceProj_joinTime _ _),
        (pderiv_spaceProj (F := fun y => P.transition i j y (φ y)) (z := joinTime t x)
          ((spaceProj_joinTime t x).symm ▸ hP)).2 μ, spaceProj_joinTime]
    simp only [e, jacobian_joinTime (φ := φ) (z := joinTime t x)
      ((spaceProj_joinTime t x).symm ▸ hd), Fin.sum_univ_succ (n := 3)] at h
    simpa [timePath, blockOne, bundle, zero_smul_end] using h

namespace IsTemporalFrame

variable (hK : IsTemporalFrame P Q C K)
include hK

/-- In a temporal frame the connection is one on the pulled-back bundle. -/
theorem isConnection_gaugeForm (hC : Q.IsConnection C) :
    (bundle P).IsConnection (gaugeForm K C) :=
  Marking.isConnection_carriedForm (isBundleIso_star hK.isBundleIso) hC

/-- In a temporal frame the connection has no time component. -/
theorem gaugeForm_zero (hC : Q.IsConnection C) (q : (atlas A).Index) (z : Coord 4) :
    gaugeForm K C q z 0 = 0 := by
  by_cases hz : z ∈ (atlas A).domain q
  · rw [gaugeForm_apply hz, Marking.pderiv_star, hK.pderiv_time q z hz,
      star_neg_end, star_mul, hC.2.2.1, mul_neg_end, neg_neg, sub_self, zero_mul]
  · exact congrFun ((hK.isConnection_gaugeForm hC).2.1 q z hz) 0

/-- The space components of the connection in a temporal frame. -/
theorem gaugeForm_succ (hC : Q.IsConnection C) {q : (atlas A).Index} {z : Coord 4}
    (hz : z ∈ (atlas A).domain q) (k : Fin 3) :
    gaugeForm K C q z k.succ = gaugePath K C (z 0) q.2 (spaceProj z) k := by
  rw [connection_window (hK.isConnection_gaugeForm hC) hz]
  change _ = gaugeForm K C (none, q.2) (joinTime (z 0) (spaceProj z)) k.succ
  rw [joinTime_spaceProj]

/-- The path of a connection in a temporal frame is smooth. -/
theorem contDiffOn_gaugePath (hC : Q.IsConnection C) (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => gaugePath K C p.1 i p.2 μ) (univ ×ˢ A.domain i) :=
  contDiffOn_joined ((hK.isConnection_gaugeForm hC).1 (none, i) μ.succ)

/-- The path of a connection in a temporal frame consists of connections. -/
theorem isConnection_gaugePath (hC : Q.IsConnection C) (t : ℝ) :
    P.IsConnection (gaugePath K C t) :=
  isConnection_timePath (hK.isConnection_gaugeForm hC) t

end IsTemporalFrame

end GaugeAnalysis.WebTemporalGauge

end
