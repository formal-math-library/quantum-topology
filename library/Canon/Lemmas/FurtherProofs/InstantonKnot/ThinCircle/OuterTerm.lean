/-
The perturbation of the slices on a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.SmallerSupport
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Shrink
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Support

/-!
# The perturbation on the side of the cylinder

A cylinder is joined to a closed four-manifold along a circle at the time zero.  If the perturbation
of the slices acts off a tube about this circle, then it is also one of the equation on the sum.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.exists_isConnection_outer`: connections.
* `FurtherProofs.InstantonKnot.CircleSum.exists_outerTerm`: the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : SliceDatum (𝓡 3)} {V : Set N.Slice}

/-- The averages at a point of the cylinder only depend on the slice through it, off the tube. -/
private theorem majorant_perturbation_congr (hV : DependsOn N.term.majorant.toFun V)
    {f g : ℝ × N.Slice → ℝ≥0∞} {q : ℝ × N.Slice} (h : ∀ y ∈ V, f (q.1, y) = g (q.1, y)) :
    N.perturbation.majorant.toFun f q = N.perturbation.majorant.toFun g q :=
  congrArg (_ * ·) (indicator_eq_indicator Iff.rfl (congrFun (hV h) q.2))

/-- The open solid tori of a tube lie in the closed ones. -/
theorem IsTube.image_subset_interior {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {τ : Circle × ℂ → Y} (h : IsTube τ) (b : ℝ) :
    τ '' {p | ‖p.2‖ < b} ⊆ interior (τ '' {p | ‖p.2‖ ≤ b}) :=
  interior_maximal (image_mono fun p (hp : ‖p.2‖ < b) => hp.le) (h.isOpen_image b)

namespace CircleSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {L : Type*} [TopologicalSpace L] {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ}
  (S : CircleSum N.Slice L M u ℓ)

/-- The part of the cylinder which does not lie over the open solid torus of radius `b`. -/
def offTube (b : ℝ) : Set (ℝ × N.Slice) := {q | q.2 ∉ S.tube '' {p | ‖p.2‖ < b}}

variable {S} in
theorem notMem_tubeBox_of_mem_offTube {b b' : ℝ} (hb : b' < b) {q : ℝ × N.Slice}
    (hq : q ∈ S.offTube b) : q ∉ tubeBox S.tube b' :=
  fun h => hq (h.2.imp fun _ hp => ⟨hp.1.trans_lt hb, hp.2⟩)

/-- One-forms on the sum, cut off and carried to the cylinder. -/
private theorem isConnection_smul_comp
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer) {δ : ℝ}
    {χ : ℝ × N.Slice → ℝ} {χ' : M → ℝ} (hχ : N.frame.cylinder.IsSharedCutoff T S.outer δ χ χ')
    {A : M → FormSpace} (hA : F.IsConnection A) :
    N.bundle.cylinder.IsConnection fun x => χ x • A (S.outer x) :=
  ⟨hχ.isSmooth_smul_comp hS.forms hA.1, fun x i => by
    show (χ x • A (S.outer x) i).re = 0
    rw [Quaternion.re_smul, hA.2, smul_zero]⟩

variable [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- A cut-off which vanishes near the core of the tube at the time zero. -/
private theorem exists_cutoff (hS : N.frame.cylinder.IsIdentification T S.outer) {b : ℝ}
    (hb : S.size 0 < b) : ∃ δ χ χ', N.frame.cylinder.IsSharedCutoff T S.outer δ χ χ' ∧
      ∀ q ∉ tubeBox S.tube b, χ =ᶠ[𝓝 q] 1 := by
  obtain ⟨η, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (S.isTube.isClosed_tubeBox (S.size 0))
      (S.isTube.tubeBox_subset_interior hb)
  have hη : tsupport η ⊆ tubeBox S.tube b := closure_minimal (fun q hq => by_contra fun h =>
    hq (h2 q h)) (S.isTube.isClosed_tubeBox b)
  obtain ⟨C, hC⟩ := (MetricBundle.isBoundedCutoff_of_hasCompactSupport N.frame.cylinder η.contMDiff
    ((S.isTube.isCompact_tubeBox b).of_isClosed_subset (isClosed_tsupport _) hη)).exists_bound
  let χ (q : ℝ × N.Slice) : ℝ := 1 - η q
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ χ := contMDiff_const.sub η.contMDiff
  have hχs : tsupport χ ⊆ S.outer.source := by
    rw [S.source_outer]
    refine fun q hq hq' => notMem_tsupport_iff_eventuallyEq.2 ?_ hq
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hq')] with z hz
    exact sub_eq_zero.2 hz.symm
  have hd (i) (q) : frameDeriv N.frame.cylinder.frame i χ q =
      -frameDeriv N.frame.cylinder.frame i η q := by
    have h4 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (η q) := (hasDerivAt_id _).const_sub 1
    rw [PropertyP.frameDeriv_comp_real (p := fun t => 1 - t) (t := η) h4.differentiableAt
      (η.contMDiff.mdifferentiableAt (by simp)), h4.deriv, neg_one_mul]
  obtain ⟨χ', h4⟩ := hS.exists_isSharedCutoff_of_isClosed (δ := √4 * |C|) hχ hχs
    (S.isClosed_image_outer (isClosed_tsupport _) hχs) (fun q => abs_le.2 ⟨by linarith [(h3 q).2],
      by linarith [(h3 q).1]⟩) (by positivity) fun q => by
    rw [mul_pow, Real.sq_sqrt zero_le_four, sq_abs]
    refine (Finset.sum_le_card_nsmul _ _ (C ^ 2) fun i _ => ?_).trans_eq (by simp)
    rw [hd, neg_sq]
    exact sq_le_sq.2 (((hC q).2 i).trans (le_abs_self C))
  refine ⟨_, χ, χ', h4, fun q hq => ?_⟩
  filter_upwards [(S.isTube.isClosed_tubeBox b).isOpen_compl.mem_nhds hq] with z hz
  exact (congrArg (1 - ·) (h2 z hz)).trans (sub_zero 1)

/-- **Connections on the sum** are connections on the cylinder off the core of the tube. -/
theorem exists_isConnection_outer
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer) {b : ℝ}
    (hb : S.size 0 < b) {A : M → FormSpace} (hA : F.IsConnection A) :
    ∃ B, N.bundle.cylinder.IsConnection B ∧ ∀ q ∉ tubeBox S.tube b, A (S.outer q) = B q := by
  obtain ⟨δ, χ, χ', hχ, hχ1⟩ := S.exists_cutoff hS.toIsIdentification hb
  refine ⟨_, S.isConnection_smul_comp hS hχ hA, fun q hq => ?_⟩
  rw [(hχ1 q hq).eq_of_nhds, Pi.one_apply, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **The perturbation of the slices** as one on the sum. -/
theorem exists_outerTerm
    (hS : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle S.outer) {b : ℝ}
    (hb : S.size 0 < b) (hN : DependsOn N.term.majorant.toFun (S.tube '' {p | ‖p.2‖ ≤ b})ᶜ) :
    ∃ Q : Perturbation F, Q.support = S.outer '' S.offTube b ∧
      (∀ π : M → ℝ, (∀ q ∈ S.offTube b, ∀ q' ∈ S.offTube b, q.1 = q'.1 →
        π (S.outer q) = π (S.outer q')) → Q.IsLocalOver π) ∧
      ∀ A B q, F.IsConnection A → N.bundle.cylinder.IsConnection B → q ∈ S.outer.source →
        (∀ q' ∈ S.offTube b, q'.1 = q.1 → A (S.outer q') = B q') →
          Q.toFun A (S.outer q) = liftForm (N.term.toFun (timeSlice B q.1) q.2) := by
  obtain ⟨b', hb', hb''⟩ := exists_between hb
  obtain ⟨δ, χ, χ', hχ, hχ1⟩ := S.exists_cutoff hS.toIsIdentification hb'
  have hχ1 (q) (hq : q ∈ S.offTube b) := hχ1 q (notMem_tubeBox_of_mem_offTube hb'' hq)
  have hO := S.isTube.image_subset_interior b
  have hV := hN.mono (compl_subset_compl.2 (hO.trans interior_subset))
  have hC : IsClosed (S.offTube b) :=
    (S.isTube.isOpen_image b).isClosed_compl.preimage continuous_snd
  have hCs : S.offTube b ⊆ S.outer.source := fun q hq =>
    S.source_outer.ge (notMem_tubeBox_of_mem_offTube hb hq)
  have h0 {A : ℝ × N.Slice → FormSpace} (q : ℝ × N.Slice) :
      N.perturbation.toFun A q = liftForm (N.term.toFun (timeSlice A q.1) q.2) := one_smul ℝ _
  have h1 (A) (hA : N.bundle.cylinder.IsConnection A) (q) (hq : q ∉ S.offTube b) :
      N.perturbation.toFun A q = 0 := by
    rw [h0, N.term.toFun_eq_zero_of_dependsOn hN
      (hA.isConnectionPath_timeSlice.isConnection q.1) (hO (not_not.1 hq))]
    exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
  obtain ⟨Q, hQ, hQJ, hQA⟩ := hχ.exists_perturbation hχ1 hS (Q := N.perturbation.withSupport h1)
    (fun f g hfg q hq => majorant_perturbation_congr hV fun y hy => hfg hy) hC subset_rfl
  refine ⟨Q, hQ, fun π hπ f g x hfg => ?_, fun A B q hA hB hq hAB => ?_⟩
  · rw [hQJ, hQJ]
    by_cases hx : x ∈ S.outer '' S.offTube b
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      obtain ⟨q, hq, rfl⟩ := hx
      rw [S.outer.left_inv (hCs hq)]
      refine majorant_perturbation_congr hV fun y hy => indicator_eq_indicator Iff.rfl ?_
      exact hfg _ (hπ _ hy q hq rfl)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · have hA' := S.isConnection_smul_comp hS hχ hA
    rw [hQA, indicator_of_mem (S.outer.map_source hq), S.outer.left_inv hq,
      Perturbation.withSupport_toFun _ _ hA', h0]
    refine congrArg liftForm (congrFun (N.term.toFun_congr_of_dependsOn hV
      (hA'.isConnectionPath_timeSlice.isConnection q.1)
      (hB.isConnectionPath_timeSlice.isConnection q.1) fun y hy => PiLp.ext fun i => ?_) q.2)
    show χ (q.1, y) • A (S.outer (q.1, y)) i.succ = B (q.1, y) i.succ
    rw [(hχ1 (q.1, y) hy).eq_of_nhds, Pi.one_apply, one_smul, hAB (q.1, y) hy rfl]

end CircleSum

end FurtherProofs.InstantonKnot
