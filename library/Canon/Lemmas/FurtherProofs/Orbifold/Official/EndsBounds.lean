/-
Exponential decay of one-forms on the ends of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingSections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.HalfPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PairPath

/-!
# One-forms which decay on the ends

The one-forms over a bifold with cylindrical ends are those over the orbifold with its ends.  They
decay exponentially in the charts, with all derivatives, if and only if their covariant derivatives
decay exponentially.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.IsExpSmall`: one-forms which decay in the charts.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isConnection_read`,
  `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_read_eq`: the one-forms.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isExpSmall_iff`: those which decay.
-/

open scoped ENNReal NNReal Manifold Quaternion Topology
open Set GaugeAnalysis InstantonWeb
open FurtherProofs.InstantonKnot (ImaginaryForm formMap formMap_formMap imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {b : FrameOneForm A}

/-- On the ends without their first parts of the length `r` the one-form `b` decays exponentially
with all its derivatives. -/
def IsExpSmall (D : BifoldEnds g P N ε ρ) (b : FrameOneForm A) (r : ℝ) : Prop :=
  ∀ e, InstantonWeb.IsExpSmall {t | ρ e + r ≤ ε e * t} fun t =>
    (timePart (D.index e) b t, slicePart (D.index e) b t)

namespace Model

variable [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ)

/-- One-forms on the bifold are one-forms on the orbifold. -/
theorem isConnection_read (hb : P.IsOneForm b) : m.bundle.IsConnection (m.read b) :=
  (congrArg m.bundle.IsConnection (funext fun _ => add_zero _)).mp
    (m.isBundleMap.isConnection rfl (isConnection_toForm g ho hA m.isConnection hb))

/-- **All one-forms on the orbifold** are one-forms on the bifold. -/
theorem exists_read_eq {a : Bifold A → PropertyP.FormSpace} (ha : m.bundle.IsConnection a) :
    ∃ b, P.IsOneForm b ∧ m.read b = a := by
  have hj := m.isIsometry.isPositive
  have h (x : Bifold A) : formMap (m.matrix x) (m.turn x).symm
      (formMap (m.matrix x)⁻¹ (m.turn x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) = a x := by
    rw [formMap_formMap,
      Matrix.mul_nonsing_inv _ (m.isBundleMap.det_pos hj (mem_univ x)).ne'.isUnit]
    simp
  have h1 := (m.isBundleMap.isConnection_iff hj rfl rfl
    (A := fun x => formMap (m.matrix x)⁻¹ (m.turn x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x))).1
      ((congrArg m.bundle.IsConnection (funext fun x => (add_zero _).trans (h x))).mpr ha)
  exact ⟨ofForm g hA P _, isOneForm_ofForm g ho hA m.isConnection h1.1, funext fun x =>
    (congrArg _ (congrFun (toForm_ofForm g hA P h1.2) x)).trans (h x)⟩

/-- The section over the orbifold which is the one-form `b` far out on the ends and vanishes at
small times. -/
private def farPart (b : FrameOneForm A) (x : Bifold A) : ImaginaryForm 4 :=
  imaginaryPart (Real.smoothTransition (m.ends.time x - (|δ| + 1)) • m.read b x)

private theorem isSmooth_farPart (hb : P.IsOneForm b) :
    m.bundle.imaginaryForms.IsSmooth (m.farPart b) :=
  QuaternionBundle.isParallel_imaginaryPart.isSmooth (MetricBundle.IsSmooth.smul
    (Real.smoothTransition.contDiff.contMDiff.comp
      (m.ends.isEndSystem.contMDiff.sub contMDiff_const)) (m.isConnection_read hb).1)

/-- Its derivatives far out on the ends. -/
private theorem orderSize_farPart (hb : P.IsOneForm b) (k : ℕ) {x : Bifold A}
    (hx : |δ| + 2 < m.ends.time x) : m.bundle.imaginaryForms.orderSize k (m.farPart b) x =
      m.bundle.forms.orderSize k (m.read b) x := by
  have h1 := m.isConnection_read hb
  have h2 : m.farPart b =ᶠ[𝓝 x] fun x => imaginaryPart (m.read b x) := by
    filter_upwards [(isOpen_Ioi.preimage m.ends.isEndSystem.contMDiff.continuous).mem_nhds hx]
      with y (hy : |δ| + 2 < m.ends.time y)
    rw [farPart, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  rw [MetricBundle.orderSize_congr_of_eventuallyEq k h2]
  have h3 := QuaternionBundle.isParallel_imaginaryPart (F := m.bundle)
  refine le_antisymm (h3.orderSize_le InstantonKnot.norm_imaginaryPart_le k h1.1 x) ?_
  have h4 := QuaternionBundle.isParallel_toForm.orderSize_le
    (fun v => (InstantonKnot.toForm.norm_map v).le) k (h3.isSmooth h1.1) x
  exact (congrArg (fun a => m.bundle.forms.orderSize k a x) (funext fun y =>
    InstantonKnot.toForm_imaginaryPart (h1.2 y))).symm.trans_le h4

/-- **One-forms which decay** exponentially on one end. -/
private theorem isExpSmall_end_iff (hb : P.IsOneForm b) {r : ℝ} (hr : 0 < r) (e : κ) :
    (InstantonWeb.IsExpSmall {t | ρ e + r ≤ ε e * t} fun t =>
      (timePart (D.index e) b t, slicePart (D.index e) b t)) ↔
      ∃ δ₀ > 0, ∀ k, ∃ C : ℝ≥0, ∀ p ∈ (m.ends.endAt e).map.source,
        m.bundle.imaginaryForms.orderSize k (m.farPart b) ((m.ends.endAt e).map p) ≤
          C * ENNReal.ofReal (Real.exp (-δ₀ * |D.time δ e p.1|)) := by
  let χ (t : ℝ) : ℝ := Real.smoothTransition (ε e * t - (ρ e + δ) - (|δ| + 1))
  rw [isExpSmall_iff_isWeightedPair (χ := χ) (a := ρ e) (b := ρ e + δ + |δ| + 2)
    (c := ρ e + δ + |δ| + 1) (D.sign_mul_self e) (by linarith [neg_abs_le δ]) (by linarith)
      (by fun_prop) (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
        (fun t ht => Real.smoothTransition.one_of_one_le (by linarith))]
  · have hχ (t : ℝ) : χ (D.time δ e t) = Real.smoothTransition (ε e * t - (|δ| + 1)) := by
      simp only [χ, D.sign_mul_time, add_sub_cancel_right]
    have hq (s : ℝ) : χ s • (timePart (D.index e) b s, slicePart (D.index e) b s) ∈
        pairForms (N e).bundle := by
      by_cases hs : ρ e < ε e * s
      · exact (pairForms _).smul_mem _
          ((D.isPiece e).isOneForm_slicePart (D.isPullBack e) hs hb)
      · have h1 : χ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [neg_abs_le δ])
        exact (smul_eq_zero_of_left h1 (_ : FramePair (N e).atlas)) ▸ zero_mem _
    refine exists_congr fun δ₀ => and_congr_right fun _ => ?_
    have hw (t : ℝ) : 0 ≤ Real.exp (-δ₀ * |t|) := (Real.exp_pos _).le
    have ht (p : ℝ × (N e).Slice) (hp : p ∈ (m.ends.endAt e).map.source) :
        m.ends.time ((m.ends.endAt e).map p) = ε e * p.1 := m.ends.isEndSystem.apply_map e p hp
    refine (isReadingPath_pairEquiv_iff (N e).metric (N e).isOriented (N e).convex_domain
      (N e).isConnection (u := fun s => ⟨_, hq s⟩) hw).symm.trans ?_
    refine (m.ends.toEnd e).isSliceBundle_imaginaryForms.isReadingPath_iff (m.isSmooth_farPart hb)
      one_pos (fun p hp hp1 => ?_) (c := ε e * (ρ e + δ)) hw fun t (y : (N e).Slice) => ?_
    · have h1 : ε e * p.1 ≤ 1 := hp1
      have h2 : Real.smoothTransition (m.ends.time ((m.ends.endAt e).map p) - (|δ| + 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [ht p hp, abs_nonneg δ])
      refine (congrArg imaginaryPart ?_).trans (map_zero _)
      exact (congrArg (· • _) h2).trans (zero_smul ℝ _)
    · refine Subtype.ext ((WithLp.ofLp_injective 2 (Prod.ext (congrFun (toSection_smul _ _) y)
        (congrFun (toForm_smul _ (N e).convex_domain _ _) y)) : _ = χ (D.time δ e t) • WithLp.toLp 2
          (toSection (timePart (D.index e) b (D.time δ e t)) y, toForm (N e).metric
            (N e).convex_domain (slicePart (D.index e) b (D.time δ e t)) y)).trans ?_)
      rw [hχ]
      by_cases hp : (t, y) ∈ (m.ends.endAt e).map.source
      · have h1 := ((m.ends.endAt e).mem_source_map _).1 hp
        have h2 := m.isConnection_read hb
        refine (((InstantonKnot.consForm 3 ℍ[ℝ]).symm_apply_eq).2 ?_).symm.trans
          (congrArg (fun a => (InstantonKnot.imaginaryPair a).1)
            (MetricFrame.End.pull_apply _ hp).symm)
        exact (InstantonKnot.toForm_imaginaryPart fun i => (congrArg (_ * ·) (h2.2 _ i)).trans
          (mul_zero _)).trans ((congrArg₂ (· • ·) (congrArg (fun s => Real.smoothTransition
            (s - (|δ| + 1))) (ht _ hp)) (m.formMap_toForm e (t, y) hb h1)).trans
              (map_smul _ _ _).symm)
      · have h1 : (m.ends.toEnd e).toEnd.pull (m.farPart b) (t, y) = 0 := indicator_of_notMem hp _
        have h2 : Real.smoothTransition (ε e * t - (|δ| + 1)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by
            linarith [not_lt.1 fun h => hp (((m.ends.endAt e).mem_source_map _).2 h), abs_nonneg δ])
        rw [h1, h2, map_zero, zero_smul]
        rfl
  · refine fun i => ⟨?_, fun μ => ?_⟩
    all_goals
      exact (hb.1 (D.index e i) _).comp timeEquiv.contDiff.contDiffOn fun z hz =>
        (D.isPiece e).timeCons_mem hz.1 hz.2

/-- **One-forms which decay** exponentially on the ends. -/
theorem isExpSmall_iff [Finite κ] (hb : P.IsOneForm b) {r : ℝ} (hr : 0 < r) :
    D.IsExpSmall b r ↔ ∃ δ₀ > 0, ∀ k, ∃ C : ℝ≥0, ∀ x, m.bundle.forms.orderSize k (m.read b) x ≤
      C * ENNReal.ofReal (Real.exp (-δ₀ * m.ends.time x)) := by
  have ht (e : κ) (p : ℝ × (N e).Slice) (hp : 0 < ε e * p.1) :
      m.ends.time ((m.ends.endAt e).map p) = ε e * p.1 :=
    m.ends.isEndSystem.apply_map e p (((m.ends.endAt e).mem_source_map p).2 hp)
  have ha (e : κ) (t : ℝ) : |D.time δ e t| = |ε e * t + (ρ e + δ)| := by
    rw [← D.sign_mul_time, abs_mul]
    exact ((congrArg (· * _) (m.ends.toEnd e).toEnd.abs_sign).trans (one_mul _)).symm
  have hexp {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (C : ℝ≥0) (e : κ) : ∃ C' : ℝ≥0, ∀ s t, t ≤ s + |ρ e + δ| →
      C * ENNReal.ofReal (Real.exp (-δ₀ * s)) ≤ C' * ENNReal.ofReal (Real.exp (-δ₀ * t)) := by
    refine ⟨C * (Real.exp (δ₀ * |ρ e + δ|)).toNNReal, fun s t h => ?_⟩
    rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    gcongr
    nlinarith
  refine ⟨fun h => (exists_orderSize_le_exp_iff (m.isConnection_read hb).1).2 fun e => ?_,
    fun ⟨δ₀, hδ₀, h⟩ e => (m.isExpSmall_end_iff hb hr e).2 ⟨δ₀, hδ₀, fun k => ?_⟩⟩
  · obtain ⟨δ₀, hδ₀, h⟩ := (m.isExpSmall_end_iff hb hr e).1 (h e)
    refine ⟨δ₀, hδ₀, fun k => ?_⟩
    obtain ⟨C, hC⟩ := h k
    obtain ⟨C', hC'⟩ := hexp hδ₀ C e
    refine ⟨C', |δ| + 3, fun p hp => ?_⟩
    have hp' : 0 < ε e * p.1 := by linarith [abs_nonneg δ]
    rw [← m.orderSize_farPart hb k (by rw [ht e p hp']; linarith)]
    refine (hC p (((m.ends.endAt e).mem_source_map p).2 hp')).trans (hC' _ _ ?_)
    rw [ha]
    linarith [le_abs_self (ε e * p.1 + (ρ e + δ)), neg_abs_le (ρ e + δ)]
  · obtain ⟨C, hC⟩ := h k
    obtain ⟨C', hC'⟩ := exists_orderSize_le_exp (W := m.ends) (m.isSmooth_farPart hb) (m := k) hδ₀
      (fun _ => le_rfl) fun e => ⟨C, |δ| + 3, fun p hp => by
        have h1 := ht e p (by linarith [abs_nonneg δ])
        rw [m.orderSize_farPart hb k (by rw [h1]; linarith), ← h1]
        exact hC _⟩
    refine (hexp hδ₀ C' e).imp fun C'' hC'' p hp => (hC' _).trans (hC'' _ _ ?_)
    have hp' := ((m.ends.endAt e).mem_source_map p).1 hp
    rw [ht e p hp', ha]
    exact (abs_add_le _ _).trans_eq (congrArg (· + _) (abs_of_pos hp'))

end Model

end FurtherProofs.Orbifold.Official.BifoldEnds
