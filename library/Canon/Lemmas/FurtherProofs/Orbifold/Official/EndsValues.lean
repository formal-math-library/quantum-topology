/-
The decay of sections and self-dual two-forms over a bifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ValuesAreForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinearSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SelfDualPairs

/-!
# The decay of sections and self-dual two-forms over a bifold with ends

The sections and self-dual two-forms over a bifold with cylindrical ends are the smooth right sides
of the linearised equation over the orbifold with its ends.  They decay exponentially in the charts,
with all derivatives, if and only if their covariant derivatives decay exponentially.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isExpSmall_readValue_iff`: those which decay.
-/

open scoped ENNReal NNReal Manifold ContDiff Topology Quaternion
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open GaugeAnalysis.WebProductCylinder (isExpSmall_congr isExpSmall_smul)
open FurtherProofs.InstantonKnot (consForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ)
  {v : FrameZeroForm A × FrameTwoForm A}

private theorem re_toValue (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) (k : Fin 4) :
    (toValue g hA v x k).re = 0 := by
  have h (i j : Fin 4) : (toTwoForm g hA v.2 i j x).re = 0 :=
    InstantonKnot.QuaternionBundle.re_sum_eq_zero fun μ =>
      InstantonKnot.QuaternionBundle.re_sum_eq_zero fun ν => by
        rw [Quaternion.re_smul, FlatModel.spin_re, smul_zero]
  refine Fin.cases (re_toSection _ _) (fun i => ?_) k
  exact (Quaternion.re_add _ _).trans (by rw [h, h, add_zero])

theorem re_readValue (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) (k : Fin 4) :
    (m.readValue v x k).re = 0 := by
  have h (p q : ℍ[ℝ]) : (m.turn x).symm (p * q) = (m.turn x).symm p * (m.turn x).symm q :=
    (m.turn x).injective (by simp [m.isBundleMap.map_mul])
  refine (congrArg (fun q : ℍ[ℝ] => q.re) (InstantonKnot.formMap_apply_eq _ _ _ _)).trans
    ((InstantonKnot.re_apply_of_map_mul h _).trans
      (InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => ?_))
  rw [Quaternion.re_smul, re_toValue, smul_zero]

omit [LindelofSpace W] [T2Space W] in
/-- Exponential decay does not depend on the first part of an end. -/
private theorem isExpSmall_iff_of_lt (D : BifoldEnds g P N ε ρ) {e : κ}
    {u : ℝ → FramePair (N e).atlas} (hu : GaugeAnalysis.WebProductCylinder.IsSmoothPath
      {t | ρ e < ε e * t} u) {r r' : ℝ} (hr : ρ e < r) (hr' : ρ e < r') :
    InstantonWeb.IsExpSmall {t | r ≤ ε e * t} u ↔ InstantonWeb.IsExpSmall {t | r' ≤ ε e * t} u := by
  have h {r : ℝ} (hr : ρ e < r) := isExpSmall_iff_isWeightedPair (u := u) (a := ρ e)
    (b := ρ e + 2) (c := ρ e + 1) (χ := fun t => Real.smoothTransition (ε e * t - (ρ e + 1)))
    (D.sign_mul_self e) (by linarith) hr (by fun_prop)
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht => Real.smoothTransition.one_of_one_le (by linarith)) hu
  exact (h hr).trans (h hr').symm

/-- Between the ends a section is cut off. -/
private def cutValue (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) : FormSpace :=
  Real.smoothTransition (m.ends.time x - 1) • m.readValue v x

private theorem isConnection_cutValue (h : m.bundle.values.IsSmooth (m.readValue v)) :
    m.bundle.IsConnection (m.cutValue v) := by
  have h : m.bundle.values.IsSmooth (m.cutValue v) :=
    MetricBundle.IsSmooth.smul (Real.smoothTransition.contDiff.contMDiff.comp
      (m.ends.isEndSystem.contMDiff.sub contMDiff_const)) h
  refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x k => ?_⟩
  · rcases lt_or_ge (m.ends.time x) 1 with hx | hx
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage m.ends.isEndSystem.contMDiff.continuous).mem_nhds hx]
        with y (hy : m.ends.time y < 1)
      rw [cutValue, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
      rfl
    · obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (one_pos.trans_le hx)
      exact ((m.ends.endAt e).isIdentification.isSmoothAt_values_iff hp).1 (h.isSmoothAt _)
  · rw [cutValue, PiLp.smul_apply, Quaternion.re_smul, m.re_readValue, smul_zero]

/-- The one-form on the bifold which is a section and a self-dual two-form far out. -/
private theorem slicePart_eq_of_read_eq (h₁ : P.IsZeroForm v.1) (h₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) {b : FrameOneForm A}
    (hb : P.IsOneForm b) (hbv : m.read b = m.cutValue v) {e : κ} {t : ℝ}
    (hδ : ρ e < ε e * t) (ht : ρ e + δ + 2 ≤ ε e * t) :
    timePart (D.index e) b t = -(fun i x => v.1 (D.index e i) (timeCons t x)) ∧
      slicePart (D.index e) b t = (2 : ℝ) • timeContraction (D.index e) v.2 t := by
  have hbt := (D.isPiece e).isOneForm_slicePart (D.isPullBack e) hδ hb
  have hvt := (D.isPiece e).isZeroForm_slice (D.isPullBack e) hδ h₁
  have hwt := (D.isPiece e).isOneForm_timeContraction (D.isPullBack e) h₂ hδ
  obtain ⟨s, rfl, h1⟩ := D.exists_time_eq δ e t
  have hs : 0 < ε e * s := by linarith
  have h2 (y : (N e).Slice) :
      Real.smoothTransition (m.ends.time ((m.ends.endAt e).map (s, y)) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le ((show 1 ≤ ε e * s - 1 by linarith).trans_eq
      (congrArg (· - 1) (m.ends.isEndSystem.apply_map e (s, y)
        (((m.ends.endAt e).mem_source_map _).2 hs)).symm))
  have h2 (y : (N e).Slice) := (m.formMap_toForm e (s, y) hb hs).symm.trans ((congrFun hbv _).trans
    ((congrArg (· • _) (h2 y)).trans ((one_smul ℝ _).trans (m.readValue_map h₁ h₂ hv e hs))))
  have h3 (y : (N e).Slice) := WithLp.toLp_injective 2 ((consForm 3 ℍ[ℝ]).injective (h2 y))
  set γ : FrameZeroForm (N e).atlas := fun i x => v.1 (D.index e i) (timeCons (D.time δ e s) x)
  have hγ : (N e).bundle.IsZeroForm (-γ) := isZeroForm_neg hvt
  have h4 : toSection (timePart (D.index e) b (D.time δ e s)) = toSection (-γ) := funext fun y =>
    (congrArg Prod.fst (h3 y)).trans (congrFun (toSection_neg γ) y).symm
  have h5 : toForm (N e).metric (N e).convex_domain (slicePart (D.index e) b (D.time δ e s)) =
      toForm (N e).metric (N e).convex_domain
        ((2 : ℝ) • timeContraction (D.index e) v.2 (D.time δ e s)) :=
    funext fun y => congrArg Prod.snd (h3 y)
  constructor
  · rw [← ofSection_toSection hbt.1, h4, ofSection_toSection hγ]
  · rw [← ofForm_toForm (N e).metric (N e).convex_domain hbt.2, h5,
      ofForm_toForm (N e).metric (N e).convex_domain (GaugeAnalysis.isOneForm_smul 2 hwt)]

/-- **Sections and two-forms which decay** exponentially on the ends. -/
theorem isExpSmall_readValue_iff [Finite κ] (h₁ : P.IsZeroForm v.1) (h₂ : P.IsTwoForm v.2)
    (hv : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) {r : ℝ}
    (hr : 0 < r) : (∀ e, InstantonWeb.IsExpSmall {t | ρ e + r ≤ ε e * t} fun t =>
      ((fun i x => v.1 (D.index e i) (timeCons t x) : FrameZeroForm (N e).atlas),
        timeContraction (D.index e) v.2 t)) ↔
      ∃ δ₀ > 0, ∀ k, ∃ C : ℝ≥0, ∀ x, m.bundle.values.orderSize k (m.readValue v) x ≤
        C * ENNReal.ofReal (Real.exp (-δ₀ * m.ends.time x)) := by
  have hv' := m.isSmooth_readValue ⟨v, h₁, h₂, hv⟩
  obtain ⟨b, hb, hbv⟩ := m.exists_read_eq (m.isConnection_cutValue hv')
  have hO (e : κ) (r : ℝ) : IsOpen {t | r < ε e * t} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hδ := abs_nonneg δ
  have hδ' := le_abs_self δ
  have hs (e : κ) {f : Coord 4 → End3} {i : (N e).atlas.Index}
      (hf : ContDiffOn ℝ ∞ f (A.domain (D.index e i))) : ContDiffOn ℝ ∞
        (fun p : ℝ × Coord 3 => f (timeCons p.1 p.2))
          ({t | ρ e < ε e * t} ×ˢ (N e).atlas.domain i) :=
    hf.comp timeEquiv.contDiff.contDiffOn fun z hz => (D.isPiece e).timeCons_mem hz.1 hz.2
  have h1 (e : κ) {t : ℝ} (ht : ρ e + (|δ| + 2) < ε e * t) :=
    m.slicePart_eq_of_read_eq h₁ h₂ hv hb hbv (e := e) (t := t) (by linarith) (by linarith)
  have h2 (e : κ) : InstantonWeb.IsExpSmall {t | ρ e + r ≤ ε e * t} (fun t =>
      ((fun i x => v.1 (D.index e i) (timeCons t x) : FrameZeroForm (N e).atlas),
        timeContraction (D.index e) v.2 t)) ↔
      InstantonWeb.IsExpSmall {t | ρ e + (|δ| + 3) ≤ ε e * t} fun t =>
        (timePart (D.index e) b t, slicePart (D.index e) b t) := by
    have hu : GaugeAnalysis.WebProductCylinder.IsSmoothPath {t | ρ e < ε e * t} (fun t =>
      ((fun i x => v.1 (D.index e i) (timeCons t x) : FrameZeroForm (N e).atlas),
        timeContraction (D.index e) v.2 t)) := fun i => ⟨hs e (h₁.1 _), fun μ => hs e (h₂.1 _ _ _)⟩
    have hw : GaugeAnalysis.WebProductCylinder.IsSmoothPath {t | ρ e < ε e * t} (fun t =>
        (timePart (D.index e) b t, slicePart (D.index e) b t)) :=
      fun i => ⟨hs e (hb.1 _ _), fun μ => hs e (hb.1 _ _)⟩
    have hT : {t | ρ e + (|δ| + 3) ≤ ε e * t} ⊆ {t | ρ e < ε e * t} := fun t ht => by
      have ht : ρ e + (|δ| + 3) ≤ ε e * t := ht
      show ρ e < ε e * t
      linarith
    have hT' : {t | ρ e + (|δ| + 3) ≤ ε e * t} ⊆ {t | ρ e + (|δ| + 2) < ε e * t} := fun t ht => by
      have ht : ρ e + (|δ| + 3) ≤ ε e * t := ht
      show ρ e + (|δ| + 2) < ε e * t
      linarith
    refine (isExpSmall_iff_of_lt D hu (r' := ρ e + (|δ| + 3)) (by linarith) (by linarith)).trans
      ⟨fun h => ?_, fun h => ?_⟩
    · refine isExpSmall_congr (hO e _) hT' (fun t ht i x _ => ?_)
        (isExpSmall_smul (hO e _) hT hu h (-1) 2)
      rw [(h1 e ht).1, (h1 e ht).2]
      exact ⟨neg_one_smul ℝ (v.1 (D.index e i) (timeCons t x)), fun μ => rfl⟩
    · refine isExpSmall_congr (hO e _) hT' (fun t ht i x _ => ?_)
        (isExpSmall_smul (hO e _) hT hw h (-1) 2⁻¹)
      rw [(h1 e ht).1, (h1 e ht).2]
      exact ⟨by simp, fun μ => by simp⟩
  have hb' := m.isConnection_read hb
  refine (forall_congr' h2).trans ((m.isExpSmall_iff hb (by positivity)).trans
    ((exists_orderSize_le_exp_iff hb'.1).trans (Iff.trans (forall_congr' fun e => ?_)
      (exists_orderSize_le_exp_iff hv').symm)))
  have h3 (k : ℕ) (p : ℝ × (N e).Slice) (hp : 2 < ε e * p.1) :
      m.bundle.forms.orderSize k (m.read b) ((m.ends.endAt e).map p) =
        m.bundle.values.orderSize k (m.readValue v) ((m.ends.endAt e).map p) := by
    have hp' : p ∈ (m.ends.endAt e).map.source :=
      ((m.ends.endAt e).mem_source_map p).2 (two_pos.trans hp)
    rw [(m.ends.endAt e).isIdentification.orderSize_values hp'
      (hv'.isSmoothAt _)]
    refine MetricBundle.orderSize_congr_of_eventuallyEq k ?_
    have h4 : 2 < m.ends.time ((m.ends.endAt e).map p) :=
      hp.trans_eq (m.ends.isEndSystem.apply_map e p hp').symm
    filter_upwards [(isOpen_Ioi.preimage m.ends.isEndSystem.contMDiff.continuous).mem_nhds h4]
      with y (hy : 2 < m.ends.time y)
    rw [hbv, cutValue, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  refine exists_congr fun δ₀ => and_congr_right fun _ => forall_congr' fun k =>
    exists_congr fun C => ⟨fun ⟨R, h⟩ => ⟨max R 3, fun p hp => ?_⟩,
      fun ⟨R, h⟩ => ⟨max R 3, fun p hp => ?_⟩⟩
  · rw [← h3 k p (by linarith [(le_max_right R 3).trans hp])]
    exact h p ((le_max_left R 3).trans hp)
  · rw [h3 k p (by linarith [(le_max_right R 3).trans hp])]
    exact h p ((le_max_left R 3).trans hp)

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
