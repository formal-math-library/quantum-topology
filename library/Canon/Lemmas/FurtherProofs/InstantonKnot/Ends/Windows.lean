/-
Sections over a four-manifold near a slice of an end, as sections over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RestrictedMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Windows of an end

Near a slice of an end a section over a four-manifold is one over the cylinder.  The equation of
anti-self-duality and the linearised equation are the same there.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsWindow W k t m a c`: sections on a cylinder
  which are given near a slice of an end.
* `FurtherProofs.InstantonKnot.SliceDatum.IsTangentOn N C m c`: solutions of the linearised
  equation near the slice at the time zero of a cylinder.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isWindow`: forms as forms on the
  cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsWindow.equation_eq`: the equation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsWindow.deformation_add_deriv_eq`: the
  linearised equation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsWindow.eLpNorm_eq`: the norms in `L²`.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {C c : ℝ × N.Slice → FormSpace} {m : ℝ}

/-- The one-form `c` of class `L²` on the cylinder solves the linearised equation at the connection
`C` at the times up to `m`. -/
structure SliceDatum.IsTangentOn (N : SliceDatum J) (C : ℝ × N.Slice → FormSpace) (m : ℝ)
    (c : ℝ × N.Slice → FormSpace) : Prop where
  isConnection : N.bundle.cylinder.IsConnection c
  eLpNorm_ne_top : eLpNorm c 2 N.frame.cylinder.volume ≠ ⊤
  deformation_add_deriv (p : ℝ × N.Slice) : |p.1| ≤ m →
    N.bundle.cylinder.deformation C c p + N.perturbation.deriv C c p = 0

/-- Multiples. -/
theorem SliceDatum.IsTangentOn.const_smul (h : N.IsTangentOn C m c)
    (hC : N.bundle.cylinder.IsConnection C) (r : ℝ) : N.IsTangentOn C m (r • c) where
  isConnection := h.isConnection.const_smul r
  eLpNorm_ne_top := by
    rw [eLpNorm_const_smul]
    exact ENNReal.mul_ne_top enorm_ne_top h.eLpNorm_ne_top
  deformation_add_deriv p hp := by
    rw [QuaternionBundle.deformation_const_smul _ _ (h.isConnection.1.isDiffAt p),
      N.perturbation.deriv_smul r hC h.isConnection, Pi.smul_apply, ← smul_add,
      h.deformation_add_deriv p hp, smul_zero]

end Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {k : κ} {t m : ℝ}

namespace QuaternionBundle.Ends

/-- The part of the cylinder which is the end `k`, where the time `t` of the end is the time
zero. -/
def windowMap (W : F.Ends N ε) (k : κ) (t : ℝ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
  (translate _ (ε k * t)).trans (W.endAt k).map

theorem isIdentification_windowMap (W : F.Ends N ε) (k : κ) (t : ℝ) :
    (N k).bundle.cylinder.IsIdentification F.toMetricBundle (W.windowMap k t) :=
  ((N k).bundle.toMetricBundle.isIdentification_translate _).trans (W.endAt k).isIdentification

/-- Times of an end, counted from the time `t`. -/
theorem abs_sign_mul_sub (W : F.Ends N ε) (k : κ) (s t : ℝ) :
    |ε k * (s + ε k * t) - t| = |s| := by
  rw [show ε k * (s + ε k * t) - t = ε k * s by linear_combination t * W.sign_mul_self k]
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h <;> simp [h]

theorem mem_source_windowMap {p : ℝ × (N k).Slice} (hp : |p.1| < t) :
    p ∈ (W.windowMap k t).source := by
  refine ⟨mem_univ _, ((W.endAt k).mem_source_map _).2 ?_⟩
  have h := neg_le_of_abs_le (W.abs_sign_mul_sub k p.1 t).le
  show 0 < ε k * (p.1 + ε k * t)
  linarith

theorem windowMap_mem_piece {p : ℝ × (N k).Slice} (hp : |p.1| < m) (hm : m ≤ t) :
    W.windowMap k t p ∈ W.piece k (Ioo (t - m) (t + m)) := by
  have h1 := (mem_source_windowMap (W := W) (hp.trans_le hm)).2
  have h2 : W.time (W.windowMap k t p) = ε k * (p.1 + ε k * t) := W.isEndSystem.apply_map k _ h1
  have h3 := abs_lt.1 ((W.abs_sign_mul_sub k p.1 t).trans_lt hp)
  refine ⟨(W.endAt k).map.map_source h1, ?_⟩
  rw [mem_preimage, h2]
  constructor <;> linarith

/-- Up to the distance `m` from the time `t` of the end `k` the section `a` is the section `c` on
the cylinder. -/
def IsWindow {V : Type*} (W : F.Ends N ε) (k : κ) (t m : ℝ) (a : M → V)
    (c : ℝ × (N k).Slice → V) : Prop :=
  ∀ p : ℝ × (N k).Slice, |p.1| ≤ m → c p = a ((W.endAt k).map (p.1 + ε k * t, p.2))

theorem IsWindow.mono {V : Type*} {a : M → V} {c : ℝ × (N k).Slice → V} {m' : ℝ}
    (h : W.IsWindow k t m a c) (hm : m' ≤ m) : W.IsWindow k t m' a c :=
  fun p hp => h p (hp.trans hm)

theorem IsWindow.eventuallyEq {V : Type*} {a : M → V} {c : ℝ × (N k).Slice → V}
    (h : W.IsWindow k t m a c) {p : ℝ × (N k).Slice} (hp : |p.1| < m) :
    c =ᶠ[𝓝 p] a ∘ W.windowMap k t := by
  filter_upwards [(isOpen_lt (f := fun p : ℝ × (N k).Slice => |p.1|) (by fun_prop)
    continuous_const).mem_nhds hp] with q hq using h q hq.le

/-- **One-forms near a slice of an end** as one-forms on the cylinder. -/
theorem exists_isWindow [FiniteDimensional ℝ E] {a : M → FormSpace} (ha : F.IsConnection a)
    (hm : 0 ≤ m) (hmt : m < t) :
    ∃ c, (N k).bundle.cylinder.IsConnection c ∧ HasCompactSupport c ∧ W.IsWindow k t m a c := by
  obtain ⟨r, hmr, hrt⟩ := exists_between hmt
  obtain ⟨c, hc, hca⟩ := exists_isConnection_comp (W.isIdentification_windowMap k t) ha
    (C := {p | |p.1| ≤ r}) (isClosed_le (by fun_prop) continuous_const) fun p hp =>
      mem_source_windowMap (lt_of_le_of_lt hp hrt)
  let f : ContDiffBump (0 : ℝ) := ⟨(m + r) / 2, r, by linarith, by linarith⟩
  refine ⟨fun p => f p.1 • c p, hc.smul (f.contDiff.contMDiff.comp contMDiff_fst),
    .intro ((isCompact_closedBall (0 : ℝ) r).prod isCompact_univ) fun p hp => ?_, fun p hp => ?_⟩
  · beta_reduce
    rw [f.zero_of_le_dist (not_lt.1 fun h => hp ⟨Metric.mem_closedBall.2 h.le, mem_univ _⟩),
      zero_smul]
  · beta_reduce
    rw [f.one_of_mem_closedBall, one_smul]
    · exact (hca p (hp.trans hmr.le)).eq_of_nhds
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hp.trans (show m ≤ (m + r) / 2 by linarith)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [J.Boundaryless]

/-- **The norms in `L²`** near a slice of an end. -/
theorem IsWindow.eLpNorm_eq {V : Type*} [NormedAddCommGroup V] {a : M → V}
    {c : ℝ × (N k).Slice → V} (h : W.IsWindow k t m a c) (hmt : m < t) :
    eLpNorm c 2 ((N k).frame.cylinder.volume.restrict {p | |p.1| ≤ m}) =
      eLpNorm a 2 (T.volume.restrict (W.piece k (Icc (t - m) (t + m)))) := by
  have hS : MeasurableSet {p : ℝ × (N k).Slice | |p.1| ≤ m} :=
    measurableSet_le (by fun_prop) measurable_const
  have h0 (p : ℝ × (N k).Slice) : |p.1| ≤ m ↔ ε k * (p.1 + ε k * t) ∈ Icc (t - m) (t + m) := by
    rw [← W.abs_sign_mul_sub k p.1 t, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add',
      mem_Icc, sub_le_iff_le_add]
  have h1 : W.windowMap k t '' {p | |p.1| ≤ m} = W.piece k (Icc (t - m) (t + m)) := by
    ext x
    rw [mem_piece_iff fun s hs => (sub_pos.2 hmt).trans_le hs.1]
    refine ⟨fun ⟨p, hp, hpx⟩ => ⟨_, (h0 p).1 hp, hpx⟩, fun ⟨p, hp, hpx⟩ =>
      ⟨(p.1 - ε k * t, p.2), (h0 _).2 ?_, ?_⟩⟩
    · rwa [sub_add_cancel]
    · refine Eq.trans (congrArg (W.endAt k).map ?_) hpx
      exact Prod.ext (sub_add_cancel _ _) rfl
  rw [← h1, (W.isIdentification_windowMap k t).toIsIdentification.eLpNorm_image
    (s := {p | |p.1| ≤ m}) fun p hp => mem_source_windowMap (lt_of_le_of_lt hp hmt)]
  exact eLpNorm_congr_ae (ae_restrict_of_forall_mem hS h)

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {P : Perturbation F} {R : ℝ} {A a : M → FormSpace} {C c : ℝ × (N k).Slice → FormSpace}
  (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) (ht : max R 0 + m ≤ t) (hA : F.IsConnection A)
  (hC : (N k).bundle.cylinder.IsConnection C) (hAC : W.IsWindow k t m A C)
include hP ht hA hC hAC

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] hC in
/-- The perturbation near a slice of an end. -/
private theorem IsWindow.toFun_eq {p : ℝ × (N k).Slice} (hp : |p.1| < m) :
    P.toFun A (W.windowMap k t p) = (N k).perturbation.toFun C p := by
  have h1 : R < ε k * (p.1 + ε k * t) := by
    have h2 := neg_le_of_abs_le (W.abs_sign_mul_sub k p.1 t).le
    linarith [le_max_left R 0]
  have h2 : timeSlice C p.1 = (W.toEnd k).slice A (p.1 + ε k * t) := funext fun y => PiLp.ext
    fun i => congrArg (fun v : FormSpace => v i.succ) (hAC (p.1, y) hp.le)
  refine (hP _ hA _ _ h1).trans ((one_smul ℝ _).trans ?_).symm
  show headForm 3 ℍ[ℝ] ((N k).term.toFun (timeSlice C p.1) p.2) = _
  rw [h2]
  exact PiLp.ext (Fin.cases rfl fun _ => rfl)

omit [T2Space M] [SigmaCompactSpace M] hC in
/-- **The equation** near a slice of an end. -/
theorem IsWindow.equation_eq {p : ℝ × (N k).Slice} (hp : |p.1| < m) :
    (N k).perturbation.equation C p = P.equation A (W.windowMap k t p) := by
  have h1 (i : Fin 3) : (N k).bundle.cylinder.selfDualCurvature C i p =
      F.selfDualCurvature A i (W.windowMap k t p) := by
    rw [← selfDualCurvature_comp (W.isIdentification_windowMap k t)
      (mem_source_windowMap (hp.trans_le (by linarith [le_max_right R 0]))) (hA.1.isDiffAt _)]
    simp only [selfDualCurvature, curvature_congr (hAC.eventuallyEq hp)]
  have h2 : selfDualForm ((N k).bundle.cylinder.selfDualCurvature C) p =
      selfDualForm (F.selfDualCurvature A) (W.windowMap k t p) := PiLp.ext (Fin.cases rfl h1)
  exact congrArg₂ (· + ·) h2 (IsWindow.toFun_eq hP ht hA hAC hp).symm

/-- **The linearised equation** near a slice of an end. -/
theorem IsWindow.deformation_add_deriv_eq (ha : F.IsConnection a)
    (hc : (N k).bundle.cylinder.IsConnection c) (hac : W.IsWindow k t m a c)
    {p : ℝ × (N k).Slice} (hp : |p.1| < m) :
    (N k).bundle.cylinder.deformation C c p + (N k).perturbation.deriv C c p =
      F.deformation A a (W.windowMap k t p) + P.deriv A a (W.windowMap k t p) := by
  have hj : {p : ℝ × (N k).Slice | |p.1| < m} ⊆ (W.windowMap k t).source := fun p hp =>
    mem_source_windowMap (lt_of_lt_of_le hp (by linarith [le_max_right R 0]))
  refine congrArg₂ (· + ·) (deformation_comp (W.isIdentification_windowMap k t) (hj hp)
    (ha.1.isDiffAt _) (hAC p hp.le) (hac.eventuallyEq hp)).symm
      (Perturbation.deriv_eq_of_forall (W.isIdentification_windowMap k t)
        (isOpen_lt (by fun_prop) continuous_const) hj hA ha hC hc (fun s q hq => ?_) hp).symm
  refine IsWindow.toFun_eq hP ht (hA.add (ha.const_smul s)) (fun q hq => ?_) hq
  rw [Pi.add_apply, Pi.smul_apply, hAC q hq, hac q hq]
  rfl

/-- **Solutions of the linearised equation** near a slice of an end. -/
theorem IsWindow.isTangentOn (ha : F.IsConnection a) (hc : (N k).bundle.cylinder.IsConnection c)
    (hcs : HasCompactSupport c) (hac : W.IsWindow k t m a c)
    (h0 : ∀ x ∈ W.piece k (Ioo (t - m) (t + m)), F.deformation A a x + P.deriv A a x = 0) {D : ℝ}
    (hD : D < m) : (N k).IsTangentOn C D c where
  isConnection := hc
  eLpNorm_ne_top := (hc.1.memLp 2 hcs).2.ne
  deformation_add_deriv p hp := by
    rw [deformation_add_deriv_eq hP ht hA hC hAC ha hc hac (hp.trans_lt hD)]
    exact h0 _ (windowMap_mem_piece (hp.trans_lt hD) (by linarith [le_max_right R 0]))

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
