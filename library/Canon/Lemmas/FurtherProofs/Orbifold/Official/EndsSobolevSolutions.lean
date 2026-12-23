/-
Solutions of a Sobolev class over bifolds with cylindrical ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevLimits
import Canon.Lemmas.FurtherProofs.Excision.SobolevGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndCut
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComponentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLeftSide
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSobolevLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EquationBound
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakComposites

/-!
# Solutions of a Sobolev class over a bifold with ends

Over a bifold of dimension four with cylindrical ends the perturbed equation of anti-self-duality is
extended by continuity from the smooth connections to those in a space `B₀ + L²_k`, where `B₀` is a
smooth connection with limits on the ends.  If these limits are nondegenerate, then each solution
has a smooth transform, which tends exponentially to the same limits.

## Main definition

* `InstantonWeb.IsSobolevSolution`: the solutions.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_carries_solves`: **smooth transforms.**
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isSobolevSolution`: smooth solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Filter Set MeasureTheory InstantonWeb FurtherProofs.Orbifold.Official
open FarTopology.Excision (IsGaugeTransformation normSq)
open FarTopology.Excision.ParallelFrame (conjTurn)
open FarTopology.Excision.SobolevLimits (normSq_zero tendsto_normSq_zero)
open GaugeAnalysis (isConnection_add isOneForm_add isOneForm_sub)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R}

/-- The connection `B` lies in the space `B₀ + L²_k` and solves the equation whose left side at the
smooth connections is given by `L`, as a self-dual two-form.  The left side is extended by
continuity to a map to `L²`: it is zero at `B` if it tends to zero in `L²` along the smooth
connections which tend to `B`. -/
structure InstantonWeb.IsSobolevSolution (g : BifoldMetric A) (P : BifoldBundle A)
    (𝒮 : A.Index → Set (Coord 4) → Prop) (L : FrameOneForm A → FrameTwoForm A → Prop) (k : ℕ)
    (B₀ B : FrameOneForm A) : Prop where
  exists_isSobolevLimit : ∃ ψ, IsSobolevLimit P 𝒮 k ψ (B - B₀)
  tendsto_leftSide {ψ : ℕ → FrameOneForm A} {v : ℕ → FrameTwoForm A} :
    IsSobolevLimit P 𝒮 k ψ (B - B₀) → (∀ n, (0, v n) ∈ selfDualPairs g P ∧ L (B₀ + ψ n) (v n)) →
      ∀ i C, 𝒮 i C → Tendsto (fun n => eLpNorm (v n i) 2 (volume.restrict C)) atTop (𝓝 0)

end Definition

namespace FurtherProofs.Orbifold

/-- The late members of a uniformly convergent sequence of bounded functions have one bound. -/
private theorem exists_eventually_norm_le {X V : Type*} [NormedAddCommGroup V] {f : ℕ → X → V}
    {g : X → V} (h : TendstoUniformly f g atTop) (hf : ∀ n, ∃ C, ∀ x, ‖f n x‖ ≤ C) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ x, ‖f n x‖ ≤ R := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h 1 one_pos)
  obtain ⟨C, hC⟩ := hf m
  refine ⟨C + 2, eventually_atTop.2 ⟨m, fun n hn x => ?_⟩⟩
  have h1 := hm n hn x
  have h2 := hm m le_rfl x
  have h3 := dist_triangle_left (f n x) (f m x) (g x)
  rw [dist_eq_norm (f n x)] at h3
  linarith [norm_le_norm_add_norm_sub' (f n x) (f m x), hC x]

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The equation** tends to zero along connections if it does so along connections which differ
from them by forms that tend to zero in `L²_1`. -/
theorem Perturbation.tendsto_equation_add (P : Perturbation F) {a b : ℕ → M → FormSpace} {R : ℝ}
    (ha : ∀ n, F.IsConnection (a n)) (hb : ∀ n, F.IsConnection (b n))
    (haR : ∀ᶠ n in atTop, ∀ x, ‖a n x‖ ≤ R) (hbR : ∀ᶠ n in atTop, ∀ x, ‖b n x‖ ≤ R)
    (h1 : Tendsto (fun n => eLpNorm (F.forms.orderSize 1 (b n)) 2 T.volume) atTop (𝓝 0))
    (h : Tendsto (fun n => eLpNorm (P.equation (a n)) 2 T.volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (P.equation (a n + b n)) 2 T.volume) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := P.exists_eLpNorm_equation_sub_le R.toNNReal
  have h2 := h.add (ENNReal.Tendsto.const_mul (a := C) h1 (.inr ENNReal.coe_ne_top))
  rw [mul_zero, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [haR, hbR] with n hn hn'
  have hm {a : M → FormSpace} (ha : F.IsConnection a) :
      AEStronglyMeasurable (P.equation a) T.volume := ((F.isSmooth_selfDualCurvature ha.1).add
    (P.isSmooth ha)).stronglyMeasurable.aestronglyMeasurable
  rw [← sub_add_cancel (P.equation _) (P.equation (a n))]
  refine (eLpNorm_add_le ((hm ((ha n).add (hb n))).sub (hm (ha n))) (hm (ha n)) one_le_two).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (hC _ _ (ha n) (hb n) (fun x => (hn x).trans (Real.le_coe_toNNReal R))
    fun x => (hn' x).trans (Real.le_coe_toNNReal R))

/-- Sums of sections which tend to zero in Sobolev norms. -/
private theorem tendsto_orderSize_add {n : ℕ} {T : MetricFrame I M n} {V τ : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {j : ℕ} {l : Filter τ} {f g : τ → M → V} (hf : ∀ n, F.IsSmooth (f n))
    (hg : ∀ n, F.IsSmooth (g n))
    (h1 : Tendsto (fun n => ∫⁻ x, F.orderSize j (f n) x ^ 2 ∂T.volume) l (𝓝 0))
    (h2 : Tendsto (fun n => ∫⁻ x, F.orderSize j (g n) x ^ 2 ∂T.volume) l (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, F.orderSize j (f n + g n) x ^ 2 ∂T.volume) l (𝓝 0) := by
  have h3 (f : M → V) : ∫⁻ x, F.orderSize j f x ^ 2 ∂T.volume =
      eLpNorm (F.orderSize j f) 2 T.volume ^ 2 := (eLpNorm_sq _ _).symm
  simp only [h3, tendsto_sq_iff] at h1 h2 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((h1.add h2).trans_eq (by simp)) (fun _ => zero_le) fun n => ?_
  exact (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_add_le j (hf n) (hg n) x).trans
    (eLpNorm_add_le (MetricBundle.measurable_orderSize j (hf n)).aestronglyMeasurable
      (MetricBundle.measurable_orderSize j (hg n)).aestronglyMeasurable one_le_two)

end Equation

namespace Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ} {r : ℝ} {i : A.Index}
  {C : Set (Coord 4)}

/-- The sets over which norms are taken lie in the charts. -/
theorem IsNormSet.subset (h : D.IsNormSet r i C) (hr : 0 < r) : C ⊆ A.domain i := by
  obtain ⟨-, h⟩ | ⟨e, j, K, -, hK, rfl, rfl⟩ := h
  · exact h
  · rintro z ⟨hz, hz'⟩
    rw [(D.isPiece e).domain_eq]
    exact ⟨show ρ e < ε e * z 0 by linarith, hK hz'⟩

/-- The sets over which norms are taken are closed. -/
theorem IsNormSet.isClosed (h : D.IsNormSet r i C) : IsClosed C := by
  obtain ⟨h, -⟩ | ⟨e, j, K, hK, -, rfl, rfl⟩ := h
  · exact h.isClosed
  · exact (isClosed_le continuous_const ((continuous_const_mul _).comp
      (continuous_fst.comp timeEquiv.symm.continuous))).inter
        (hK.isClosed.preimage (continuous_snd.comp timeEquiv.symm.continuous))

namespace Model

variable [LindelofSpace W] [T2Space W] {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} {m : D.Model ho hA S δ} [MeasurableSpace W]
  [BorelSpace W] [Finite κ] (hδ : 0 ≤ δ) (hr : 0 < r) {k : ℕ} {ψ : ℕ → FrameOneForm A}
  {u : FrameOneForm A}

include hδ hr

omit hδ [LindelofSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W] [Finite κ] in
/-- Smooth limits in `L²_k` over the charts. -/
private theorem tendsto_eLpNorm_sub (h : IsSobolevLimit P (D.IsNormSet r) k ψ u)
    (hu : P.IsOneForm u) (hC : D.IsNormSet r i C) {j : ℕ} (hj : j ≤ k) : Tendsto (fun n =>
      eLpNorm (iteratedFDeriv ℝ j ((ψ n - u) i)) 2 (volume.restrict C)) atTop (𝓝 0) := by
  have h1 (n : ℕ × ℕ) : (ψ n.1 - u) i - (ψ n.2 - u) i = ψ n.1 i - ψ n.2 i :=
    sub_sub_sub_cancel_right _ _ _
  have h2 {C : Set (Coord 4)} (hC : D.IsNormSet r i C) : Tendsto (fun n : ℕ × ℕ =>
      normSq 0 j C ((ψ n.1 - u) i - (ψ n.2 - u) i)) atTop (𝓝 0) := by
    simp only [h1, normSq_zero]
    exact (tendsto_sum_iff (w := fun n : ℕ × ℕ => ψ n.1 i - ψ n.2 i)).2 fun j' hj' =>
      h.tendsto_sub hC j' (hj'.trans hj)
  have h3 := tendsto_normSq_zero (A.isOpen_domain i) (hC.subset hr) hC.isClosed.measurableSet
    (fun n => contDiffOn_pi.2 (((oneForms P).sub_mem (h.mem n).1 hu).1 i))
      (fun z _ => by simpa using (h.tendsto_apply i z).sub_const (u i z))
        (fun K hK hKc => h2 (.inl ⟨hKc, hK⟩)) (h2 hC)
  simp only [normSq_zero] at h3
  exact (tendsto_sum_iff (w := fun n => (ψ n - u) i)).1 h3 j le_rfl

/-- **Smooth limits in `L²_k`** over the orbifold. -/
theorem tendsto_orderSize_sub (h : IsSobolevLimit P (D.IsNormSet r) k ψ u) (hu : P.IsOneForm u)
    {j : ℕ} (hj : j ≤ k) : Tendsto (fun n =>
      eLpNorm (m.bundle.forms.orderSize j (m.read (ψ n) - m.read u)) 2 m.frame.volume) atTop
        (𝓝 0) := by
  let d (n : ℕ) : oneForms P := ⟨ψ n - u, (oneForms P).sub_mem (h.mem n).1 hu⟩
  have h1 := ((m.isFamily_read hδ).tendsto_iff_isNormSet hδ j hr (l := atTop) (u := d)).2
    fun i C hC j' hj' => tendsto_eLpNorm_sub hr h hu hC (hj'.trans hj)
  refine tendsto_sq_iff.1 (h1.congr fun n => ?_)
  rw [← m.read_sub]
  exact (eLpNorm_sq _ _).symm

variable {Q : Perturbation m.bundle}
  {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
  (hQ : m.IsTermOf Q.toFun V) (h0 : ∀ e t C, ε e * t ≤ ρ e + δ → V e t C = 0)
  (hV : ∀ e t C, (N e).bundle.IsConnection C → (N e).bundle.IsOneForm (V e t C))

include hQ h0 hV

/-- The left side tends to zero over the bifold and over the orbifold. -/
private theorem tendsto_equation_iff {B : ℕ → FrameOneForm A} (hB : ∀ n, P.IsConnection (B n))
    {v : ℕ → FrameTwoForm A} (hv : ∀ n, (0, v n) ∈ selfDualPairs g P ∧ D.IsLeftSide V (B n) (v n)) :
    Tendsto (fun n => eLpNorm (Q.equation (m.read (B n - m.form))) 2 m.frame.volume) atTop (𝓝 0) ↔
      ∀ i C, D.IsNormSet r i C →
        Tendsto (fun n => eLpNorm (v n i) 2 (volume.restrict C)) atTop (𝓝 0) := by
  have h1 (n : ℕ) : Q.equation (m.read (B n - m.form)) = m.readValue (0, v n) :=
    (m.isLeftSide_iff (hB n) hδ hQ h0 hV (hv n).1 rfl).1 (hv n).2
  refine Iff.trans ?_ (((m.isFamily_readValue hδ).tendsto_iff_isNormSet hδ 0 hr (l := atTop)
    (u := fun n => ⟨(0, v n), (hv n).1⟩)).trans (forall₃_congr fun i C hC => ?_))
  · rw [← tendsto_sq_iff]
    refine tendsto_congr fun n => ?_
    rw [h1]
    exact PropertyP.eLpNorm_pow_eq_lintegral _ _ 2
  · simp only [Nat.le_zero, forall_eq]
    refine tendsto_congr fun n => eLpNorm_congr_norm_ae (.of_forall fun z => ?_)
    rw [norm_iteratedFDeriv_zero, Prod.norm_mk]
    simp

variable (hδr : δ < r) (hc : ∀ e, (S e).IsCritical 0) {B₀ : FrameOneForm A}
  (hB₀ : P.IsConnection B₀) (hB₀' : D.TendsTo B₀ (fun e => (N e).form) r) (hk : 3 ≤ k)

omit hδ hQ h0 hV in
include hc hB₀ hB₀' in
/-- Connections with critical limits are bounded. -/
private theorem exists_norm_read_le : ∃ K, ∀ x, ‖m.read (B₀ - m.form) x‖ ≤ K :=
  (m.read_mem_withLimits hB₀ (fun e => (N e).isConnection) (X := fun e => ⟨0, hc e⟩)
    (fun e => by rw [sub_self, toForm_zero]) hr hB₀').1

include hδr hc hB₀ hB₀' hk

/-- **Solutions of class `L²_k` have smooth transforms**: a gauge transformation of determinant one
carries each solution with nondegenerate limits to a smooth one, which tends to the same limits
exponentially. -/
theorem exists_carries_solves [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ∞ W] [BoundarylessManifold I W]
    {v : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas}
    (hS : ∀ e, (N e).IsTermOf (S e) (v e)) (hSl : ∀ e, (S e).IsLocal) (hSr : ∀ e, (S e).IsRegular)
    {r' : ℝ} (hr' : 0 ≤ r') (hfar : ∀ e t, ρ e + δ + r' < ε e * t → V e t = v e)
    (hW : ∀ x : W, ¬IsCompact (connectedComponent x)) {B : FrameOneForm A}
    (h : IsSobolevSolution g P (D.IsNormSet r) (D.IsLeftSide V) k B₀ B) :
    ∃ C q, P.IsConnection C ∧ IsGaugeTransformation P q ∧
      Carries (fun i x => conjTurn (q i x)) B C ∧ D.Solves V C ∧
        D.TendsTo C (fun e => (N e).form) r := by
  have : SigmaCompactSpace W := D.sigmaCompactSpace
  have : SigmaCompactSpace (Bifold A) := this
  have hu := isOneForm_sub hB₀ m.isConnection
  obtain ⟨K, hK⟩ := exists_norm_read_le (m := m) hr hc hB₀ hB₀'
  -- approximations by smooth connections
  obtain ⟨ψ, hψ⟩ := h.exists_isSobolevLimit
  obtain ⟨w, hw, hw'⟩ := m.exists_isSobolevLimit hδ hr hu
    ((tendsTo_iff (fun e t ht => m.isConstantAfter e t ht) hδr).1 hB₀')
  have hcs {ψ : ℕ → FrameOneForm A} {u : FrameOneForm A}
      (h : IsSobolevLimit P (D.IsNormSet r) k ψ u) (n : ℕ) :
      m.bundle.IsConnection (m.read (ψ n)) ∧ HasCompactSupport (m.read (ψ n)) :=
    ⟨m.isConnection_read (h.mem n).1, (m.hasCompactSupport_read_iff hδ (h.mem n).1).2 (h.mem n).2⟩
  have hψB (n : ℕ) : P.IsConnection (B₀ + ψ n) := isConnection_add hB₀ (hψ.mem n).1
  have hψu := m.tendstoUniformly_read hδ hr hψ hk
  have hwu := m.tendstoUniformly_read hδ hr (hw k) hk
  have hsum : m.read (B - m.form) = m.read (B - B₀) + m.read (B₀ - m.form) := by
    rw [← sub_add_sub_cancel B B₀ m.form]
    exact map_add m.readMap _ _
  have hψs (n : ℕ) : m.read (B₀ + ψ n - m.form) = m.read (ψ n) + m.read (B₀ - m.form) := by
    rw [add_sub_right_comm, add_comm]
    exact map_add m.readMap _ _
  -- the left side of the equation tends to zero
  choose v' hv' using fun n => m.exists_isLeftSide (hψB n) hδ hQ h0 hV
  have h1 := (tendsto_equation_iff hδ hr hQ h0 hV hψB hv').2 (h.tendsto_leftSide hψ hv')
  obtain ⟨R, hR⟩ := exists_eventually_norm_le (f := fun n => m.read (ψ n) + m.read (B₀ - m.form))
    (g := m.read (B - B₀) + m.read (B₀ - m.form))
    (hψu.add (Metric.tendstoUniformly_iff.2 fun ε hε => .of_forall fun n x => by simpa using hε))
      fun n => by
        obtain ⟨L, hL⟩ := (hcs hψ n).2.norm.exists_bound_of_continuous
          (hcs hψ n).1.1.continuous_norm
        exact ⟨L + K, fun x => norm_add_le_of_le ((norm_norm _).symm.trans_le (hL x)) (hK x)⟩
  have h2 := Q.tendsto_equation_add (R := max R 1) (fun n => m.isConnection_read
    (isOneForm_sub (hψB n) m.isConnection)) (fun n => (hcs (hw k) n).1.sub (m.isConnection_read hu))
      (hR.mono fun n hn x => (hψs n ▸ hn x).trans (le_max_left _ _))
        ((Metric.tendstoUniformly_iff.1 hwu 1 one_pos).mono fun n hn x => by
          have h2 := (hn x).le
          rw [dist_comm, dist_eq_norm] at h2
          exact h2.trans (le_max_right _ _)) (hw' 1) h1
  have h3 (n : ℕ) : m.read (B₀ + ψ n - m.form) + (m.read (w n) - m.read (B₀ - m.form)) =
      0 + (m.read (ψ n) + m.read (w n)) := by
    rw [hψs]
    abel
  simp only [h3] at h2
  -- the smooth solution
  have h4 (x : Bifold A) (hx : r' < m.ends.time x) : Q.equation 0 x = 0 := by
    have hx0 := hr'.trans_lt hx
    obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq hx0
    rw [m.ends.isEndSystem.apply_map e p hp] at hx hx0
    exact (QuaternionBundle.End.IsConstantAfter.equation_eq_zero (e := m.ends.toEnd e)
      (x := ⟦⟨0, hc e⟩⟧) ⟨⟨0, hc e⟩, rfl, fun _ _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl)⟩
        (hQ.isSliceTermAfter hδ hS hr' hfar e) QuaternionBundle.isConnection_zero hx0 hx hx0).1
  have h5 (U : Set (Bifold A)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ y ∈ U, 0 < m.ends.time y := by
    by_contra! h5
    obtain ⟨x, hx⟩ := hne
    exact hW x ((m.ends.isEndSystem.isCompact_le 0).of_isClosed_subset isClosed_connectedComponent
      ((hU.connectedComponent_subset hx).trans h5))
  have h6 : Tendsto (fun n : ℕ × ℕ => ∫⁻ x, m.bundle.forms.orderSize 2 (m.read (ψ n.1) +
      m.read (w n.1) - (m.read (ψ n.2) + m.read (w n.2))) x ^ 2 ∂m.frame.volume) atTop (𝓝 0) := by
    have h6 (n : ℕ × ℕ) : m.read (ψ n.1) + m.read (w n.1) - (m.read (ψ n.2) + m.read (w n.2)) =
        m.read (ψ n.1) - m.read (ψ n.2) + (m.read (w n.1) - m.read (w n.2)) := by abel
    simp only [h6]
    exact tendsto_orderSize_add (fun n => ((hcs hψ n.1).1.sub (hcs hψ n.2).1).1)
      (fun n => ((hcs (hw k) n.1).1.sub (hcs (hw k) n.2).1).1)
        (m.tendsto_orderSize hδ hr hψ (by omega)) (m.tendsto_orderSize hδ hr (hw k) (by omega))
  obtain ⟨A', p, hA', hA'Y, hp⟩ := Q.exists_isSolution_of_tendstoUniformly m.ends
    (B := fun e => ⟨0, hc e⟩) (A₀ := 0) h5
      (fun e f hf hf0 h => (hSr e).eq_zero_of_covForm (hc e) ⟨hf, .of_compactSpace f, hf0⟩ h)
      (by simp) ⟨QuaternionBundle.isConnection_zero, 0, fun _ _ _ _ =>
        PiLp.ext (Fin.cases rfl fun _ => rfl)⟩ ⟨r', h4⟩
          (fun n => (hcs hψ n).1.add (hcs (hw k) n).1) (fun n => (hcs hψ n).2.add (hcs (hw k) n).2)
            (hψu.add hwu) h6 h2
  obtain ⟨p', hp', C, hC, hCp, hCt⟩ := m.exists_tendsTo_of_mem_near_components hSl hSr
    hA'.isConnection (fun e => (N e).isConnection)
      (fun e => ((congrArg (toForm (N e).metric (N e).convex_domain) (sub_self _)).trans
        (toForm_zero _ _)).symm) hA'Y
      (fun e => ⟨_, (hQ.isSliceTermAfter hδ hS hr' hfar e).isSolutionAfter hA'⟩) hr
  rw [zero_add, ← hsum] at hp
  obtain ⟨q, hq, hqC⟩ := m.exists_isGaugeTransformation hC hψB (fun i K hK hKc => by
    have h7 : TendstoUniformlyOn (fun _ : ℕ => B₀ i) (B₀ i) atTop K :=
      fun u hu => .of_forall fun _ x _ => refl_mem_uniformity hu
    simpa using! h7.add (m.tendstoUniformlyOn hδ hr hψ hk hKc hK))
      (hp.trans (hCp ▸ QuaternionBundle.isWeakGauge_gaugeTransform hp'))
  exact ⟨C, q, hC, hq, hqC, (m.isSolution_read_iff hδ hQ h0 hV hC).1
    (hCp ▸ Perturbation.isSolution_gaugeTransform hA' hp'), hCt⟩

/-- **Smooth solutions** are solutions of class `L²_k`. -/
theorem isSobolevSolution {C : FrameOneForm A} (hC : P.IsConnection C) (hCs : D.Solves V C)
    (hCt : D.TendsTo C (fun e => (N e).form) r) :
    IsSobolevSolution g P (D.IsNormSet r) (D.IsLeftSide V) k B₀ C := by
  have hu := isOneForm_sub hC hB₀
  have hexp : D.IsExpSmall (C - B₀) r := by
    have h1 {B : FrameOneForm A} (hB : P.IsConnection B) (h : D.TendsTo B (fun e => (N e).form) r) :
        m.read (B - m.form) ∈ m.ends.decayingForms := by
      have h1 := isOneForm_sub hB m.isConnection
      exact ⟨m.isConnection_read h1, (m.isExpSmall_iff h1 hr).1
        ((tendsTo_iff (fun e t ht => m.isConstantAfter e t ht) hδr).1 h)⟩
    refine (m.isExpSmall_iff hu hr).2 ?_
    have h2 := (m.ends.decayingForms.sub_mem (h1 hC hCt) (h1 hB₀ hB₀')).2
    rwa [← m.read_sub, sub_sub_sub_cancel_right] at h2
  refine ⟨(m.exists_isSobolevLimit hδ hr hu hexp).imp fun ψ h => h.1 k, fun {ψ v} hψ hv =>
    (tendsto_equation_iff hδ hr hQ h0 hV (fun n => isConnection_add hB₀ (hψ.mem n).1) hv).1 ?_⟩
  obtain ⟨K, hK⟩ := exists_norm_read_le (m := m) hr hc hC hCt
  have hCm := m.isConnection_read (isOneForm_sub hC m.isConnection)
  have h1 : Q.equation (m.read (C - m.form)) = 0 :=
    (Perturbation.isSolution_iff.1 ((m.isSolution_read_iff hδ hQ h0 hV hC).2 hCs)).2
  have h2 := Q.tendsto_equation_add (R := max K 1) (a := fun _ => m.read (C - m.form))
    (fun _ => hCm) (fun n => (m.isConnection_read (hψ.mem n).1).sub (m.isConnection_read hu))
      (.of_forall fun _ x => (hK x).trans (le_max_left _ _))
        ((Metric.tendstoUniformly_iff.1 (m.tendstoUniformly_read hδ hr hψ hk) 1 one_pos).mono
          fun n hn x => by
            have h2 := (hn x).le
            rw [dist_comm, dist_eq_norm] at h2
            exact h2.trans (le_max_right _ _)) (tendsto_orderSize_sub hδ hr hψ hu (by omega))
              (by simp [h1])
  refine h2.congr fun n => ?_
  have h3 : C - m.form + (ψ n - (C - B₀)) = B₀ + ψ n - m.form := by abel
  rw [← m.read_sub, ← h3]
  exact congrArg (fun a => eLpNorm (Q.equation a) 2 m.frame.volume) (map_add m.readMap _ _).symm

end Model

end Official.BifoldEnds

end FurtherProofs.Orbifold
