/-
The perturbed equation of anti-self-duality on connections of a Sobolev class.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.FurtherProofs.Excision.CobordismOperator
import Canon.Lemmas.FurtherProofs.Excision.SobolevConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EquationBound

/-!
# The equation on connections of a Sobolev class

The left hand side `F⁺ + V` of the equation of a cobordism is that of a perturbed equation over its
orbifold.  So it is continuous from bounded sets of connections of class `L²_1` to `L²`, and it
extends to the connections of a Sobolev class.

## Main results

* `FarTopology.Excision.CobordismData.tendsto_orderSize_iff`: the norms in `L²_k`.
* `FarTopology.Excision.CobordismData.tendsto_equation_iff`: the left hand side in `L²`.
* `FarTopology.Excision.CobordismData.tendsto_leftSide_congr`: its continuity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter MeasureTheory InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace selfDualForm)
open private readValue_perturb from Canon.Lemmas.FurtherProofs.Excision.CobordismOperator

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}
  {Q : Perturbation m.bundle} (hδ : δ = 1) (hQ : m.IsTermOf Q.toFun (E.endTerm α β))
  {B : FrameOneForm E.atlas} (hB : c.bundle.IsConnection B)

/-- **The norms** of sections over the orbifold and over the parts of the charts. -/
theorem tendsto_orderSize_iff (hδ : 0 ≤ δ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ι : Type*} {F : MetricBundle m.frame V} {s : ι → Bifold E.atlas → V}
    {f : E.atlas.Index → ι → Coord 4 → G} (h : m.IsFamily F s f) (k : ℕ) {τ : Type*} {l : Filter τ}
    {u : τ → ι} : Tendsto (fun n => ∫⁻ x, F.orderSize k (s (u n)) x ^ 2 ∂m.frame.volume) l (𝓝 0) ↔
      ∀ i C, CovariantNorm.IsPart E.leftEnd E.rightEnd i C →
        Tendsto (fun n => normSq 0 k C (f i (u n))) l (𝓝 0) := by
  have h1 (C : Set (Coord 3)) : {z : Coord 4 | 2 ≤ -1 * z 0 ∧ spacePart z ∈ C} =
      {z | z 0 ∈ Iic (-2) ∧ spacePart z ∈ C} := by
    ext z
    simp [le_neg]
  have h2 (C : Set (Coord 3)) : {z : Coord 4 | 2 ≤ 1 * z 0 ∧ spacePart z ∈ C} =
      {z | z 0 ∈ Ici 2 ∧ spacePart z ∈ C} := by
    simp
  simp only [SobolevLimits.normSq_zero]
  rw [h.tendsto_iff hδ k (r := fun _ => 2) fun e => one_lt_two]
  constructor
  · rintro ⟨h3, h4⟩ i C (⟨hC, hC'⟩ | ⟨hC, hC'⟩ | ⟨hC, hC'⟩)
    · exact h3 _ _ hC hC'
    · exact h1 _ ▸ h4 (.inl 0) _ _ hC hC'
    · exact h2 _ ▸ h4 (.inr 0) _ _ hC hC'
  · refine fun h3 => ⟨fun i C hC hC' => h3 i C (.compact hC hC'), ?_⟩
    rintro (e | e) i C hC hC'
    · exact (h1 C).symm ▸ h3 _ _ (.left hC hC')
    · exact (h2 C).symm ▸ h3 _ _ (.right hC hC')

include hδ hQ hB

/-- **The equation** over the orbifold. -/
theorem exists_readValue_eq_equation : ∃ v : SelfDualPair E.metric c.bundle,
    m.readValue v = Q.equation (m.read (B - m.form)) ∧ v.1.1 = 0 ∧
      ∀ i, ∀ z ∈ E.atlas.domain i, v.1.2 i z = E.leftSide α β c B i z := by
  have ha := m.isConnection_read (GaugeAnalysis.isOneForm_sub hB m.isConnection)
  set a := m.read (B - m.form)
  have h0 : ∀ x k, (selfDualForm (m.bundle.selfDualCurvature a) x k).re = 0 := fun x =>
    Fin.cases rfl fun k => by
      simp [selfDualForm, QuaternionBundle.selfDualCurvature, FurtherProofs.PropertyP.selfDual,
        QuaternionBundle.re_curvature ha.2 (ha.1.isDiffAt x)]
  obtain ⟨v, hv⟩ := m.exists_readValue_eq (m.bundle.isSmooth_selfDualCurvature ha.1) h0
  set β₀ : FrameTwoForm E.atlas := fun i => (E.atlas.domain i).indicator (curvature B i)
  have hβ₀ : c.bundle.IsTwoForm β₀ := isTwoForm_curvature E.metric E.isOriented E.isConvex hB
  have h1 {i : E.atlas.Index} {z : Coord 4} (hz : z ∈ E.atlas.domain i) (μ ν : Fin 4) :
      v.1.2 i z μ ν = selfDual E.metric (curvature B) i z μ ν := by
    rw [← v.2.2.2 i z hz μ ν]
    refine ((m.readValue_succ_eq_iff (w := (0, β₀)) v.2.2.1 hβ₀ hz).1 (fun k => ?_) μ ν).trans ?_
    · have h2 := m.isBundleMap.selfDualCurvature_eq (fun x _ =>
        m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x))
          (mem_univ (E.atlas.chart i z : Bifold E.atlas)) ((isSmooth_toForm E.metric E.isOriented
            E.isConvex m.isConnection (GaugeAnalysis.isOneForm_sub hB m.isConnection)).isDiffAt _) k
      simp only [Pi.zero_apply, add_zero] at h2
      rw [hv]
      refine (h2.trans (congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_))).trans
        (m.readValue_apply_succ (0, β₀) (E.atlas.chart i z) k).symm
      refine congrArg (FurtherProofs.PropertyP.selfDual · l) (funext₂ fun j k => ?_)
      rw [toTwoForm_congr E.metric E.isConvex (β' := curvature B) fun i x hx =>
        indicator_of_mem hx _]
      exact curvature_toForm E.metric E.isOriented E.isConvex m.isConnection hB j k _
    · simp only [selfDual, β₀, indicator_of_mem hz]
  obtain ⟨h₁, h₂, hs, -⟩ := E.isEndsForm_perturb hα hβ hB
  refine ⟨⟨(0, v.1.2), h₁, v.2.2⟩ + ⟨(0, E.perturb α β c B), h₁, h₂, hs⟩, ?_, add_zero _,
    fun i z hz => congrArg (· + _) (funext₂ (h1 hz))⟩
  refine (m.readValue_add (0, v.1.2) (0, E.perturb α β c B)).trans
    (congrArg₂ (· + ·) (funext fun x => PiLp.ext (Fin.cases ?_ fun k => ?_))
      (readValue_perturb hδ hQ hB))
  · exact (m.readValue_apply_zero (0, v.1.2) x).trans (neg_eq_zero.2
      ((congrArg (m.turn x).symm (map_zero ParallelFrame.spinCLM)).trans (map_zero _)))
  · rw [← hv, m.readValue_apply_succ, m.readValue_apply_succ]

omit hB in
/-- Connections at which the equation tends to zero in `L²`. -/
theorem tendsto_equation_iff {ι : Type*} {l : Filter ι} {B : ι → FrameOneForm E.atlas}
    (hB : ∀ n, c.bundle.IsConnection (B n)) :
    Tendsto (fun n => eLpNorm (Q.equation (m.read (B n - m.form))) 2 m.frame.volume) l (𝓝 0) ↔
      ∀ i D, CovariantNorm.IsPart E.leftEnd E.rightEnd i D →
        Tendsto (fun n => normSq 0 0 D (E.leftSide α β c (B n) i)) l (𝓝 0) := by
  choose v hv h0 h1 using fun n => exists_readValue_eq_equation hδ hQ (hB n)
  have hδ' : 0 ≤ δ := hδ ▸ zero_le_one
  refine Iff.trans ?_ ((tendsto_orderSize_iff hδ' (m.isFamily_readValue hδ') 0 (l := l)
    (u := v)).trans (forall₃_congr fun i C hC => ?_))
  · have h2 (n : ι) : ∫⁻ x, m.bundle.values.orderSize 0 (m.readValue (v n)) x ^ 2 ∂m.frame.volume =
        eLpNorm (Q.equation (m.read (B n - m.form))) 2 m.frame.volume ^ 2 := by
      rw [← hv]
      exact (FurtherProofs.PropertyP.eLpNorm_pow_eq_lintegral _ _ 2).symm
    simp only [h2]
    refine ⟨fun h => by simpa using ENNReal.Tendsto.pow (n := 2) h, fun h => ?_⟩
    have h3 := h.ennrpow_const ((2 : ℕ) : ℝ)⁻¹
    simp only [ENNReal.pow_rpow_inv_natCast two_ne_zero] at h3
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  · refine tendsto_congr fun n => ?_
    rw [CovariantNorm.normSq_zero_zero, CovariantNorm.normSq_zero_zero]
    refine setLIntegral_congr_fun hC.measurableSet fun z hz => ?_
    beta_reduce
    rw [h1 n i z (hC.subset hz), show (v n).1.1 i z = 0 from congrFun₂ (h0 n) i z,
      enorm_eq_nnnorm, Prod.nnnorm_mk, nnnorm_zero, max_eq_right zero_le, enorm_eq_nnnorm]

omit hB in
/-- **The equation is continuous** on bounded sets, from `L²_1` to `L²`. -/
theorem tendsto_leftSide_congr {ι : Type*} {l : Filter ι} {B B' : ι → FrameOneForm E.atlas}
    (hB : ∀ n, c.bundle.IsConnection (B n)) (hB' : ∀ n, c.bundle.IsConnection (B' n)) {R : ℝ≥0}
    (hR : ∀ n x, ‖m.read (B n - m.form) x‖ ≤ R) (hR' : ∀ n x, ‖m.read (B' n - B n) x‖ ≤ R)
    (h : ∀ i D, CovariantNorm.IsPart E.leftEnd E.rightEnd i D →
      Tendsto (fun n => normSq 0 1 D (B' n i - B n i)) l (𝓝 0))
    (h0 : ∀ i D, CovariantNorm.IsPart E.leftEnd E.rightEnd i D →
      Tendsto (fun n => normSq 0 0 D (E.leftSide α β c (B n) i)) l (𝓝 0)) {i : E.atlas.Index}
    {D : Set (Coord 4)} (hD : CovariantNorm.IsPart E.leftEnd E.rightEnd i D) :
    Tendsto (fun n => normSq 0 0 D (E.leftSide α β c (B' n) i)) l (𝓝 0) := by
  refine (tendsto_equation_iff hδ hQ hB').1 ?_ i D hD
  have h1 := (tendsto_equation_iff hδ hQ hB).2 h0
  obtain ⟨C, hC⟩ := Q.exists_eLpNorm_equation_sub_le R
  have h2 (n : ι) : c.bundle.IsOneForm (B' n - B n) := GaugeAnalysis.isOneForm_sub (hB' n) (hB n)
  have hδ' : 0 ≤ δ := hδ ▸ zero_le_one
  have h3 := (tendsto_orderSize_iff hδ' (m.isFamily_read hδ') 1 (l := l)
    (u := fun n => ⟨B' n - B n, h2 n⟩)).2 h
  have h4 : Tendsto (fun n => eLpNorm (m.bundle.forms.orderSize 1 (m.read (B' n - B n))) 2
      m.frame.volume) l (𝓝 0) := by
    have h4 := h3.ennrpow_const ((2 : ℕ) : ℝ)⁻¹
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h4
    refine h4.congr fun n => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp
  have h5 := h1.add (ENNReal.Tendsto.const_mul (a := C) h4 (.inr ENNReal.coe_ne_top))
  rw [mul_zero, add_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
    fun n => ?_
  have h6 : m.read (B' n - m.form) = m.read (B n - m.form) + m.read (B' n - B n) := by
    rw [← sub_eq_iff_eq_add', ← m.read_sub, sub_sub_sub_cancel_right]
  have ha := m.isConnection_read (GaugeAnalysis.isOneForm_sub (hB n) m.isConnection)
  have hb := m.isConnection_read (h2 n)
  have hm {a : Bifold E.atlas → FormSpace} (ha : m.bundle.IsConnection a) :
      AEStronglyMeasurable (Q.equation a) m.frame.volume :=
    ((m.bundle.isSmooth_selfDualCurvature ha.1).add
      (Q.isSmooth ha)).stronglyMeasurable.aestronglyMeasurable
  rw [h6, ← sub_add_cancel (Q.equation _) (Q.equation (m.read (B n - m.form)))]
  refine (eLpNorm_add_le ((hm (ha.add hb)).sub (hm ha)) (hm ha) one_le_two).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (hC _ _ ha hb (hR n) (hR' n))

end FarTopology.Excision.CobordismData
