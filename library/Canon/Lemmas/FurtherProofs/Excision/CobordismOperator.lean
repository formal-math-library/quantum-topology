/-
The linearised operator of a cobordism over its orbifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.FurtherProofs.Excision.CobordismEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PointwiseDerivative
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinearSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies

/-!
# The linearised operator of a cobordism

The linearised operator of a cobordism with data of singular instanton homology acts on smooth
one-forms.  It is the linearised equation over the orbifold with two ends, and it is continuous in
the norm of class `C¹`.

## Main results

* `FarTopology.Excision.CobordismData.readValue_operator`: the operator over the orbifold.
* `FarTopology.Excision.CobordismData.operator_mem`: its values.
* `FarTopology.Excision.CobordismData.tendsto_operator_sub`: its continuity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

private theorem coe_mul_coe_div_le (C ε : ℝ≥0) : (C : ℝ≥0∞) * (ε / (C + 1) : ℝ≥0) ≤ ε := by
  rw [← ENNReal.coe_mul, ← mul_div_assoc]
  refine ENNReal.coe_le_coe.2 ((div_le_iff₀ (by positivity)).2 ?_)
  rw [mul_comm]
  exact mul_le_mul' le_rfl le_self_add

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
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ} {Q : Perturbation m.bundle}
  (hδ : δ = 1) (hQ : m.IsTermOf Q.toFun (E.endTerm α β)) {B : FrameOneForm E.atlas}
  (hB : c.bundle.IsConnection B)

omit [MeasurableSpace W] [BorelSpace W] in
variable (m) in
/-- The values at a point and the components there. -/
private theorem exists_valueAt_eq {i : E.atlas.Index} {z : Coord 4} (hz : z ∈ E.atlas.domain i) :
    ∃ (L : FormSpace →L[ℝ] End3 × (Fin 4 → Fin 4 → End3))
      (L' : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] FormSpace),
        ∀ v : SelfDualPair E.metric c.bundle,
          valueAt v.1 i z = L (m.readValue v (E.atlas.chart i z)) ∧
            m.readValue v (E.atlas.chart i z) = L' (valueAt v.1 i z) := by
  obtain ⟨ψ, L, L', -, -, -, -, h⟩ := m.isReadAt_readValue hz
  obtain ⟨h1, h⟩ := h.self_of_nhds
  set k := m.frame.cover.index (OrbifoldSpace.lift (E.atlas.chart i z : Bifold E.atlas))
  have h2 (v : SelfDualPair E.metric c.bundle) : m.bundle.values.cover.read k
      (m.readValue v ∘ OrbifoldSpace.proj) (ψ z) =
        m.bundle.values.cover.turn k (ψ z) (m.readValue v (E.atlas.chart i z)) :=
    congrArg (fun x => m.bundle.values.cover.turn k (ψ z) (m.readValue v x)) h1
  refine ⟨L z ∘L (m.bundle.values.cover.turn k (ψ z)).toContinuousLinearEquiv,
    (m.bundle.values.cover.turn k (ψ z)).symm.toContinuousLinearEquiv ∘L L' z, fun v => ⟨?_, ?_⟩⟩
  · exact (h v).1.trans (congrArg (L z) (h2 v))
  · exact (LinearIsometryEquiv.eq_symm_apply _).2 ((h2 v).symm.trans (h v).2)

include hδ hQ hB

/-- **The perturbation** over the orbifold. -/
private theorem readValue_perturb :
    m.readValue (0, E.perturb α β c B) = Q.toFun (m.read (B - m.form)) := by
  obtain ⟨h₁, h₂, hs, h0, hl', hr'⟩ := E.isEndsForm_perturb hα hβ hB
  have h1 (e : Fin 1 ⊕ Fin 1) {t : ℝ} (ht : 1 < Sum.elim (fun _ => -1) (fun _ => 1) e * t) :
      toForm (E.slices α β e).metric (E.slices α β e).convex_domain
        ((2 : ℝ) • timeContraction ((E.bifoldEnds hα hβ).index e) (E.perturb α β c B) t) =
      toForm (E.slices α β e).metric (E.slices α β e).convex_domain (E.endTerm α β e t
        (slicePart ((E.bifoldEnds hα hβ).index e) B t)) := by
    refine toForm_congr _ _ fun i x hx => ?_
    rcases e with j | j
    · exact (congrArg ((2 : ℝ) • ·) (hl' i t (by linarith [show 1 < -1 * t from ht]) x hx).2).trans
        (smul_inv_smul₀ two_ne_zero _)
    · exact (congrArg ((2 : ℝ) • ·) (hr' i t (by linarith [show 1 < 1 * t from ht]) x hx).2).trans
        (smul_inv_smul₀ two_ne_zero _)
  have h2 {δ : ℝ} (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ) (hδ : 0 ≤ δ)
      (e : Fin 1 ⊕ Fin 1) {p : ℝ × (E.slices α β e).Slice}
      (hp : 0 < Sum.elim (fun _ => -1) (fun _ => 1) e * p.1) :
      m.readValue (0, E.perturb α β c B) ((m.ends.endAt e).map p) =
        liftForm (toForm (E.slices α β e).metric (E.slices α β e).convex_domain
          (E.endTerm α β e ((E.bifoldEnds hα hβ).time δ e p.1)
            (slicePart ((E.bifoldEnds hα hβ).index e) B
              ((E.bifoldEnds hα hβ).time δ e p.1))) p.2) := by
    have h3 : 1 < Sum.elim (fun _ => -1) (fun _ => 1) e *
        (E.bifoldEnds hα hβ).time δ e p.1 := by
      rw [BifoldEnds.sign_mul_time]
      linarith
    refine (m.readValue_map h₁ h₂ hs e hp).trans ?_
    rw [h1 e h3]
    exact PiLp.ext (Fin.cases ((congrArg Neg.neg (map_zero ParallelFrame.spinCLM)).trans neg_zero)
      fun _ => rfl)
  have h3 {δ : ℝ} (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ)
      {i : E.atlas.Index} {z : Coord 4} (hz : z ∈ E.atlas.domain i) :
      m.readValue (0, E.perturb α β c B) (E.atlas.chart i z) = 0 ↔ E.perturb α β c B i z = 0 := by
    obtain ⟨L, L', h⟩ := exists_valueAt_eq m hz
    obtain ⟨h3, h4⟩ := h ⟨_, h₁, h₂, hs⟩
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · rw [h5, map_zero] at h3
      exact congrArg Prod.snd h3
    · have h6 : valueAt (0, E.perturb α β c B) i z = 0 := Prod.ext rfl h5
      rw [h6, map_zero] at h4
      exact h4
  funext x
  by_cases hx : m.ends.time x ≤ 0
  · rw [(hQ B hB).1 x hx]
    obtain ⟨i, z, hz, rfl⟩ := E.atlas.exists_chart x
    refine (h3 m hz).2 ?_
    by_cases hi : ∀ e (p : ℝ × (E.slices α β e).Space),
      1 < Sum.elim (fun _ => -1) (fun _ => 1) e * p.1 →
        E.atlas.chart i z ≠ (E.bifoldEnds hα hβ).collar e p
    · refine (h0 i z hz ?_ ?_).2
      · rintro ⟨p, hp, hpz⟩
        exact hi (.inl 0) p (show 1 < -1 * p.1 by linarith [show p.1 < -1 from hp.1]) hpz.symm
      · rintro ⟨p, hp, hpz⟩
        exact hi (.inr 0) p (show 1 < 1 * p.1 by linarith [show 1 < p.1 from hp.1]) hpz.symm
    · push Not at hi
      obtain ⟨e, ⟨t, y⟩, ht, h⟩ := hi
      obtain ⟨δ', hδ', h4⟩ := exists_between (sub_pos.2 ht)
      obtain ⟨m'⟩ := BifoldEnds.nonempty_model (ho := E.isOriented) (hA := E.isConvex) (S := S)
        (D := E.bifoldEnds hα hβ) hB hδ'
      obtain ⟨s, rfl, h5⟩ := (E.bifoldEnds hα hβ).exists_time_eq δ' e t
      rw [← h3 m' hz, h, ← m'.map_eq e (s, y) (by linarith)]
      refine (h2 m' hδ'.le e (p := (s, y)) (by linarith)).trans ?_
      rw [E.endTerm_eq_zero, toForm_zero]
      · exact PiLp.ext (Fin.cases rfl fun _ => rfl)
      · have h6 := (m.time_collar_pos_iff (by linarith) e ht).not.1 (h ▸ hx.not_gt)
        linarith
  · obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (not_le.1 hx)
    have hp' := ((m.ends.endAt e).mem_source_map p).1 hp
    exact (h2 m (by linarith) e hp').trans ((hQ B hB).2 e p hp').symm

/-- **The derivative of the perturbation** over the orbifold. -/
private theorem exists_readValue_eq_deriv {u : FrameOneForm E.atlas} (hu : c.bundle.IsOneForm u) :
    ∃ v : SelfDualPair E.metric c.bundle,
      m.readValue v = Q.deriv (m.read (B - m.form)) (m.read u) ∧ v.1.1 = 0 ∧
        ∀ i, ∀ z ∈ E.atlas.domain i, ∀ μ ν,
          deriv (fun s : ℝ => E.perturb α β c (B + s • u) i z μ ν) 0 = v.1.2 i z μ ν := by
  have ha := m.isConnection_read (GaugeAnalysis.isOneForm_sub hB m.isConnection)
  have hb := m.isConnection_read hu
  have hs (s : ℝ) := GaugeAnalysis.isConnection_add hB (GaugeAnalysis.isOneForm_smul s hu)
  have h1 (s : ℝ) : m.readValue (0, E.perturb α β c (B + s • u)) =
      Q.toFun (m.read (B - m.form) + s • m.read u) := by
    rw [readValue_perturb hδ hQ (hs s), ← m.read_add_smul, sub_add_eq_add_sub]
  have h2 (x : Bifold E.atlas) := Q.hasDerivAt_line ha hb x
  simp only [← h1] at h2
  obtain ⟨v, hv⟩ := m.exists_readValue_eq (Q.isSmooth_deriv ha hb) (Q.re_deriv_apply ha hb)
  have h4 {i : E.atlas.Index} {z : Coord 4} (hz : z ∈ E.atlas.domain i) : HasDerivAt
      (fun s : ℝ => valueAt (0, E.perturb α β c (B + s • u)) i z) (valueAt v.1 i z) 0 := by
    obtain ⟨L, _, h⟩ := exists_valueAt_eq m hz
    have h5 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2 (E.atlas.chart i z))
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · exact (congrArg L (congrFun hv _)).symm.trans (h v).1.symm
    · obtain ⟨h₁, h₂, hs, -⟩ := E.isEndsForm_perturb hα hβ (hs s)
      exact (h ⟨_, h₁, h₂, hs⟩).1
  refine ⟨v, hv, funext₂ fun i z => ?_, fun i z hz μ ν => ?_⟩
  · by_cases hz : z ∈ E.atlas.domain i
    · exact ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4 hz)).unique
        (hasDerivAt_const _ _)
    · exact v.2.1.2.1 i z hz
  · have h5 := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h4 hz)
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h5 μ) ν).deriv

omit [MeasurableSpace W] [BorelSpace W] hδ hQ in
variable (m) in
/-- **The unperturbed operator** over the orbifold. -/
private theorem exists_readValue_eq_deformation {u : FrameOneForm E.atlas}
    (hu : c.bundle.IsOneForm u) : ∃ v : SelfDualPair E.metric c.bundle,
      m.readValue v = m.bundle.deformation (m.read (B - m.form)) (m.read u) ∧
        ∀ i, ∀ z ∈ E.atlas.domain i, covAdjoint E.metric B u i z = v.1.1 i z ∧
          ∀ μ ν, selfDual E.metric (covCurl B u) i z μ ν = v.1.2 i z μ ν := by
  have ha := m.isConnection_read (GaugeAnalysis.isOneForm_sub hB m.isConnection)
  have hb := m.isConnection_read hu
  obtain ⟨v, hv⟩ := m.exists_readValue_eq (MetricBundle.isSmooth_iff.2 fun x =>
    QuaternionBundle.isSmoothAt_deformation (ha.1.isSmoothAt x) (hb.1.isSmoothAt x))
      (QuaternionBundle.re_deformation_apply _ hb)
  refine ⟨v, hv, fun i z hz => ⟨?_, (m.deformation_read_succ_eq_iff hB hu v.2.2.1 v.2.2.2 hz).1
    fun a => by rw [hv]⟩⟩
  let w : SelfDualPair E.metric c.bundle :=
    ⟨(fun i => (E.atlas.domain i).indicator (covAdjoint E.metric B u i), v.1.2),
      isZeroForm_covAdjoint E.metric E.isOriented hB hu, v.2.2⟩
  have hw : m.readValue w = m.readValue v := by
    refine funext fun x => PiLp.ext (Fin.cases ?_ fun a => ?_)
    · rw [hv, m.deformation_read hB hu, m.readValue_apply_zero, m.readValue_apply_zero]
      exact congrArg (fun q => -(m.turn x).symm (ParallelFrame.spinCLM q))
        (indicator_of_mem (Over.coord_mem (OrbifoldSpace.lift x)) _)
    · rw [m.readValue_apply_succ, m.readValue_apply_succ]
  obtain ⟨L, _, h⟩ := exists_valueAt_eq m hz
  have h1 := (h w).1.trans ((congrArg L (congrFun hw (E.atlas.chart i z))).trans (h v).1.symm)
  exact (indicator_of_mem hz _).symm.trans (congrArg Prod.fst h1)

/-- **The linearised operator** over the orbifold. -/
private theorem exists_operator_eq {u : FrameOneForm E.atlas} (hu : c.bundle.IsOneForm u) :
    ∃ v : SelfDualPair E.metric c.bundle,
      linearised.operator E.metric B (E.perturb α β c) u = (-v.1.1, v.1.2) ∧ m.readValue v =
        m.bundle.deformation (m.read (B - m.form)) (m.read u) +
          Q.deriv (m.read (B - m.form)) (m.read u) := by
  obtain ⟨v, hv, h1⟩ := exists_readValue_eq_deformation m hB hu
  obtain ⟨w, hw, hw0, h2⟩ := exists_readValue_eq_deriv hδ hQ hB hu
  refine ⟨v + w, Prod.ext (funext₂ fun i z => ?_) (funext₂ fun i z => funext₂ fun μ ν => ?_),
    by rw [← hv, ← hw]; exact m.readValue_add v w⟩
  · by_cases hz : z ∈ E.atlas.domain i
    · refine (if_pos hz).trans (congrArg Neg.neg ((h1 i z hz).1.trans ?_))
      exact ((congrArg (v.1.1 i z + ·) (congrFun₂ hw0 i z)).trans (add_zero _)).symm
    · exact (if_neg hz).trans (((congrArg Neg.neg ((v + w).2.1.2.1 i z hz)).trans neg_zero).symm)
  · by_cases hz : z ∈ E.atlas.domain i
    · exact (if_pos hz).trans (congrArg₂ (· + ·) ((h1 i z hz).2 μ ν) (h2 i z hz μ ν))
    · exact (if_neg hz).trans (congrFun₂ ((v + w).2.2.1.2.1 i z hz) μ ν).symm

/-- **The linearised operator** on smooth one-forms is the linearised equation over the orbifold. -/
theorem readValue_operator {u : FrameOneForm E.atlas} (hu : c.bundle.IsOneForm u)
    (x : Bifold E.atlas) : m.readValue (-(linearised.operator E.metric B (E.perturb α β c) u).1,
      (linearised.operator E.metric B (E.perturb α β c) u).2) x =
        m.bundle.deformation (m.read (B - m.form)) (m.read u) x +
          Q.deriv (m.read (B - m.form)) (m.read u) x := by
  obtain ⟨v, hv, h⟩ := exists_operator_eq hδ hQ hB hu
  rw [hv, neg_neg]
  exact congrFun h x

/-- Its values are sections and self-dual two-forms. -/
theorem operator_mem {u : FrameOneForm E.atlas} (hu : c.bundle.IsOneForm u) :
    let v := linearised.operator E.metric B (E.perturb α β c) u
    c.bundle.IsZeroForm v.1 ∧ c.bundle.IsTwoForm v.2 ∧
      ∀ i, ∀ z ∈ E.atlas.domain i, ∀ μ ν, selfDual E.metric v.2 i z μ ν = v.2 i z μ ν := by
  obtain ⟨v, hv, -⟩ := exists_operator_eq hδ hQ hB hu
  rw [hv]
  exact ⟨isZeroForm_neg v.2.1, v.2.2⟩

omit [MeasurableSpace W] [BorelSpace W] hδ hQ hB in
variable (m) in
/-- Forms which tend to zero in the charts do so over the orbifold. -/
private theorem eventually_enorm_read_le {w : ℕ → FrameOneForm E.atlas}
    (hw : ∀ n, c.bundle.IsOneForm (w n)) (h : ∀ i, ∀ C ⊆ E.atlas.domain i, IsCompact C →
      TendstoUniformlyOn (fun n => w n i) 0 atTop C) {L : Set (Bifold E.atlas)} (hL : IsCompact L)
    {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x ∈ L, ‖m.read (w n) x‖ₑ ≤ ε := by
  refine hL.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s, ‖m.read (w n) x‖ₑ ≤ ε)
    (.of_forall fun _ _ => False.elim) (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => ?_) fun x _ => ?_
  · filter_upwards [hs, ht] with n h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  · obtain ⟨i, z, hz, rfl⟩ := E.atlas.exists_chart x
    obtain ⟨C, hC⟩ := (m.isReadAt_read hz).exists_orderSize_le
      (fun u => (m.isConnection_read u.2).1) 0
    obtain ⟨K, ⟨hKz, hK⟩, hKC⟩ := (compact_basis_nhds z).mem_iff.1
      (hC.and ((E.atlas.isOpen_domain i).mem_nhds hz))
    refine ⟨E.atlas.chart i '' interior K, mem_nhdsWithin_of_mem_nhds ((E.atlas.isOpen_image i _
      isOpen_interior fun y hy => (hKC (interior_subset hy)).2).mem_nhds
        ⟨z, mem_interior_iff_mem_nhds.2 hKz, rfl⟩), ?_⟩
    have h1 := Metric.tendstoUniformlyOn_iff.1 (h i K (fun y hy => (hKC hy).2) hK)
      (ε / (C + 1)) (by positivity)
    filter_upwards [h1] with n hn
    rintro _ ⟨y, hy, rfl⟩
    have h2 : ‖w n i y‖₊ ≤ ε / (C + 1) := by
      have h2 := (hn y (interior_subset hy)).le
      rw [Pi.zero_apply, dist_zero_left] at h2
      exact_mod_cast h2
    refine ((hKC (interior_subset hy)).1 ⟨w n, hw n⟩).trans ?_
    have h3 : ‖iteratedFDeriv ℝ 0 (w n i) y‖ₑ = ‖w n i y‖ₑ := by
      rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
    rw [zero_add, Finset.sum_range_one, h3]
    exact (mul_le_mul' le_rfl (enorm_le_coe.2 h2)).trans (coe_mul_coe_div_le C ε)

/-- **The operator is continuous** in `C¹`: sequences with the same limit have images with the same
limit. -/
theorem tendsto_operator_sub {u : FrameOneForm E.atlas} {v v' : ℕ → FrameOneForm E.atlas}
    (hv : ∀ n, c.bundle.IsOneForm (v n)) (hv' : ∀ n, c.bundle.IsOneForm (v' n)) (h : TendsToC1 v u)
    (h' : TendsToC1 v' u) (i : E.atlas.Index) (z : Coord 4) : Tendsto (fun n =>
      valueAt (linearised.operator E.metric B (E.perturb α β c) (v n)) i z -
        valueAt (linearised.operator E.metric B (E.perturb α β c) (v' n)) i z) atTop (𝓝 0) := by
  by_cases hz : z ∈ E.atlas.domain i
  · have ha := m.isConnection_read (GaugeAnalysis.isOneForm_sub hB m.isConnection)
    obtain ⟨L, _, hL⟩ := exists_valueAt_eq m hz
    have h1 {u : FrameOneForm E.atlas} (hu : c.bundle.IsOneForm u) :
        valueAt (linearised.operator E.metric B (E.perturb α β c) u) i z =
          valueAt (linearised.operator E.metric B (fun _ => 0) u) i z +
            L (Q.deriv (m.read (B - m.form)) (m.read u) (E.atlas.chart i z)) := by
      obtain ⟨w, hw, hw0, h2⟩ := exists_readValue_eq_deriv hδ hQ hB hu
      rw [← hw]
      refine Eq.trans (Prod.ext ?_ (funext₂ fun μ ν => ?_)) (congrArg _ (hL w).1)
      · exact ((congrArg (_ + ·) (congrFun₂ hw0 i z)).trans (add_zero _)).symm
      · simp only [valueAt, linearised.operator, if_pos hz, Prod.snd_add, Pi.add_apply, h2 i z hz,
          Pi.zero_apply, deriv_const, add_zero]
    have h2 (n : ℕ) : c.bundle.IsOneForm (v n - v' n) :=
      (oneForms c.bundle).sub_mem (hv n) (hv' n)
    have h3 : Tendsto (fun n => L (Q.deriv (m.read (B - m.form)) (m.read (v n - v' n))
        (E.atlas.chart i z))) atTop (𝓝 0) := by
      rw [← map_zero L]
      refine (L.continuous.tendsto 0).comp (tendsto_zero_iff_enorm_tendsto_zero.2 ?_)
      obtain ⟨K, hK, hKQ⟩ := Q.exists_enorm_deriv_le (E.atlas.chart i z)
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      obtain ⟨ε', hε', hε''⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      have h3 : 0 < ε' / (Q.majorant.bound + 1) := div_pos (ENNReal.coe_pos.1 hε') (by positivity)
      filter_upwards [eventually_enorm_read_le m h2 (fun i C hC hc =>
        sub_self (u i) ▸ (h i C hC hc).1.sub (h' i C hC hc).1) hK h3] with n hn
      exact (hKQ _ _ _ ha (m.isConnection_read (h2 n)) hn).trans
        ((coe_mul_coe_div_le _ _).trans hε''.le)
    have h4 := ((tendsto_operator (g := E.metric) hv h B i z).sub
      (tendsto_operator (g := E.metric) hv' h' B i z)).add h3
    rw [sub_self, zero_add] at h4
    refine h4.congr fun n => ?_
    have h5 : Q.deriv (m.read (B - m.form)) (m.read (v n)) =
        Q.deriv (m.read (B - m.form)) (m.read (v n - v' n)) +
          Q.deriv (m.read (B - m.form)) (m.read (v' n)) := by
      rw [← Q.deriv_add ha (m.isConnection_read (h2 n)) (m.isConnection_read (hv' n))]
      exact congrArg _ (eq_add_of_sub_eq (map_sub m.readMap _ _).symm)
    rw [h1 (hv n), h1 (hv' n), h5, add_sub_add_comm]
    exact congrArg₂ (· + ·) rfl (eq_sub_of_add_eq (map_add L _ _).symm)
  · refine tendsto_const_nhds.congr fun n => ?_
    simp [valueAt, linearised.operator, if_neg hz]

end FarTopology.Excision.CobordismData
