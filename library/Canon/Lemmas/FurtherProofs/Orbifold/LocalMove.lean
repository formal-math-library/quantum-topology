/-
Local diffeomorphisms over the identity of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.MoveClass
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegularIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame

/-!
# Local diffeomorphisms over the identity

A local diffeomorphism of the manifold over an orbifold may lie over the identity without being one
of the chosen moves.  If it keeps a point, then it is a move near this point.  So it identifies each
bundle with itself at the regular points, as the moves do.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_eventuallyEq_move`: it is a move near fixed points.
* `FurtherProofs.Orbifold.MetricFrame.eventuallyEq_id`: it is the identity near fixed points where
  its derivative is the identity.
* `FurtherProofs.Orbifold.MetricBundle.isIdentificationOn_of_isMove`: bundles are identified.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A differentiable function which near the points of a dense set is one of finitely many linear
maps is one of them. -/
private theorem exists_eventuallyEq_of_finite {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : P → Q} (hf : ContDiffAt ℝ 1 f 0)
    {S : Set (P →L[ℝ] Q)} (hS : S.Finite) {D : Set P} (hD : ∀ᶠ z in 𝓝 0, z ∈ closure D)
    (h : ∀ᶠ z in 𝓝[D] 0, ∃ L ∈ S, f =ᶠ[𝓝 z] L) : ∃ L ∈ S, f =ᶠ[𝓝 0] L := by
  have hne : (𝓝[D] (0 : P)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hD.self_of_nhds
  have h1 : Tendsto (fderiv ℝ f) (𝓝[D] 0) (𝓝 (fderiv ℝ f 0)) :=
    (hf.continuousAt_fderiv one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ z in 𝓝[D] 0, fderiv ℝ f z ∈ S ∧ f z = fderiv ℝ f z z := by
    filter_upwards [h] with z ⟨L, hL, hz⟩
    rw [hz.fderiv_eq, L.fderiv, hz.eq_of_nhds]
    exact ⟨hL, rfl⟩
  refine ⟨fderiv ℝ f 0, hS.isClosed.mem_of_tendsto h1 (h2.mono fun z hz => hz.1), ?_⟩
  have h3 : ∀ᶠ z in 𝓝 0, z ∈ D → f z = fderiv ℝ f 0 z := by
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [h2, h1.eventually ((hS.subset (sdiff_subset
      (t := {fderiv ℝ f 0}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with z hz hz'
    rw [hz.2]
    exact congrArg (· z) (not_not.1 fun h => hz' ⟨hz.1, h⟩)
  filter_upwards [hD, h3.eventually_nhds, (hf.eventually (by simp)).mono fun z hz =>
    hz.continuousAt] with z hz hz3 hzc
  exact tendsto_nhds_unique_of_frequently_eq hzc.tendsto
    ((fderiv ℝ f 0).continuous.tendsto z) ((mem_closure_iff_frequently.1 hz).mp hz3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {φ : OpenPartialHomeomorph (Cover I X) (Cover I X)}

/-- In linear coordinates `r` near a fixed point, with the inverse `p`, a local diffeomorphism over
the identity is a linear map `L`, which is a move. -/
private theorem MetricFrame.exists_coordinates (T : MetricFrame I X n)
    (hφ : IsMove I (proj : Cover I X → X) φ) {c : Cover I X} (hc : c ∈ φ.source) (hφc : φ c = c) :
    ∃ (p : EuclideanSpace ℝ (Fin n) → Cover I X) (r : Cover I X → EuclideanSpace ℝ (Fin n))
      (m : Move I X) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      c ∈ (move m).source ∧ p 0 = c ∧ ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ p 0 ∧
        ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ r c ∧ (∀ᶠ z in 𝓝 0, r (p z) = z) ∧
          ∀ᶠ w in 𝓝 c, p (r w) = w ∧ r (φ w) = L (r w) ∧ φ w = p (L (r w)) ∧ move m w = φ w := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, c ∈ T.cover.source k := ⟨_, T.cover.mem_source_index c⟩
  obtain ⟨p, r, R, s, L, h, rfl, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  let r' (w : Cover I X) : EuclideanSpace ℝ (Fin n) :=
    if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
  have hrp {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ball 0 R) : r' (p v) = v :=
    (dif_pos (p v).2).trans (h.left_inv v hv)
  have hr : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ r' (p 0) := by
    rw [h.contMDiffAt_iff le_rfl h0]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz using hrp hz
  have hpc : Tendsto (fun z => (p z : Cover I X)) (𝓝 0) (𝓝 (p 0)) :=
    (h.contMDiffAt_val h0).continuousAt
  have hφp : Tendsto (fun z => φ (p z)) (𝓝 0) (𝓝 (p 0)) := by
    have h1 := (φ.continuousAt hc).tendsto
    rw [hφc] at h1
    exact h1.comp hpc
  have hO : (fun z => (p z : Cover I X)) '' ball 0 R ∈ 𝓝 (p 0 : Cover I X) :=
    h.isUniformized.isOpen.mem_nhds ⟨0, h0, rfl⟩
  have hf : ContDiffAt ℝ 1 (fun z => r' (φ (p z))) 0 := by
    have h1 : ContMDiffAt I I ∞ φ (p 0) := hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hc)
    have h2 := ((hr.comp_of_eq h1 hφc).comp 0 (h.contMDiffAt_val h0)).contDiffAt
    exact h2.of_le (by simp)
  obtain ⟨_, ⟨m, hm, rfl⟩, h1⟩ := exists_eventuallyEq_of_finite hf
    (S := (fun m => (L m).toContinuousLinearEquiv.toContinuousLinearMap) '' s)
    (s.finite_toSet.image _) (D := {z ∈ ball 0 R | (p z : Cover I X) ∈ regular})
    (by filter_upwards [isOpen_ball.mem_nhds h0] with z hz using h.subset_closure hz) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hφp hO),
        mem_nhdsWithin_of_mem_nhds (hpc (φ.open_source.mem_nhds hc))] with z hz hz' hzφ
      have h2 := hφ.proj_apply hzφ
      obtain ⟨m, hm, h3 : move m (p z) = φ (p z)⟩ :=
        h.isUniformized.surjOn ⟨z, hz.1, rfl⟩ ⟨hz', h2⟩
      have hzm := h.isUniformized.subset_source hm ⟨z, hz.1, rfl⟩
      have h4 : φ =ᶠ[𝓝 (p z : Cover I X)] move m := by
        refine eventuallyEq_of_proj (φ.continuousAt hzφ) ((move m).continuousAt hzm) ?_ h3.symm ?_
        · rw [← h3]
          exact (move_mem_regular_iff m hzm).2 hz.2
        · filter_upwards [φ.open_source.mem_nhds hzφ, (move m).open_source.mem_nhds hzm]
            with w hw hw'
          rw [hφ.proj_apply hw, proj_move m hw']
      refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
      filter_upwards [(h.contMDiffAt_val hz.1).continuousAt.eventually h4,
        isOpen_ball.mem_nhds hz.1] with w hw hw'
      rw [hw, ← h.apply_isometry hm hw']
      exact hrp (by simpa using hw'))
  have hr0 : Tendsto r' (𝓝 (p 0)) (𝓝 0) := by
    have := hr.continuousAt
    rwa [ContinuousAt, hrp h0] at this
  have h2 : ∀ᶠ w in 𝓝 (p 0 : Cover I X), φ w ∈ (fun z => (p z : Cover I X)) '' ball 0 R := by
    have := (φ.continuousAt hc).tendsto
    rw [hφc] at this
    exact this hO
  refine ⟨fun z => p z, r', m, (L m).toContinuousLinearEquiv,
    h.isUniformized.subset_source hm ⟨0, h0, rfl⟩, rfl, h.contMDiffAt_val h0, hr, ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds h0] with z hz using hrp hz
  filter_upwards [hO, hr0.eventually h1, h2]
  rintro _ ⟨z, hz, rfl⟩ hz' ⟨w, hw, hw'⟩
  rw [hrp hz, ← hw', hrp hw] at hz'
  simp only [← hw', hrp hz, hrp hw]
  refine ⟨trivial, hz', congrArg (fun z => (p z : Cover I X)) hz', ?_⟩
  rw [← h.apply_isometry hm hz, hz']
  rfl

/-- **A local diffeomorphism over the identity** which keeps a point is a move near it. -/
theorem MetricFrame.exists_eventuallyEq_move (T : MetricFrame I X n)
    (hφ : IsMove I (proj : Cover I X → X) φ) {c : Cover I X} (hc : c ∈ φ.source) (hφc : φ c = c) :
    ∃ m : Move I X, c ∈ (move m).source ∧ φ =ᶠ[𝓝 c] move m := by
  obtain ⟨p, r, m, L, h1, -, -, -, -, h2⟩ := T.exists_coordinates hφ hc hφc
  exact ⟨m, h1, h2.mono fun w hw => hw.2.2.2.symm⟩

/-- **A local diffeomorphism over the identity** whose derivative at a fixed point is the identity
is the identity near this point. -/
theorem MetricFrame.eventuallyEq_id (T : MetricFrame I X n)
    (hφ : IsMove I (proj : Cover I X → X) φ) {c : Cover I X} (hc : c ∈ φ.source) (hφc : φ c = c)
    (hD : (mfderiv I I φ c : E →L[ℝ] E) = .id ℝ E) : φ =ᶠ[𝓝 c] id := by
  obtain ⟨p, r, m, L, -, rfl, hp, hr, h1, h2⟩ := T.exists_coordinates hφ hc hφc
  set r₁ : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r (p 0)
  set p₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p 0
  have hr' := (hr.mdifferentiableAt (by simp)).hasMFDerivAt
  have hφ' := ((hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hc)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 : r₁ = L.comp r₁ := by
    have h4 : HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r (φ (p 0)) r₁ := by rwa [hφc]
    have h5 := (L.hasFDerivAt.hasMFDerivAt.comp (p 0) hr').congr_of_eventuallyEq
      (h2.mono fun w hw => hw.2.1)
    have h6 : r₁.comp (mfderiv I I φ (p 0) : E →L[ℝ] E) = L.comp r₁ :=
      hasMFDerivAt_unique (h4.comp (p 0) hφ') h5
    exact (congrArg r₁.comp hD).symm.trans h6
  have h4 (v : EuclideanSpace ℝ (Fin n)) : L v = v := by
    have h5 := (hr'.comp (0 : EuclideanSpace ℝ (Fin n))
      (hp.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := id) (h1.mono fun z hz => hz.symm)
    have h6 (v : EuclideanSpace ℝ (Fin n)) : r₁ (p₁ v) = v :=
      congrArg (fun a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => a v)
        (hasMFDerivAt_unique h5 (hasMFDerivAt_id 0))
    have h7 := congrArg (fun a : E →L[ℝ] EuclideanSpace ℝ (Fin n) => a (p₁ v)) h3
    exact ((h6 v).symm.trans (h7.trans (congrArg L (h6 v)))).symm
  filter_upwards [h2] with w ⟨hw, _, hw', _⟩
  rw [hw', h4, hw]
  rfl

/-- **Local diffeomorphisms over the identity** identify a bundle with itself at the regular
points. -/
theorem MetricBundle.isIdentificationOn_of_isMove {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)
    (hφ : IsMove I (proj : Cover I X → X) φ) :
    F.cover.IsIdentificationOn F.cover φ isOpen_regular := by
  have hm (m : Move I X) : IsMove I (proj : Cover I X → X) (move m) :=
    ⟨contMDiffOn_move m, contMDiffOn_move_symm m, proj_move m⟩
  have hms (m : Move I X) : F.cover.IsIdentificationOn F.cover (move m).symm isOpen_regular :=
    (F.isIdentificationOn_move m).symm fun y => move_mem_regular_iff m
  refine .of_forall_exists dense_regular fun y hy => ?_
  have h1 := lift_mem_source y
  have h2 := lift_mem_source (φ y)
  have h3 := move_base (φ y)
  rw [hφ.proj_apply hy] at h2 h3
  have h1' := move_base y
  set b := base y
  set b' := base (φ y)
  have hy' : φ y ∈ (move b').target := h3 ▸ (move b').map_source h2
  have hyb : y ∈ (move b).target := h1' ▸ (move b).map_source h1
  have h4 : lift (proj y) ∈ ((move b).trans (φ.trans (move b').symm)).source :=
    ⟨h1, by
      show move b (lift (proj y)) ∈ (φ.trans (move b').symm).source
      rw [h1']
      exact ⟨hy, hy'⟩⟩
  have h5 : (move b').symm (φ (move b (lift (proj y)))) = lift (proj y) := by
    rw [h1', ← h3, (move b').left_inv h2]
  obtain ⟨m, hym, h6⟩ :=
    T.exists_eventuallyEq_move ((hm b).trans (hφ.trans (hm b').symm)) h4 h5
  have h7 : (move b).symm y = lift (proj y) := by rw [← h1', (move b).left_inv h1, h1']
  refine ⟨(move b).symm.trans ((move m).trans (move b')),
    (hms _).trans ((F.isIdentificationOn_move _).trans (F.isIdentificationOn_move _) fun z =>
      move_mem_regular_iff m) fun z hz => ?_, ⟨hyb, ?_⟩, ?_⟩
  · rw [← move_mem_regular_iff b ((move b).map_target hz), (move b).right_inv hz]
  · show (move b).symm y ∈ ((move m).trans (move b')).source
    rw [h7]
    refine ⟨hym, ?_⟩
    show move m (lift (proj y)) ∈ (move b').source
    rwa [h6.self_of_nhds.symm.trans h5]
  · have h8 : Tendsto (move b).symm (𝓝 y) (𝓝 (lift (proj y))) := by
      have := ((move b).continuousAt_symm hyb).tendsto
      rwa [h7] at this
    filter_upwards [h8.eventually h6, (move b).open_target.mem_nhds hyb,
      φ.continuousAt hy ((move b').open_target.mem_nhds hy')] with z hz hzb hz'
    have h9 : (move b').symm (φ z) = move m ((move b).symm z) := by
      rw [← hz]
      show _ = (move b').symm (φ (move b ((move b).symm z)))
      rw [(move b).right_inv hzb]
    show φ z = move b' (move m ((move b).symm z))
    rw [← h9, (move b').right_inv hz']

end FurtherProofs.Orbifold
