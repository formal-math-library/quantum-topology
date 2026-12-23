/-
Bundles over orbifolds which extend trivial bundles over dense open sets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Dense
import Canon.Lemmas.FurtherProofs.SingularForms.FrameSystem

/-!
# Bundles over orbifolds which extend trivial bundles over dense open sets

Let there be a frame and a connection of the trivial bundle over a dense open part of an orbifold.
If the connection extends smoothly in frames over the manifold above the orbifold, and the moves
carry these frames to each other, then they extend the bundle to one over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.IsFrameInvariant`: the hypotheses on the moves.

## Main result

* `FurtherProofs.Orbifold.IsFrameInvariant.exists_quaternionBundle`: the bundle.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Manifold Filter
open FurtherProofs.InstantonKnot (HasSmoothChange IsFrameClass IsFrameSystem automorphisms)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {C : InstantonKnot.FrameCover I (Cover I X) n} {k : C.Index}
  {U : Set X} {α : (y : Cover I X) → TangentSpace I y →L[ℝ] ℍ[ℝ]}
  {Q : (Cover I X → automorphisms) → Cover I X → Prop} {ι : Type} {s : ι → Set (Cover I X)}
  {r : ι → Cover I X → automorphisms} {β : ι → (y : Cover I X) → TangentSpace I y →L[ℝ] ℍ[ℝ]}

variable (k U α Q) in
/-- The moves keep the frame `k` over the set `U` and the potential `α`, and they carry the frames
in the class `Q`, which extend the trivial bundle over `U`, to such frames. -/
structure IsFrameInvariant : Prop where
  isOpen : IsOpen (proj ⁻¹' U : Set (Cover I X))
  dense : Dense (proj ⁻¹' U : Set (Cover I X))
  contMDiffOn_potential (l : C.Index) (i : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => α y (C.frame l i y)) (C.source l ∩ proj ⁻¹' U)
  subset_source : proj ⁻¹' U ⊆ C.source k
  mfderiv_frame (m : Move I X) (i : Fin n) {y : Cover I X} : y ∈ (move m).source → proj y ∈ U →
    mfderiv I I (move m) y (C.frame k i y) = C.frame k i (move m y)
  potential_mfderiv (m : Move I X) {y : Cover I X} (v : TangentSpace I y) : y ∈ (move m).source →
    proj y ∈ U → α (move m y) (mfderiv I I (move m) y v) = α y v
  isFrameClass : IsFrameClass (I := I) α (proj ⁻¹' U) Q
  comp_move (m : Move I X) {r : Cover I X → automorphisms} {y : Cover I X} :
    y ∈ (move m).source → Q r (move m y) → Q (fun z => r (move m z)) y

namespace IsFrameInvariant

variable [Countable ι]

/-- The frame of the manifold. -/
private abbrev frame (hr : IsFrameSystem C (proj ⁻¹' U) α s r β) (k : C.Index) :
    InstantonKnot.MetricFrame I (Cover I X) n :=
  (C.refine hr.isOpen_source hr.exists_mem).preferred (k, none)

variable (hr : IsFrameSystem C (proj ⁻¹' U) α s r β) (hQ : ∀ a, ∀ y ∈ s a, Q (r a) y)
  (ha : IsFrameInvariant k U α Q) {y : Cover I X} {m : Move I X}

private theorem move_mem (hm : y ∈ (move m).source) (hy : proj y ∈ U) : proj (move m y) ∈ U := by
  rwa [proj_move m hm]

include ha in
private theorem frame_apply (hy : proj y ∈ U) (i : Fin n) :
    (frame hr k).frame i y = C.frame k i y :=
  InstantonKnot.FrameCover.preferred_frame (C.refine hr.isOpen_source hr.exists_mem)
    (k := (k, none)) ⟨ha.subset_source hy, hy⟩ i

include ha in
private theorem mfderiv_frame_frame (hm : y ∈ (move m).source) (hy : proj y ∈ U) (i : Fin n) :
    mfderiv I I (move m) y ((frame hr k).frame i y) = (frame hr k).frame i (move m y) := by
  rw [frame_apply hr ha hy, frame_apply hr ha (move_mem hm hy)]
  exact ha.mfderiv_frame m i hm hy

include ha in
private theorem transition_apply {a b : C.Index × Option ι} (hm : y ∈ (move m).source)
    (hy : proj y ∈ U) (hya : move m y ∈ C.source a.1 ∩ a.2.elim (proj ⁻¹' U) s)
    (hyb : y ∈ C.source b.1 ∩ b.2.elim (proj ⁻¹' U) s) (v : ℍ[ℝ]) :
    (hr.bundle k).turn a (move m y) (((hr.bundle k).turn b y).symm v) =
      ((a.2.elim 1 r (move m y))⁻¹ * b.2.elim 1 r y).1 v := by
  have hy' := move_mem hm hy
  refine (hr.turn_bundle (ha.subset_source hy') hy' hya _).trans (congrArg _ ?_)
  refine (((hr.bundle k).turn b y).symm_apply_eq).2 ?_
  refine Eq.trans ?_ (hr.turn_bundle (ha.subset_source hy) hy hyb _).symm
  exact ((b.2.elim 1 r y).1.symm_apply_apply v).symm

omit [Countable ι] in
include hr hQ ha in
/-- The moves carry the frames to each other up to smooth functions. -/
private theorem hasSmoothChange {a b : Option ι} (hm : y ∈ (move m).source)
    (hya : move m y ∈ a.elim (proj ⁻¹' U) s) (hyb : y ∈ b.elim (proj ⁻¹' U) s) :
    HasSmoothChange I (proj ⁻¹' U) (fun z => a.elim 1 r (move m z)) (b.elim 1 r) y := by
  by_cases hy : proj y ∈ U
  · refine ⟨fun z => (a.elim 1 r (move m z))⁻¹ * b.elim 1 r z, ?_⟩
    filter_upwards [(move m).open_source.mem_nhds hm, ha.isOpen.mem_nhds hy,
      (hr.isOpen_source b).mem_nhds hyb, ((move m).continuousAt hm).preimage_mem_nhds
        ((hr.isOpen_source a).mem_nhds hya)] with z hzm hz hzb hza
    exact ⟨fun q => InstantonKnot.contMDiffAt_apply_apply (fun q =>
      ((hr.isFrameChange hza (move_mem hzm hz)).inv.contMDiffAt q).comp z
        ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hzm)))
          ((hr.isFrameChange hzb hz).contMDiffAt q), fun _ => (mul_inv_cancel_left _ _).symm⟩
  · obtain _ | a := a
    · exact (hy (proj_move m hm ▸ hya)).elim
    obtain _ | b := b
    · exact (hy hyb).elim
    exact ha.isFrameClass.hasSmoothChange hy (ha.comp_move m hm (hQ a _ hya)) (hQ b y hyb)

include hQ ha in
private theorem exists_transition {a b : C.Index × Option ι} (hm : y ∈ (move m).source)
    (hya : move m y ∈ C.source a.1 ∩ a.2.elim (proj ⁻¹' U) s)
    (hyb : y ∈ C.source b.1 ∩ b.2.elim (proj ⁻¹' U) s) :
    ∃ τ : Cover I X → ℍ[ℝ] →L[ℝ] ℍ[ℝ], ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ τ y ∧
      (hr.bundle k).transition (hr.bundle k).toMetricBundle (move m) a b =ᶠ[𝓝[proj ⁻¹' U] y] τ := by
  have hg := (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)
  have ho (a : C.Index × Option ι) : IsOpen (C.source a.1 ∩ a.2.elim (proj ⁻¹' U) s) :=
    (C.isOpen_source a.1).inter (hr.isOpen_source a.2)
  obtain ⟨g, h1⟩ := hasSmoothChange hr hQ ha hm hya.2 hyb.2
  refine ⟨fun z => InstantonKnot.toClm (g z), InstantonKnot.contMDiffAt_toClm h1.self_of_nhds.1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((ho b).mem_nhds hyb),
    mem_nhdsWithin_of_mem_nhds ((move m).open_source.mem_nhds hm),
    mem_nhdsWithin_of_mem_nhds (hg.continuousAt.preimage_mem_nhds ((ho a).mem_nhds hya)),
    mem_nhdsWithin_of_mem_nhds h1] with z hz hzb hzm hza h2
  refine ContinuousLinearMap.ext fun v => (transition_apply hr ha hzm hz hza hzb v).trans ?_
  exact congrArg (fun c : automorphisms => c.1 v) (inv_mul_eq_iff_eq_mul.2 (h2.2 hz))

include ha in
/-- The covariant derivatives over the dense open set. -/
private theorem deriv_bundle {φ : Cover I X → ℍ[ℝ]} (hy : proj y ∈ U)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) φ y) (i : Fin n) : (hr.bundle k).deriv i φ y =
      frameDeriv (C.frame k) i φ y + ⁅α y (C.frame k i y), φ y⁆ := by
  have hk : y ∈ (frame hr k).source (k, none) := ⟨ha.subset_source hy, hy⟩
  have h1 : (hr.bundle k).read (k, none) φ = φ := funext fun z => hr.turn_bundle_none k _
  have h2 : (hr.bundle k).IsDiffAt φ y :=
    (InstantonKnot.MetricBundle.isDiffAt_iff hk).2 (h1.symm ▸ hφ)
  have h3 := InstantonKnot.MetricBundle.turn_deriv hk h2 i
  rw [h1, hr.form_bundle (ha.subset_source hy) hy] at h3
  refine (hr.turn_bundle_none k _).symm.trans (h3.trans (congrArg (· + _) ?_))
  exact congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) φ y) (frame_apply hr ha hy i)

include ha in
private theorem isIdentification (m : Move I X) : (hr.bundle k).IsIdentification
    (hr.bundle k).toMetricBundle ((move m).restrOpen (proj ⁻¹' U) ha.isOpen) := by
  refine InstantonKnot.MetricBundle.isIdentification_of_forall
    ⟨(contMDiffOn_move m).mono inter_subset_left, (contMDiffOn_move_symm m).mono inter_subset_left,
      fun i y hy => mfderiv_frame_frame hr ha hy.1 hy.2 i⟩ fun φ y ⟨hm, hy⟩ hφ => ?_
  have hy' := move_mem hm hy
  have hk : y ∈ (frame hr k).source (k, none) := ⟨ha.subset_source hy, hy⟩
  have hk' : move m y ∈ (frame hr k).source (k, none) := ⟨ha.subset_source hy', hy'⟩
  have hg := (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)
  have h1 (φ : Cover I X → ℍ[ℝ]) : (hr.bundle k).read (k, none) φ = φ :=
    funext fun z => hr.turn_bundle_none k _
  have h2 := (InstantonKnot.MetricBundle.isSmoothAt_iff hk').1 hφ
  rw [h1] at h2
  have h3 := h2.comp y hg
  have hd := hg.mdifferentiableAt (by simp)
  have hφ' := h2.mdifferentiableAt (by simp)
  refine ⟨(InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (by rw [h1]; exact h3), fun i =>
    (deriv_bundle hr ha hy (h3.mdifferentiableAt (by simp)) i).trans
      (Eq.trans ?_ (deriv_bundle hr ha hy' hφ' i).symm)⟩
  have h4 := ha.potential_mfderiv m (C.frame k i y) hm hy
  rw [ha.mfderiv_frame m i hm hy] at h4
  rw [h4]
  refine congrArg (· + _) ?_
  exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (C.frame k i y))
    (mfderiv_comp y hφ' hd)).trans
      (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) φ (move m y)) (ha.mfderiv_frame m i hm hy))

omit [Countable ι] in
include ha in
/-- **The bundle over the orbifold.**  Over the dense open set it is the trivial one, with the given
frame and potential. -/
theorem exists_quaternionBundle :
    ∃ (T : MetricFrame I X n) (F : QuaternionBundle T) (l : T.cover.Index),
      T.cover.source l = proj ⁻¹' U ∧ ∀ y, proj y ∈ U → T.cover.turn l y = 1 ∧
        (∀ q, F.cover.turn l y q = q) ∧ ∀ i, T.cover.frame i y = C.frame k i y ∧
          ∀ q, F.cover.form l i y q = ⁅α y (C.frame k i y), q⁆ := by
  obtain ⟨ι, _, s, r, β, hr, hQ⟩ := ha.isFrameClass.exists_isFrameSystem ha.isOpen ha.dense
    ha.contMDiffOn_potential
  have h1 (m : Move I X) : (hr.bundle k).IsIdentificationOn (hr.bundle k).toMetricBundle (move m)
      ha.isOpen :=
    .of_forall ha.dense (contMDiffOn_move m) (contMDiffOn_move_symm m)
      (isIdentification hr ha m) fun hm ha' hb => exists_transition hr hQ ha hm ha' hb
  obtain ⟨V, hV, hmul, hV1⟩ := exists_isInvariant ha.dense (fun m y hm hy => move_mem hm hy) h1
  set hT : ∀ m : Move I X, (frame hr k).IsIsometry (frame hr k) (move m) :=
    fun m => (h1 m).isIsometry ha.dense
  refine ⟨metricFrame hT, hV.quaternionBundle hmul, ((k, none), []),
    (source_metricFrame hT (k, none)).trans (inter_eq_right.2 ha.subset_source), fun y hy => ?_⟩
  have hk {y} (hy : proj y ∈ U) : y ∈ (frame hr k).source (k, none) := ⟨ha.subset_source hy, hy⟩
  have hl {y : Cover I X} (hy : proj y ∈ U) : proj (lift (proj y) : Cover I X) ∈ U := by
    rwa [proj_lift]
  have h2 {y} (hy : proj y ∈ U) : spin hT (base y) y = 1 := by
    have h2 : spin hT (base y) (move (base y) (lift (proj y))) = 1 :=
      (frame hr k).eq_of_sum_smul_frame_eq fun i =>
        (mfderiv_move_frame hT (lift_mem_source y) i).symm.trans
          ((mfderiv_frame_frame hr ha (lift_mem_source y) (hl hy) i).trans (by
            simp [Matrix.one_apply]))
    rwa [move_base] at h2
  have h3 {y} (hy : proj y ∈ U) : V (base y) (lift (proj y)) = .refl ℝ ℍ[ℝ] :=
    hV1 _ _ ⟨lift_mem_source y, hl hy⟩
  have h4 (i) : (metricFrame hT).cover.frame i y = (frame hr k).frame i y := by
    refine Eq.trans (b := ∑ j, spin hT (base y) y i j • (frame hr k).frame j y) rfl ?_
    simp [h2 hy, Matrix.one_apply]
  have h5 {y} (hy : proj y ∈ U) (q : ℍ[ℝ]) :
      (hV.quaternionBundle hmul).cover.turn ((k, none), []) y q = q := by
    refine (hV.turn_metricBundle (hk hy) q).trans ?_
    rw [h3 hy]
    exact hr.turn_bundle_none k q
  refine ⟨(metricFrame hT).cover.eq_of_sum_smul_frame_eq (x := y) fun i => ?_, h5 hy, fun i =>
    ⟨(h4 i).trans (frame_apply hr ha hy i), fun q => ?_⟩⟩
  · refine (gauge_metricFrame hT (hk hy) i).trans ?_
    simp only [h4]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • (frame hr k).frame j y) ?_
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
      (InstantonKnot.FrameCover.preferred_turn _ _ _)
  · set F := hV.quaternionBundle hmul
    set φ : Cover I X → ℍ[ℝ] := fun z => (F.cover.turn ((k, none), []) z).symm q
    have hk' : y ∈ (metricFrame hT).cover.source ((k, none), []) :=
      (source_metricFrame hT (k, none)).symm ▸ hk hy
    have h6 : F.cover.read ((k, none), []) φ = fun _ => q :=
      funext fun z => (F.cover.turn _ z).apply_symm_apply q
    have h7 : (hr.bundle k).IsSmoothAt (fun _ => q) y := by
      refine (InstantonKnot.MetricBundle.isSmoothAt_iff (hk hy)).2 ?_
      exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun z => hr.turn_bundle_none k q)
    have h8 := InstantonKnot.MetricBundle.turn_deriv hk' (F := F.cover) (f := φ)
      ((InstantonKnot.MetricBundle.isSmoothAt_iff hk').2 (h6 ▸ contMDiffAt_const)).isDiffAt i
    have h9 : φ =ᶠ[𝓝 y] fun z => (V (base z) (lift (proj z))).symm q := by
      filter_upwards [ha.isOpen.mem_nhds hy] with z hz
      rw [h3 hz]
      exact (LinearIsometryEquiv.symm_apply_eq _).2 (h5 hz q).symm
    rw [h6, InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h9] at h8
    have h10 : F.cover.deriv i (fun z => (V (base z) (lift (proj z))).symm q) y = _ :=
      hV.deriv_cover h7.isDiffAt i
    rw [h10, h2 hy, h3 hy, frameDeriv_fun_const, zero_add] at h8
    refine h8.symm.trans ((h5 hy _).trans ?_)
    have h11 := deriv_bundle hr ha (φ := fun _ => q) hy mdifferentiableAt_const i
    rw [frameDeriv_fun_const, zero_add] at h11
    refine Eq.trans ?_ h11
    simp [Matrix.one_apply]
    rfl

end IsFrameInvariant

end FurtherProofs.Orbifold
