/-
Isomorphisms of bundles over slices from isomorphisms over cylinders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt

/-!
# Slices of maps between cylinders

A map between cylinders which does not change the time and does not depend on it is a map of the
slices.  If it is an isomorphism of bundles at one time, then so is the map of the slices.  The time
at which the isomorphism of the fibres is taken may also vary.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCovered.comp_time`: isomorphisms at other times.
* `FurtherProofs.Orbifold.MetricBundle.IsCovered.of_cylinder`: isomorphisms of bundles.
* `FurtherProofs.Orbifold.MetricBundle.AgreesAt.of_cylinder`: bundles with the same sections.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The map `e` at the time `t`. -/
private def sliceMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : OpenPartialHomeomorph (ℝ × A) (ℝ × B)) (he : ∀ p ∈ e.source, (e p).1 = p.1) (t : ℝ) :
    OpenPartialHomeomorph A B where
  toFun a := (e (t, a)).2
  invFun b := (e.symm (t, b)).2
  source := {a | (t, a) ∈ e.source}
  target := {b | (t, b) ∈ e.target}
  map_source' a ha := by
    have h1 : (t, (e (t, a)).2) = e (t, a) := Prod.ext (he _ ha).symm rfl
    exact h1 ▸ e.map_source ha
  map_target' b hb := by
    have h1 : (t, (e.symm (t, b)).2) = e.symm (t, b) := Prod.ext
      ((congrArg Prod.fst (e.right_inv hb)).symm.trans (he _ (e.map_target hb))) rfl
    exact h1 ▸ e.map_target hb
  left_inv' a ha := by
    have h1 : (t, (e (t, a)).2) = e (t, a) := Prod.ext (he _ ha).symm rfl
    rw [h1, e.left_inv ha]
  right_inv' b hb := by
    have h1 : (t, (e.symm (t, b)).2) = e.symm (t, b) := Prod.ext
      ((congrArg Prod.fst (e.right_inv hb)).symm.trans (he _ (e.map_target hb))) rfl
    rw [h1, e.right_inv hb]
  open_source := e.open_source.preimage (by fun_prop)
  open_target := e.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (e.continuousOn.comp (by fun_prop) fun _ ha => ha)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (e.continuousOn_symm.comp (by fun_prop) fun _ hb => hb)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph X' X}

/-- A lift of a map of cylinders which keeps the time keeps it too. -/
private theorem fst_apply {i : OpenPartialHomeomorph (ℝ × X') (ℝ × X)} {p : ℝ × X'}
    {e : OpenPartialHomeomorph (ℝ × Cover I' X') (ℝ × Cover I X)}
    (h : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I') i p e)
    {q : ℝ × Cover I' X'} (hq : q ∈ e.source) (hi : (i (q.1, proj q.2)).1 = q.1) :
    (e q).1 = q.1 :=
  (congrArg Prod.fst (h.proj_apply hq)).trans hi

/-- A lift at one time is a lift of the map of the slices. -/
private theorem isLift_sliceMap {i : OpenPartialHomeomorph (ℝ × X') (ℝ × X)} {t : ℝ} {x : X'}
    {e : OpenPartialHomeomorph (ℝ × Cover I' X') (ℝ × Cover I X)}
    (h : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I') i (t, x) e)
    (hi : ∀ q ∈ e.source, proj q.2 ∈ j.source ∧ i (q.1, proj q.2) = (q.1, j (proj q.2))) :
    OrbifoldSpace.IsLift (I := I) (I' := I') j x
      (sliceMap e (fun q hq => fst_apply h hq (congrArg Prod.fst (hi q hq).2)) t) where
  contMDiffOn := contMDiff_snd.comp_contMDiffOn (h.contMDiffOn.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ ha => ha)
  contMDiffOn_symm := contMDiff_snd.comp_contMDiffOn (h.contMDiffOn_symm.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ ha => ha)
  lift_mem_source := h.lift_mem_source
  apply_lift := by
    have h1 := (hi _ h.lift_mem_source).2
    have h2 : i (t, x) = (t, j x) := by
      have h3 : proj (lift (I := I') x) = x := proj_lift x
      have h4 : i (t, proj (lift (I := I') x)) = (t, j (proj (lift (I := I') x))) := h1
      rwa [h3] at h4
    exact congrArg Prod.snd (h.apply_lift.trans (congrArg lift h2))
  proj_mem_source hy := (hi _ hy).1
  proj_apply hy := congrArg Prod.snd ((h.proj_apply hy).trans (hi _ hy).2)
  mem_regular_iff hy := ⟨fun h1 => ((h.mem_regular_iff hy).1 ⟨trivial, h1⟩).2,
    fun h1 => ((h.mem_regular_iff hy).2 ⟨trivial, h1⟩).2⟩

/-- A set in the cylinder over the manifold on which a property holds. -/
private theorem exists_isOpen {P : ℝ × X' → Prop} {t : ℝ} {x : X'} (hP : ∀ᶠ p in 𝓝 (t, x), P p) :
    ∃ s : Set (ℝ × Cover I' X'), IsOpen s ∧ (t, lift x) ∈ s ∧ ∀ q ∈ s, P (q.1, proj q.2) := by
  obtain ⟨s, hs, hs', hx⟩ := eventually_nhds_iff.1 hP
  refine ⟨(fun q : ℝ × Cover I' X' => (q.1, proj q.2)) ⁻¹' s, hs'.preimage
    (continuous_fst.prodMk (continuous_proj.comp continuous_snd)), ?_, fun q hq => hs _ hq⟩
  show (t, proj (lift (I := I') x)) ∈ s
  rwa [proj_lift]

/-- Near a point a lift of a map of cylinders over a map of the slices does not depend on the
time. -/
private theorem eventually_snd_apply {i : OpenPartialHomeomorph (ℝ × X') (ℝ × X)} {p : ℝ × X'}
    {e : OpenPartialHomeomorph (ℝ × Cover I' X') (ℝ × Cover I X)}
    (h : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I') i p e)
    (hi : ∀ q ∈ e.source, (i (q.1, proj q.2)).2 = j (proj q.2)) :
    ∀ᶠ q in 𝓝 (p.1, lift (I := I') p.2), (e q).2 = (e (p.1, q.2)).2 := by
  have hp : (p.1, lift (I := I') p.2) ∈ e.source := h.lift_mem_source
  obtain ⟨W, hW, hpW, s, -, hs, -⟩ := exists_orbit (e (p.1, lift p.2)).2
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (inter_mem (e.open_source.mem_nhds hp)
    (((e.continuousAt hp).snd).preimage_mem_nhds (hW.mem_nhds hpW)))
  obtain ⟨δ, hδ, hA⟩ := Metric.mem_nhds_iff.1 hA
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds _ hδ) hB] with q hq
  have h1 {t : ℝ} (ht : t ∈ Metric.ball p.1 δ) : (t, q.2) ∈ e.source ∧ (e (t, q.2)).2 ∈ W :=
    hAB ⟨hA ht, hq.2⟩
  have h2 {t : ℝ} (ht : t ∈ Metric.ball p.1 δ) : proj (e (t, q.2)).2 = j (proj q.2) :=
    (congrArg Prod.snd (h.proj_apply (h1 ht).1)).trans (hi _ (h1 ht).1)
  have h3 : (W ∩ proj ⁻¹' {j (proj q.2)}).Finite := by
    have h4 := hs _ (h1 (Metric.mem_ball_self hδ)).2
    rw [h2 (Metric.mem_ball_self hδ)] at h4
    exact (s.finite_toSet.image _).subset h4
  exact (convex_ball p.1 δ).isPreconnected.constant_of_mapsTo h3.isDiscrete
    (f := fun t => (e (t, q.2)).2) (continuous_snd.comp_continuousOn (e.continuousOn.comp
      (by fun_prop) fun t ht => (h1 ht).1)) (fun t ht => ⟨(h1 ht).2, h2 ht⟩) hq.1
    (Metric.mem_ball_self hδ)

/-- **Isomorphisms over cylinders at other times.**  An isomorphism over a map of the slices stays
one if it is taken at the time `θ p` instead of the time of `p`. -/
theorem MetricBundle.IsCovered.comp_time {i g : OpenPartialHomeomorph (ℝ × X') (ℝ × X)}
    {U : ℝ × X' → V ≃ₗᵢ[ℝ] V} (h : F'.cylinder.IsCovered F.cylinder i U)
    (hi : ∀ p ∈ i.source, p.2 ∈ j.source ∧ i p = (p.1, j p.2)) {θ : ℝ × X' → ℝ}
    (hθ : IsSmoothFunction (𝓘(ℝ, ℝ).prod I') θ)
    (hg : ∀ p ∈ g.source, (θ p, p.2) ∈ i.source ∧ g p = (p.1, j p.2)) :
    F'.cylinder.IsCovered F.cylinder g fun p => U (θ p, p.2) := fun p hp => by
  obtain ⟨e, W, he⟩ := h _ (hg p hp).1
  have h1 := isLift_sliceMap (j := j) he.toIsLift fun q hq => hi _ (he.proj_mem_source hq)
  set d := sliceMap e _ (θ p)
  let κ (q : ℝ × Cover I' X') : ℝ × Cover I' X' := (θ (q.1, proj q.2), q.2)
  have hκ : ContMDiff (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I') ∞ κ := hθ.prodMk contMDiff_snd
  have hκp : κ (p.1, lift p.2) = (θ p, lift p.2) := Prod.ext (congrArg θ
    (Prod.ext rfl (proj_lift p.2))) rfl
  have h2 : ∀ᶠ q in 𝓝 (p.1, lift (I := I') p.2),
      (e (κ q)).2 = (e (θ p, q.2)).2 ∧ κ q ∈ e.source := by
    have h3 := hκ.continuous.tendsto (p.1, lift (I := I') p.2)
    rw [hκp] at h3
    exact h3.eventually ((eventually_snd_apply he.toIsLift fun q hq =>
      congrArg Prod.snd (hi _ (he.proj_mem_source hq)).2).and
        (e.open_source.mem_nhds he.lift_mem_source))
  obtain ⟨s, hs, hso, hps⟩ := eventually_nhds_iff.1 (h2.and
    (((g.open_source.preimage (continuous_proj (I := 𝓘(ℝ, ℝ).prod I'))).eventually_mem (by
      show (p.1, proj (lift (I := I') p.2)) ∈ g.source
      rwa [proj_lift]))))
  have h4 := h1.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id (mem_univ p.1)
  refine ⟨((OpenPartialHomeomorph.refl ℝ).prod d).restrOpen s hso, W ∘ κ,
    (h4.restr hso hps).congr fun q hq => ?_, fun k l q hq hk hl => ?_, fun {q} hq hq' => ?_⟩
  · exact ⟨(hs q hq.2).2, (hg _ (hs q hq.2).2).2⟩
  · obtain ⟨h3, h4⟩ := (hs q hq.2).1
    refine ((he.isCovered k l (κ q) h4 ?_ hl).comp q hκ.contMDiffAt).congr_of_eventuallyEq ?_
    · show (e (κ q)).2 ∈ T.cover.source k
      rw [h3]
      exact hk
    · filter_upwards [hso.mem_nhds hq.2] with w hw
      refine ContinuousLinearMap.ext fun v => ?_
      show F.cover.turn k (e (θ p, w.2)).2 (W (κ w) ((F'.cover.turn l w.2).symm v)) =
        F.cover.turn k (e (κ w)).2 (W (κ w) ((F'.cover.turn l w.2).symm v))
      rw [(hs w hw).1.1]
  · refine he.apply_eq (hs q hq.2).1.2 ?_
    obtain rfl | h3 := hq'
    · exact .inl hκp
    · exact .inr ⟨mem_univ _, h3.2⟩

/-- **Isomorphisms over slices** from isomorphisms over cylinders, for each point at one time. -/
theorem MetricBundle.isCovered_of_cylinder {U : X' → V ≃ₗᵢ[ℝ] V} (h : ∀ x ∈ j.source,
    ∃ (i : OpenPartialHomeomorph (ℝ × X') (ℝ × X)) (W : ℝ × X' → V ≃ₗᵢ[ℝ] V) (t : ℝ),
      (t, x) ∈ i.source ∧ F'.cylinder.IsCovered F.cylinder i W ∧
        ∀ᶠ p in 𝓝 (t, x), i p = (p.1, j p.2) ∧ W p = U p.2) : F'.IsCovered F j U := fun x hx => by
  obtain ⟨i, W, t, hi, h1, h2⟩ := h x hx
  obtain ⟨e, R, he⟩ := h1 (t, x) hi
  have h3 : ∀ᶠ p : ℝ × X' in 𝓝 (t, x), p.2 ∈ j.source :=
    continuous_snd.continuousAt.eventually_mem (j.open_source.mem_nhds hx)
  obtain ⟨s, hs, hxs, h4⟩ := exists_isOpen (I' := I') (h2.and h3)
  have h5 := he.toIsLift.restr hs hxs
  refine ⟨_, fun y => R (t, y), isLift_sliceMap h5 fun q hq => ⟨(h4 q hq.2).2, (h4 q hq.2).1.1⟩,
    fun k l y hy hk hl => ?_, fun {y} hy hy' => ?_⟩
  · have h6 := he.isCovered k l (t, y) hy.1 ?_ hl
    · exact ContMDiffAt.comp (g := F'.cylinder.cover.readMap F.cylinder.cover e R k l) y h6
        (contMDiffAt_const.prodMk contMDiffAt_id)
    · exact hk
  · exact (he.apply_eq hy.1 (hy'.imp (congrArg _) fun h6 => ⟨mem_univ t, h6⟩)).trans (h4 _ hy.2).1.2

/-- **Isomorphisms over slices** from isomorphisms over cylinders. -/
theorem MetricBundle.IsCovered.of_cylinder {U : X' → V ≃ₗᵢ[ℝ] V}
    (h : F'.cylinder.IsCovered F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) fun p => U p.2) :
    F'.IsCovered F j U :=
  isCovered_of_cylinder fun _ hx => ⟨(OpenPartialHomeomorph.refl ℝ).prod j, _, 0,
    ⟨mem_univ _, hx⟩, h, .of_forall fun _ => ⟨rfl, rfl⟩⟩

/-- The orientation of slices is kept if that of the cylinders is kept at one time. -/
theorem MetricFrame.isPositive_of_cylinder (h : ∀ x ∈ j.source,
    ∃ (i : OpenPartialHomeomorph (ℝ × X') (ℝ × X)) (t : ℝ), (t, x) ∈ i.source ∧
      T'.cylinder.IsPositive T.cylinder i ∧ ∀ᶠ p in 𝓝 (t, x), i p = (p.1, j p.2)) :
    T'.IsPositive T j := fun x hx => by
  obtain ⟨i, t, hi, h1, h2⟩ := h x hx
  obtain ⟨e, he, h5⟩ := h1 (t, x) hi
  have h3 : ∀ᶠ p : ℝ × X' in 𝓝 (t, x), p.2 ∈ j.source :=
    continuous_snd.continuousAt.eventually_mem (j.open_source.mem_nhds hx)
  obtain ⟨s, hs, hxs, h4⟩ := exists_isOpen (I' := I') (h2.and h3)
  have h6 := isLift_sliceMap (j := j) (he.restr hs hxs) fun q hq =>
    ⟨(h4 q hq.2).2, (h4 q hq.2).1⟩
  refine ⟨_, h6, h6.contMDiffOn, h6.contMDiffOn_symm, fun y hy => ?_⟩
  obtain ⟨B, hB, hB'⟩ := h5.exists_matrix (t, y) hy.1
  have h7 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) e (t, y) :=
    (h5.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy.1)).mdifferentiableAt (by simp)
  set D : ℝ × E' →L[ℝ] ℝ × E := mfderiv (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) e (t, y) with hD
  have h8 (w : ℝ × E') : (D w).1 = w.1 := by
    have h9 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) (fun q => (e q).1) (t, y)
        ((ContinuousLinearMap.fst ℝ ℝ E).comp D) := (hasMFDerivAt_fst _).comp _ h7.hasMFDerivAt
    have h10 : (fun q => (e q).1) =ᶠ[𝓝 (t, y)] Prod.fst := by
      filter_upwards [(e.restrOpen s hs).open_source.mem_nhds hy] with q hq
      exact fst_apply (he.restr hs hxs) hq (congrArg Prod.fst (h4 q hq.2).1)
    exact congrArg (fun L : ℝ × E' →L[ℝ] ℝ => L w)
      (hasMFDerivAt_unique h9 ((hasMFDerivAt_fst _).congr_of_eventuallyEq h10))
  have h9 : mfderiv I' I (sliceMap (e.restrOpen s hs) (fun q hq => fst_apply (he.restr hs hxs) hq
      (congrArg Prod.fst (h4 q hq.2).1)) t) y = (ContinuousLinearMap.snd ℝ ℝ E).comp
        (D.comp (ContinuousLinearMap.inr ℝ ℝ E')) := by
    have h9 : HasMFDerivAt I' (𝓘(ℝ, ℝ).prod I') (fun a => (t, a)) y
        (ContinuousLinearMap.inr ℝ ℝ E') := (hasMFDerivAt_const t y).prodMk (hasMFDerivAt_id y)
    exact ((hasMFDerivAt_snd _).comp y (h7.hasMFDerivAt.comp y h9)).mfderiv
  have h10 (i) : D (InstantonKnot.cylinderFrame T'.cover.frame i (t, y)) =
      ((B i 0, (∑ l, B i l.succ • T.cover.frame l (e (t, y)).2 : E)) : ℝ × E) :=
    (hB' i).trans (InstantonKnot.sum_smul_cylinderFrame _ _)
  have h11 (i) : B i 0 = (InstantonKnot.cylinderFrame T'.cover.frame i (t, y) : ℝ × E').1 :=
    (congrArg Prod.fst (h10 i)).symm.trans (h8 _)
  refine ⟨B.submatrix Fin.succ Fin.succ, ?_, fun i => ?_⟩
  · have h12 : B.det = (B.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, h11]
      · show (-1) ^ 0 * (1 : ℝ) * (B.submatrix (Fin.succAbove 0) Fin.succ).det + 0 = _
        rw [pow_zero, one_mul, one_mul, add_zero]
        rfl
      · rw [h11]
        exact mul_eq_zero_of_left (mul_zero _) _
    exact h12 ▸ hB
  · rw [h9]
    exact congrArg Prod.snd (h10 i.succ)

/-- **Bundles over slices agree** if those over the cylinders do at one time. -/
theorem MetricBundle.AgreesAt.of_cylinder {f : X' → X} {t : ℝ} {x : X'}
    (h : F'.cylinder.AgreesAt F.cylinder (Prod.map id f) (t, x)) : F'.AgreesAt F f x := by
  obtain ⟨i, hi, h1, h2⟩ := h
  obtain ⟨s, hs, hs', hx⟩ := eventually_nhds_iff.1 h1
  let j := sliceMap (i.restrOpen s hs') (fun p hp => congrArg Prod.fst (hs p hp.2)) t
  have hj {a : X'} (ha : a ∈ j.source) : j a = f a := congrArg Prod.snd (hs _ ha.2)
  have key (a) (ha : a ∈ j.source) : ∀ᶠ p in 𝓝 (t, a), i p = (p.1, j p.2) := by
    filter_upwards [hs'.mem_nhds ha.2,
      continuous_snd.continuousAt.eventually_mem (j.open_source.mem_nhds ha)] with p hp hp'
    exact (hs p hp).trans (Prod.ext rfl (hj hp').symm)
  exact ⟨j, ⟨hi, hx⟩, eventually_of_mem (j.open_source.mem_nhds ⟨hi, hx⟩) fun _ => hj,
    MetricFrame.isPositive_of_cylinder fun a ha => ⟨i, t, ha.1, h2.isPositive, key a ha⟩,
    isCovered_of_cylinder fun a ha =>
      ⟨i, _, t, ha.1, h2.isCovered, (key a ha).mono fun _ h => ⟨h, rfl⟩⟩⟩

end FurtherProofs.Orbifold
