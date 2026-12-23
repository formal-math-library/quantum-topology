/-
Integrability of wedge products over the edges of a graph near coinciding points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.PairExtension
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.PointClusters.Integrable
import Mathlib.Topology.Separation.Hausdorff

/-!
# Integrability near every configuration

Near any configuration, coinciding points allowed, the configurations of distinct points are
covered by the parameters of finitely many trees, on whose compact closures two points of a tree
differ by a scale times a vector without zeros.  So a wedge product over the edges of two-forms
that are smooth off the diagonal and extend to the blow-up is absolutely integrable there.

## Main results

* `Gauge.AxelrodSinger.exists_integrableOn_edgePull`: the integrability in the charts at the points.
* `Gauge.AxelrodSinger.isLocallyIntegrable_of_places`: the charts at the points suffice.
-/

open Set Filter MeasureTheory Manifold Jacobi Jacobi.PointClusters Jacobi.ConfigurationPartition
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {D : Diagram (Fin m) Empty}
  {ζ : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- On the coordinate vectors the wedge product in a composite is the determinant times it. -/
theorem edgePull_comp {A A' : Fin m → (Fin m → E3) → M} {φ : (Fin m → E3) → Fin m → E3}
    {q : Fin m → E3} (hA : ∀ v, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3) (A v) (φ q))
    (hφ : DifferentiableAt ℝ φ q) (hA' : ∀ v, A' v =ᶠ[𝓝 q] A v ∘ φ) :
    edgePull D ζ A' q (pointBasis m) =
      (fderiv ℝ φ q).det * edgePull D ζ A (φ q) (pointBasis m) := by
  rw [edgePull_eq_wedgeForm, edgePull_eq_wedgeForm, mul_left_comm, ContinuousLinearMap.det,
    ← wedgeForm_comp]
  congr 3
  funext h
  rw [pairPull_congr (hA' _) (hA' _), pairPull_comp (hA _) (hA _) hφ]

/-- A multiplier may lose its absolute value. -/
theorem integrableOn_mul_of_abs_smul {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {d g : X → ℝ} (hd : Measurable d) (h : IntegrableOn (fun x => |d x| • g x) s μ) :
    IntegrableOn (fun x => d x * g x) s μ := by
  have := h.bdd_mul (g := fun x => |d x| • g x) (f := fun x => if 0 ≤ d x then (1 : ℝ) else -1)
    (c := 1) ((measurable_const.ite (measurableSet_le measurable_const hd)
      measurable_const).aestronglyMeasurable) (Eventually.of_forall fun x => by split <;> simp)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  split
  · rw [abs_of_nonneg ‹_›, one_mul]
  · rw [abs_of_neg (not_le.1 ‹_›), neg_one_mul, neg_mul, neg_neg]

variable [T2Space M]

/-- **The wedge product is integrable near every configuration of the charts at its points.**  The
forms are smooth at distinct points of `U` and extend to the blow-up over `U`. -/
theorem exists_integrableOn_edgePull (hD : D.HasNoLoop) (z : Fin m → M) {U : Set M}
    (hU : IsOpen U) (hz : ∀ v, z v ∈ U)
    (hsm : ∀ t (p₀ : M × M), ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (ζ t))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {p | p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2}))
    (hblow : ∀ t, ∀ x ∈ U, ExtendsToBlowupAt (ζ t) x) :
    ∃ N ∈ 𝓝 (fun v => extChartAt (𝓡 3) (z v) (z v)),
      IntegrableOn (fun y => edgePull D ζ (fun v y => (extChartAt (𝓡 3) (z v)).symm (y v)) y
        (pointBasis m)) (N ∩ Diagram.configurationChartDomain z) := by
  classical
  set A : Fin m → (Fin m → E3) → M := fun v y => (extChartAt (𝓡 3) (z v)).symm (y v)
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨v₀⟩⟩
  · exact ⟨univ, univ_mem, (continuous_of_discreteTopology.continuousOn.integrableOn_compact
      finite_univ.isCompact).mono_set (subset_univ _)⟩
  obtain ⟨q, hq⟩ : ∃ q : M, q ∉ range z := by
    have h1 : (extChartAt (𝓡 3) (z v₀)).target.Infinite :=
      infinite_of_mem_nhds (extChartAt (𝓡 3) (z v₀) (z v₀)) (extChartAt_target_mem_nhds (z v₀))
    obtain ⟨x, -, hx⟩ := ((h1.image (extChartAt (𝓡 3) (z v₀)).symm.injOn).sdiff
      (finite_range z)).nonempty
    exact ⟨x, hx⟩
  let e : E3 → M := fun _ => q
  have hzq : ∀ v, z v ≠ e 0 := fun v h => hq ⟨v, h⟩
  have hcen : ∀ v, placeCentre e (place e z (some v)) = extChartAt (𝓡 3) (z v) (z v) :=
    fun v => if_neg (hzq v)
  obtain ⟨V, hV, hdisj⟩ := (finite_range z).t2_separation
  obtain ⟨δ, hδ, hδ2, hball⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ ∀ v,
      ∀ u ∈ Metric.closedBall (extChartAt (𝓡 3) (z v) (z v)) δ,
        u ∈ (extChartAt (𝓡 3) (z v)).target ∧
          (extChartAt (𝓡 3) (z v)).symm u ∈ U ∩ V (z v) := by
    have h : ∀ v, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u ∈ Metric.closedBall (extChartAt (𝓡 3) (z v) (z v)) δ,
        u ∈ (extChartAt (𝓡 3) (z v)).target ∧
          (extChartAt (𝓡 3) (z v)).symm u ∈ U ∩ V (z v) := fun v => by
      have hn : (extChartAt (𝓡 3) (z v)).target ∩
          (extChartAt (𝓡 3) (z v)).symm ⁻¹' (U ∩ V (z v)) ∈
            𝓝 (extChartAt (𝓡 3) (z v) (z v)) :=
        inter_mem (extChartAt_target_mem_nhds _)
          ((continuousAt_extChartAt_symm (z v)).preimage_mem_nhds
          ((hU.inter (hV (z v)).2).mem_nhds (by rw [extChartAt_to_inv]; exact ⟨hz v, (hV _).1⟩)))
      obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr)] with
        δ hδ u hu
      exact hsub (Metric.closedBall_subset_closedBall hδ hu)
    obtain ⟨δ, h1, h2, h3⟩ := ((eventually_all.2 h).and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and self_mem_nhdsWithin)).exists
    exact ⟨δ, h3, h2, h1⟩
  let N : Set (Fin m → E3) := {y | ∀ v, y v ∈ Metric.ball (extChartAt (𝓡 3) (z v) (z v)) δ}
  have hNo : IsOpen N := by
    simp only [N, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => Metric.isOpen_ball.preimage (continuous_apply v)
  refine ⟨N, hNo.mem_nhds fun v => Metric.mem_ball_self hδ, ?_⟩
  set s : Set (Fin m → E3) := N ∩ Diagram.configurationChartDomain z
  have hs : IsOpen s := hNo.inter (isOpen_configurationChartDomain z)
  let conf : Tree m → (Fin m → E3) → Fin m → E3 := fun S p v => S.point p (some v)
  let good : Set (Tree m) :=
    {S | S.Valid ∧ ∀ a b, S.root a = S.root b ↔ place e z a = place e z b}
  let par : Tree m → Set (Fin m → E3) := fun S =>
    closedParameters S e z δ ∩ {p | S.Pos p} ∩ conf S ⁻¹' s
  have hcover : s ⊆ ⋃ S ∈ good, conf S '' par S := by
    intro w hw
    have hmem : ∀ a, a.elim 0 w ∈ Metric.closedBall (placeCentre e (place e z a)) δ := by
      rintro (_ | v)
      · simpa [place, placeCentre_infinity] using hδ.le
      · rw [hcen]
        exact Metric.ball_subset_closedBall (hw.1 v)
    obtain ⟨S, hS, hiff, p, hA, hp⟩ := exists_tree w (place e z) fun a b hab hc => by
      refine ⟨?_, ?_⟩
      · rcases a with _ | a <;> rcases b with _ | b
        · exact absurd rfl hab
        · exact absurd hc.symm (hzq b)
        · exact absurd hc (hzq a)
        · intro heq
          refine hab (congrArg some (hw.2.2 ?_))
          show (extChartAt (𝓡 3) (z a)).symm (w a) = (extChartAt (𝓡 3) (z b)).symm (w b)
          rw [show z a = z b from hc, show w a = w b from heq]
      · have ha := hmem a
        have hb := hmem b
        rw [← hc] at hb
        rw [Metric.mem_closedBall] at ha hb
        rw [← dist_eq_norm]
        have := dist_triangle_right (a.elim 0 w) (b.elim 0 w) (placeCentre e (place e z a))
        linarith
    have hconf : conf S p = w := funext fun v => hp (some v)
    refine mem_biUnion (⟨hS, hiff⟩ : S ∈ good) ⟨p, ⟨⟨subset_closure ⟨hA, fun a => ?_⟩, hA.1⟩,
      show conf S p ∈ s by rwa [hconf]⟩, hconf⟩
    rw [hp]
    exact hmem a
  refine IntegrableOn.mono_set ?_ hcover
  rw [integrableOn_finite_biUnion (toFinite _)]
  rintro S ⟨hS, hiff⟩
  have hconf : ContDiff ℝ ∞ (conf S) := contDiff_pi.2 fun v => S.contDiff_point hS (some v)
  have hPos : IsOpen {p : Fin m → E3 | S.Pos p} := by
    simp only [Tree.Pos, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (Tree.contDiff_coord l _).continuous
  have hpar : MeasurableSet (par S) := (isClosed_closure.measurableSet.inter
    hPos.measurableSet).inter (hs.preimage hconf.continuous).measurableSet
  have hclosed : ∀ p ∈ closedParameters S e z δ, ∀ v,
      conf S p v ∈ (extChartAt (𝓡 3) (z v)).target ∧
        (extChartAt (𝓡 3) (z v)).symm (conf S p v) ∈ U ∩ V (z v) := fun p hp v => by
    have h := point_mem_ball hS hp (some v)
    rw [hcen] at h
    exact hball v _ h
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f' := fderiv ℝ (conf S)) volume
    hpar (fun p _ => ((hconf.differentiable (by simp)) p).hasFDerivAt.hasFDerivWithinAt)]
  swap
  · intro p _ p' hp' heq
    refine S.eq_of_point_eq hS hp'.1.2 fun a => ?_
    rcases a with _ | v
    · rw [S.point_none, S.point_none]
    · exact congrFun heq v
  refine integrableOn_abs_smul (ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_fderiv ℝ (conf S))) ?_
  let B : Fin m → (Fin m → E3) → M := fun v p => A v (conf S p)
  suffices h : IntegrableOn (fun p => edgePull D ζ B p (pointBasis m)) (par S) by
    refine h.congr_fun (fun p hp => ?_) hpar
    exact edgePull_comp (fun v => (((contMDiffOn_extChartAt_symm (n := ∞) (z v)).contMDiffAt
        ((isOpen_extChartAt_target (z v)).mem_nhds (hp.2.2.1 v))).mdifferentiableAt
          (by simp)).comp (conf S p) (differentiableAt_apply v _).mdifferentiableAt)
      ((hconf.differentiable (by simp)) p) fun v => EventuallyEq.rfl
  refine IntegrableOn.mono_set (t := closedParameters S e z δ ∩ par S) ?_
    fun p hp => ⟨hp.1.1, hp⟩
  refine (isCompact_closedParameters S e z δ).induction_on (p := fun t => IntegrableOn
    (fun p => edgePull D ζ B p (pointBasis m)) (t ∩ par S) volume) (by simp)
    (fun t t' htt h => h.mono_set (inter_subset_inter_left _ htt))
    (fun t t' h h' => by rw [union_inter_distrib_right]; exact h.union h') fun p₀ hp₀ => ?_
  obtain ⟨n, hn, hf⟩ := exists_contDiffOn_edgePull (D := D) (ζ := ζ) (A := B)
    (s := {p | S.Pos p}) (q₀ := p₀) fun t _ => by
    let a := t.1
    let b := (D.slotPair t).1
    have hab : a ≠ b := slot_ends_ne hD t
    let Ω : Set (Fin m → E3) := ⋂ v, conf S ⁻¹' ((fun y => y v) ⁻¹'
      ((extChartAt (𝓡 3) (z v)).target ∩ (extChartAt (𝓡 3) (z v)).symm ⁻¹' U))
    have hΩ : IsOpen Ω := isOpen_iInter_of_finite fun v => (((continuousOn_extChartAt_symm
      (z v)).isOpen_inter_preimage (isOpen_extChartAt_target (z v)) hU).preimage
        (continuous_apply v)).preimage hconf.continuous
    have hmem : p₀ ∈ Ω := mem_iInter.2 fun v => ⟨(hclosed p₀ hp₀ v).1, (hclosed p₀ hp₀ v).2.1⟩
    have hB : ∀ v, ∀ p ∈ Ω, ContMDiffAt 𝓘(ℝ, Fin m → E3) (𝓡 3) ∞ (B v) p := fun v p hp =>
      ((contMDiffOn_extChartAt_symm (n := ∞) (z v)).contMDiffAt
        ((isOpen_extChartAt_target (z v)).mem_nhds (mem_iInter.1 hp v).1)).comp p
          (S.contDiff_point hS (some v)).contMDiff.contMDiffAt
    have apart : B a p₀ ≠ B b p₀ → ExtendsAlong (ζ t) (B a) (B b) {p | S.Pos p} p₀ := fun hne =>
      extendsAlong_of_apart ((hU.preimage continuous_fst).inter ((hU.preimage continuous_snd).inter
        (isOpen_ne_fun continuous_fst continuous_snd))) (hsm t) hΩ hmem (hB a) (hB b)
        ⟨(hclosed p₀ hp₀ a).2.1, (hclosed p₀ hp₀ b).2.1, hne⟩ _
    by_cases hzab : z a = z b
    · obtain ⟨k, g, hg, hid, hg0⟩ := exists_factor_closed (e := e) (z := z) (ε := δ) hS
        (a := some a) (b := some b) ((hiff _ _).2 hzab) (fun h => hab (Option.some.inj h))
      have hsum : ∀ p, S.point p (some a) + S.scale p k • g p = S.point p (some b) := fun p => by
        rw [← hid p]
        abel
      rcases (scale_nonneg hp₀ k).lt_or_eq with hpos | hzero
      · refine apart fun heq => ?_
        have h1 : conf S p₀ a = conf S p₀ b := by
          refine (extChartAt (𝓡 3) (z a)).symm.injOn (hclosed p₀ hp₀ a).1
            (hzab ▸ (hclosed p₀ hp₀ b).1) ?_
          exact heq.trans (by rw [hzab])
        exact smul_ne_zero hpos.ne' (hg0 p₀ hp₀)
          ((hid p₀).symm.trans (sub_eq_zero.2 h1.symm))
      · let Φ : (Fin m → E3) → E3 × ℝ × E3 := fun p => (S.point p (some a), S.scale p k, g p)
        have hsrc : (extChartAt (𝓡 3) (z a)).symm (conf S p₀ a) ∈
            (extChartAt (𝓡 3) (z a)).source :=
          (extChartAt (𝓡 3) (z a)).map_target (hclosed p₀ hp₀ a).1
        obtain ⟨n, hn, f, hf, hfeq⟩ := extendsAlong_of_polar (Φ := Φ) (c := z a)
          (hblow t _ (hclosed p₀ hp₀ a).2.1) hsrc hΩ hmem
          (((S.contDiff_point hS _).prodMk ((S.contDiff_scale k).prodMk hg)).contDiffOn)
          ((extChartAt (𝓡 3) (z a)).right_inv (hclosed p₀ hp₀ a).1).symm hzero.symm (hg0 p₀ hp₀)
        have hY : (fun p => (chartPair (z a) (Φ p)).2) = B b := funext fun p => by
          show (extChartAt (𝓡 3) (z a)).symm (S.point p (some a) + S.scale p k • g p) = _
          rw [hsum, hzab]
        refine ⟨n, hn, f, hf, fun p hp => ?_⟩
        rw [← hfeq ⟨hp.1, S.scale_pos hp.2 k⟩, hY]
        rfl
    · refine apart fun heq => ?_
      exact Set.disjoint_left.1 (hdisj (mem_range_self a) (mem_range_self b) hzab)
        (hclosed p₀ hp₀ a).2.2 (show B a p₀ ∈ V (z b) by rw [heq]; exact (hclosed p₀ hp₀ b).2.2)
  obtain ⟨f, hfs, hfeq⟩ := hf (pointBasis m)
  obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  refine ⟨Metric.closedBall p₀ η, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p₀ hη), ?_⟩
  exact (((hfs.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall p₀ η)).mono_set
    inter_subset_left).congr_fun (fun p hp => hfeq p (hsub hp.1) hp.2.1.2)
      (measurableSet_closedBall.inter hpar)

/-- A form of top degree that is integrable near the coinciding points in the charts at these is
integrable near every configuration of every product of charts. -/
theorem isLocallyIntegrable_of_places
    {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} (hF : IsTopForm F)
    (h : ∀ z : Fin m → M, ∃ N ∈ 𝓝 (fun v => extChartAt (𝓡 3) (z v) (z v)),
      IntegrableOn (fun y => F (fun v => (extChartAt (𝓡 3) (z v)).symm (y v))
        (Diagram.configurationChartFrame z fun v => (extChartAt (𝓡 3) (z v)).symm (y v)))
        (N ∩ Diagram.configurationChartDomain z)) :
    IsLocallyIntegrable F := by
  intro c y₀ hy
  let z : Fin m → M := fun v => (extChartAt (𝓡 3) (c v)).symm (y₀ v)
  obtain ⟨N, hN, hint⟩ := h z
  obtain ⟨O, hON, hO, hmem⟩ := mem_nhds_iff.1 hN
  have hd : ∀ v, (extChartAt (𝓡 3) (c v)).symm (y₀ v) ∈ (extChartAt (𝓡 3) (z v)).source :=
    fun v => mem_extChartAt_source (z v)
  have hev : ∀ᶠ y in 𝓝 y₀, (∀ v, (extChartAt (𝓡 3) (c v)).symm (y v) ∈
      (extChartAt (𝓡 3) (z v)).source) ∧ change c z y ∈ O :=
    (eventually_all.2 fun v =>
      ((continuousOn_point c v).continuousAt ((isOpen_chartBox c).mem_nhds hy)).preimage_mem_nhds
        ((isOpen_extChartAt_source (z v)).mem_nhds (hd v))).and
      ((hasFDerivAt_change hy hd).continuousAt.preimage_mem_nhds (hO.mem_nhds hmem))
  refine ⟨_, hev, ?_⟩
  set W : Set (Fin m → E3) := overlap c z ∩ change c z ⁻¹' O
  have hW : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) (isOpen_overlap c z) hO
    exact (hasFDerivAt_change hy.1.1 hy.2).continuousAt.continuousWithinAt
  refine IntegrableOn.mono_set (t := W) ?_ fun y hy => ⟨⟨hy.2, hy.1.1⟩, hy.1.2⟩
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (f' := fderiv ℝ (change c z)) volume hW.measurableSet
    (fun y hy =>
      (hasFDerivAt_change hy.1.1.1 hy.1.2).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (fun y hy y' hy' e => by rw [← change_change hy.1, e, change_change hy'.1]) _).1
      (hint.mono_set (image_subset_iff.2 fun y hy =>
        ⟨hON hy.2, (mapsTo_change c z hy.1).1⟩))
  refine (integrableOn_mul_of_abs_smul (ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_fderiv ℝ (change c z))) hI).congr_fun (fun y hy => ?_) hW.measurableSet
  have hd' := hasFDerivAt_change hy.1.1.1 hy.1.2
  show (fderiv ℝ (change c z) y).det * _ = _
  simp only [hd'.fderiv, det_changeDeriv, symm_change hy.1]
  exact (hF c z _ (fun v => (extChartAt (𝓡 3) (c v)).map_target (hy.1.1.1 v)) hy.1.2).symm

end Gauge.AxelrodSinger

end
