/-
Narrow boxes which all members of a twisted family cross alike.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.SlideEnd
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Connection

/-!
# Boxes for the slide

Narrow boxes at the zeros of index two other than the end are crossed by all members as by the
field.  With the narrowed box of the end, when its tube misses theirs, they give nodes of the two
members which lie on the two sides of the crossing.

## Main results

* `HandleCalculus.Cerf.IsTwist.exists_radius_unchanged`: a box which all members cross alike;
* `HandleCalculus.Cerf.IsTwist.exists_narrow`: all of them;
* `HandleCalculus.Cerf.IsTwist.crossPoint_notMem_endSide`: their cores miss the tube of the end;
* `HandleCalculus.Cerf.IsTwist.isFieldNode_slide`: the nodes.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition

/-- The squash of a small point is undone at most twofold. -/
theorem norm_unsquash_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖unsquash z‖ ≤ 2 * ‖z‖ := by
  have h : 1 / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : (1 : ℝ) / 2 ≤ √(1 - ‖z‖ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  rw [unsquash, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) h2) two_pos]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- A core which misses a closed set has a narrow box whose side misses it. -/
theorem exists_scale_notMem {S : Set M} {φ : ℝ → M → M} {h : M → ℝ} {m : ℕ}
    {c : Fin m → ℂ × ℂ → M} {δ : ℝ} (hδ : 0 < δ)
    (hT : IsTubeSystem S fun i => sideTube φ h fun p => c i (p.1, δ • p.2)) {L : Set M}
    (hL : IsClosed L) (i : Fin m)
    (hcore : ∀ s : ℝ, crossPoint φ h (c i ((Circle.exp s : ℂ), 0)) ∉ L) :
    ∃ r > 0, r ≤ δ ∧ ∀ (s : ℝ) (w : ℂ), ‖w‖ < 1 →
      crossPoint φ h (c i ((Circle.exp s : ℂ), r • w)) ∉ L := by
  obtain ⟨ρ, hρ, H⟩ := IsTubeSystem.exists_radius_notMem (S := S)
    (T := fun _ : Fin 1 => sideTube φ h fun p => c i (p.1, δ • p.2))
    ⟨fun _ => hT.contMDiff i, fun _ => hT.periodic i, fun _ => hT.mfderiv_injective i,
      fun _ _ _ _ _ _ eq => ⟨Subsingleton.elim _ _, (hT.injective _ _ _ _ _ _ eq).2⟩,
      fun _ => hT.mem i⟩ hL fun _ s => by simpa [sideTube, boxSide] using hcore s
  have hm : 0 < min ρ 1 / 4 := div_pos (lt_min hρ one_pos) four_pos
  have hm1 : min ρ 1 / 4 ≤ 1 / 4 := by linarith [min_le_right ρ 1]
  refine ⟨δ * (min ρ 1 / 4), mul_pos hδ hm, mul_le_of_le_one_right hδ.le (by linarith),
    fun s w hw => ?_⟩
  have hz : ‖(min ρ 1 / 4) • w‖ ≤ min ρ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hm.le]
    exact mul_le_of_le_one_right hm.le hw.le
  have hmem := H 0 s (unsquash ((min ρ 1 / 4) • w))
    ((norm_unsquash_le (hz.trans (by linarith))).trans_lt
      (by linarith [min_le_left ρ 1, lt_min hρ one_pos]))
  simp only [sideTube, boxSide] at hmem
  rwa [squash_unsquash (lt_of_le_of_lt hz (by linarith)), smul_smul] at hmem

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : Fin m → ℂ × ℂ → M} {l k : Fin m}
  {v v' : ℝ} {D : TwistData M}

namespace IsTwist

variable (T : IsTwist g a b X φ c l k v v' D)
include T

omit [CompactSpace M] in
/-- A point of the level whose orbit meets a point of the chart does not run to a centre other
than the end. -/
theorem not_tendsto_point {i : Fin m} (hi : i ≠ k) {q : ℂ × ℝ} (hq : q ∈ D.domain) :
    ¬Tendsto (fun t => φ t (D.point φ (fun x => g x - v) (c k) q)) atTop (𝓝 (c i 0)) := by
  intro hlim
  obtain ⟨t, ht⟩ := T.exists_flow_point q
  have hlim' : Tendsto (fun r => φ r (c k ((Circle.exp (D.coord q).1 : ℂ), (D.coord q).2))) atTop
      (𝓝 (c i 0)) := by
    rw [← ht]
    exact (tendsto_flow_iff T.isFlow t).1.2 hlim
  by_cases hz : (D.coord q).2 = 0
  · rw [hz] at hlim'
    exact hi (T.family.eq_of_value (congrArg g
      (tendsto_nhds_unique hlim' (T.tendsto_circle _))))
  · obtain ⟨r, hr⟩ := T.exit _ ⟨by linarith [(abs_lt.1 hq.1).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hq.1).2, Real.pi_gt_three]⟩ hq.2 hz
    have := (monotone_height T.pseudo T.isFlow T.family.isMorse.1 _).ge_of_tendsto
      ((T.family.isMorse.1.continuous.tendsto _).comp hlim') r
    linarith [(T.family.middle i).2]

/-- Near the first circle of a box other than that of the end all members cross the lower level
as the field does. -/
theorem exists_radius_unchanged {i : Fin m} (hi : i ≠ k) : ∃ δ > 0, ∀ q : ℂ × ℂ, ‖q.1‖ = 1 →
    ‖q.2‖ < δ → ∀ p, (c i q ∈ IsFlowCut.crossed (D.flow p) (fun x => g x - a) ↔
      c i q ∈ IsFlowCut.crossed φ fun x => g x - a) ∧
    (c i q ∈ IsFlowCut.crossed φ (fun x => g x - a) →
      crossPoint (D.flow p) (fun x => g x - a) (c i q) =
        crossPoint φ (fun x => g x - a) (c i q)) := by
  rcases T.box_sides i with hlow | hhigh
  · exact ⟨1, one_pos, fun q h1 h2 p => T.crossPoint_of_le p
      (hlow q ⟨h1.trans_lt one_lt_two, h2.trans one_lt_two⟩).le⟩
  have F := T.family
  obtain ⟨K, hKc, hK, hfix, hout⟩ := T.exists_support
  set e := D.point φ (fun x => g x - v) (c k)
  have hKim : IsClosed (e '' K) :=
    (hKc.image_of_continuousOn (T.contMDiffOn_point.continuousOn.mono hK)).isClosed
  set O : Set M := {x | x ∈ IsFlowCut.crossed φ (fun x => g x - v) ∧
    crossPoint φ (fun x => g x - v) x ∉ e '' K}
  have hO : IsOpen O :=
    (show ContinuousOn (crossPoint φ fun x => g x - v) (IsFlowCut.crossed φ fun x => g x - v) from
      fun x hx => (contMDiffAt_crossPoint T.cut T.isFlow hx).continuousAt.continuousWithinAt
      ).isOpen_inter_preimage (isOpen_crossed T.cut T.isFlow) hKim.isOpen_compl
  have hd : ∀ u : ℂ, ‖u‖ = 1 → ((u, 0) : ℂ × ℂ) ∈ boxDomain := fun u hu =>
    ⟨hu.trans_lt one_lt_two, by simp⟩
  have hcore : ∀ u : ℂ, ‖u‖ = 1 → c i (u, 0) ∈ O := by
    intro u hu
    have htop := box_tendsto_center (T.isFlowBox i) (hu.trans_lt one_lt_two)
    have hcr : c i (u, 0) ∈ IsFlowCut.crossed φ fun x => g x - v := by
      obtain ⟨⟨p, hp, hbot⟩, -⟩ := exists_limits F.isMorse T.pseudo T.isFlow (c i (u, 0))
      refine (mem_crossed_sub_iff T.cut T.isFlow hp
        (T.pseudo.eq_zero _ (F.critical i)) hbot htop).2 ⟨?_,
          T.lt'.trans (hhigh 0 (by simp [boxDomain]))⟩
      by_contra hge
      have hxc : ¬IsCriticalPoint (𝓡 4) g (c i (u, 0)) := fun hc => by
        have e' : c i (u, 0) = c i 0 := tendsto_nhds_unique
          (tendsto_const_nhds.congr fun t => (T.pseudo.flow_eq_self T.isFlow hc t).symm) htop
        have h1 := congrArg Prod.fst ((T.isFlowBox i).injOn (hd u hu) (by simp [boxDomain]) e')
        simp only [Prod.fst_zero] at h1
        simp [h1] at hu
      have hpi : g p < g (c i 0) := (lt_of_tendsto_atBot F.isMorse.1 T.pseudo T.isFlow hxc
        hbot).trans (lt_of_tendsto_atTop F.isMorse.1 T.pseudo T.isFlow hxc htop)
      obtain ⟨j, rfl⟩ := F.exists_centre (T.pseudo.eq_zero_iff.1 hp)
        (T.lt.trans_le (not_lt.1 hge)) (hpi.trans (F.middle i).2)
      obtain ⟨t, w, hw, ht⟩ := exists_flow_eq_axis (T.isFlowBox j) T.isFlow (T.flow_centre j)
        (fun h => hxc (by rw [h]; exact T.pseudo.eq_zero_iff.1 hp)) hbot
      exact hi (T.only j i w ⟨hw, by rw [← ht, (tendsto_flow_iff T.isFlow t).1]; exact htop⟩).2
    refine ⟨hcr, ?_⟩
    rintro ⟨q, hq, eq⟩
    refine T.not_tendsto_point hi (hK hq) ?_
    show Tendsto (fun t => φ t (e q)) atTop _
    rw [eq]
    exact (tendsto_flow_iff T.isFlow _).1.2 htop
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ u ∈ sphere (0 : ℂ) 1, c i (u, z) ∈ O := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      (P := fun z u => c i (u, z) ∈ O) fun u hu => ?_
    rw [mem_sphere_zero_iff_norm] at hu
    exact (ContinuousAt.comp (g := c i) (f := fun w : ℂ × ℂ => (w.2, w.1)) (x := ((0 : ℂ), u))
      ((T.isFlowBox i).isLocalDiffeomorphAt _ (hd u hu)).contMDiffAt.continuousAt
      (by fun_prop)).eventually (hO.mem_nhds (hcore u hu))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min r 1, lt_min hr one_pos, fun q h1 h2 p => ?_⟩
  obtain ⟨hx, hy'⟩ := hball q.2 (mem_ball_zero_iff.2 (h2.trans_le (min_le_left _ _))) q.1
    (mem_sphere_zero_iff_norm.2 h1)
  have hgt := hhigh q ⟨h1.trans_lt one_lt_two,
    (h2.trans_le (min_le_right _ _)).trans one_lt_two⟩
  set x := c i q
  set y := crossPoint φ (fun x => g x - v) x
  have hy : g y = v := sub_eq_zero.1 (apply_crossPoint hx)
  have ht : φ (IsFlowCut.crossTime φ (fun x => g x - v) x) y = x := T.isFlow.apply_neg _ _
  obtain ⟨-, hiff, heq⟩ := T.crossPoint_band p hy hy (hout p y hy hy') ht hgt
  have hxy : x ∈ IsFlowCut.crossed φ (fun z => g z - a) ↔
      y ∈ IsFlowCut.crossed φ fun z => g z - a :=
    ⟨fun h => (T.cut_low.crossTime_flow T.isFlow h _).1,
      fun h => ht ▸ (T.cut_low.crossTime_flow T.isFlow h _).1⟩
  refine ⟨hiff.trans hxy.symm, fun hc => (heq (hxy.1 hc)).trans ?_⟩
  conv_rhs => rw [← ht, crossPoint_flow T.cut_low T.isFlow (hxy.1 hc) _]

/-- **Narrow boxes**: apart from that of the end, every member crosses their sides as the field
does. -/
theorem exists_narrow : ∃ δ > 0, δ ≤ 1 ∧
    IsTubeSystem {x | g x - a = 0} (fun i => sideTube (D.flow ![1, 1, 0, 1]) (fun x => g x - a)
      fun p => c i (p.1, δ • p.2)) ∧
    (∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ → ‖q'.1‖ = 1 → ‖q'.2‖ < δ →
      ∀ t, D.flow ![1, 1, 0, 1] t (c i q) = c j q' → i = j ∧ q = q') ∧
    ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ →
      c i q ∈ IsFlowCut.crossed φ (fun x => g x - a) ∧
      ∀ p, c i q ∈ IsFlowCut.crossed (D.flow p) (fun x => g x - a) ∧
        crossPoint (D.flow p) (fun x => g x - a) (c i q) =
          crossPoint φ (fun x => g x - a) (c i q) := by
  have F := T.family
  set P : Fin 4 → ℝ := ![1, 1, 0, 1]
  obtain ⟨δ₀, hδ₀, hδ₀1, hcr, honce⟩ := exists_good_scale (F.isFlowCut P) (F.isFlow P)
    (c := c) (F.isFlowBox P) F.disjoint fun i u hu => by
      by_contra hc
      obtain ⟨l', z, -, hl', -⟩ := F.exists_connection_of_notMem hu hc
      exact T.not_isConnection (fun j => by fin_cases j <;> simp [P]) (by simp [P]) l' i z hl'
  have hun : ∀ i, ∃ δ > 0, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ → ∀ p,
      (c i q ∈ IsFlowCut.crossed (D.flow p) (fun x => g x - a) ↔
        c i q ∈ IsFlowCut.crossed φ fun x => g x - a) ∧
      (c i q ∈ IsFlowCut.crossed φ (fun x => g x - a) →
        crossPoint (D.flow p) (fun x => g x - a) (c i q) =
          crossPoint φ (fun x => g x - a) (c i q)) := fun i => by
    by_cases hi : i = k
    · exact ⟨1, one_pos, fun h => absurd hi h⟩
    · obtain ⟨δ, hδ, H⟩ := T.exists_radius_unchanged hi
      exact ⟨δ, hδ, fun _ => H⟩
  choose δu hδu hU using hun
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 δ₀ ∧ ∀ i, x < δu i :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hδ₀) (eventually_all.2 fun i =>
      mem_of_superset (Ioo_mem_nhdsGT (hδu i)) fun _ h => h.2)
  obtain ⟨δ, ⟨hδ, hδ'⟩, hlt⟩ := hev.exists
  have hsm : ∀ {w : ℂ}, ‖w‖ < 1 → ‖δ • w‖ < δ₀ := fun hw => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_lt_of_lt_one_right hδ hw).trans hδ'
  refine ⟨δ, hδ, hδ'.le.trans hδ₀1, ?_, fun i j q q' h1 h2 h1' h2' t ht =>
    honce i j q q' h1 (h2.trans hδ') h1' (h2'.trans hδ') t ht, fun i hi q h1 h2 => ?_⟩
  · refine isTubeSystem_sideTube (F.isFlowCut P) (F.isFlow P)
      (fun i => isFlowBox_scale (F.isFlowBox P i) hδ (hδ'.le.trans hδ₀1))
      (fun i q h1 h2 => hcr i (q.1, δ • q.2) h1 (hsm h2)) fun i j q q' h1 h2 h1' h2' t ht => ?_
    obtain ⟨hij, e⟩ := honce i j (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hsm h2) h1' (hsm h2') t ht
    simp only [Prod.mk.injEq] at e
    exact ⟨hij, Prod.ext e.1 (smul_right_injective ℂ hδ.ne' e.2)⟩
  · have H := hU i hi q h1 (h2.trans (hlt i))
    have h0 := (H P).1.1 (hcr i q h1 (h2.trans hδ'))
    exact ⟨h0, fun p => ⟨(H p).1.2 h0, (H p).2 h0⟩⟩

omit [CompactSpace M] in
/-- The core of a box other than that of the end misses the tube of the end. -/
theorem crossPoint_notMem_endSide {i : Fin m} (hi : i ≠ k) {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) {u : ℂ}
    (hu : ‖u‖ = 1)
    (hc : c i (u, 0) ∈ IsFlowCut.crossed (D.flow ![1, 1, σ, 1]) fun x => g x - a) :
    crossPoint (D.flow ![1, 1, σ, 1]) (fun x => g x - a) (c i (u, 0)) ∉
      D.endSide (fun x => g x - a) (c k) σ := by
  rintro ⟨q, ⟨hq1, hq2⟩, eq⟩
  rw [mem_sphere_zero_iff_norm] at hq1
  rw [mem_closedBall_zero_iff] at hq2
  obtain ⟨hm, -⟩ := T.crossPoint_endBox hσ hq1 hq2
  obtain ⟨t, ht⟩ := (crossPoint_eq_iff (T.family.isFlowCut _) (T.family.isFlow _) hm).1 ⟨hc, eq⟩
  have hbd : ((q.1, (⟨D.scale / 8 * q.2.re,
      D.scale * (D.normal * D.stretch) / 8 * q.2.im⟩ : ℂ)) : ℂ × ℂ) ∈ boxDomain :=
    ⟨hq1.trans_lt one_lt_two, (T.end_lt_side hq2).trans (T.side_mem.2.trans_lt one_lt_two)⟩
  have hlim₀ : Tendsto (fun r => D.flow ![1, 1, σ, 1] r (D.endBox (c k) q)) atTop
      (𝓝 (c i 0)) := by
    refine (tendsto_flow_iff (T.family.isFlow _) t).1.1 ?_
    rw [ht]
    exact box_tendsto_center (T.family.isFlowBox _ i) (hu.trans_lt one_lt_two)
  have hlim : Tendsto (fun r => φ r (D.endBox (c k) q)) atTop (𝓝 (c i 0)) := by
    refine hlim₀.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact T.flow_above _ r _ (T.lt_endBox hbd).le hr
  rw [T.endBox_eq hq1, T.coord_endArg] at hlim
  set z : ℂ := ⟨D.scale / 8 * q.2.re, D.scale * (D.normal * D.stretch) / 8 * q.2.im⟩
  by_cases hz : z = 0
  · rw [show (Prod.mk q.1.arg z).2 = (0 : ℂ) from hz] at hlim
    exact hi (T.family.eq_of_value (congrArg g (tendsto_nhds_unique hlim (T.tendsto_circle _))))
  · obtain ⟨r, hr⟩ := T.exit (q.1.arg, z) ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
      (T.end_lt_side hq2) hz
    have := (monotone_height T.pseudo T.isFlow T.family.isMorse.1 _).ge_of_tendsto
      ((T.family.isMorse.1.continuous.tendsto _).comp hlim) r
    linarith [(T.family.middle i).2]

omit [CompactSpace M] in
/-- The core of a box other than that of the end misses the meridian region of the start. -/
theorem crossPoint_ne_meridian {i : Fin m} (hi : i ≠ k) {w : ℂ} (hw : ‖w‖ = 1)
    (hc : c i (w, 0) ∈ IsFlowCut.crossed φ fun x => g x - a) {u : ℂ × ℝ} (hu : u.1 ≠ 0)
    (hu12 : ‖u.1‖ ≤ 12) (hu2 : |u.2| ≤ 2) :
    crossPoint φ (fun x => g x - a) (c i (w, 0)) ≠ D.meridian φ (fun x => g x - a) (c l) u := by
  intro eq
  obtain ⟨hdom, hval⟩ := T.meridian_eq u ((Complex.abs_re_le_norm _).trans hu12)
    ((Complex.abs_im_le_norm _).trans hu12) hu2
  obtain ⟨hcr, hcp⟩ := hval hu
  obtain ⟨r, hr⟩ := (crossPoint_eq_iff T.cut_low T.isFlow hcr).1 ⟨hc, hcp.trans eq.symm⟩
  refine T.not_tendsto_point hi hdom ((tendsto_flow_iff T.isFlow r).1.1 ?_)
  rw [hr]
  exact box_tendsto_center (T.isFlowBox i) (hw.trans_lt one_lt_two)

omit [CompactSpace M] in
/-- **The nodes of the two members on the sides of the crossing.** -/
theorem isFieldNode_slide {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (honce : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ → ‖q'.1‖ = 1 → ‖q'.2‖ < δ →
      ∀ t, D.flow ![1, 1, 0, 1] t (c i q) = c j q' → i = j ∧ q = q')
    (hnar : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < δ →
      c i q ∈ IsFlowCut.crossed φ (fun x => g x - a) ∧
      ∀ p, c i q ∈ IsFlowCut.crossed (D.flow p) (fun x => g x - a) ∧
        crossPoint (D.flow p) (fun x => g x - a) (c i q) =
          crossPoint φ (fun x => g x - a) (c i q))
    {r : Fin m → ℝ × ℝ} (hk : r k = (D.scale / 8, D.scale * (D.normal * D.stretch) / 8))
    (hr : ∀ i, i ≠ k → 0 < (r i).1 ∧ 0 < (r i).2 ∧ (r i).1 ≤ δ ∧ (r i).2 ≤ δ)
    (hmiss : ∀ j, j ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      crossPoint φ (fun x => g x - a) (scaleBox (c j) (r j).1 (r j).2 q) ∉
        D.endSide (fun x => g x - a) (c k) σ) :
    IsFieldNode (D.field ![1, 1, σ, 1]) (D.flow ![1, 1, σ, 1])
      ⟨fun x => g x - a, m, fun i => sideTube (D.flow ![1, 1, σ, 1]) (fun x => g x - a)
        (scaleBox (c i) (r i).1 (r i).2)⟩ := by
  have F := T.family
  set h : M → ℝ := fun x => g x - a
  set fl : ℝ → M → M := D.flow ![1, 1, σ, 1]
  set d : Fin m → ℂ × ℂ → M := fun i => scaleBox (c i) (r i).1 (r i).2
  have hdk : d k = D.endBox (c k) := by simp [d, hk, TwistData.endBox]
  have hall : ∀ i, 0 < (r i).1 ∧ 0 < (r i).2 ∧ (r i).1 ≤ 1 ∧ (r i).2 ≤ 1 := fun i => by
    by_cases hi : i = k
    · have h1 := mul_pos T.scale_pos (mul_pos T.normal_pos T.stretch_pos)
      have h2 := T.scale_le
      have h3 := T.side_mem.2
      have h4 := T.scale_pos
      rw [hi, hk]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hr i hi
      exact ⟨h1, h2, h3.trans hδ1, h4.trans hδ1⟩
  have hlt : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.2‖ < 1 →
      ‖(⟨(r i).1 * q.2.re, (r i).2 * q.2.im⟩ : ℂ)‖ < δ := fun i hi q hq =>
    (norm_axes_le ((abs_of_pos (hr i hi).1).trans_le (hr i hi).2.2.1)
      ((abs_of_pos (hr i hi).2.1).trans_le (hr i hi).2.2.2) q.2).trans_lt
      (mul_lt_of_lt_one_right hδ hq)
  have hd : ∀ i, i ≠ k → ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 →
      d i q ∈ IsFlowCut.crossed φ h ∧ ∀ p, d i q ∈ IsFlowCut.crossed (D.flow p) h ∧
        crossPoint (D.flow p) h (d i q) = crossPoint φ h (d i q) :=
    fun i hi q h1 h2 => hnar i hi (q.1, ⟨(r i).1 * q.2.re, (r i).2 * q.2.im⟩) h1 (hlt i hi q h2)
  have hcross : ∀ i, IsCrossedSide fl h (d i) := fun i q h1 h2 => by
    rcases eq_or_ne i k with rfl | hi
    · rw [hdk]; exact (T.crossPoint_endBox hσ h1 h2.le).1
    · exact ((hd i hi q h1 h2).2 _).1
  have hne : ∀ j, j ≠ k → ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
      crossPoint fl h (d k q) ≠ crossPoint fl h (d j q') := by
    intro j hj q q' h1 h2 h1' h2' eq
    rw [((hd j hj q' h1' h2').2 _).2, hdk] at eq
    exact hmiss j hj q' h1' h2'
      ⟨q, ⟨mem_sphere_zero_iff_norm.2 h1, mem_closedBall_zero_iff.2 h2.le⟩, eq⟩
  have honce' : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
      ∀ t, fl t (d i q) = d j q' → i = j ∧ q = q' := by
    intro i j q q' h1 h2 h1' h2' t ht
    have heq : crossPoint fl h (d i q) = crossPoint fl h (d j q') := by
      rw [← ht]
      exact (crossPoint_flow (F.isFlowCut _) (F.isFlow _) (hcross i q h1 h2) t).symm
    rcases eq_or_ne i k with rfl | hi
    · rcases eq_or_ne j i with rfl | hj
      · rw [hdk] at ht
        exact ⟨rfl, T.endBox_once _ h1 h2.le h1' h2'.le ht⟩
      · exact absurd heq (hne j hj q q' h1 h2 h1' h2')
    rcases eq_or_ne j k with rfl | hj
    · exact absurd heq.symm (hne i hi q' q h1' h2' h1 h2)
    obtain ⟨-, hi'⟩ := hd i hi q h1 h2
    obtain ⟨-, hj'⟩ := hd j hj q' h1' h2'
    rw [(hi' _).2, ← (hi' ![1, 1, 0, 1]).2, (hj' _).2, ← (hj' ![1, 1, 0, 1]).2] at heq
    obtain ⟨t', ht'⟩ := (crossPoint_eq_iff (F.isFlowCut _) (F.isFlow _) (hi' _).1).1
      ⟨(hj' _).1, heq⟩
    obtain ⟨rfl, e⟩ := honce i j (q.1, ⟨(r i).1 * q.2.re, (r i).2 * q.2.im⟩)
      (q'.1, ⟨(r j).1 * q'.2.re, (r j).2 * q'.2.im⟩) h1 (hlt i hi q h2) h1' (hlt j hj q' h2')
      t' ht'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := Complex.mk.inj e2
    exact ⟨rfl, Prod.ext e1 (Complex.ext (mul_left_cancel₀ (hr i hi).1.ne' e3)
      (mul_left_cancel₀ (hr i hi).2.1.ne' e4))⟩
  have hdbox : ∀ i, IsFlowBox fl (d i) := fun i =>
    isFlowBox_scaleBox (F.isFlowBox _ i) (hall i).1 (hall i).2.2.1 (hall i).2.1 (hall i).2.2.2
  have hsub : ∀ i, d i '' boxDomain ⊆ c i '' boxDomain := by
    rintro i _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem _ (axes_mem_boxDomain ((abs_of_pos (hall i).1).trans_le (hall i).2.2.1)
      ((abs_of_pos (hall i).2.1).trans_le (hall i).2.2.2) hq)
  exact isFieldNode_of_boxes (N := ⟨h, m, fun i => sideTube fl h (d i)⟩)
    (F.pseudo _).contMDiff_field (F.isFlow _) (F.isLinearZero _) (F.isFlowCut _)
    (fun p i hp => (F.neg_iff hp).1)
    (isTubeSystem_sideTube (F.isFlowCut _) (F.isFlow _) hdbox hcross honce')
    hdbox (fun i j hij => (F.disjoint hij).mono (hsub i) (hsub j))
    (fun p => (F.centre' _ p).trans (exists_congr fun i => by
      rw [show d i 0 = c i 0 from scaleBox_zero (c i) _ _ 0]))
    fun i s w => ⟨_, rfl⟩

end IsTwist

end HandleCalculus.Cerf

end
