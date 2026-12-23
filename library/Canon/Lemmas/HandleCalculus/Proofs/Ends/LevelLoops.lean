/-
The classes of the level of a node which die in the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Arc
import Canon.Lemmas.Manifold.HomotopicAvoidThin

/-!
# Loops in the level of a node

Read in the level along the flow, a homomorphism of the fundamental group of the level is a
cocycle on the crossed points.  If it kills the attaching circles it is trivial on the crossed
loops near the cores and cocores of the boxes, so it extends over them; what remains is covered by
curves, so the cocycle is trivial on the crossed loops in every coordinate ball and extends to the
manifold.

## Main result

* `HandleCalculus.Ends.IsGradient.eq_one_of_killsLoop_core`: a homomorphism which kills the
  attaching circles kills the classes of the level which die in the manifold.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle Canon.MorseDynamics HandleCalculus.Cerf
open FundamentalGroup (KillsLoop circleLoop fromPath)
open scoped Manifold ContDiff Topology unitInterval Real

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {E : Ends 4 M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Along the second axis the orbits of a box come from its centre. -/
theorem box_tendsto_center_atBot {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) {y : ℂ} (hy : ‖y‖ < 2) :
    Tendsto (fun t => φ t (c (0, y))) atBot (𝓝 (c 0)) := by
  have h0 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hlim : Tendsto (fun t : ℝ => boxFlow t ((0, y) : ℂ × ℂ)) atBot (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Real.exp t • y) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.smul_const y
    simp only [boxFlow_apply, smul_zero]
    exact (tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds this
  refine ((hc.isLocalDiffeomorphAt 0 h0).contMDiffAt.continuousAt.tendsto.comp hlim).congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  refine (hc.flow_eq _ ⟨by simp, hy⟩ t ⟨by simp, ?_⟩).symm
  simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact (mul_le_of_le_one_left (norm_nonneg y) (Real.exp_le_one_iff.2 ht)).trans_lt hy

/-- A transport on the pairs of an angle and a normal coordinate which is periodic and trivial on
one period is trivial on the paths between points which differ by periods. -/
theorem toFun_eq_one_of_periodic {G : Type*} [Group G] (ρ : PathTransport (ℝ × ℂ) G)
    (hper : ∀ {a b : ℝ × ℂ} (p : Path a b) {a' b' : ℝ × ℂ} (q : Path a' b'),
      (∀ t, q t = p t + ((2 * π : ℝ), (0 : ℂ))) → ρ.toFun q = ρ.toFun p)
    (hone : ρ.toFun (Path.segment (0 : ℝ × ℂ) ((2 * π : ℝ), (0 : ℂ))) = 1) {a b : ℝ × ℂ}
    (k : ℤ) (hab : b = a + k • ((2 * π : ℝ), (0 : ℂ))) (p : Path a b) : ρ.toFun p = 1 := by
  set e : ℝ × ℂ := ((2 * π : ℝ), (0 : ℂ))
  set F : ℝ × ℂ → G := fun z => ρ.toFun (Path.segment 0 z) with hF
  have hpath : ∀ {x y : ℝ × ℂ} (q : Path x y), F x * ρ.toFun q = F y := fun {x y} q => by
    rw [hF, ← ρ.map_trans]
    exact ρ.map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  have hp : Periodic F e := fun z => by
    let q : Path ((0 : ℝ × ℂ) + e) (z + e) :=
      (Path.segment 0 z).map (continuous_id.add continuous_const)
    have h1 : F (0 + e) = 1 := by rw [zero_add]; exact hone
    have h2 : ρ.toFun q = F z := hper _ q fun t => rfl
    rw [← hpath q, h1, one_mul, h2]
  have hb : F b = F a := by rw [hab, hp.zsmul k]
  exact mul_eq_left.1 ((hpath p).trans hb)

variable [T2Space M]

namespace IsGradient

/-- Every point has small neighbourhoods which meet the crossed points in path-connected sets. -/
theorem exists_isPathConnected_inter_crossed (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPathConnected (W ∩ IsFlowCut.crossed φ N.cut) := by
  obtain ⟨m, g, V, hV, hg, hsub⟩ := hX.exists_thin_compl_crossed hf hN hs
  exact Manifold.exists_isPathConnected_inter_of_thin (P := ℝ × ℝ) (by simp) hV hg hsub x hU

/-- **The kernel of the level.**  A homomorphism of the fundamental group of the level of a node
which kills the attaching circles kills every class of the level which dies in the manifold. -/
theorem eq_one_of_killsLoop_core (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) {G : Type*} [Group G] {x₀ : ↥N.level}
    (ψ : FundamentalGroup ↥N.level x₀ →* G) (core : Fin N.count → C(Circle, ↥N.level))
    (hcore : ∀ k s, (core k (Circle.exp s) : M) = N.tube k (s, 0))
    (hkill : ∀ k, KillsLoop ψ (core k)) {g : FundamentalGroup ↥N.level x₀}
    (hg : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥N.level, M)) x₀ g = 1) :
    ψ g = 1 := by
  classical
  obtain ⟨τ, hτ, hτl⟩ := FundamentalGroup.exists_pathTransport_killsLoop ψ
  set D : Set M := IsFlowCut.crossed φ N.cut with hD
  have hDo : IsOpen D := isOpen_crossed hN.isFlowCut hN.isFlow
  let cp : C(↥D, ↥N.level) := ⟨fun x => ⟨crossPoint φ N.cut x, apply_crossPoint x.2⟩,
    ((continuousOn_of_forall_continuousAt fun x hx =>
      (contMDiffAt_crossPoint hN.isFlowCut hN.isFlow hx).continuousAt).comp_continuous
        continuous_subtype_val fun x => x.2).subtype_mk _⟩
  -- the cocycle of the crossed points
  set Φ : ∀ a b : M, Path a b → G := (τ.comap cp).toCocycle
  have hΦ : VanKampen.IsCocycleOn D Φ := (τ.comap cp).isCocycleOn_toCocycle
  have hval : ∀ {a b : M} (p : Path a b) (hp : ∀ t, p t ∈ D) {a' b' : ↥N.level} (q : Path a' b'),
      (∀ t, (q t : M) = crossPoint φ N.cut (p t)) → Φ _ _ p = τ.toFun q := fun p hp _ _ q hq => by
    refine ((τ.comap cp).toCocycle_of_forall_mem p hp).trans ?_
    exact τ.toFun_congr _ _ fun t => Subtype.ext (hq t).symm
  obtain ⟨c, hc, -, hzero, hside⟩ := hN.exists_boxes
  set B : Set (ℂ × ℂ) := {q | ‖q.1‖ < 1 ∧ ‖q.2‖ < 1} with hB
  have hBo : IsOpen B := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hBsub : B ⊆ boxDomain := fun q hq => ⟨hq.1.trans one_lt_two, hq.2.trans one_lt_two⟩
  have hcB : ∀ k, IsLocalHomeomorphOn (c k) B := fun k =>
    IsLocalDiffeomorphOn.isLocalHomeomorphOn fun q => (hc k).isLocalDiffeomorphAt q (hBsub q.2)
  have hopen : ∀ k (U : Set (ℂ × ℂ)), IsOpen U → U ⊆ B → IsOpen (c k '' U) := fun k U hU hUB =>
    isOpen_iff_mem_nhds.2 fun _ ⟨q, hq, e⟩ => e ▸
      (hcB k).map_nhds_eq (hUB hq) ▸ image_mem_map (hU.mem_nhds hq)
  have hflowopen : ∀ t {U : Set M}, IsOpen U → IsOpen (φ t '' U) := fun t U hU => by
    have : φ t '' U = φ (-t) ⁻¹' U := by
      ext x
      exact ⟨fun ⟨y, hy, e⟩ => by rwa [mem_preimage, ← e, hN.isFlow.neg_apply],
        fun hx => ⟨_, hx, hN.isFlow.apply_neg _ _⟩⟩
    rw [this]
    exact hU.preimage (hN.isFlow.continuous.comp (continuous_const.prodMk continuous_id))
  set O : Set M := D ∪ ⋃ k, ⋃ t, φ t '' (c k '' B) with hO
  have hOo : IsOpen O :=
    hDo.union (isOpen_iUnion fun k => isOpen_iUnion fun t => hflowopen t (hopen k B hBo Subset.rfl))
  -- the loops near the moved boxes
  have hbox : ∀ k (t₀ : ℝ) {a : M} (p : Path a a),
      (∀ s, p s ∈ φ t₀ '' (c k '' B) ∩ D) → Φ _ _ p = 1 := by
    intro k t₀ a p hp
    have hq : ∀ s, ∃ q : ↥B, φ t₀ (c k q) = p s := fun s => by
      obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := (hp s).1
      exact ⟨⟨q, hq⟩, e⟩
    choose q hqe using hq
    have hemb : Topology.IsOpenEmbedding fun z : ↥B => c k z :=
      Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuousOn_iff_continuous_domRestrict.1 (hcB k).continuousOn)
        (fun z z' e => Subtype.ext ((hc k).injOn (hBsub z.2) (hBsub z'.2) e)) fun U hU => by
          rw [← image_image]
          exact hopen k _ (hBo.isOpenMap_subtype_val U hU) (Subtype.coe_image_subset _ _)
    have hcq : ∀ s, c k (q s) = φ (-t₀) (p s) := fun s => by rw [← hqe, hN.isFlow.neg_apply]
    have hqc : Continuous q := hemb.isInducing.continuous_iff.2 (by
      simp only [comp_def, hcq]
      exact hN.isFlow.continuous.comp (continuous_const.prodMk p.continuous))
    have hne : ∀ s, ((q s : ℂ × ℂ).1) ≠ 0 := fun s h0 => by
      have hlim : Tendsto (fun t => φ t (p s)) atBot (𝓝 (c k 0)) := by
        have := (box_tendsto_center_atBot (hc k) (y := (q s : ℂ × ℂ).2)
          ((q s).2.2.trans one_lt_two)).comp (tendsto_atBot_add_const_right _ t₀ tendsto_id)
        refine this.congr fun t => ?_
        rw [comp_apply, id, hN.isFlow.map_add, ← h0, Prod.mk.eta, hqe]
      have h2 : IsLinearZero X (c k 0) 2 := (hzero _).2 ⟨k, rfl⟩
      have := ((hX.mem_crossed_iff hf hN.isFlow hN.isFlowCut hs _).1 (hp s).2).1 _
        h2.field_eq_zero hlim
      exact absurd ((hN.neg_iff _ 2 h2).1 this) (by norm_num)
    -- the angle and the normal coordinate
    let z : C(I, Circle) := ⟨fun s => ⟨(‖(q s : ℂ × ℂ).1‖)⁻¹ • (q s : ℂ × ℂ).1,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne s))])⟩,
      ((continuous_subtype_val.comp hqc).fst.norm.inv₀ fun s => norm_ne_zero_iff.2 (hne s)).smul
        (continuous_subtype_val.comp hqc).fst |>.subtype_mk _⟩
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ, Circle.exp θ = z 0 := ⟨_, Circle.exp_arg _⟩
    let θ := Circle.isCoveringMap_exp.liftPath z θ₀ hθ₀.symm
    have hθ : ∀ s, Circle.exp (θ s) = z s :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts z θ₀ hθ₀.symm)
    have hlt : ∀ s, ‖‖(q s : ℂ × ℂ).1‖ • (q s : ℂ × ℂ).2‖ < 1 := fun s => by
      rw [norm_smul, norm_norm]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (q s).2.1 (q s).2.2.le
    let v : C(I, ℂ) := ⟨fun s => unsquash (‖(q s : ℂ × ℂ).1‖ • (q s : ℂ × ℂ).2),
      continuous_iff_continuousAt.2 fun s => (contDiffAt_unsquash (hlt s)).continuousAt.comp
        (f := fun s : I => ‖(q s : ℂ × ℂ).1‖ • (q s : ℂ × ℂ).2)
        ((continuous_subtype_val.comp hqc).fst.norm.smul
          (continuous_subtype_val.comp hqc).snd).continuousAt⟩
    let Θ : Path (θ 0, v 0) (θ 1, v 1) :=
      ⟨⟨fun s => (θ s, v s), θ.continuous.prodMk v.continuous⟩, rfl, rfl⟩
    have hcross : ∀ s, crossPoint φ N.cut (p s) = N.tube k (θ s, v s) := fun s => by
      set u := (q s : ℂ × ℂ).1
      set w := (q s : ℂ × ℂ).2
      have hu : 0 < ‖u‖ := norm_pos_iff.2 (hne s)
      have hflow : φ (Real.log ‖u‖) (c k (q s)) = c k ((z s : ℂ), ‖u‖ • w) := by
        have e : boxFlow (Real.log ‖u‖) (q s : ℂ × ℂ) = ((z s : ℂ), ‖u‖ • w) := by
          rw [boxFlow_apply, Real.exp_neg, Real.exp_log hu]
          rfl
        rw [(hc k).flow_eq _ (hBsub (q s).2) _ (e ▸
          ⟨(Circle.norm_coe (z s)).trans_lt one_lt_two, (hlt s).trans one_lt_two⟩), e]
      obtain ⟨t, ht⟩ := hside k (θ s) (v s)
      rw [hθ, show squash (v s) = ‖u‖ • w from squash_unsquash (hlt s), ← hflow, hcq,
        ← hN.isFlow.map_add, ← hN.isFlow.map_add] at ht
      exact (crossPoint_eq_of_flow_eq hN.isFlowCut hN.isFlow ht (hN.isTubeSystem.mem k _)).2
    let T : C(ℝ × ℂ, ↥N.level) := ⟨fun y => ⟨N.tube k y, hN.isTubeSystem.mem k y⟩,
      (hN.isTubeSystem.contMDiff k).continuous.subtype_mk _⟩
    rw [hval p (fun s => (hp s).2) (Θ.map T.continuous) fun s => (hcross s).symm]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, θ 1 = θ 0 + j * (2 * π) := by
      have e : q 1 = q 0 := hemb.injective (by rw [hcq, hcq, p.target, p.source])
      exact Circle.exp_eq_exp.1 (by
        rw [hθ, hθ]
        exact Subtype.ext (congrArg (fun y : ↥B => ‖(y : ℂ × ℂ).1‖⁻¹ • (y : ℂ × ℂ).1) e))
    -- the transport read on the angle and the normal coordinate
    let ρ : PathTransport (ℝ × ℂ) G :=
      { toFun := fun p => τ.toFun (p.map T.continuous)
        map_trans := fun p p' => by rw [Path.map_trans, τ.map_trans]
        map_homotopic := fun h => τ.map_homotopic (h.map T) }
    refine toFun_eq_one_of_periodic ρ (fun {a b} p' {a' b'} q' hq' => ?_) ?_ j ?_ Θ
    · refine τ.toFun_congr _ _ fun t => Subtype.ext ?_
      show N.tube k (q' t) = N.tube k (p' t)
      rw [hq', show p' t + ((2 * π : ℝ), (0 : ℂ)) = ((p' t).1 + 2 * π, (p' t).2) by
        rw [Prod.ext_iff]; simp]
      exact hN.isTubeSystem.periodic k _ _
    · refine (τ.toFun_congr _ (circleLoop (core k)) fun t => Subtype.ext ?_).trans (hτ _ (hkill k))
      show N.tube k (Path.segment (0 : ℝ × ℂ) _ t) = (core k (Circle.exp (2 * π * t)) : M)
      rw [hcore]
      congr 1
      simp [Path.segment_apply, AffineMap.lineMap_apply_module, mul_comm]
    · have e : q 1 = q 0 := hemb.injective (by rw [hcq, hcq, p.target, p.source])
      rw [Prod.ext_iff]
      simp [hj, v, e]
  -- the extension over the boxes
  have hconn := fun (x : M) U (hU : U ∈ 𝓝 x) =>
    hX.exists_isPathConnected_inter_crossed hf hN hs x hU
  obtain ⟨Ψ₁, hΨ₁, hΨ₁Φ⟩ := hΦ.exists_extension_of_local (O := O) subset_union_left
    (fun x hx => by
      rcases hx with hx | hx
      · obtain ⟨r, hr, hrt, hrD⟩ := Manifold.exists_chartBall_subset (n := 4) (hDo.mem_nhds hx)
        exact ⟨_, (Manifold.isOpen_chartBall x r).mem_nhds (Manifold.mem_chartBall_self x hr),
          fun p hp => hΦ.eq_one_of_mem_chartBall hrt hrD p fun t => (hp t).1⟩
      · obtain ⟨k, hx⟩ := mem_iUnion.1 hx
        obtain ⟨t, hx⟩ := mem_iUnion.1 hx
        exact ⟨_, (hflowopen t (hopen k B hBo Subset.rfl)).mem_nhds hx, fun p hp => hbox k t p hp⟩)
    fun x _ U hU => hconn x U hU
  -- the rest is covered by curves
  obtain ⟨m, gc, V, hV, hgc, hcov⟩ := hX.exists_thin_cover_of_index hf hN.isFlow (j := 1) (j' := 3)
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1))
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 3 1))
    (fun i hi v hv => ⟨v 0, by
      ext l
      fin_cases l <;> simp [hv 1 (if_neg (not_lt.2 (hi.trans (by decide)))),
        hv 2 (if_neg (not_lt.2 (hi.trans (by decide)))),
        hv 3 (if_neg (not_lt.2 (hi.trans (by decide))))]⟩)
    (fun i hi v hv => ⟨v 3, by
      ext l
      fin_cases l <;> simp [hv 0 (if_pos (lt_of_lt_of_le (by decide) hi)),
        hv 1 (if_pos (lt_of_lt_of_le (by decide) hi)),
        hv 2 (if_pos (lt_of_lt_of_le (by decide) hi))]⟩)
  have hthin : Oᶜ ⊆ ⋃ z, gc z '' V z := fun x hx => by_contra fun hno => by
    refine hx (.inl ((hX.mem_crossed_iff hf hN.isFlow hN.isFlowCut hs x).2
      ⟨fun a ha hta => ?_, fun b hb htb => ?_⟩))
    · obtain ⟨i, hi⟩ := hN.isLinearZero a ha
      refine (hN.neg_iff a i hi).2 (by_contra fun h => ?_)
      rcases (show i = 2 ∨ 3 ≤ i by omega) with rfl | h3
      · obtain ⟨k, hk⟩ := (hzero a).1 hi
        obtain ⟨t, ht⟩ := (hta.eventually ((hopen k B hBo Subset.rfl).mem_nhds
          ⟨0, by simp [hB], hk⟩)).exists
        refine hx (.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨-t, _, ht, ?_⟩⟩))
        exact hN.isFlow.neg_apply _ _
      · exact hno (hcov x a i hi (.inr ⟨h3, hta⟩))
    · obtain ⟨i, hi⟩ := hN.isLinearZero b hb
      exact (hN.isFlowCut.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h =>
        hno (hcov x b i hi (.inl ⟨(hN.neg_iff b i hi).1 h, htb⟩))
  -- the extension to the manifold
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_extension_of_local (O := univ) (subset_univ D)
    (fun x _ => by
      obtain ⟨r, hr, hrt, -⟩ := Manifold.exists_chartBall_subset (n := 4) (univ_mem (f := 𝓝 x))
      refine ⟨_, (Manifold.isOpen_chartBall (n := 4) x r).mem_nhds
          (Manifold.mem_chartBall_self x hr),
        fun p hp => ?_⟩
      rw [← hΨ₁Φ p fun t => (hp t).2]
      exact hΨ₁.eq_one_of_mem_chartBall_thin (P := ℝ) (by simp) hV hgc hOo hthin hrt p
        fun t => ⟨(hp t).1, .inl (hp t).2⟩)
    fun x _ U hU => hconn x U hU
  obtain ⟨l, rfl⟩ : ∃ l : Path x₀ x₀, fromPath (Path.Homotopic.Quotient.mk l) = g :=
    Path.Homotopic.Quotient.mk_surjective g
  refine hτl l ?_
  have hhom : (l.map continuous_subtype_val).Homotopic (Path.refl (x₀ : M)) :=
    Path.Homotopic.Quotient.eq.1 hg
  have hmem : ∀ t, (l t : M) ∈ D := fun t => ⟨0, by rw [hN.isFlow.map_zero]; exact (l t).2⟩
  rw [← hval (l.map continuous_subtype_val) hmem l fun t => (crossPoint_eq_of_flow_eq
      hN.isFlowCut hN.isFlow (hN.isFlow.map_zero (l t : M)) (l t).2).2.symm, ← hΨΦ _ hmem,
    hΨ.2 _ (Path.refl _) (fun _ => trivial) (fun _ => trivial) (Path.Homotopic.of_forall_eq
      (p' := (l.map continuous_subtype_val).map (continuous_id.subtype_mk fun _ => mem_univ _))
      (q' := (Path.refl (x₀ : M)).map (continuous_id.subtype_mk fun _ => mem_univ _))
      (fun t => rfl) (fun t => rfl) (hhom.map ⟨_, continuous_id.subtype_mk fun _ => mem_univ _⟩))]
  exact hΨ.refl (mem_univ _)

end IsGradient

end Ends

end HandleCalculus

end
