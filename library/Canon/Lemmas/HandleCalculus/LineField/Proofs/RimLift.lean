/-
Side lifts along part of the boundary of a cut-open surface.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.LiftProduct
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideLabels
import Canon.Lemmas.HandleCalculus.LineField.Proofs.TriangleCharts

/-!
# Side lifts along the rim

At a boundary point other than a corner the labels of a side lift are forced: the first push is off
the first graph, so it is on the second.  So two side lifts in one chart agree near such a point,
and as a chart has one corner at most, the local lifts along a compact part of the boundary glue.

## Main results

* `HandleCalculus.LineField.IsSheetChart.exists_nhds_isPreconnected`: connected neighbourhoods.
* `HandleCalculus.LineField.IsSheetChart.eventually_lift_eq`: two lifts agree off a corner.
* `HandleCalculus.LineField.IsSheetChart.exists_isSideLift_rim`: the lift along a rim.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {y : Fin k → ℝ}
  {P : (Fin k → ℝ) → ℝ → Sym2 E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N M M' : Set (Fin k → ℝ)}

/-- The closed sheet is convex in the plane. -/
theorem convex_sideFun_zero (κ : Fin 3) : Convex ℝ {u : ℂ | sideFun κ u = 0} := by
  fin_cases κ
  · simp [sideFun_eq_zero_iff, convex_univ]
  · simpa [sideFun_eq_zero_iff] using convex_halfSpace_re_ge 0
  · simpa [sideFun_eq_zero_iff, ofPred_and] using
      (convex_halfSpace_re_ge 0).inter (convex_halfSpace_im_ge 0)

/-- Small connected neighbourhoods within the surface. -/
theorem IsSheetChart.exists_nhds_isPreconnected (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hy : y ∈ N) {U : Set (Fin k → ℝ)}
    (hU : U ∈ 𝓝[C.space] y) : ∃ M ∈ 𝓝[C.space] y, M ⊆ N ∩ U ∧ IsPreconnected M := by
  obtain ⟨ρ', hρ', hsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (hc.mem_nhds y hy) hU)
  obtain ⟨ρ, hρ, hρlt⟩ := exists_between hρ'
  set K := closedBall y ρ ∩ C.space
  have hK : K ⊆ N ∩ U := fun w hw => hsub ⟨closedBall_subset_ball hρlt hw.1, hw.2⟩
  have hKn : K ∈ 𝓝[C.space] y :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hρ)) self_mem_nhdsWithin
  have hp := (hc.continuousOn_param h).mono fun w hw => (hK hw).1
  obtain ⟨r, hr, hcov⟩ := hc.exists_preimage h hy hKn
  have hinj : InjOn (sheetParam g f) K := hc.injOn_param.mono fun w hw => (hK hw).1
  have hball : ball (sheetParam g f y) r ∩ {u | sideFun κ u = 0} ⊆ sheetParam g f '' K :=
    fun u hu => by
      obtain ⟨w, hw, e⟩ := hcov u hu.1 hu.2
      exact ⟨w, hw.2, e⟩
  refine ⟨K ∩ sheetParam g f ⁻¹' ball (sheetParam g f y) r, inter_mem hKn ?_,
    inter_subset_left.trans hK, ?_⟩
  · exact nhdsWithin_le_of_mem hKn
      ((hp y (mem_of_mem_nhdsWithin (hc.subset hy) hKn)).preimage_mem_nhdsWithin
        (ball_mem_nhds _ hr))
  have hconn := ((convex_ball (sheetParam g f y) r).inter (convex_sideFun_zero κ)).isPreconnected
  convert hconn.image _ ((continuousOn_invFunOn_of_isCompact
    (h.isCompact_space.inter_left isClosed_closedBall) hp hinj).mono hball) using 1
  ext w
  constructor
  · exact fun hw => ⟨sheetParam g f w, ⟨hw.2, (hc.param_spec (hK hw.1).1).2.2.1⟩,
      hinj.leftInvOn_invFunOn hw.1⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Function.invFunOn_mem (hball hu), ?_⟩
    rw [mem_preimage, Function.invFunOn_eq (hball hu)]
    exact hu.1

/-- **Two lifts agree near a boundary point that is no corner.** -/
theorem IsSheetChart.eventually_lift_eq (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) {ε ε' : ℝ}
    {a b a' b' : (Fin k → ℝ) × ℝ → Fin 4 → ℝ} (hl : IsSideLift C f P g κ M ε a b)
    (hl' : IsSideLift C f P g κ M' ε' a' b') (hM : M ∈ 𝓝[C.space] y) (hM' : M' ∈ 𝓝[C.space] y)
    (hy : y ∈ N) (hb : y ∈ (C.boundary 2).space) (hv : κ = 2 → sheetParam g f y ≠ 0)
    (hP : IsPushOffAt W.space X C.space (C.boundary 2).space f P y) :
    ∀ᶠ p in 𝓝[C.space] y ×ˢ 𝓝[>] (0 : ℝ), a' p = a p ∧ b' p = b p := by
  obtain ⟨δ₀, hδ₀, hd⟩ := exists_not_isDiag_near hP
  obtain ⟨M₀, hM₀, hsub, hconn⟩ := hc.exists_nhds_isPreconnected h hy
    (U := {z | z ∈ M ∧ z ∈ M' ∧ ∀ s ∈ Ioc (0 : ℝ) δ₀, ¬(P z s).IsDiag})
    (Eventually.and hM (Eventually.and hM' hd))
  set δ := min (min ε ε') δ₀
  have hδ : 0 < δ := lt_min (lt_min hl.pos hl'.pos) hδ₀
  have hsI : ∀ s ∈ Ioc (0 : ℝ) δ, s ∈ Ioc 0 ε ∧ s ∈ Ioc 0 ε' ∧ s ∈ Ioc 0 δ₀ := fun s hs => by
    have := hs.2
    simp only [δ, le_min_iff] at this
    exact ⟨⟨hs.1, this.1.1⟩, ⟨hs.1, this.1.2⟩, hs.1, this.2⟩
  have hmaps : M₀ ×ˢ Ioc 0 δ ⊆ M ×ˢ Icc 0 ε ∧ M₀ ×ˢ Ioc 0 δ ⊆ M' ×ˢ Icc 0 ε' :=
    ⟨fun p hp => ⟨(hsub hp.1).2.1, Ioc_subset_Icc_self (hsI _ hp.2).1⟩,
      fun p hp => ⟨(hsub hp.1).2.2.1, Ioc_subset_Icc_self (hsI _ hp.2).2.1⟩⟩
  have hinj := hc.patch.isPositive.1.1
  have hcases := eq_or_swap (hconn.prod (isPreconnected_Ioc : IsPreconnected (Ioc (0 : ℝ) δ)))
    (hl.continuousOn_fst.mono hmaps.1) (hl.continuousOn_snd.mono hmaps.1)
    (hl'.continuousOn_fst.mono hmaps.2) (α := a) (β := b) (α' := a') (β' := b')
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hl.mem_cube (hmaps.1 hp).1 (hmaps.1 hp).2
      obtain ⟨h1', h2'⟩ := hl'.mem_cube (hmaps.2 hp).1 (hmaps.2 hp).2
      rcases Sym2.eq_iff.1 ((hl'.eq p.1 (hmaps.2 hp).1 p.2 (hsI _ hp.2).2.1).symm.trans
        (hl.eq p.1 (hmaps.1 hp).1 p.2 (hsI _ hp.2).1)) with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Sym2.eq_iff.2 (.inl ⟨hinj h1' h1 e₁, hinj h2' h2 e₂⟩)
      · exact Sym2.eq_iff.2 (.inr ⟨hinj h1' h2 e₁, hinj h2' h1 e₂⟩))
    fun p hp e => (hsub hp.1).2.2.2 p.2 (hsI _ hp.2).2.2 <| by
      rw [hl.eq p.1 (hmaps.1 hp).1 p.2 (hsI _ hp.2).1]
      exact Sym2.mk_isDiag_iff.2 (congrArg g e)
  rcases hcases with hsame | hswap
  · exact eventually_of_mem (prod_mem_prod hM₀ (Ioc_mem_nhdsGT hδ)) hsame
  -- the point itself forbids the exchange
  obtain ⟨r, hr, -, hball⟩ := exists_ball_frontier (hc.param_spec hy).2.2.1
    ((hc.mem_boundary_iff h hy).1 hb) hv
  have hyM₀ : y ∈ M₀ := mem_of_mem_nhdsWithin (hc.subset hy) hM₀
  have hyM : y ∈ M := (hsub hyM₀).2.1
  have hpre : ∀ᶠ s in 𝓝[Icc 0 ε] (0 : ℝ), planeCoord (b (y, s)) ∈ ball (sheetParam g f y) r := by
    refine ((continuous_planeCoord.comp_continuousOn (hl.continuousOn_snd.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hyM, hs⟩)) 0
        (left_mem_Icc.2 hl.pos.le)).eventually_mem (isOpen_ball.mem_nhds ?_)
    simp [(hl.zero y hyM).2, hr]
  have hpre' : ∀ᶠ s in 𝓝[>] (0 : ℝ), planeCoord (b (y, s)) ∈ ball (sheetParam g f y) r :=
    (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hl.pos) Ioc_subset_Icc_self)) hpre
  obtain ⟨s, hs, hsb⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hδ)).and hpre').exists
  refine absurd ?_ (hl'.ne y (hsub hyM₀).2.2.1 s (hsI s hs).2.1).1
  rw [(hswap (y, s) ⟨hyM₀, hs⟩).1]
  exact sideCoord_eq_zero_of_inModel hball hsb (hl.boundary y hyM hb s (hsI s hs).1).2
    (hl.ne y hyM s (hsI s hs).1).2

/-- **The lift along a rim**: near a compact part of the boundary inside a chart the pairs have
one side lift. -/
theorem IsSheetChart.exists_isSideLift_rim (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) {R : Set (Fin k → ℝ)} (hR : IsCompact R)
    (hRN : R ⊆ N) (hRB : R ⊆ (C.boundary 2).space)
    (hP : ∀ y ∈ R, IsPushOffAt W.space X C.space (C.boundary 2).space f P y) :
    ∃ V, IsOpen V ∧ R ⊆ V ∧ closure V ∩ C.space ⊆ N ∧
      ∃ ε a b, IsSideLift C f P g κ (closure V ∩ C.space) ε a b := by
  classical
  -- local lifts, each corner in the closed ball of one alone
  choose M hM hMN ε A B hl using fun i : R => exists_isSideLift hc h (hP i i.2) (hRN i.2)
  have hρ : ∀ i : R, ∃ ρ > 0, ball (i : Fin k → ℝ) (2 * ρ) ∩ C.space ⊆ M i ∧
      ∀ w ∈ closedBall (i : Fin k → ℝ) ρ, w ∈ N → κ = 2 → sheetParam g f w = 0 → w = i := by
    intro i
    have hfin : IsClosed {w | w ∈ N ∧ κ = 2 ∧ sheetParam g f w = 0 ∧ w ≠ (i : Fin k → ℝ)} :=
      (Set.Subsingleton.finite fun v hv w hw =>
        hc.injOn_param hv.1 hw.1 (hv.2.2.1.trans hw.2.2.1.symm)).isClosed
    obtain ⟨σ, hσ, hσM⟩ := Metric.mem_nhdsWithin_iff.1 (hM i)
    obtain ⟨τ, hτ, hτsub⟩ := Metric.mem_nhds_iff.1
      (hfin.isOpen_compl.mem_nhds fun e => e.2.2.2 (rfl : (i : Fin k → ℝ) = i))
    have h2 : 2 * (min σ τ / 2) = min σ τ := by ring
    refine ⟨min σ τ / 2, half_pos (lt_min hσ hτ), ?_, fun w hw hwN hκ h0 => ?_⟩
    · rw [h2]
      exact (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hσM
    · by_contra hne
      exact hτsub (closedBall_subset_ball ((half_lt_self (lt_min hσ hτ)).trans_le
        (min_le_right _ _)) hw) ⟨hwN, hκ, h0, hne⟩
  choose ρ hρ hKM hcorner using hρ
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun i : R => ball (i : Fin k → ℝ) (ρ i))
    (fun i => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hρ ⟨z, hz⟩)⟩
  let K : R → Set (Fin k → ℝ) := fun i => closedBall (i : Fin k → ℝ) (ρ i) ∩ C.space
  -- the lifts agree near the rim
  have hev : ∀ᶠ p in 𝓝ˢ R ×ˢ 𝓝[>] (0 : ℝ), ∀ i ∈ t, p.2 ≤ ε i ∧ ∀ j ∈ t,
      p.1 ∈ K i → p.1 ∈ K j → A i p = A j p ∧ B i p = B j p := by
    refine hR.mem_nhdsSet_prod_of_forall fun z hz => ?_
    refine (Finset.eventually_all t).2 fun i _ => Eventually.and ?_ ?_
    · filter_upwards [tendsto_snd.eventually (Ioc_mem_nhdsGT (hl i).pos)] with p hp using hp.2
    refine (Finset.eventually_all t).2 fun j _ => ?_
    by_cases hzK : z ∈ K i ∧ z ∈ K j
    swap
    · have hout : ∀ᶠ w in 𝓝 z, ¬(w ∈ K i ∧ w ∈ K j) :=
        ((isClosed_closedBall.inter h.isCompact_space.isClosed).inter
          (isClosed_closedBall.inter h.isCompact_space.isClosed)).isOpen_compl.mem_nhds hzK
      filter_upwards [tendsto_fst.eventually hout] with p hp h₁ h₂ using absurd ⟨h₁, h₂⟩ hp
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun p _ _ => ⟨rfl, rfl⟩
    have hv : κ = 2 → sheetParam g f z ≠ 0 := fun hκ h0 => hij (Subtype.ext
      ((hcorner i z hzK.1.1 (hRN hz) hκ h0).symm.trans (hcorner j z hzK.2.1 (hRN hz) hκ h0)))
    have hMz : ∀ l : R, z ∈ K l → M l ∈ 𝓝[C.space] z := fun l hzl => by
      refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by linarith [hρ l]) hzl.1))) self_mem_nhdsWithin) (hKM l)
    have hagree := hc.eventually_lift_eq h (hl i) (hl j) (hMz i hzK.1) (hMz j hzK.2) (hRN hz)
      (hRB hz) hv (hP z hz)
    rw [eventually_prod_iff] at hagree ⊢
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := hagree
    exact ⟨fun w => w ∈ C.space → pa w, eventually_nhdsWithin_iff.1 hpa, pb, hpb,
      fun hw _ hs h₁ _ => ⟨(hab (hw h₁.2) hs).1.symm, (hab (hw h₁.2) hs).2.symm⟩⟩
  rw [eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨δ, hδ, hδb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hpb
  obtain ⟨V₀, hV₀, hRV₀, hV₀a⟩ := mem_nhdsSet_iff_exists.1 hpa
  obtain ⟨V, hV, hRV, hVc⟩ := hR.exists_isOpen_closure_subset
    ((hV₀.inter (isOpen_biUnion fun i (_ : i ∈ t) => isOpen_ball)).mem_nhdsSet.2
      (subset_inter hRV₀ ht))
  set D := closure V ∩ C.space
  have hball : ∀ w ∈ D, ∃ i ∈ t, w ∈ K i := fun w hw => by
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hVc hw.1).2
    exact ⟨i, hi, ball_subset_closedBall hwi, hw.2⟩
  have hKsub : ∀ i, K i ⊆ M i := fun i w hw =>
    hKM i ⟨closedBall_subset_ball (by linarith [hρ i]) hw.1, hw.2⟩
  let a : (Fin k → ℝ) × ℝ → Fin 4 → ℝ := fun p =>
    if hp : ∃ i ∈ t, p.1 ∈ K i then A hp.choose p else 0
  let b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ := fun p =>
    if hp : ∃ i ∈ t, p.1 ∈ K i then B hp.choose p else 0
  have hsame : ∀ i ∈ t, ∀ p ∈ (D ∩ K i) ×ˢ Icc 0 δ, a p = A i p ∧ b p = B i p := by
    rintro i hi ⟨w, s⟩ ⟨⟨hwD, hwK⟩, hs⟩
    have hp : ∃ j ∈ t, w ∈ K j := ⟨i, hi, hwK⟩
    simp only [a, b, dif_pos hp]
    obtain ⟨hj, hwj⟩ := hp.choose_spec
    rcases hs.1.eq_or_lt with e | hs0
    · subst e
      rw [((hl _).zero w (hKsub _ hwj)).1, ((hl _).zero w (hKsub _ hwj)).2,
        ((hl i).zero w (hKsub i hwK)).1, ((hl i).zero w (hKsub i hwK)).2]
      exact ⟨rfl, rfl⟩
    · exact (hab (hV₀a (hVc hwD.1).1) (hδb ⟨hs0, hs.2⟩) _ hj).2 i hi hwj hwK
  have hδε : ∀ i ∈ t, ∀ w ∈ D, δ ≤ ε i := fun i hi w hw =>
    (hab (hV₀a (hVc hw.1).1) (hδb ⟨hδ, le_rfl⟩) i hi).1
  have hcl : ∀ i, IsClosed ((D ∩ K i) ×ˢ Icc (0 : ℝ) δ) := fun i =>
    ((isClosed_closure.inter h.isCompact_space.isClosed).inter
      (isClosed_closedBall.inter h.isCompact_space.isClosed)).prod isClosed_Icc
  have hcov : D ×ˢ Icc (0 : ℝ) δ = ⋃ i : t, (D ∩ K i) ×ˢ Icc (0 : ℝ) δ := by
    ext p
    simp only [mem_iUnion, mem_prod, mem_inter_iff]
    constructor
    · intro hp
      obtain ⟨i, hi, hw⟩ := hball p.1 hp.1
      exact ⟨⟨i, hi⟩, ⟨hp.1, hw⟩, hp.2⟩
    · rintro ⟨i, hp⟩
      exact ⟨hp.1.1, hp.2⟩
  have hcont : ∀ (c : (Fin k → ℝ) × ℝ → Fin 4 → ℝ) (L : R → (Fin k → ℝ) × ℝ → Fin 4 → ℝ),
      (∀ i, ContinuousOn (L i) (M i ×ˢ Icc 0 (ε i))) →
      (∀ i ∈ t, ∀ p ∈ (D ∩ K i) ×ˢ Icc 0 δ, c p = L i p) → ContinuousOn c (D ×ˢ Icc 0 δ) := by
    intro c L hL hcL
    rw [hcov]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => hcl i) fun i => ?_
    exact ((hL i).mono fun p hp => ⟨hKsub _ hp.1.2, hp.2.1,
      hp.2.2.trans (hδε i i.2 _ hp.1.1)⟩).congr (hcL i i.2)
  refine ⟨V, hV, hRV, fun w hw => ?_, δ, a, b, ?_⟩
  · obtain ⟨i, -, hi⟩ := hball w hw
    exact hMN i (hKsub i hi)
  have key : ∀ w ∈ D, ∀ s ∈ Icc 0 δ, ∃ i, w ∈ M i ∧ s ≤ ε i ∧
      a (w, s) = A i (w, s) ∧ b (w, s) = B i (w, s) := fun w hw s hs => by
    obtain ⟨i, hi, hwi⟩ := hball w hw
    exact ⟨i, hKsub i hwi, hs.2.trans (hδε i hi w hw), hsame i hi (w, s) ⟨⟨hw, hwi⟩, hs⟩⟩
  exact
    { pos := hδ
      continuousOn_fst := hcont a A (fun i => (hl i).continuousOn_fst)
        fun i hi p hp => (hsame i hi p hp).1
      continuousOn_snd := hcont b B (fun i => (hl i).continuousOn_snd)
        fun i hi p hp => (hsame i hi p hp).2
      zero := fun w hw => by
        obtain ⟨i, hi, -, ea, eb⟩ := key w hw 0 ⟨le_rfl, hδ.le⟩
        rw [ea, eb]
        exact (hl i).zero w hi
      norm_le := fun w hw s hs => by
        obtain ⟨i, hi, hsi, ea, eb⟩ := key w hw s hs
        rw [ea, eb]
        exact (hl i).norm_le w hi s ⟨hs.1, hsi⟩
      eq := fun w hw s hs => by
        obtain ⟨i, hi, hsi, ea, eb⟩ := key w hw s (Ioc_subset_Icc_self hs)
        rw [ea, eb]
        exact (hl i).eq w hi s ⟨hs.1, hsi⟩
      ne := fun w hw s hs => by
        obtain ⟨i, hi, hsi, ea, eb⟩ := key w hw s (Ioc_subset_Icc_self hs)
        rw [ea, eb]
        exact (hl i).ne w hi s ⟨hs.1, hsi⟩
      boundary := fun w hw hwB s hs => by
        obtain ⟨i, hi, hsi, ea, eb⟩ := key w hw s (Ioc_subset_Icc_self hs)
        rw [ea, eb]
        exact (hl i).boundary w hi hwB s ⟨hs.1, hsi⟩
      interior := fun w hw hwB s hs => by
        obtain ⟨i, hi, hsi, ea, eb⟩ := key w hw s (Ioc_subset_Icc_self hs)
        rw [ea, eb]
        exact (hl i).interior w hi hwB s ⟨hs.1, hsi⟩ }

end HandleCalculus.LineField

end
