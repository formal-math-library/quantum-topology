/-
A singled out point on the torus side of the neck does not move.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SheetTracking
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TorusCollapse
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.TorusCrossing

/-!
# A singled out sheet on the torus side is constant

The points of a Whitney disc of the model on the torus side of the neck are followed in the torus,
with the disc at the puncture squashed to a point.

## Main results

* `FurtherProofs.FloerNaturality.forall_constantSheet`: a singled out sheet is constant.
-/

open Set Metric Filter Topology HeegaardFloer SymmetricProductSpace
open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.TR

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Off the points of a tuple there is a neighbourhood that nearby tuples miss. -/
theorem eventually_disjoint_points {S : Type*} [TopologicalSpace S] [T2Space S] {d : ℕ}
    {s : SymmetricProductSpace S d} {x : S} (hx : x ∉ points s) :
    ∃ M ∈ 𝓝 x, ∀ᶠ s' in 𝓝 s, Disjoint M {e | e ∈ points s'} := by
  classical
  obtain ⟨M, V, hM, hV, hxM, hsV, hMV⟩ := SeparatedNhds.of_finset_finset ({x} : Finset S)
    (points s).toFinset (by simpa using hx)
  refine ⟨M, hM.mem_nhds (hxM (by simp)), ?_⟩
  filter_upwards [(isOpen_setOf_forall_mem hV).mem_nhds
    (show s ∈ {s | ∀ e ∈ points s, e ∈ V} from fun e he => hsV (by simpa using he))] with s' hs'
  exact disjoint_left.2 fun e heM he => disjoint_left.1 hMV heM (hs' e he)

/-- The tuples with one point in an open set and the others off its closure form an open set, on
which this point depends continuously on the tuple. -/
theorem exists_onlyPoint {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {d : ℕ} {U : Set S}
    (hU : IsOpen U) {κ : S → T} (hκ : Continuous κ) :
    ∃ (O : Set (SymmetricProductSpace S (d + 1))) (g : SymmetricProductSpace S (d + 1) → T),
      IsOpen O ∧ ContinuousOn g O ∧
      (∀ p : Fin (d + 1) → S, p (Fin.last d) ∈ U → (∀ i : Fin d, p i.castSucc ∉ closure U) →
        SymmetricProductSpace.mk p ∈ O) ∧
      ∀ s ∈ O, ∃ e ∈ points s, e ∈ U ∧ g s = κ e ∧ ∀ e' ∈ points s, e' ∈ U → e' = e := by
  set W : Set (Fin (d + 1) → S) :=
    {p | p (Fin.last d) ∈ U ∧ ∀ i : Fin d, p i.castSucc ∈ (closure U)ᶜ} with hW
  have hWo : IsOpen W := (hU.preimage (continuous_apply _)).inter <| by
    change IsOpen {p : Fin (d + 1) → S | ∀ i : Fin d, p i.castSucc ∈ (closure U)ᶜ}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isClosed_closure.isOpen_compl.preimage (continuous_apply i.castSucc)
  have honly : ∀ p ∈ W, ∀ e ∈ points (SymmetricProductSpace.mk p), e ∈ U → e = p (Fin.last d) := by
    intro p hp e he heU
    obtain ⟨k, rfl⟩ := mem_points_mk.1 he
    induction k using Fin.lastCases with
    | last => rfl
    | cast i => exact absurd (subset_closure heU) (hp.2 i)
  have hex : ∀ s : SymmetricProductSpace S (d + 1), ∃ e, s ∈ SymmetricProductSpace.mk '' W →
      e ∈ points s ∧ e ∈ U := fun s => by
    obtain ⟨q, rfl⟩ := mk_surjective s
    by_cases h : SymmetricProductSpace.mk q ∈ SymmetricProductSpace.mk '' W
    · obtain ⟨p, hp, he⟩ := h
      exact ⟨p (Fin.last d), fun _ => ⟨he ▸ mem_points_mk.2 ⟨_, rfl⟩, hp.1⟩⟩
    · exact ⟨q 0, fun h' => absurd h' h⟩
  choose y hy using hex
  have hyp : ∀ p ∈ W, y (SymmetricProductSpace.mk p) = p (Fin.last d) := fun p hp =>
    have h := hy _ ⟨p, hp, rfl⟩
    honly p hp _ h.1 h.2
  refine ⟨SymmetricProductSpace.mk '' W, κ ∘ y, isOpenMap_mk W hWo, ?_,
    fun p h h' => ⟨p, ⟨h, h'⟩, rfl⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← isOpenQuotientMap_mk.isOpenMap.map_nhds_eq
      SymmetricProductSpace.mk.continuous.continuousAt, tendsto_map'_iff, Function.comp_apply,
      hyp p hp]
    refine ((hκ.comp (continuous_apply (Fin.last d))).tendsto p).congr' ?_
    filter_upwards [hWo.mem_nhds hp] with p' hp'
    simp only [Function.comp_apply, hyp p' hp']
  · rintro _ ⟨p, hp, rfl⟩
    have h := hy _ ⟨p, hp, rfl⟩
    exact ⟨_, h.1, h.2, rfl, fun e he heU => (honly p hp e he heU).trans (hyp p hp).symm⟩

/-- A set of points of the closed disc that is closed and misses the circle lies in a smaller
disc. -/
theorem exists_forall_norm_le {C : Set (closedBall (0 : ℂ) 1)} (hC : IsClosed C)
    (h : ∀ z ∈ C, ‖(z : ℂ)‖ < 1) : ∃ r, 0 ≤ r ∧ r < (1 : ℝ) ∧ ∀ z ∈ C, ‖(z : ℂ)‖ ≤ r := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, one_pos, fun z hz => hz.elim⟩
  · obtain ⟨z, hz, hmax⟩ := hC.isCompact.exists_isMaxOn hne
      (continuous_norm.comp continuous_subtype_val).continuousOn
    exact ⟨_, norm_nonneg _, h z hz, fun w hw => hmax hw⟩

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- **A singled out sheet on the torus side is constant.**  Let `u` be a Whitney disc of the model
whose points on the torus side move, near every inner point of the disc off a finite set, by maps
that are constant or open there.  If a condition singles out at most one of these points, on all or
nothing of every local sheet, and holds somewhere near the boundary, then it holds everywhere off
the finite set, for the crossing of the two coordinate circles of the torus. -/
theorem forall_constantSheet {x y : (modelDiagram D c hc hdis).Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsWhitneyDisk (lowerTorus (modelDiagram D c hc hdis))
      (upperTorus (modelDiagram D c hc hdis)) x.1 y.1 u) {E : Set ℂ} (hE : E.Finite)
    {R : ℂ → ModelSurface c → Prop}
    (hR : ∀ z ∈ ball (0 : ℂ) 1, ∀ e, R z e → e ∈ points (diskExtension u z) ∧ e ∈ torusSide c)
    (huniq : ∀ z ∈ ball (0 : ℂ) 1 \ E, ∀ e e', R z e → R z e' → e = e')
    (hloc : ∀ z ∈ ball (0 : ℂ) 1 \ E, ∀ e ∈ points (diskExtension u z), e ∈ torusSide c →
      ∃ b : ℂ → ModelSurface c, ContinuousAt b z ∧ b z = e ∧
        ((∀ᶠ z' in 𝓝 z, b z' = e) ∨ 𝓝 e ≤ map b (𝓝 z)) ∧
        ∃ M ∈ 𝓝 e, ∀ᶠ z' in 𝓝 z, b z' ∈ points (diskExtension u z') ∧
          (∀ e' ∈ M, e' ∈ points (diskExtension u z') → e' = b z') ∧ (R z' (b z') ↔ R z e))
    (hedge : ∀ r < (1 : ℝ), ∃ z, r < ‖z‖ ∧ ‖z‖ < 1 ∧ ∃ e ∈ torusBand c, R z e) :
    ∀ z ∈ ball (0 : ℂ) 1 \ E, R z (newMap c (AngleTorus.mk 1 1)) := by
  have : CompactSpace (ModelSurface c) := (modelDiagram D c hc hdis).isOfType.compactSpace
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => dif_pos z.2
  have hextc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt (diskExtension u) z := fun z hz =>
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  set Q : Set AngleTorus := (torusCoordinates.coord 0).symm '' closedBall 0 2 with hQ
  have hQcl : IsClosed Q := isClosed_disc torusCoordinates_target (by norm_num)
  have hQc : ∀ y ∉ (torusCoordinates.coord 0).source, y ∉ Q := fun y hy =>
    notMem_disc torusCoordinates_target (by norm_num) hy
  obtain ⟨κ, hκ, hκ₀, hκQ⟩ := exists_torusCollapse c hc
  have hcQ : torusCenter ∈ Q := ⟨0, by simp, by
    rw [← torusCoordinates.coord_point 0]
    exact (torusCoordinates.coord 0).left_inv (torusCoordinates.point_mem 0)⟩
  have hU := isOpen_torusSide c hc
  obtain ⟨O, g, hO, hg, hmkO, hOg⟩ := exists_onlyPoint (d := D.d) hU hκ
  -- the singled out points, read on the torus
  obtain ⟨f, hf, hfR⟩ := exists_continuousOn_sheet isOpen_ball hE
    (P := fun z => {e | e ∈ points (diskExtension u z)})
    (fun z _ => Multiset.finite_toSet _) (fun z hz x hx => by
      obtain ⟨M, hM, hev⟩ := eventually_disjoint_points hx
      exact ⟨M, hM, (hextc z hz).eventually hev⟩) hκ hκ₀ hR huniq
    fun z hz e he heU => let ⟨b, h1, h2, _, h3⟩ := hloc z hz e he heU; ⟨b, h1, h2, h3⟩
  -- the boundary
  have hbd : ∀ {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus},
      (∀ i t, γ i t ∉ (c.coord 0).source) → (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      ∀ s ∈ torus (range ∘ modelCircles D c γ δ), s ∈ O ∧ ∃ t, g s = δ t := by
    rintro γ δ hγ hδ _ ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := hp (Fin.last D.d)
    simp only [modelCircles, Fin.snoc_last, Function.comp_apply] at ht
    have hpU : p (Fin.last D.d) ∈ torusSide c := ht ▸ (hκQ _ (hQc _ (hδ t))).1
    have hO' : SymmetricProductSpace.mk p ∈ O := hmkO p hpU fun i hcl => by
      obtain ⟨t', ht'⟩ := hp i.castSucc
      simp only [modelCircles, Fin.snoc_castSucc, Function.comp_apply] at ht'
      have htar := closure_torusSide_subset c hc hcl
      refine hγ i t' (coord_of_oldMap_eq_newMap c ?_ ((newMap c).map_target htar) ?_).1
      · rw [oldMap_source]
        exact notMem_small_disc c (hγ i t')
      · rw [(newMap c).right_inv htar, ← ht']
    obtain ⟨e, he, heU, hge, huni⟩ := hOg _ hO'
    refine ⟨hO', t, ?_⟩
    rw [hge, ← huni _ (mem_points_mk.2 ⟨_, rfl⟩) hpU, ← ht]
    exact ((hκQ _ (hQc _ (hδ t))).2.1 _).2 rfl
  obtain ⟨hl, hup, -⟩ := notMem_coord_source D c hdis
  have hlow : ∀ s ∈ lowerTorus (modelDiagram D c hc hdis), s ∈ O ∧ ∃ t, g s = torusLower t :=
    hbd hl fun t => (mk_notMem_torusCoord_source t).1
  have hupp : ∀ s ∈ upperTorus (modelDiagram D c hc hdis), s ∈ O ∧ ∃ t, g s = torusUpper t :=
    hbd hup fun t => (mk_notMem_torusCoord_source t).2
  obtain ⟨r, hr0, hr1, hr⟩ := exists_forall_norm_le
    (C := (u ⁻¹' O)ᶜ ∪ Subtype.val ⁻¹' (E ∩ ball 0 1))
    ((hO.preimage u.continuous).isClosed_compl.union
      ((hE.subset inter_subset_left).isClosed.preimage continuous_subtype_val)) (by
    rintro z (hz | hz)
    · refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h1 => hz ?_
      rcases le_total 0 (z : ℂ).re with h | h
      · exact (hlow _ (hu.2.2.1 z h1 h)).1
      · exact (hupp _ (hu.2.2.2 z h1 h)).1
    · exact mem_ball_zero_iff.1 hz.2)
  have hrO : ∀ z : closedBall (0 : ℂ) 1, r < ‖(z : ℂ)‖ → u z ∈ O := fun z hz =>
    not_not.1 fun h => (hr z (Or.inl h)).not_gt hz
  have hrE : ∀ z ∈ ball (0 : ℂ) 1 \ closedBall 0 r, z ∈ ball (0 : ℂ) 1 \ E := fun z hz =>
    ⟨hz.1, fun h => hz.2 (mem_closedBall_zero_iff.2
      (hr ⟨z, ball_subset_closedBall hz.1⟩ (Or.inr ⟨h, hz.1⟩)))⟩
  have hone : ∀ z ∈ ball (0 : ℂ) 1 \ closedBall 0 r, ∃ e ∈ points (diskExtension u z),
      e ∈ torusSide c ∧ g (diskExtension u z) = κ e ∧
        ∀ e' ∈ points (diskExtension u z), e' ∈ torusSide c → e' = e := fun z hz => by
    refine hOg _ ?_
    rw [hext ⟨z, ball_subset_closedBall hz.1⟩]
    exact hrO _ (not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h))
  -- near the boundary the condition holds everywhere
  have hann : ball (0 : ℂ) 1 \ closedBall 0 r ⊆
      {z | z ∈ ball (0 : ℂ) 1 \ closedBall 0 r ∧ ∃ e, R z e} := by
    refine (isPreconnected_annulus_of_nonneg hr0).subset_of_closure_inter_subset
      (isOpen_iff_mem_nhds.2 ?_) ?_ ?_
    · rintro z ⟨hz, e, he⟩
      obtain ⟨b, -, -, -, M, -, hev⟩ := hloc z (hrE z hz) e (hR z hz.1 e he).1 (hR z hz.1 e he).2
      filter_upwards [hev, (isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz] with z' hz' hzA
      exact ⟨hzA, _, hz'.2.2.2 he⟩
    · obtain ⟨z, hz, hz1, e, -, he⟩ := hedge r hr1
      have hzA : z ∈ ball (0 : ℂ) 1 \ closedBall 0 r :=
        ⟨mem_ball_zero_iff.2 hz1, fun h => hz.not_ge (mem_closedBall_zero_iff.1 h)⟩
      exact ⟨z, hzA, hzA, e, he⟩
    · rintro z ⟨hcl, hz⟩
      refine ⟨hz, ?_⟩
      obtain ⟨e, he, heU, -, -⟩ := hone z hz
      obtain ⟨b, hb, hbz, -, M, -, hev⟩ := hloc z (hrE z hz) e he heU
      obtain ⟨z', ⟨hz'A, e', he'⟩, hz', hbU⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually
        (hev.and (hb.eventually (hU.mem_nhds (hbz ▸ heU)))) |>.exists
      obtain ⟨e₀, -, -, -, huni⟩ := hone z' hz'A
      have h := hR z' hz'A.1 e' he'
      refine ⟨e, hz'.2.2.1 ?_⟩
      rwa [huni _ hz'.1 hbU, ← huni _ h.1 h.2]
  have hfg : ∀ z : closedBall (0 : ℂ) 1, r < ‖(z : ℂ)‖ → ‖(z : ℂ)‖ < 1 → f z = g (u z) :=
    fun z hz hz1 => by
      have hzA : (z : ℂ) ∈ ball (0 : ℂ) 1 \ closedBall 0 r :=
        ⟨mem_ball_zero_iff.2 hz1, fun h => hz.not_ge (mem_closedBall_zero_iff.1 h)⟩
      obtain ⟨-, e', he'⟩ := hann hzA
      obtain ⟨e, -, -, hge, huni⟩ := hone z hzA
      have h := hR z hzA.1 e' he'
      rw [(hfR z (hrE z hzA)).1 e' he', ← hext, hge, huni _ h.1 h.2]
  -- so they form a disc in the torus
  classical
  set F : closedBall (0 : ℂ) 1 → AngleTorus := fun z => if ‖(z : ℂ)‖ < 1 then f z else g (u z)
    with hF
  have hFf : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ᶠ z' in 𝓝 z, F z' = f z' := fun z hz => by
    filter_upwards [(continuous_norm.comp continuous_subtype_val).continuousAt.eventually
      (gt_mem_nhds hz)] with z' hz'
    exact if_pos hz'
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : ‖(z : ℂ)‖ < 1
    · exact ((hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))).comp
        continuous_subtype_val.continuousAt).congr ((hFf z hz).mono fun _ h => h.symm)
    · have hzr : r < ‖(z : ℂ)‖ := hr1.trans_le (not_lt.1 hz)
      refine ((hg.continuousAt (hO.mem_nhds (hrO z hzr))).comp u.continuous.continuousAt).congr ?_
      filter_upwards [(continuous_norm.comp continuous_subtype_val).continuousAt.eventually
        (lt_mem_nhds hzr)] with z' hz'
      by_cases h1 : ‖(z' : ℂ)‖ < 1
      · simp only [hF, if_pos h1, hfg z' hz' h1, Function.comp_apply]
      · simp only [hF, if_neg h1, Function.comp_apply]
  have hFg : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → F z = g (u z) := fun z hz =>
    if_neg hz.not_lt
  have hW : IsWhitneyDisk {p : AngleTorus | p.2 = Circle.exp 0}
      {p : AngleTorus | p.1 = Circle.exp 0} (F ⟨-Complex.I, by simp⟩) (F ⟨Complex.I, by simp⟩)
      ⟨F, hFc⟩ := by
    refine ⟨fun z hz => congrArg F (Subtype.ext hz), fun z hz => congrArg F (Subtype.ext hz),
      fun z hz h => ?_, fun z hz h => ?_⟩
    · obtain ⟨-, t, ht⟩ := hlow _ (hu.2.2.1 z hz h)
      rw [Circle.exp_zero]
      exact congrArg Prod.snd ((hFg z hz).trans ht)
    · obtain ⟨-, t, ht⟩ := hupp _ (hu.2.2.2 z hz h)
      rw [Circle.exp_zero]
      exact congrArg Prod.fst ((hFg z hz).trans ht)
  have hsingle : ∀ z ∈ ball (0 : ℂ) 1 \ E, f z ∉ Q → R z (newMap c (f z)) := fun z hz hfz => by
    by_contra hn
    refine hfz ?_
    rw [(hfR z hz).2 fun e he => hn ?_]
    · exact hcQ
    · have he' := (hfR z hz).1 e he
      rwa [← ((hκQ _ hfz).2.1 e).1 he'.symm]
  have hconst := eq_mk_of_isWhitneyDisk hW hE hQcl (fun p hp => ⟨fun h => ?_, fun h => ?_⟩)
    fun w hw hwE hwQ => ?_
  · intro z hz
    have h := hconst ⟨z, ball_subset_closedBall hz.1⟩
    have hfz : f z = AngleTorus.mk 1 1 := by
      rw [← Circle.exp_zero, ← h]
      exact (if_pos (mem_ball_zero_iff.1 hz.1)).symm
    have := hsingle z hz (hfz ▸ hQc _ (mk_notMem_torusCoord_source 1).1)
    rwa [hfz] at this
  · refine hQc _ ?_ hp
    rw [show p = AngleTorus.mk 1 p.2 from Prod.ext (h.trans Circle.exp_zero) rfl]
    exact (mk_notMem_torusCoord_source p.2).2
  · refine hQc _ ?_ hp
    rw [show p = AngleTorus.mk p.1 1 from Prod.ext rfl (h.trans Circle.exp_zero)]
    exact (mk_notMem_torusCoord_source p.1).1
  · have hwE' : (w : ℂ) ∈ ball (0 : ℂ) 1 \ E := ⟨mem_ball_zero_iff.2 hw, hwE⟩
    have hFw : F w = f w := if_pos hw
    change F w ∉ Q at hwQ
    change (∀ᶠ w' in 𝓝 w, F w' = F w) ∨ 𝓝 (F w) ≤ Filter.map F (𝓝 w)
    rw [hFw] at hwQ ⊢
    have hRw := hsingle w hwE' hwQ
    have h := hR w hwE'.1 _ hRw
    obtain ⟨b, -, -, hbo, M, -, hev⟩ := hloc w hwE' _ h.1 h.2
    have hfb : ∀ᶠ z' in 𝓝 (w : ℂ), f z' = κ (b z') := by
      filter_upwards [hev, (isOpen_ball.sdiff hE.isClosed).mem_nhds hwE'] with z' hz' hz'E
      exact (hfR z' hz'E).1 _ (hz'.2.2.2 hRw)
    refine hbo.imp (fun hb => ?_) fun hb => ?_
    · filter_upwards [hFf w hw, continuous_subtype_val.continuousAt.eventually (hfb.and hb)]
        with w' h1 h2
      rw [h1, h2.1, h2.2]
      exact ((hκQ _ hwQ).2.1 _).2 rfl
    · calc 𝓝 (f w) ≤ Filter.map κ (𝓝 (newMap c (f w))) := (hκQ _ hwQ).2.2
        _ ≤ Filter.map κ (Filter.map b (𝓝 (w : ℂ))) := Filter.map_mono hb
        _ = Filter.map f (𝓝 (w : ℂ)) := by
          rw [Filter.map_map]
          exact Filter.map_congr (hfb.mono fun _ h => h.symm)
        _ = Filter.map F (𝓝 w) := by
          rw [← map_nhds_subtype_coe_eq_nhds w.2 (mem_of_superset
            (isOpen_ball.mem_nhds hwE'.1) ball_subset_closedBall), Filter.map_map]
          exact Filter.map_congr ((hFf w hw).mono fun _ h => h.symm)

end FurtherProofs.FloerNaturality
