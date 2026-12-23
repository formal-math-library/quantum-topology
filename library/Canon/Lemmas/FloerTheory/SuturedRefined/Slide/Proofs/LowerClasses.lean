/-
Lemmas only: small thin slides of lower circles keep the classes of crossings.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.BandWindows
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.DiscRealised
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.GraphPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.Proofs.ThinClasses
import Canon.Lemmas.FloerTheory.SuturedRefined.Slide.ThinDisc
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer

/-!
# Classes across thin slides of lower circles

The circles near the cores, the old circle displaced and the other thin circles, are small graphs
in the bands of the frame.  They are realised together with the cores, and a slide in the disc of
the thin slide turns them into the thin family, away from the translated crossings.  So small
thin slides of lower circles keep classes.

## Main results

* `FarFloer.Sutured.Nodes.hasLowerThinSlideClasses`: small thin slides keep classes.
-/

noncomputable section

open Set Function Filter Topology Metric HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (bandCurve waveGraph wave)
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam IsTranslateBy translateHeight thinCurve)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

/-- Graphs of small periodic functions and their doubles. -/
theorem isSmallFamily_two_mul {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i) ∧ Periodic (f i) (2 * Real.pi) ∧ (∀ v, |f i v| < 1 / 2) ∧
      ∀ v, |deriv (f i) v| < 1 / 2) : IsSmallFamily fun i v => 2 * f i v := fun i => by
  obtain ⟨h1, h2, h3, h4⟩ := hf i
  refine ⟨contDiff_const.mul h1, fun v => by simp [h2 v], fun v => ?_, fun v => ?_⟩
  · rw [abs_mul, abs_two]
    linarith [h3 v]
  · rw [deriv_const_mul_field, abs_mul, abs_two]
    linarith [h4 v]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

set_option maxHeartbeats 1200000 in
-- the graphs, both slides and the indices are compared in one proof
/-- **Small thin slides of lower circles keep classes.** -/
theorem hasLowerThinSlideClasses
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s) : HasLowerThinSlideClasses γ := by
  classical
  intro D L C hs K B a hXK harc hp
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.Closed := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : Nonempty (Fin D.size) := ⟨B.slid⟩
  have has := hp.upper.isSmoothEmbedding
  have had := hp.upper.disjoint
  have ha : CurveFamily.IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding has had
  have hcc : CurveFamily.IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding hp.lower.isSmoothEmbedding hp.lower.disjoint
  have hat : circleSet a ⊆ C.map.target := hp.subset_target.2
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, U₁, -, -, hfar, hU₁, hseg₁, haU, -, -⟩ :=
    Signs.exists_bandWindows ha hcc hp.swap.crosses harc finite_empty (empty_subset _)
  obtain ⟨o', R, hold₀, ν₀, hν₀, hev⟩ := exists_thinDisc (hU₁.inter B.isOpen_window)
    (subset_inter hseg₁ (Signs.segment_subset_window B))
  -- the cores as circles in the bands
  set b := bandCurve B.shell 0
  have hsys := B.isBandFamily_shell.isCircleSystem_waveGraph (v := 0) (by simp)
  have hbr : ∀ i, range (b i) = range (B.coreCurve i) := fun i =>
    (B.isBandFamily_shell.range_bandCurve_zero i).trans (B.range_coreCurve i).symm
  have hbc : CurveFamily.IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding
    hsys.isSmoothEmbedding_circleDescent fun i j hij => by
      show Disjoint (range (b i)) (range (b j))
      rw [hbr, hbr]
      exact hp.lower.disjoint hij
  have hab : CurveFamily.Crosses a b := fun j i s t hst =>
    transverse_of_range_eq (has j) (B.isSmoothEmbedding_coreCurve i)
      (hsys.isSmoothEmbedding_circleDescent i) (hbr i) (hp.swap.crosses j i) hst
  have hGb : ∀ i s, b i (Circle.exp s) = B.shell i (s, 0) := fun i s => by
    rw [show b i = Manifold.circleDescent (waveGraph B.shell 0 i) from rfl,
      Manifold.circleDescent_exp (hsys.periodic i)]
    simp [waveGraph, wave]
  have hfar' := hfar.of_circleSet_eq
    (show circleSet b = circleSet B.coreCurve from iUnion_congr hbr)
  -- the classes of nearby crossings
  obtain ⟨U₂, hU₂, τ, hτ, hcls⟩ := exists_nhds_classes_graph (hs := hs) (a := a) hfield
    B.isBandFamily_shell hXK (b := B.coreCurve) (iUnion_congr B.range_coreCurve) hp
  set Pants := (B.shape.enlarge B.small).pants with hPants
  set Kc := Pants ∩ closedBall o' R
  have hclosed : ∀ {A : Set ℂ}, IsCompact A → A ⊆ Pants → IsClosed (B.chart '' A) :=
    fun hA hsub => (hA.image_of_continuousOn (B.isDisc.contMDiffOn.continuousOn.mono
      (hsub.trans (B.enlarge_subset.trans B.window_subset)))).isClosed
  have hKc : IsClosed (B.chart '' Kc) :=
    hclosed ((PantsShape.isCompact_pants _).inter_right isClosed_closedBall) inter_subset_left
  have hPc : IsClosed (B.chart '' Pants) := hclosed (PantsShape.isCompact_pants _) subset_rfl
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := Signs.widthBounds B
  simp only [Signs.oldWidth, Signs.keptWidth] at b1 b2
  have hwin : ∀ {l r : ℝ}, l < r → l ∈ B.shape.axis (8 * B.δ) → r ∈ B.shape.axis (8 * B.δ) →
      roundCircle l r ⊆ B.window := fun hlr hl hr => by
    rw [← range_roundCurve hlr]
    exact B.range_roundCurve_subset_window hlr hl hr
  -- the other cores are off the window, the old one is in the disc next to the arc only
  have hother : ∀ p l, l ≠ B.slid → l ≠ B.kept → p ∈ range (B.coreCurve l) →
      p ∉ B.chart '' Pants := fun p l hs hk hp' h => by
    rw [B.range_coreCurve] at hp'
    obtain ⟨θ, rfl⟩ := hp'
    exact B.shell_window l hk hs (θ, 0) (by simp) (image_mono B.enlarge_subset h)
  have holdK : ∀ p ∈ circleSet a, p ∈ range (B.coreCurve B.slid) → p ∉ B.chart '' Kc := by
    intro p hpa hp' ⟨w, hw, hwp⟩
    rw [(Signs.range_coreCurve_round (B := B)).1] at hp'
    obtain ⟨z, hz, rfl⟩ := hp'
    have hzw := hwin B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith [B.shape.oldRight_lt]⟩)) hz
    obtain rfl := B.isDisc.injOn (B.window_subset (B.enlarge_subset hw.1))
      (B.window_subset hzw) hwp
    exact disjoint_left.1 haU (mem_image_of_mem _ (hold₀ ⟨hz, hw.2⟩).1) hpa
  refine ⟨fun p => U₂ p ∩
    (if ∃ l, l ≠ B.slid ∧ l ≠ B.kept ∧ p ∈ range (B.coreCurve l) then (B.chart '' Pants)ᶜ
      else if p ∈ range (B.coreCurve B.slid) then (B.chart '' Kc)ᶜ else univ),
    fun p hp' => inter_mem (hU₂ p hp') ?_, ν₀, hν₀, fun ν hν => ?_⟩
  · split_ifs with h1 h2
    · obtain ⟨l, hl, hl', hpl⟩ := h1
      exact hPc.isOpen_compl.mem_nhds (hother p l hl hl' hpl)
    · exact hKc.isOpen_compl.mem_nhds (holdK p hp'.1 h2)
    · exact univ_mem
  have hgraphs := Signs.eventually_translate_graphs ha
    (fun k => (has k).contMDiff.comp contMDiff_circleExp) hbc hab B.isBandFamily_shell hGb hfar'
    (U := fun _ => univ) (fun _ _ => univ_mem)
    (fun i => (Signs.translateHeight_spec B ν (1 / 2) 0 i).1)
    (fun i => (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.1)
    (fun i => (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.1)
    (fun i => (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.2.1)
    (fun i => (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.2.2)
  filter_upwards [hev ν hν, hgraphs.filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 fun i => Signs.eventually_small_family
      (Signs.translateHeight_spec B ν (1 / 2) 0 i).1
      (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.1
      (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.1
      (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.2.1
      (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.2.2
      (lt_min hτ (show (0 : ℝ) < 1 / 2 by norm_num))).filter_mono nhdsWithin_le_nhds,
    (Signs.eventually_range_shiftHeight B.chart (k := (B.shape.oldLeft + B.shape.oldRight) / 2)
      ((1 + ν) / 2) (-((1 - ν) / 2))
      (show 0 < (B.shape.oldRight - B.shape.oldLeft) / 2 by linarith) B.δ_pos).filter_mono
        nhdsWithin_le_nhds,
    (Signs.eventually_range_shiftHeight B.chart (k := (B.shape.keptLeft + B.shape.keptRight) / 2)
      (1 / 2) 0 (show 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith)
        B.δ_pos).filter_mono nhdsWithin_le_nhds]
    with η hdisc hgr hsmall hold hkept P hq T hT
  obtain ⟨-, cc, ρ, hρ, hin, hsph, hsub, -, hout, hhole, S₀, G, hS₀, hS₀R, hG⟩ := hdisc
  obtain ⟨c, hcf, hce, hac, hcr, -, -⟩ := hgr
  set σ := roundCircle (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) with hσdef
  set σ' := range (thinCurve B ν η)
  set h : Fin D.size → ℝ → ℝ := fun i v => translateHeight B ν (1 / 2) 0 i (η, v)
  have hη := P.η_pos; have := P.η_le
  have hνη : ν * η ≤ η := by nlinarith [P.ν_le]
  have hνη0 : 0 ≤ ν * η := mul_nonneg P.ν_pos.le hη.le
  -- the circles near the cores
  have hcs : range (c B.slid) = B.chart '' σ := by
    rw [hcr]
    simp only [translateHeight, if_true, B.shell_slid]
    rw [hold, hσdef]
    congr 2 <;> ring
  have hck : range (thinFamily B ν η B.kept) = B.chart '' sphere cc ρ := by
    rw [hsph, Signs.thinFamily_kept, range_comp, range_roundCurve (by linarith)]
  have hco : ∀ i, i ≠ B.slid → range (thinFamily B ν η i) = range (c i) := fun i hi => by
    by_cases hk : i = B.kept
    · subst hk
      rw [hcr, Signs.thinFamily_kept, range_comp, range_roundCurve (by linarith)]
      simp only [translateHeight, if_neg B.kept_ne, if_true, B.shell_kept]
      rw [hkept]
      congr 2 <;> ring
    · rw [hcr, Signs.thinFamily_other B ν η hi hk, B.isBandFamily_shell.range_bandCurve]
      simp only [translateHeight, if_neg hi, if_neg hk]
  have htj : range (thinFamily B ν η B.slid) = B.chart '' σ' := by
    rw [Signs.thinFamily_slid, range_comp]
  have hcset : circleSet c = ⋃ i, range fun v => B.shell i (v, h i v) := iUnion_congr hcr
  have hh2 : IsSmallFamily fun i v => 2 * h i v := isSmallFamily_two_mul fun i =>
    ⟨(hsmall i).1, (Signs.translateHeight_spec B ν (1 / 2) 0 i).2.2.2.1 η,
      fun v => ((hsmall i).2.1 v).trans_le (min_le_right _ _),
      fun v => ((hsmall i).2.2 v).trans_le (min_le_right _ _)⟩
  have h02 : IsSmallFamily fun (i : Fin D.size) (v : ℝ) => 2 * (0 : ℝ) := fun i =>
    ⟨contDiff_const, fun _ => rfl, fun _ => by simp, fun _ => by simp⟩
  have hbar : ∀ i v, |h i v| < τ := fun i v => ((hsmall i).2.1 v).trans_le (min_le_left _ _)
  have hct : circleSet c ⊆ C.map.target := by
    rw [hcset]
    refine iUnion_subset fun i => range_subset_iff.2 fun v => ?_
    exact not_not.1 fun hn => B.isBandFamily_shell.notMem i (v, h i v)
      (((hsmall i).2.1 v).trans_le ((min_le_right _ _).trans (by norm_num))) (hXK hn)
  have hwt : B.chart '' B.window ⊆ C.map.target := fun y hy =>
    not_not.1 fun hn => disjoint_left.1 B.disjoint_avoid hy (hXK hn)
  have hσw : σ ⊆ B.window := hwin (by linarith)
    (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hσ'p : σ' ⊆ Pants := by
    have hm : Signs.movingProfile B ν η 1 = Signs.slidProfile B ν η :=
      funext fun x => by simp [Signs.movingProfile]
    have h1 := P.range_thinCurve_subset_pants (s := 1) ⟨zero_le_one, le_rfl⟩
    simpa [σ', thinCurve, hm] using h1
  have hmiss : ∀ l, l ≠ B.kept → l ≠ B.slid →
      Disjoint (B.chart '' (closedBall o' R \ ball cc ρ)) (range (thinFamily B ν η l)) := by
    intro l hk hl
    rw [Signs.thinFamily_other B ν η hl hk]
    refine (B.disjoint_bandCurve_window ?_ hk hl).symm.mono_left
      (image_mono (hsub.trans B.enlarge_subset))
    rw [abs_zero, add_zero, abs_of_pos hη]
    exact P.η_lt
  have hsph' : sphere cc ρ ⊆ closedBall o' R \ ball cc ρ := fun z hz =>
    ⟨mem_closedBall_iff_norm.2 (by
      linarith [norm_sub_le_norm_sub_add_norm_sub z cc o', mem_sphere_iff_norm.1 hz]),
      fun h => (mem_ball.1 h).ne (mem_sphere.1 hz)⟩
  -- down and up between the thin family and the graphs
  have hdown : ∀ E, IsRealisedBy (C := C) (hs := hs) (thinFamily B ν η, a) E →
      ∃ E', IsRealisedBy (C := C) (hs := hs) (c, a) E' ∧
        ∀ r : Fin D.size → C.Closed, range r ⊆ C.map.target →
          Disjoint (range r) (B.chart '' (closedBall o' R \ closedBall cc ρ)) →
          ∀ s, E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s →
            E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s := fun E hE =>
    exists_isRealisedBy_discSlide hq.lower.isSmoothEmbedding hq.lower.disjoint
      hq.subset_target.1 hce hcf.disjoint hct has had hat (MOV.crosses_symm hac) B.isOpen_window
      (B.isDisc.injOn.mono B.window_subset) (B.isDisc.contMDiffOn.mono B.window_subset)
      (fun z hz => (BP.bijective_of_det_ne_zero
        (B.isDisc.det_pos z (B.window_subset hz)).ne').1) hwt B.kept_ne hρ hin
      (hsub.trans B.enlarge_subset) hck.symm hmiss (fun l hl => (hco l hl).symm)
      (hσ'p.trans B.enlarge_subset) htj hcs hout.symm (by rwa [union_comm]) hS₀ hS₀R G.inv
      (by
        rw [← hG, ← image_comp]
        exact (image_congr fun z _ => G.inv_map 1 z).trans (image_id' _))
      hE
  have hup : ∀ E, IsRealisedBy (C := C) (hs := hs) (c, a) E →
      ∃ E', IsRealisedBy (C := C) (hs := hs) (thinFamily B ν η, a) E' := fun E hE =>
    (exists_isRealisedBy_discSlide hce hcf.disjoint hct hq.lower.isSmoothEmbedding
      hq.lower.disjoint hq.subset_target.1 has had hat hq.crosses B.isOpen_window
      (B.isDisc.injOn.mono B.window_subset) (B.isDisc.contMDiffOn.mono B.window_subset)
      (fun z hz => (BP.bijective_of_det_ne_zero
        (B.isDisc.det_pos z (B.window_subset hz)).ne').1) hwt B.kept_ne hρ hin
      (hsub.trans B.enlarge_subset) (hck.symm.trans (hco _ B.kept_ne))
      (fun l hk hl => hco l hl ▸ hmiss l hk hl) hco hσw hcs htj hout hhole hS₀ hS₀R G hG
      hE).imp fun E' hE' => hE'.1
  have hcore : circleSet B.coreCurve = ⋃ i, range fun v => B.shell i (v, 0) :=
    iUnion_congr B.range_coreCurve
  refine ⟨⟨fun ⟨E, hE⟩ => ?_, fun ⟨E', hE'⟩ => ?_⟩, fun E E' hE hE' x v hx hv hxv s hcl => ?_⟩
  · obtain ⟨E₁, hE₁⟩ := exists_isRealisedBy_graph B.isBandFamily_shell hXK h02 hh2 hcore hcset
      hce hcf.disjoint has had hat (MOV.crosses_symm hac) hE
    exact hup E₁ hE₁
  · obtain ⟨E₁, hE₁, -⟩ := hdown E' hE'
    exact exists_isRealisedBy_graph B.isBandFamily_shell hXK hh2 h02 hcset hcore
      hp.lower.isSmoothEmbedding hp.lower.disjoint has had hat hp.crosses hE₁
  -- the translated crossings are off the disc
  obtain ⟨r, -, hr, hrv⟩ := hxv
  obtain ⟨-, hrA'⟩ := generator_points hp
    ⟨SymmetricProductSpace.mk x, hx.1, hx.2⟩ hr
  have hrA : range r ⊆ circleSet a ∩ circleSet B.coreCurve := fun y hy =>
    ⟨(hrA' hy).2, (hrA' hy).1⟩
  obtain ⟨w, hw, hwx⟩ := hx.1
  obtain ⟨u, hu, huv⟩ := hv.1
  obtain ⟨π₁, hπ₁⟩ := (SymmetricProductSpace.mk_eq_mk_iff r w).1 (hr.trans hwx.symm)
  obtain ⟨π₂, hπ₂⟩ := (SymmetricProductSpace.mk_eq_mk_iff (T ∘ r) u).1 (hrv.trans huv.symm)
  -- the index of the thin circle under each moved crossing
  set θ : Equiv.Perm (Fin D.size) := π₁.trans π₂.symm
  have hθ : ∀ m, T (w m) ∈ range (thinFamily B ν η (θ m)) ∧ r (π₁ m) = w m := fun m => by
    have hrm : r (π₁ m) = w m := (congrFun hπ₁ m).symm
    refine ⟨?_, hrm⟩
    have h4 : u (θ m) = T (r (π₁ m)) := by simp [θ, hπ₂]
    have h3 : u (θ m) ∈ range (thinFamily B ν η (θ m)) := hu (θ m)
    rwa [h4, hrm] at h3
  have hNm : ∀ m, T (w m) ∈ U₂ (w m) ∧
      (m ≠ B.slid → m ≠ B.kept → T (w m) ∉ B.chart '' Pants) ∧
      (m = B.slid → T (w m) ∉ B.chart '' Kc) := fun m => by
    have hwm : w m ∈ circleSet a ∩ circleSet B.coreCurve :=
      hrA ((hθ m).2 ▸ mem_range_self _)
    obtain ⟨h1, h2⟩ := hT _ hwm
    refine ⟨h1, fun hms hmk => ?_, ?_⟩
    · rwa [if_pos ⟨m, hms, hmk, hw m⟩] at h2
    · rintro rfl
      have hws : w B.slid ∈ range (B.coreCurve B.slid) := hw _
      rw [if_neg fun ⟨l, hl, _, hlw⟩ => disjoint_left.1 (hp.lower.disjoint hl) hlw hws,
        if_pos hws] at h2
      exact h2
  have hkeptK : range (thinFamily B ν η B.kept) ⊆ B.chart '' Kc := by
    rw [hck]
    exact image_mono fun z hz => ⟨hsub (hsph' hz), (hsph' hz).1⟩
  have hinP : ∀ l, l = B.slid ∨ l = B.kept → range (thinFamily B ν η l) ⊆ B.chart '' Pants := by
    rintro l (rfl | rfl)
    · rw [htj]; exact image_mono hσ'p
    · exact hkeptK.trans (image_mono inter_subset_left)
  set O : Set (Fin D.size) := {m | m ≠ B.slid ∧ m ≠ B.kept}
  have hO : MapsTo θ O O := fun m hm => by
    by_contra hn
    refine (hNm m).2.1 hm.1 hm.2 (hinP (θ m) ?_ (hθ m).1)
    by_contra h'
    exact hn (not_or.1 h')
  have hOs : SurjOn θ O O :=
    ((toFinite O).injOn_iff_bijOn_of_mapsTo hO).1 θ.injective.injOn |>.surjOn
  have hOn : ∀ m, m ∉ O → θ m ∉ O := fun m hm hn => by
    obtain ⟨m', hm', he⟩ := hOs hn
    exact hm (θ.injective he ▸ hm')
  have hθs : θ B.slid = B.slid := by
    have h1 := hOn B.slid fun hh => hh.1 rfl
    by_contra hne
    have hk : θ B.slid = B.kept := not_not.1 fun h' => h1 ⟨hne, h'⟩
    exact (hNm B.slid).2.2 rfl (hkeptK (hk ▸ (hθ _).1))
  have hθk : θ B.kept = B.kept := by
    have h1 := hOn B.kept fun hh => hh.2 rfl
    by_contra hne
    refine h1 ⟨fun h' => B.kept_ne (θ.injective (h'.trans hθs.symm)), hne⟩
  have hoff : ∀ m, T (w m) ∉ B.chart '' (closedBall o' R \ closedBall cc ρ) := fun m hmem => by
    obtain ⟨z, hz, hzT⟩ := hmem
    have hzΔ : z ∈ closedBall o' R \ ball cc ρ := ⟨hz.1, fun h' => hz.2 (ball_subset_closedBall h')⟩
    rcases eq_or_ne m B.slid with rfl | hms
    · exact (hNm _).2.2 rfl ⟨z, ⟨hsub hzΔ, hz.1⟩, hzT⟩
    rcases eq_or_ne m B.kept with rfl | hmk
    · have h1 := (hθ B.kept).1
      rw [hθk, hck] at h1
      obtain ⟨z', hz', hz'T⟩ := h1
      obtain rfl := B.isDisc.injOn (B.window_subset (B.enlarge_subset (hsub (hsph' hz'))))
        (B.window_subset (B.enlarge_subset (hsub hzΔ))) (hz'T.trans hzT.symm)
      exact hz.2 (sphere_subset_closedBall hz')
    · exact (hNm m).2.1 hms hmk ⟨z, hsub hzΔ, hzT⟩
  -- the classes
  have hru : ∀ k, r k = w (π₁.symm k) := fun k => by
    rw [← (hθ (π₁.symm k)).2, π₁.apply_symm_apply]
  have hTt : range (T ∘ r) ⊆ C.map.target := range_subset_iff.2 fun k => by
    rw [comp_apply, hru]
    exact hq.subset_target.1 (mem_iUnion.2 ⟨_, (hθ _).1⟩)
  obtain ⟨s', hs'⟩ := exists_hasClassAt_pair hq hE' ⟨SymmetricProductSpace.mk v, hv.1, hv.2⟩
    (r := T ∘ r) hrv
  obtain ⟨E₁, hE₁, hE₁c⟩ := hdown E' hE'
  have hdis : Disjoint (range (T ∘ r)) (B.chart '' (closedBall o' R \ closedBall cc ρ)) :=
    disjoint_left.2 fun y ⟨k, hk⟩ hy => hoff (π₁.symm k) (by
      rw [← hru, show T (r k) = y from hk]
      exact hy)
  have hx' : range (D.inclusion ∘ C.map.symm ∘ x) = range (D.inclusion ∘ C.map.symm ∘ r) := by
    rw [← comp_assoc, range_comp, range_eq_of_mk_eq hr.symm, ← range_comp, comp_assoc]
  have hv' : range (D.inclusion ∘ C.map.symm ∘ v) = range (D.inclusion ∘ C.map.symm ∘ T ∘ r) := by
    rw [← comp_assoc, range_comp, range_eq_of_mk_eq hrv.symm, ← range_comp, comp_assoc]
  have key := hcls h hh2 hbar c hcset E E₁ hE hE₁ r T hrA
    (fun k => by rw [hru]; exact (hNm _).1) s s' (hx' ▸ hcl) (hE₁c _ hTt hdis s' hs')
  rw [hv', key]
  exact hs'

end FarFloer.Sutured.Nodes

end
