/-
Pairs of a line field as labelled pushes in a side patch.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.FieldSides

/-!
# Side lifts

Near each point of the surface the pairs of a line field are the two values of continuous pushes
in a side patch, labelled so that the first avoids the graph of sign `1` and the second that of
sign `-1`.  Off the boundary both avoid both graphs, and on it the first side coordinate is then
positive and the second negative.

## Main definitions

* `FurtherTheory.RegionGleam.IsSideLift`: such pushes.

## Main results

* `FurtherTheory.RegionGleam.sideCoord_pos_of_inModel`: the signs on the boundary.
* `FurtherTheory.RegionGleam.exists_isSideLift`: side lifts at every point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

/-- On the model the first side coordinate is positive off the graph of sign `1`. -/
theorem sideCoord_pos_of_inModel {κ : Fin 3} {q : Fin 4 → ℝ} (h : InModel κ q)
    (h0 : sideCoord κ 1 q ≠ 0) : 0 < (sideCoord κ 1 q).re ∧ (sideCoord κ 1 q).im = 0 := by
  refine ⟨lt_of_le_of_ne ?_ fun e => h0 (Complex.ext e.symm h.1), h.1⟩
  show 0 ≤ q 2 - 1 * sideFun κ (planeCoord q)
  rcases h.2 with e | ⟨rfl, e01, e⟩
  · have e' : |q 2| = -sideFun κ (planeCoord q) := e
    linarith [neg_abs_le (q 2)]
  · have e' : |q 2| ≤ -2 * q 0 := e
    have h0' : q 0 ≤ 0 := by linarith [abs_nonneg (q 2)]
    have : sideFun 2 (planeCoord q) = 2 * q 0 := by
      simp [sideFun, planeCoord, ← (show q 0 = q 1 from e01), min_eq_right h0']
    linarith [neg_abs_le (q 2)]

/-- On the model the second side coordinate is negative off the graph of sign `-1`. -/
theorem sideCoord_neg_of_inModel {κ : Fin 3} {q : Fin 4 → ℝ} (h : InModel κ q)
    (h0 : sideCoord κ (-1) q ≠ 0) :
    (sideCoord κ (-1) q).re < 0 ∧ (sideCoord κ (-1) q).im = 0 := by
  refine ⟨lt_of_le_of_ne ?_ fun e => h0 (Complex.ext e h.1), h.1⟩
  show q 2 - -1 * sideFun κ (planeCoord q) ≤ 0
  rcases h.2 with e | ⟨rfl, e01, e⟩
  · have e' : |q 2| = -sideFun κ (planeCoord q) := e
    linarith [le_abs_self (q 2)]
  · have e' : |q 2| ≤ -2 * q 0 := e
    have h0' : q 0 ≤ 0 := by linarith [abs_nonneg (q 2)]
    have : sideFun 2 (planeCoord q) = 2 * q 0 := by
      simp [sideFun, planeCoord, ← (show q 0 = q 1 from e01), min_eq_right h0']
    linarith [le_abs_self (q 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {y : Fin k → ℝ}
  {P : (Fin k → ℝ) → ℝ → Sym2 E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set (Fin k → ℝ)}

/-- Labelled pushes of the pairs `P` over `M` in the patch `g`. -/
structure IsSideLift (C : SimplicialComplex ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (P : (Fin k → ℝ) → ℝ → Sym2 E) (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (M : Set (Fin k → ℝ))
    (ε : ℝ) (a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ) : Prop where
  pos : 0 < ε
  continuousOn_fst : ContinuousOn a (M ×ˢ Icc 0 ε)
  continuousOn_snd : ContinuousOn b (M ×ˢ Icc 0 ε)
  zero : ∀ z ∈ M, a (z, 0) = sheetPoint (sheetParam g f z) ∧
    b (z, 0) = sheetPoint (sheetParam g f z)
  norm_le : ∀ z ∈ M, ∀ s ∈ Icc (0 : ℝ) ε, ‖a (z, s)‖ ≤ 1 / 4 ∧ ‖b (z, s)‖ ≤ 1 / 4
  eq : ∀ z ∈ M, ∀ s ∈ Ioc (0 : ℝ) ε, P z s = s(g (a (z, s)), g (b (z, s)))
  ne : ∀ z ∈ M, ∀ s ∈ Ioc (0 : ℝ) ε,
    sideCoord κ 1 (a (z, s)) ≠ 0 ∧ sideCoord κ (-1) (b (z, s)) ≠ 0
  boundary : ∀ z ∈ M, z ∈ (C.boundary 2).space → ∀ s ∈ Ioc (0 : ℝ) ε,
    InModel κ (a (z, s)) ∧ InModel κ (b (z, s))
  interior : ∀ z ∈ M, z ∉ (C.boundary 2).space → ∀ s ∈ Ioc (0 : ℝ) ε,
    ¬InModel κ (a (z, s)) ∧ ¬InModel κ (b (z, s))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Side lifts restrict. -/
theorem IsSideLift.mono {M M' : Set (Fin k → ℝ)} {ε ε' : ℝ}
    {a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ} (h : IsSideLift C f P g κ M ε a b) (hM : M' ⊆ M)
    (hε' : 0 < ε') (hε : ε' ≤ ε) : IsSideLift C f P g κ M' ε' a b where
  pos := hε'
  continuousOn_fst := h.continuousOn_fst.mono (prod_mono hM (Icc_subset_Icc le_rfl hε))
  continuousOn_snd := h.continuousOn_snd.mono (prod_mono hM (Icc_subset_Icc le_rfl hε))
  zero z hz := h.zero z (hM hz)
  norm_le z hz s hs := h.norm_le z (hM hz) s ⟨hs.1, hs.2.trans hε⟩
  eq z hz s hs := h.eq z (hM hz) s ⟨hs.1, hs.2.trans hε⟩
  ne z hz s hs := h.ne z (hM hz) s ⟨hs.1, hs.2.trans hε⟩
  boundary z hz hb s hs := h.boundary z (hM hz) hb s ⟨hs.1, hs.2.trans hε⟩
  interior z hz hb s hs := h.interior z (hM hz) hb s ⟨hs.1, hs.2.trans hε⟩

omit [DecidableEq E] in
/-- The boundary of a cut-open surface is closed. -/
theorem isClosed_boundary (h : IsCutSurface X (regionAt X x₀) C f) :
    IsClosed (C.boundary 2).space :=
  ((h.manifold.1.subset fun _ hs => hs.1).isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

/-- Small neighbourhoods within the surface whose boundary parts are connected. -/
theorem IsSheetChart.exists_nhds_boundary (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) (hy : y ∈ N) {U : Set (Fin k → ℝ)}
    (hU : U ∈ 𝓝[C.space] y) :
    ∃ M ∈ 𝓝[C.space] y, M ⊆ N ∩ U ∧ IsPreconnected (M ∩ (C.boundary 2).space) := by
  obtain ⟨ρ', hρ', hsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (hc.mem_nhds y hy) hU)
  obtain ⟨ρ, hρ, hρlt⟩ := exists_between hρ'
  set K := closedBall y ρ ∩ C.space
  have hK : K ⊆ N ∩ U := fun w hw => hsub ⟨closedBall_subset_ball hρlt hw.1, hw.2⟩
  have hKn : K ∈ 𝓝[C.space] y :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hρ)) self_mem_nhdsWithin
  have hKc : IsCompact K := h.isCompact_space.inter_left isClosed_closedBall
  have hp := hc.continuousOn_param h
  obtain ⟨r₀, hr₀, hcov⟩ := hc.exists_preimage h hy hKn
  set u := sheetParam g f y
  -- the edges in a small ball form a connected set
  obtain ⟨r, hr, hrle, hedge⟩ : ∃ r > 0, r ≤ r₀ ∧
      IsPreconnected (ball u r ∩ {v | sideFun κ v = 0 ∧ v ∉ sheetCore κ}) := by
    rcases (by decide : ∀ κ : Fin 3, κ = 0 ∨ κ = 1 ∨ κ = 2) κ with rfl | rfl | rfl
    · refine ⟨r₀, hr₀, le_rfl, ?_⟩
      simp [sheetCore, isPreconnected_empty]
    · refine ⟨r₀, hr₀, le_rfl, ((convex_ball u r₀).inter ?_).isPreconnected⟩
      have : {v : ℂ | sideFun 1 v = 0 ∧ v ∉ sheetCore 1} = {v | v.re = 0} := by
        ext v
        simp [sideFun, sheetCore]
        exact ⟨fun e => le_antisymm e.2 e.1, fun e => ⟨e.ge, e.le⟩⟩
      rw [this]
      exact (convex_singleton (0 : ℝ)).linear_preimage Complex.reLm
    · have hset : ∀ v : ℂ, sideFun 2 v = 0 ∧ v ∉ sheetCore 2 ↔
          0 ≤ v.re ∧ v.im = 0 ∨ v.re = 0 ∧ 0 ≤ v.im := fun v => by
        simp [sideFun, sheetCore]
        grind
      rcases em (u = 0) with hu0 | hu0
      · refine ⟨r₀, hr₀, le_rfl, ?_⟩
        refine IsConnected.isPreconnected (IsPathConnected.isConnected ?_)
        refine StarConvex.isPathConnected (a := u) ?_ ⟨mem_ball_self hr₀, ?_⟩
        · rintro v ⟨hv, hv'⟩ p q hp hq hpq
          refine ⟨(convex_ball u r₀) (mem_ball_self hr₀) hv hp hq hpq, (hset _).2 ?_⟩
          rcases (hset v).1 hv' with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact .inl ⟨by simp [hu0]; positivity, by simp [hu0, e2]⟩
          · exact .inr ⟨by simp [hu0, e1], by simp [hu0]; positivity⟩
        · exact (hset u).2 (.inl (by simp [hu0]))
      · have hφ := (sideFun_eq_zero_iff 2 u).1 (hc.param_spec hy).2.2.1
        obtain ⟨h1, h2⟩ : 0 ≤ u.re ∧ 0 ≤ u.im := by
          rcases hφ with e | ⟨e, -⟩ | ⟨-, e⟩
          · exact absurd e (by decide)
          · exact absurd e (by decide)
          · exact e
        have hpos : 0 < max u.re u.im := by
          by_contra hle
          push Not at hle
          exact hu0 (Complex.ext (le_antisymm ((le_max_left _ _).trans hle) h1)
            (le_antisymm ((le_max_right _ _).trans hle) h2))
        refine ⟨min r₀ (max u.re u.im / 2), lt_min hr₀ (half_pos hpos), min_le_left _ _, ?_⟩
        have key : ∀ v ∈ ball u (min r₀ (max u.re u.im / 2)),
            |v.re - u.re| < max u.re u.im / 2 ∧ |v.im - u.im| < max u.re u.im / 2 := fun v hv => by
          have hv' := (mem_ball_iff_norm.1 hv).trans_le (min_le_right _ _)
          exact ⟨(Complex.abs_re_le_norm (v - u)).trans_lt hv',
            (Complex.abs_im_le_norm (v - u)).trans_lt hv'⟩
        rcases le_total u.re u.im with hle | hle
        · have he : ball u (min r₀ (max u.re u.im / 2)) ∩
              {v | sideFun 2 v = 0 ∧ v ∉ sheetCore 2} =
              ball u (min r₀ (max u.re u.im / 2)) ∩ {v | v.re = 0} := by
            ext v
            refine and_congr_right fun hv => (hset v).trans ?_
            have := abs_lt.1 (key v hv).2
            rw [max_eq_right hle] at this
            constructor
            · rintro (⟨-, e⟩ | ⟨e, -⟩)
              · linarith
              · exact e
            · exact fun e => .inr ⟨e, by linarith⟩
          rw [he]
          exact ((convex_ball _ _).inter
            ((convex_singleton (0 : ℝ)).linear_preimage Complex.reLm)).isPreconnected
        · have he : ball u (min r₀ (max u.re u.im / 2)) ∩
              {v | sideFun 2 v = 0 ∧ v ∉ sheetCore 2} =
              ball u (min r₀ (max u.re u.im / 2)) ∩ {v | v.im = 0} := by
            ext v
            refine and_congr_right fun hv => (hset v).trans ?_
            have := abs_lt.1 (key v hv).1
            rw [max_eq_left hle] at this
            constructor
            · rintro (⟨-, e⟩ | ⟨e, -⟩)
              · exact e
              · linarith
            · exact fun e => .inl ⟨by linarith, e⟩
          rw [he]
          exact ((convex_ball _ _).inter
            ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  refine ⟨K ∩ sheetParam g f ⁻¹' ball u r, inter_mem hKn (nhdsWithin_le_of_mem (hc.mem_nhds y hy)
    ((hp y hy).preimage_mem_nhdsWithin (ball_mem_nhds u hr))), inter_subset_left.trans hK, ?_⟩
  set Edge := ball u r ∩ {v | sideFun κ v = 0 ∧ v ∉ sheetCore κ}
  have hinj : InjOn (sheetParam g f) K := hc.injOn_param.mono fun w hw => (hK hw).1
  have hinv : ContinuousOn (Function.invFunOn (sheetParam g f) K) (sheetParam g f '' K) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨sheetParam g f '' (K ∩ t),
      ((hKc.inter_right ht).image_of_continuousOn
        (hp.mono fun w hw => (hK hw.1).1)).isClosed, ?_⟩
    ext v
    constructor
    · rintro ⟨hv, w, hw, rfl⟩
      exact ⟨⟨w, ⟨hw, by simpa [hinj.leftInvOn_invFunOn hw] using hv⟩, rfl⟩, w, hw, rfl⟩
    · rintro ⟨⟨w, ⟨hw, hwt⟩, rfl⟩, -⟩
      exact ⟨by simpa [hinj.leftInvOn_invFunOn hw] using hwt, w, hw, rfl⟩
  have hE : Edge ⊆ sheetParam g f '' K := fun v hv => by
    obtain ⟨w, hw, e⟩ := hcov v (ball_subset_ball hrle hv.1) hv.2.1
    exact ⟨w, hw.2, e⟩
  convert hedge.image _ (hinv.mono hE) using 1
  ext w
  constructor
  · rintro ⟨⟨hw, hwr⟩, hb⟩
    exact ⟨sheetParam g f w, ⟨hwr, (hc.param_spec (hK hw).1).2.2.1,
      (hc.mem_boundary_iff h (hK hw).1).1 hb⟩, hinj.leftInvOn_invFunOn hw⟩
  · rintro ⟨v, hv, rfl⟩
    have hmem := Function.invFunOn_mem (hE hv)
    have heq := Function.invFunOn_eq (hE hv)
    refine ⟨⟨hmem, ?_⟩, (hc.mem_boundary_iff h (hK hmem).1).2 ?_⟩
    · rw [mem_preimage, heq]; exact hv.1
    · rw [heq]; exact hv.2.2

/-- **Side lifts.**  Near every point of the surface the pairs of a line field lift to a side
patch with the labels told apart by the graphs. -/
theorem exists_isSideLift (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : IsPushOffAt W.space X C.space (C.boundary 2).space f P y) (hy : y ∈ N) :
    ∃ M ∈ 𝓝[C.space] y, M ⊆ N ∧ ∃ ε a b, IsSideLift C f P g κ M ε a b := by
  classical
  obtain ⟨gL, NL, ε, a, b, hA, htwo, hε, hcont, h0, hs⟩ := hP
  obtain ⟨hPL, hW, -, hgL0, hNC, hNn, -, -, -⟩ := id hA
  set H := sideTransition gL g
  set B := (C.boundary 2).space
  have hcb : ball (0 : Fin 4 → ℝ) 1 ⊆ Icc (-1) 1 :=
    closedBall_zero_one_eq ▸ ball_subset_closedBall
  set U := ball (0 : Fin 4 → ℝ) 1 ∩ gL ⁻¹' O
  have hU : IsOpen U :=
    (hPL.continuousOn.mono hcb).isOpen_inter_preimage isOpen_ball hc.patch.isOpen
  have hU0 : (0 : Fin 4 → ℝ) ∈ U :=
    ⟨mem_ball_self one_pos, show gL 0 ∈ O from hgL0 ▸ (hc.mem y hy).1.1⟩
  have hUspec : ∀ x ∈ U, ‖H x‖ ≤ 1 / 4 ∧ g (H x) = gL x ∧ (gL x ∈ X ↔ InModel κ (H x)) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hc.patch.coord_spec ⟨hx.2, hW (mem_image_of_mem gL (hcb hx.1))⟩
    refine ⟨h2, h1, ?_⟩
    exact (Iff.of_eq (by show (gL x ∈ X) = (g (H x) ∈ X); rw [show g (H x) = gL x from h1])).trans
      (hc.patch.mem_iff _ h3)
  have hHc : ContinuousOn H U :=
    hc.patch.continuousOn_coord.comp (hPL.continuousOn.mono fun x hx => hcb hx.1) fun x hx =>
      hc.patch.inter_subset_image ⟨hx.2, hW (mem_image_of_mem gL (hcb hx.1))⟩
  -- the side of each sign avoids a graph
  obtain ⟨σ, hσ, S, hS, hS0, havoid⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∃ S : Set (Fin 4 → ℝ), IsOpen S ∧
      (0 : Fin 4 → ℝ) ∈ S ∧ (y ∈ B → ∀ x ∈ S, gL x ∈ X → ∀ s : ℝ, |s| = 1 → 0 < s * x 2 →
        sideCoord κ (σ * s) (H x) ≠ 0) := by
    by_cases hb : y ∈ B
    · obtain ⟨σ, hσ, hev⟩ := (isFieldChart_of_lifts hA (htwo hb) hε hcont h0 fun w hw t ht =>
        (hs w hw.1 t ht).2.2.2.2.2.1 hw.2).exists_side hc h hy hb
      obtain ⟨S, hSsub, hSo, hS0⟩ := _root_.mem_nhds_iff.1 hev
      exact ⟨σ, hσ, S, hSo, hS0, fun _ x hx => hSsub hx⟩
    · exact ⟨1, abs_one, univ, isOpen_univ, mem_univ _, fun hb' => absurd hb' hb⟩
  -- small parameters keep the pushes there
  have hyL : y ∈ NL := mem_of_mem_nhdsWithin (hc.subset hy) hNn
  obtain ⟨ha0, hb0, hga, hgb⟩ := h0 y hyL
  have hay : a y 0 = 0 := hPL.1 ha0 (by simp) (hga.trans hgL0.symm)
  have hby : b y 0 = 0 := hPL.1 hb0 (by simp) (hgb.trans hgL0.symm)
  have hev := hcont (y, (0 : ℝ)) ⟨hyL, left_mem_Icc.2 hε.le⟩
    (((hU.inter hS).prod (hU.inter hS)).mem_nhds
      (show (a y 0, b y 0) ∈ _ by rw [hay, hby]; exact ⟨⟨hU0, hS0⟩, hU0, hS0⟩))
  rw [mem_map, nhdsWithin_prod_eq, mem_prod_iff] at hev
  obtain ⟨V₁, hV₁, J, hJ, hsub⟩ := hev
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhdsWithin_iff.1 hJ
  set ε' := min ε (δ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos hδ)
  have hJ' : Icc 0 ε' ⊆ J := fun t ht => hδJ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right ε (δ / 2))], ht.1, ht.2.trans (min_le_left _ _)⟩
  have hI : ∀ {t}, t ∈ Ioc (0 : ℝ) ε' → t ∈ Ioc (0 : ℝ) ε := fun ht =>
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  -- the part of the surface
  set avoidB : Set (Fin k → ℝ) := if y ∈ B then univ else Bᶜ
  have havB : avoidB ∈ 𝓝[C.space] y := by
    by_cases hb : y ∈ B
    · simp [avoidB, hb]
    · simp only [avoidB, if_neg hb]
      exact mem_nhdsWithin_of_mem_nhds ((isClosed_boundary h).isOpen_compl.mem_nhds hb)
  obtain ⟨M, hMn, hM, hMB⟩ := hc.exists_nhds_boundary h hy
    (inter_mem havB (inter_mem hNn (nhdsWithin_le_of_mem hNn hV₁)))
  have hmemU : ∀ z ∈ M, ∀ t ∈ Icc (0 : ℝ) ε', a z t ∈ U ∩ S ∧ b z t ∈ U ∩ S := fun z hz t ht =>
    hsub (mk_mem_prod (hM hz).2.2.2 (hJ' ht))
  have hca : ContinuousOn (fun p : (Fin k → ℝ) × ℝ => H (a p.1 p.2)) (M ×ˢ Icc 0 ε') :=
    hHc.comp ((continuous_fst.comp_continuousOn hcont).mono
      (prod_mono (fun z hz => (hM hz).2.2.1) (Icc_subset_Icc le_rfl (min_le_left _ _))))
      fun p hp => (hmemU p.1 hp.1 p.2 hp.2).1.1
  have hcbb : ContinuousOn (fun p : (Fin k → ℝ) × ℝ => H (b p.1 p.2)) (M ×ˢ Icc 0 ε') :=
    hHc.comp ((continuous_snd.comp_continuousOn hcont).mono
      (prod_mono (fun z hz => (hM hz).2.2.1) (Icc_subset_Icc le_rfl (min_le_left _ _))))
      fun p hp => (hmemU p.1 hp.1 p.2 hp.2).2.1
  have hzero : ∀ z ∈ M, H (a z 0) = sheetPoint (sheetParam g f z) ∧
      H (b z 0) = sheetPoint (sheetParam g f z) := fun z hz => by
    obtain ⟨-, -, hga, hgb⟩ := h0 z (hM hz).2.2.1
    exact ⟨by show cubeCoord g (gL _) = _; rw [hga, (hc.param_spec (hM hz).1).1],
      by show cubeCoord g (gL _) = _; rw [hgb, (hc.param_spec (hM hz).1).1]⟩
  have hint : ∀ z ∈ M, z ∉ B → ∀ t ∈ Ioc (0 : ℝ) ε',
      ¬InModel κ (H (a z t)) ∧ ¬InModel κ (H (b z t)) := fun z hz hb t ht => by
    obtain ⟨haX, hbX, -⟩ := (hs z (hM hz).2.2.1 t (hI ht)).2.2.2.2.2.2 hb
    obtain ⟨h1, h2⟩ := hmemU z hz t (Ioc_subset_Icc_self ht)
    exact ⟨fun hm => haX ((hUspec _ h1.1).2.2.2 hm), fun hm => hbX ((hUspec _ h2.1).2.2.2 hm)⟩
  -- on the boundary the first push stays on one side
  obtain ⟨s, hs1, hsign⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ z ∈ M ∩ B, ∀ t ∈ Ioc (0 : ℝ) ε',
      0 < s * a z t 2 := by
    have hab : ∀ z ∈ M ∩ B, ∀ t ∈ Ioc (0 : ℝ) ε', a z t 2 ≠ 0 := fun z hz t ht e => by
      have := ((hs z (hM hz.1).2.2.1 t (hI ht)).2.2.2.2.2.1 hz.2).2.2
      rw [e, zero_mul] at this
      exact lt_irrefl _ this
    by_cases hpos : ∀ z ∈ M ∩ B, ∀ t ∈ Ioc (0 : ℝ) ε', 0 < a z t 2
    · exact ⟨1, abs_one, fun z hz t ht => by rw [one_mul]; exact hpos z hz t ht⟩
    · refine ⟨-1, by norm_num, fun z hz t ht => ?_⟩
      push Not at hpos
      obtain ⟨z₁, hz₁, t₁, ht₁, hle⟩ := hpos
      by_contra hge
      have hc2 : ContinuousOn (fun p : (Fin k → ℝ) × ℝ => a p.1 p.2 2)
          ((M ∩ B) ×ˢ Ioc 0 ε') :=
        (continuous_apply (2 : Fin 4)).comp_continuousOn ((continuous_fst.comp_continuousOn
          hcont).mono (prod_mono (fun w hw => (hM hw.1).2.2.1)
            fun r hr => ⟨hr.1.le, (hI hr).2⟩))
      obtain ⟨⟨z₂, t₂⟩, ⟨hz₂, ht₂⟩, h20⟩ := (hMB.prod isPreconnected_Ioc).intermediate_value
        (mk_mem_prod hz₁ ht₁) (mk_mem_prod hz ht) hc2
        (show (0 : ℝ) ∈ Icc (a z₁ t₁ 2) (a z t 2) from ⟨hle, by linarith⟩)
      exact hab z₂ hz₂ t₂ ht₂ h20
  -- the labels
  have hne : ∀ z ∈ M, ∀ t ∈ Ioc (0 : ℝ) ε', sideCoord κ (σ * s) (H (a z t)) ≠ 0 ∧
      sideCoord κ (-(σ * s)) (H (b z t)) ≠ 0 := by
    intro z hz t ht
    obtain ⟨h1, h2⟩ := hmemU z hz t (Ioc_subset_Icc_self ht)
    by_cases hb : z ∈ B
    · have hyB : y ∈ B := by
        by_contra hy'
        have := (hM hz).2.1
        simp [avoidB, hy'] at this
        exact this hb
      obtain ⟨haX, hbX, hab⟩ := (hs z (hM hz).2.2.1 t (hI ht)).2.2.2.2.2.1 hb
      have ha := hsign z ⟨hz, hb⟩ t ht
      refine ⟨havoid hyB _ h1.2 haX s hs1 ha, ?_⟩
      rw [← mul_neg]
      refine havoid hyB _ h2.2 hbX (-s) (by simpa using hs1) ?_
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hs1 with rfl | rfl <;> nlinarith
    · have hσs : |σ * s| = 1 := by rw [abs_mul, hσ, hs1, one_mul]
      obtain ⟨n1, n2⟩ := hint z hz hb t ht
      exact ⟨fun e => n1 (inModel_of_sideCoord hσs e),
        fun e => n2 (inModel_of_sideCoord (by rwa [abs_neg]) e)⟩
  have hbd : ∀ z ∈ M, z ∈ B → ∀ t ∈ Ioc (0 : ℝ) ε',
      InModel κ (H (a z t)) ∧ InModel κ (H (b z t)) := fun z hz hb t ht => by
    obtain ⟨haX, hbX, -⟩ := (hs z (hM hz).2.2.1 t (hI ht)).2.2.2.2.2.1 hb
    obtain ⟨h1, h2⟩ := hmemU z hz t (Ioc_subset_Icc_self ht)
    exact ⟨(hUspec _ h1.1).2.2.1 haX, (hUspec _ h2.1).2.2.1 hbX⟩
  have heq : ∀ z ∈ M, ∀ t ∈ Ioc (0 : ℝ) ε', P z t = s(g (H (a z t)), g (H (b z t))) :=
    fun z hz t ht => by
      obtain ⟨h1, h2⟩ := hmemU z hz t (Ioc_subset_Icc_self ht)
      rw [(hUspec _ h1.1).2.1, (hUspec _ h2.1).2.1]
      exact (hs z (hM hz).2.2.1 t (hI ht)).2.2.1
  have hnorm : ∀ z ∈ M, ∀ t ∈ Icc (0 : ℝ) ε', ‖H (a z t)‖ ≤ 1 / 4 ∧ ‖H (b z t)‖ ≤ 1 / 4 :=
    fun z hz t ht => ⟨(hUspec _ (hmemU z hz t ht).1.1).1, (hUspec _ (hmemU z hz t ht).2.1).1⟩
  refine ⟨M, hMn, fun z hz => (hM hz).1, ε', ?_⟩
  rcases abs_eq (zero_le_one (α := ℝ)) |>.1
      (show |σ * s| = 1 by rw [abs_mul, hσ, hs1, one_mul]) with e | e
  · refine ⟨fun p => H (a p.1 p.2), fun p => H (b p.1 p.2), ⟨hε', hca, hcbb, hzero, hnorm, heq,
      fun z hz t ht => ?_, hbd, hint⟩⟩
    have := hne z hz t ht
    rwa [e] at this
  · refine ⟨fun p => H (b p.1 p.2), fun p => H (a p.1 p.2), ⟨hε', hcbb, hca,
      fun z hz => (hzero z hz).symm, fun z hz t ht => (hnorm z hz t ht).symm,
      fun z hz t ht => by rw [heq z hz t ht]; exact Sym2.eq_swap,
      fun z hz t ht => ?_, fun z hz hb t ht => (hbd z hz hb t ht).symm,
      fun z hz hb t ht => (hint z hz hb t ht).symm⟩⟩
    have := (hne z hz t ht).symm
    rwa [e, neg_neg] at this

end FurtherTheory.RegionGleam

end
