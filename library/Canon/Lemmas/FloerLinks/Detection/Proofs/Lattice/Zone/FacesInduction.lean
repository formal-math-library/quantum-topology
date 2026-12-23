/-
Lemmas only: what spreads over the faces of a region with a reaching rim fills them.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.ReachInduction
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.ReachingPath
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceBounds
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.FaceCharts

/-!
# Spreading properties fill the faces

Let a sheet with a reaching rim be placed over a region.  On a rounding of small overlap the
property (the near points of the near faces of one sign that lie on the same side of the zeros are
good) holds near the sutures, is locally constant off the rim and crosses it from the side of the
push, so it holds on all of that part of the edge.  As the overlap shrinks, every inner point of a
face off the zeros is met, and hence every point of the faces is good.

## Main results

* `FloerLinks.Lattice.IsInsertable.exists_goodRadius`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A factor of a side is a sign. -/
theorem Layout.sideFactor_eq_or (L : Layout) (s : Square) (up : Bool) :
    L.sideFactor s up = 1 ∨ L.sideFactor s up = -1 := by
  rw [Layout.sideFactor]
  split_ifs <;> simp

/-- A number of modulus one with positive real part is close to one if its imaginary part is
small. -/
theorem norm_sub_one_le {w : ℂ} (hw : ‖w‖ = 1) (hre : 0 < w.re) : ‖w - 1‖ ≤ 2 * |w.im| := by
  have hsq : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    linarith
  have h₁ : |w.re - 1| ≤ |w.im| := by
    have hle : w.re ≤ 1 := by nlinarith [mul_self_nonneg w.im]
    rw [abs_of_nonpos (by linarith), neg_sub]
    have : |w.im| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_mul_abs_self w.im, abs_nonneg w.im]
  calc ‖w - 1‖ ≤ |(w - 1).re| + |(w - 1).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * |w.im| := by simp only [Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero]; linarith

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε κ : ℝ} {N : ℕ} {L : Layout}
  {c₀ : Vertex} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : Vertex → ℝ × ℝ × ℝ → ℂ} {Q : Square → Bool → Set (ℝ × ℝ × ℝ)}

/-- A radius within which faces are in a chart. -/
theorem exists_chartRadius (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g)
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C))
    (hQ : L.SpreadsOverFaces c₀ G Q) :
    ∃ ρ > 0, ∀ (s : L.squares), ∀ x ∈ (s : Square).carrier, ∃ p U,
      IsFaceChart L c₀ G Q p U ∧ Metric.ball x ρ ⊆ U ∧
        ∀ t : L.squares, ∀ z ∈ (t : Square).carrier, z ∈ Metric.ball x ρ →
          p ∈ (t : Square).carrier := by
  choose U hU hchart using exists_faceChart hN hac h hG hQ
  let W : ℝ × ℝ × ℝ → Set (ℝ × ℝ × ℝ) := fun p => interior (U p) ∩
    ⋂ t : L.squares, ⋂ (_ : p ∉ (t : Square).carrier), (t : Square).carrierᶜ
  have hW : ∀ p, IsOpen (W p) := fun p => isOpen_interior.inter
    (isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun _ =>
      (isCompact_carrier _).isClosed.isOpen_compl)
  have hK : IsCompact (⋃ t : L.squares, (t : Square).carrier) :=
    isCompact_iUnion fun t => isCompact_carrier _
  obtain ⟨ρ, hρ, hball⟩ := lebesgue_number_lemma_of_metric hK hW fun p _ => mem_iUnion.2
    ⟨p, mem_interior_iff_mem_nhds.2 (hU p), mem_iInter₂.2 fun _ ht => ht⟩
  refine ⟨ρ, hρ, fun s x hx => ?_⟩
  obtain ⟨p, hp⟩ := hball x (mem_iUnion.2 ⟨s, hx⟩)
  exact ⟨p, U p, hchart p, fun z hz => interior_subset (hp hz).1, fun t z hzt hz =>
    by_contra fun hpt => mem_iInter₂.1 (hp hz).2 t hpt hzt⟩

/-- **The induction on a small rounding.**  Near each pure point of the edge the points of its
faces on the same side of the zeros are good. -/
theorem IsInsertable.exists_goodRadius (hi : IsInsertable P φ ε N κ L c₀ e g)
    (hG : ∀ C, SameRegion L.sheets c₀ C → IsCubeExtension N g C (G C))
    (hQ : L.SpreadsOverFaces c₀ G Q) :
    ∃ ρ > 0, ∃ ν > 0, ν ≤ 1 ∧ ∀ κ' ∈ Ioc 0 ν, ∀ y ∈ frontier (roundedPart N κ' L.sheets c₀),
      ∀ (s : L.squares) us, IsNearFace N L c₀ κ' y s us →
        IsPureAt N κ' L y (decide (L.neg s = us)) →
        ∀ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ ρ →
          G ((s : Square).cubeOn us) z ≠ 1 →
          (7 / 8 < (g y).re → 0 < (g y).im * (G ((s : Square).cubeOn us) z).im) →
            z ∈ Q s us := by
  have hac := hi.regular.acute
  have hN := hi.pos
  have hp := hi.placed
  obtain ⟨ρL, hρL, hchart⟩ := exists_chartRadius hN hac hp hG hQ
  obtain ⟨ρ₁, hρ₁, hρ₁4, hmod₁⟩ :=
    hp.exists_faceModulus hN hac hG (ε := 1 / 32) (by norm_num)
  set ρ := min (ρL / 3) ρ₁ with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) hρ₁
  have hρle₁ : ρ ≤ ρ₁ := min_le_right _ _
  have hρleL : 3 * ρ ≤ ρL := by linarith [min_le_left (ρL / 3) ρ₁]
  obtain ⟨μ, hμ, hsides⟩ := hp.exists_faceSides hN hac hG (ρ := ρ / 4) (by positivity)
  set ε₂ := min (1 / 32) (μ / 4)
  obtain ⟨ρ₂, hρ₂, -, hmod₂⟩ :=
    hp.exists_faceModulus hN hac hG (ε := ε₂) (lt_min (by norm_num) (by positivity))
  obtain ⟨ν₀, hν₀, hsmall⟩ := hp.small
  set ν := min ν₀ (min (ρ / 4) ρ₂)
  have hν : 0 < ν := lt_min hν₀ (lt_min (by positivity) hρ₂)
  have hνle : ν ≤ ν₀ ∧ ν ≤ ρ / 4 ∧ ν ≤ ρ₂ := ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ, hρ, ν, hν, by linarith [hνle.2.1], fun κ' hκ' => ?_⟩
  obtain ⟨hκ₀, hκν⟩ := hκ'
  have hκρ : κ' ≤ ρ / 4 := hκν.trans hνle.2.1
  have hκ4 : κ' < 1 / 4 := by linarith
  have hκ₁ : κ' ≤ 1 := by linarith
  obtain ⟨e', Φ, hmodel, hpath, hΦ0, -, hgΦ⟩ := hsmall κ' ⟨hκ₀, hκν.trans hνle.1⟩
  have hsheet : P.IsSheet (Φ 1) := hpath.isSheet 1 ⟨zero_le_one, le_rfl⟩
  have hreach : P.HasReachingRim (Φ 1) := hpath.hasReachingRim_one.1 (hΦ0 ▸ hi.reachingRim)
  have hR : ∀ y ∈ roundedPart N κ' L.sheets c₀, y ∈ openRegion N L.sheets c₀ :=
    fun y hy => roundedPart_subset_openRegion hac hκ₀ hκ₁ hy
  have hF : ∀ y ∈ frontier (roundedPart N κ' L.sheets c₀), y ∈ roundedPart N κ' L.sheets c₀ :=
    fun y hy => (isClosed_roundedPart hac hκ₀ hκ₁).frontier_subset hy
  have hre : ∀ a b : ℂ, ∀ d, ‖a - b‖ < d → |a.re - b.re| < d ∧ |a.im - b.im| < d :=
    fun a b d h => ⟨(Complex.abs_re_le_norm (a - b)).trans_lt h,
      (Complex.abs_im_le_norm (a - b)).trans_lt h⟩
  -- a face point at distance at most the overlap
  have hE : ∀ y ∈ roundedPart N κ' L.sheets c₀, ∀ (s : L.squares) us,
      IsNearFace N L c₀ κ' y s us →
      (g y = 1 → (∃ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ ρ / 2 ∧
        G ((s : Square).cubeOn us) z = 1)) ∧
      (g y ≠ 1 → ∃ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ ρ / 2 ∧
        G ((s : Square).cubeOn us) z ≠ 1 ∧
        (7 / 8 < (g y).re → 0 < (g y).im * (G ((s : Square).cubeOn us) z).im)) := by
    intro y hy s us hs
    obtain ⟨z₀, hz₀, hd₀⟩ := hs.2.2
    have hz₀' : ‖z₀ - latticeCoords N y‖ ≤ ρ / 2 := by linarith
    have hdist := hmod₂ y (hR y hy) s us (hs.mono (hκν.trans hνle.2.2)) z₀ hz₀
      (hd₀.trans (hκν.trans hνle.2.2))
    have hε₂ : ε₂ ≤ 1 / 32 ∧ ε₂ ≤ μ / 4 := ⟨min_le_left _ _, min_le_right _ _⟩
    set w := g y
    set w₀ := G ((s : Square).cubeOn us) z₀
    obtain ⟨dre, dim⟩ := hre _ _ _ hdist
    have hnear : ∀ x, ‖x - z₀‖ ≤ ρ / 4 → ‖x - latticeCoords N y‖ ≤ ρ / 2 := fun x hx => by
      linarith [norm_sub_le_norm_sub_add_norm_sub x z₀ (latticeCoords N y)]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨⟨x, hx, hxd, hx1⟩, -⟩ := hsides s us hs.1 z₀ hz₀ (by
        rw [h1] at hdist
        linarith [hε₂.2])
      exact ⟨x, hx, hnear x hxd, hx1⟩
    by_cases hw : 7 / 8 < w.re
    swap
    · refine ⟨z₀, hz₀, hz₀', fun e0 => hw ?_, fun h' => absurd h' hw⟩
      rw [show w₀ = 1 from e0, Complex.one_re] at dre
      linarith [(abs_lt.1 dre).2, hε₂.1]
    have hwn : ‖w‖ = 1 := hp.norm_eq_one y (hR y hy)
    have him : w.im ≠ 0 := fun e0 => h1 <| sub_eq_zero.1 <| norm_eq_zero.1 <|
      le_antisymm ((norm_sub_one_le hwn (by linarith)).trans (by simp [e0])) (norm_nonneg _)
    by_cases hsame : 0 < w.im * w₀.im
    · exact ⟨z₀, hz₀, hz₀', fun e0 => by simp [show w₀ = 1 from e0] at hsame, fun _ => hsame⟩
    have himle : |w.im| ≤ ε₂ := by
      rcases lt_or_gt_of_ne him with hneg | hpos
      · have : 0 ≤ w₀.im := by nlinarith
        rw [abs_of_neg hneg]
        linarith [(abs_lt.1 dim).2]
      · have : w₀.im ≤ 0 := by nlinarith
        rw [abs_of_pos hpos]
        linarith [(abs_lt.1 dim).1]
    obtain ⟨-, hside⟩ := hsides s us hs.1 z₀ hz₀ (by
      have := norm_sub_le_norm_sub_add_norm_sub w₀ w 1
      linarith [norm_sub_one_le hwn (show 0 < w.re by linarith), hε₂.2])
    rcases lt_or_gt_of_ne him with hneg | hpos
    · obtain ⟨x, hx, hxd, hxs⟩ := hside (-1) (.inr rfl)
      exact ⟨x, hx, hnear x hxd, fun e0 => by simp [e0] at hxs, fun _ => by nlinarith⟩
    · obtain ⟨x, hx, hxd, hxs⟩ := hside 1 (.inl rfl)
      exact ⟨x, hx, hnear x hxd, fun e0 => by simp [e0] at hxs, fun _ => by nlinarith⟩
  -- the coordinates of the points of the edge
  have hcoord : ∀ x ∈ P.edge, ∃ y, Canon.toSphereThree y = e' x ∧
      y ∈ frontier (roundedPart N κ' L.sheets c₀) ∧ g y = Φ 1 x := by
    intro x hx
    have hxf : e' x ∈ frontier (roundedSide N κ' L.sheets c₀) := hmodel.edge ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy⟩ : e' x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact fun h => northPole_notMem_frontier_roundedSide hN hac hκ₀ hκ₁
        (Finset.finite_toSet L.squares) (h ▸ hxf)
    exact ⟨y, hy, (toSphereThree_mem_frontier_roundedSide_iff hac hκ₀ hκ₁).1 (hy ▸ hxf),
      hgΦ x (le_of_eq (Eq.symm hx)) y hy⟩
  have huniq : ∀ {x y y'}, Canon.toSphereThree y = e' x → Canon.toSphereThree y' = e' x → y' = y :=
    fun h h' => Canon.isOpenEmbedding_toSphereThree.injective (h'.trans h.symm)
  have hlift : ∀ {x y}, Canon.toSphereThree y = e' x → ∀ {R : Space → Prop},
      (∀ᶠ y' in 𝓝 y, R y') → ∀ᶠ x' in 𝓝 x, ∀ y', Canon.toSphereThree y' = e' x' → R y' := by
    intro x y hy R hR'
    rw [Canon.isOpenEmbedding_toSphereThree.isEmbedding.nhds_eq_comap, eventually_comap, hy] at hR'
    exact (e'.continuous.tendsto x).eventually hR'
  intro y₀ hy₀ s₀ us₀ hs₀ hpure₀
  set a := L.sideFactor s₀ us₀
  have ha : a = 1 ∨ a = -1 := L.sideFactor_eq_or _ _
  set V := {x ∈ P.edge | 0 ≤ a * P.sign x}
  let O : Set SphereThree := {x | ∀ y, Canon.toSphereThree y = e' x → ∀ (s : L.squares) us,
    IsNearFace N L c₀ κ' y s us → L.sideFactor s us = a → ∀ z ∈ (s : Square).carrier,
      ‖z - latticeCoords N y‖ ≤ ρ → (g y = 1 ∨ (G ((s : Square).cubeOn us) z ≠ 1 ∧
        (7 / 8 < (g y).re → 0 < (g y).im * (G ((s : Square).cubeOn us) z).im))) → z ∈ Q s us}
  -- some near face has the sign of the part
  have hnonempty : ∀ x ∈ P.edge, 0 ≤ a * P.sign x → ∀ y, Canon.toSphereThree y = e' x →
      y ∈ roundedPart N κ' L.sheets c₀ →
        ∃ s us, IsNearFace N L c₀ κ' y s us ∧ L.sideFactor s us = a := by
    intro x hx hsign y hy hyR
    rcases ha with e1 | e1 <;> rw [e1] at hsign ⊢
    · obtain ⟨s, us, h₁, h₂⟩ := exists_isNearFace_of_not_isPureAt hκ₀ hyR (b := true)
        fun hb => by linarith [hmodel.sign_neg x hx y hy hb]
      exact ⟨s, us, h₁, by simpa using h₂⟩
    · obtain ⟨s, us, h₁, h₂⟩ := exists_isNearFace_of_not_isPureAt hκ₀ hyR (b := false)
        fun hb => by linarith [hmodel.sign_pos x hx y hy hb]
      exact ⟨s, us, h₁, by simpa using h₂⟩
  -- nearby points with nearby coordinates
  have hclose : ∀ y ∈ roundedPart N κ' L.sheets c₀, ∀ᶠ y' in 𝓝 y,
      (y' ∈ roundedPart N κ' L.sheets c₀ → ∀ s us, IsNearFace N L c₀ κ' y' s us →
        IsNearFace N L c₀ κ' y s us) ∧ ‖latticeCoords N y' - latticeCoords N y‖ < ρ / 2 := by
    intro y hy
    obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
    refine (eventually_isNearFace hac hκ₀ hκ₁ hy hκ4).and ?_
    have := (T.continuous.tendsto y).eventually (Metric.ball_mem_nhds _ (half_pos hρ))
    filter_upwards [this] with y' hy'
    rw [hT, dist_eq_norm] at hy'
    exact hy'
  -- the chart at a near face
  have hchartAt : ∀ y, ∀ (s : L.squares) us, IsNearFace N L c₀ κ' y s us → ∃ p U,
      IsFaceChart L c₀ G Q p U ∧ p ∈ (s : Square).carrier ∧
      (∀ (t : L.squares) ut, IsNearFace N L c₀ κ' y t ut → p ∈ (t : Square).carrier) ∧
      ∀ x, ‖x - latticeCoords N y‖ ≤ 2 * ρ → x ∈ U := by
    intro y s us hs
    obtain ⟨x₀, hx₀, hd₀⟩ := hs.2.2
    obtain ⟨p, U, hU, hball, hsep⟩ := hchart s x₀ hx₀
    have hin : ∀ x, ‖x - latticeCoords N y‖ ≤ 2 * ρ → x ∈ Metric.ball x₀ ρL := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub x (latticeCoords N y) x₀
      rw [norm_sub_rev (latticeCoords N y) x₀] at this
      linarith
    refine ⟨p, U, hU, hsep s x₀ hx₀ (Metric.mem_ball_self hρL), fun t ut ht => ?_,
      fun x hx => hball (hin x hx)⟩
    obtain ⟨x, hx, hd⟩ := ht.2.2
    exact hsep t x hx (hin x (by linarith))
  -- the value at a face point is that at the point of the edge
  have hval : ∀ y ∈ roundedPart N κ' L.sheets c₀, ∀ (s : L.squares) us,
      IsNearFace N L c₀ κ' y s us → ∀ z ∈ (s : Square).carrier,
        ‖z - latticeCoords N y‖ ≤ ρ → 15 / 16 < (G ((s : Square).cubeOn us) z).re →
          7 / 8 < (g y).re := by
    intro y hy s us hs z hz hd hgt
    obtain ⟨dre, -⟩ := hre _ _ _ (hmod₁ y (hR y hy) s us (hs.mono (by linarith)) z hz (by linarith))
    linarith [(abs_lt.1 dre).2]
  have hV : V ⊆ O := by
    refine hreach.induction hsheet hi.edgeSutures ha (O := O) ?_ ?_ ?_
    · -- near the sutures both signs are near
      intro x hx
      obtain ⟨y, hy, hyF, -⟩ := hcoord x hx.1
      have hyR := hF y hyF
      refine eventually_nhdsWithin_iff.2 ((hlift hy (hclose y hyR)).mono
        fun x' hx' hx'V y' hy' t ut ht htf z hz hd _ => ?_)
      obtain ⟨y'', hy'', hy''F, -⟩ := hcoord x' hx'V.1
      obtain rfl := huniq hy'' hy'
      obtain ⟨hsub, hdist⟩ := hx' _ hy''
      have htA := hsub (hF _ hy''F) t ut ht
      obtain ⟨s, us, hs, hsf⟩ : ∃ (s : L.squares) (us : Bool),
          IsNearFace N L c₀ κ' y s us ∧ L.sideFactor s us = -a := by
        rcases ha with e1 | e1
        · obtain ⟨s, us, h₁, h₂⟩ := exists_isNearFace_of_not_isPureAt hκ₀ hyR (b := false)
            fun hb => by linarith [hmodel.sign_pos x hx.1 y hy hb, (hx.2 : P.sign x = 0)]
          exact ⟨s, us, h₁, by rw [e1]; simpa using h₂⟩
        · obtain ⟨s, us, h₁, h₂⟩ := exists_isNearFace_of_not_isPureAt hκ₀ hyR (b := true)
            fun hb => by linarith [hmodel.sign_neg x hx.1 y hy hb, (hx.2 : P.sign x = 0)]
          exact ⟨s, us, h₁, by rw [e1]; simpa using h₂⟩
      obtain ⟨p, U, hU, hpt, hpall, hUball⟩ := hchartAt y t ut htA
      refine hU.mixed t s ut us htA.1 hs.1 (htA.inSector hac hs hκ4) hpt (hpall s us hs) ?_
        ⟨hUball z ?_, hz⟩
      · rw [htf, hsf]
        rcases ha with e1 | e1 <;> rw [e1] <;> norm_num
      · linarith [norm_sub_le_norm_sub_add_norm_sub z (latticeCoords N y') (latticeCoords N y)]
    · -- off the rim it is locally constant
      intro x hx hxs hxr
      obtain ⟨y, hy, hyF, hgy⟩ := hcoord x hx
      have hyR := hF y hyF
      have hw : Φ 1 x ≠ 1 := fun e1 => hxr ⟨hx, e1⟩
      have hΦc : ContinuousAt (Φ 1) x := hsheet.contMDiff.continuous.continuousAt
      have hsignW : ∀ᶠ x' in 𝓝 x, Φ 1 x' ≠ 1 ∧
          ((Φ 1 x).im ≠ 0 → 0 < (Φ 1 x).im * (Φ 1 x').im) := by
        refine (hΦc.eventually_ne hw).and ?_
        by_cases him : (Φ 1 x).im = 0
        · exact Eventually.of_forall fun _ h' => absurd him h'
        · exact ((continuousAt_const.mul
            (Complex.continuous_im.continuousAt.comp hΦc)).eventually
              (lt_mem_nhds (mul_self_pos.2 him))).mono fun _ h' _ => h'
      refine eventually_nhdsWithin_iff.2 (((hlift hy (hclose y hyR)).and hsignW).mono
        fun x' hx' hx'V => ?_)
      obtain ⟨y', hy', hy'F, hgy'⟩ := hcoord x' hx'V.1
      have hy'R := hF y' hy'F
      obtain ⟨hsub, hdist⟩ := hx'.1 y' hy'
      obtain ⟨hw', hwsign⟩ := hx'.2
      -- agreeing points of two near faces
      have hcompare : ∀ (s t : L.squares) us ut, IsNearFace N L c₀ κ' y s us →
          IsNearFace N L c₀ κ' y' t ut → L.sideFactor s us = a → L.sideFactor t ut = a →
          ∀ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ ρ →
            G ((s : Square).cubeOn us) z ≠ 1 →
            (7 / 8 < (g y).re → 0 < (g y).im * (G ((s : Square).cubeOn us) z).im) →
          ∀ z' ∈ (t : Square).carrier, ‖z' - latticeCoords N y'‖ ≤ ρ →
            G ((t : Square).cubeOn ut) z' ≠ 1 →
            (7 / 8 < (g y').re → 0 < (g y').im * (G ((t : Square).cubeOn ut) z').im) →
              (z ∈ Q s us ↔ z' ∈ Q t ut) := by
        intro s t us ut hs ht hsf htf z hz hd hz1 hzA z' hz' hd' hz'1 hz'A
        have htA := hsub hy'R t ut ht
        obtain ⟨p, U, hU, hps, hpall, hUball⟩ := hchartAt y s us hs
        refine hU.same s t us ut hs.1 ht.1 (hs.inSector hac htA hκ4) hps (hpall t ut htA)
          (hsf.trans htf.symm) z ⟨hUball z (by linarith), hz⟩ z' ⟨hUball z' ?_, hz'⟩ hz1 hz'1
          fun hgt hgt' => ?_
        · linarith [norm_sub_le_norm_sub_add_norm_sub z' (latticeCoords N y') (latticeCoords N y)]
        have h₁ := hzA (hval y hyR s us hs z hz hd hgt)
        have h₂ := hz'A (hval y' hy'R t ut ht z' hz' hd' hgt')
        rw [hgy] at h₁
        rw [hgy'] at h₂
        have h₃ := hwsign fun e0 => by simp [e0] at h₁
        by_contra hle
        push Not at hle
        have := mul_pos h₁ h₂
        nlinarith
      constructor
      · intro hO y₁ hy₁ s us hs hsf z hz hd hz1
        obtain rfl := huniq hy hy₁
        obtain ⟨hz1, hzA⟩ := hz1.resolve_left fun e1 => hw (hgy ▸ e1)
        obtain ⟨t, ut, ht, htf⟩ := hnonempty x' hx'V.1 hx'V.2 y' hy' hy'R
        obtain ⟨z', hz', hd', hz'1, hz'A⟩ :=
          (hE y' hy'R t ut ht).2 fun e1 => hw' (hgy' ▸ e1)
        exact (hcompare s t us ut hs ht hsf htf z hz hd hz1 hzA z' hz' (by linarith) hz'1 hz'A).2
          (hO y' hy' t ut ht htf z' hz' (by linarith) (.inr ⟨hz'1, hz'A⟩))
      · intro hO y₁ hy₁ t ut ht htf z' hz' hd' hz'1
        obtain rfl := huniq hy' hy₁
        obtain ⟨hz'1, hz'A⟩ := hz'1.resolve_left fun e1 => hw' (hgy' ▸ e1)
        obtain ⟨s, us, hs, hsf⟩ := hnonempty x hx hxs y hy hyR
        obtain ⟨z, hz, hd, hz1, hzA⟩ := (hE y hyR s us hs).2 fun e1 => hw (hgy ▸ e1)
        exact (hcompare s t us ut hs ht hsf htf z hz (by linarith) hz1 hzA z' hz' hd' hz'1 hz'A).1
          (hO y hy s us hs hsf z hz (by linarith) (.inr ⟨hz1, hzA⟩))
    · -- across the rim from the side of the push
      intro x hx hxs hfreq
      obtain ⟨y, hy, hyF, hgy⟩ := hcoord x hx.1
      have hyR := hF y hyF
      have hgy1 : g y = 1 := hgy.trans hx.2
      have hΦc : ContinuousAt (Φ 1) x := hsheet.contMDiff.continuous.continuousAt
      have hevV : ∀ᶠ x' in 𝓝 x, 0 < a * P.sign x' ∧ 7 / 8 < (Φ 1 x').re :=
        ((continuousAt_const.mul P.continuous_sign.continuousAt).eventually (lt_mem_nhds hxs)).and
          ((Complex.continuous_re.continuousAt.comp hΦc).eventually
            (lt_mem_nhds (by rw [Function.comp_apply, hx.2]; norm_num)))
      obtain ⟨x', ⟨⟨hx'side, hx'O⟩, hnear', hsign', hre'⟩⟩ :
          ∃ x', ((x' ∈ {q ∈ P.edge | a * (Φ 1 q).im < 0} ∧ x' ∈ O) ∧
            (∀ y', Canon.toSphereThree y' = e' x' → _) ∧ 0 < a * P.sign x' ∧
              7 / 8 < (Φ 1 x').re) := by
        refine Exists.imp ?_ ((frequently_nhdsWithin_iff.1 hfreq).and_eventually
          ((hlift hy (hclose y hyR)).and hevV)).exists
        exact fun q hq => ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, hq.2.2.1, hq.2.2.2⟩
      obtain ⟨y', hy', hy'F, hgy'⟩ := hcoord x' hx'side.1
      have hy'R := hF y' hy'F
      obtain ⟨hsub, hdist⟩ := hnear' y' hy'
      obtain ⟨t, ut, ht, htf⟩ := hnonempty x' hx'side.1 hsign'.le y' hy' hy'R
      have hlt : a * (Φ 1 x').im < 0 := hx'side.2
      have hw' : g y' ≠ 1 := fun e1 => by
        rw [← hgy', e1, Complex.one_im, mul_zero] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨z', hz', hd', hz'1, hz'A⟩ := (hE y' hy'R t ut ht).2 hw'
      have hz'Q := hx'O y' hy' t ut ht htf z' hz' (by linarith) (.inr ⟨hz'1, hz'A⟩)
      have hminus : L.sideFactor t ut * (G ((t : Square).cubeOn ut) z').im < 0 := by
        have h₁ := hz'A (hgy' ▸ hre')
        rw [hgy'] at h₁
        rw [htf]
        rcases ha with e1 | e1 <;> rw [e1] at hlt ⊢ <;> nlinarith [hlt]
      have htA := hsub hy'R t ut ht
      obtain ⟨z₀, hz₀, hd₀, hz₀1⟩ := (hE y hyR t ut htA).1 hgy1
      obtain ⟨p, U, hU, hpt, hpall, hUball⟩ := hchartAt y t ut htA
      refine eventually_nhdsWithin_iff.2 ((hlift hy (hclose y hyR)).mono
        fun x'' hx'' hx''V y'' hy'' s us hs hsf z hz hd _ => ?_)
      obtain ⟨y₂, hy₂, hy₂F, -⟩ := hcoord x'' hx''V.1
      obtain rfl := huniq hy₂ hy''
      obtain ⟨hsub'', hdist''⟩ := hx'' _ hy₂
      have hsA := hsub'' (hF _ hy₂F) s us hs
      refine hU.cross t s ut us htA.1 hsA.1 (htA.inSector hac hsA hκ4) hpt (hpall s us hsA)
        (htf.trans hsf.symm) z₀ ⟨hUball z₀ (by linarith), hz₀⟩ hz₀1 z' ⟨hUball z' ?_, hz'⟩
        hminus hz'Q ⟨hUball z ?_, hz⟩
      · linarith [norm_sub_le_norm_sub_add_norm_sub z' (latticeCoords N y') (latticeCoords N y)]
      · linarith [norm_sub_le_norm_sub_add_norm_sub z (latticeCoords N y'') (latticeCoords N y)]
  -- at the point of the edge
  intro z hz hd hz1 hzA
  obtain ⟨x₀, hx₀, hx₀y⟩ : Canon.toSphereThree y₀ ∈ e' '' P.edge := by
    rw [hmodel.edge]
    exact (toSphereThree_mem_frontier_roundedSide_iff hac hκ₀ hκ₁).2 hy₀
  refine hV ⟨hx₀, ?_⟩ y₀ hx₀y.symm s₀ us₀ hs₀ rfl z hz hd (.inr ⟨hz1, hzA⟩)
  simp only [a, Layout.sideFactor]
  split_ifs with hneg
  · have := hmodel.sign_neg x₀ hx₀ y₀ hx₀y.symm (by simpa [hneg] using hpure₀)
    linarith
  · have := hmodel.sign_pos x₀ hx₀ y₀ hx₀y.symm (by simpa [hneg] using hpure₀)
    linarith

end FloerLinks.Lattice

end
