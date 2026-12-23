/-
A finger chart of a small arc of the knot of an arc placed diagram, after straightening.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedStraight
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedExists.Node
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ArcNormalChart

/-!
# Finger charts exist

An arc of the knot of an arc placed diagram below the surface, homotopic in its side off the rest
of the knot to a short segment in a disc of the surface, has a finger chart for a moved knot for
which the diagram is arc placed at the same side: the knot is straightened at the surface, and a
normal chart of the arc over the squeezed disc is taken off the rest of the knot in the side.

## Main results

* `FloerAnalysis.BP.exists_fingerChart`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open Canon MOV

variable {M : ClosedOrientedManifold 3}

/-- The affine map which takes the segment from `-1` to `1` of the first axis to that from `-1`
to `0`. -/
private def halfShift (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (((v 0 - 1) / 2 : ℝ) : ℂ) + ((v 1 / 2 : ℝ) : ℂ) * Complex.I

/-- The map is given by its two coordinates. -/
private theorem halfShift_eq (v : EuclideanSpace ℝ (Fin 2)) :
    halfShift v = ⟨(v 0 - 1) / 2, v 1 / 2⟩ :=
  Complex.ext (by simp [halfShift]) (by simp [halfShift])

/-- The map is smooth. -/
private theorem contDiff_halfShift : ContDiff ℝ ∞ halfShift := by
  refine (Complex.ofRealCLM.contDiff.comp ?_).add
    ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)
  · exact ((contDiff_piLp_apply 2).sub contDiff_const).div_const 2
  · exact (contDiff_piLp_apply 2).div_const 2

/-- The map is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_halfShift :
    IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ halfShift := fun v => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => contDiff_halfShift.contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hd : HasFDerivAt halfShift ((1 / 2 : ℝ) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) v := by
    set A := (1 / 2 : ℝ) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    refine (A.hasFDerivAt.sub_const ((1 / 2 : ℝ) : ℂ)).congr_of_eventuallyEq
      (.of_forall fun w => ?_)
    simp [A, halfShift]
    ring_nf
  rw [hd.fderiv]
  set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (1 / 2 : ℝ) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
  show Bijective A
  have hi : Injective A := fun a b hab => by
    have h0 := congrArg Complex.re hab
    have h1 := congrArg Complex.im hab
    ext i
    fin_cases i <;> simp [A] at h0 h1 ⊢ <;> linarith
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by rw [finrank_euclideanSpace_fin, Complex.finrank_real_complex])).1 hi⟩

/-- The squeezed disc: the plane mapped into a disc of the surface, and carried by a
diffeomorphism to another, as the disc about the segment from `-1` to `0`. -/
private theorem exists_squeezedDisc {S X : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {χ : ℂ → S} {O : Set ℂ}
    (hχ : IsDisc χ O) (hO : closedBall 0 5 ⊆ O) :
    ∃ (σ : EuclideanSpace ℝ (Fin 2) → X) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧
      ∀ v, |v 0| < 1 + ε → |v 1| < ε → σ v = Φ (χ ⟨(v 0 - 1) / 2, v 1 / 2⟩) := by
  obtain ⟨κ, ε, hε, hκ, hκi, hκV, hκid⟩ :=
    exists_shadowSquash (hχ.isOpen.preimage contDiff_halfShift.continuous) fun x hx => by
      refine hO ?_
      rw [mem_closedBall_zero_iff, halfShift_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have : |(x - 1) / 2| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, abs_zero,
        add_zero]
      linarith
  refine ⟨Φ ∘ χ ∘ halfShift ∘ κ, ε, hε, fun v => ?_, ?_, fun v h0 h1 => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (hg := Φ.isLocalDiffeomorph _) (hf :=
      IsLocalDiffeomorphAt.comp (hg := hχ.isLocalDiffeomorphAt (hκV (mem_range_self v))) (hf :=
        IsLocalDiffeomorphAt.comp (hg := isLocalDiffeomorph_halfShift (κ v)) (hf := hκ v)))
  · intro v w h
    have h' := hχ.injOn (hκV (mem_range_self v)) (hκV (mem_range_self w)) (Φ.injective h)
    refine hκi ?_
    rw [halfShift_eq, halfShift_eq] at h'
    obtain ⟨h0, h1⟩ := Complex.ext_iff.1 h'
    ext i
    fin_cases i <;> simp at h0 h1 ⊢ <;> linarith
  · simp only [comp_apply, hκid v h0 h1, halfShift_eq]

/-- A normal chart of the lower side of a node reads it as the open lower half space. -/
private theorem mem_lowSide_iff {N : SplittingNode M}
    {σ : EuclideanSpace ℝ (Fin 2) → N.middle.surface.carrier} {η : ℝ} {a : Set M.carrier}
    {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (h : IsNormalChart N.middle.collar (closure N.middle.lowSide) σ η a ψ)
    (hU : IsOpen N.middle.lowSide) (q : EuclideanSpace ℝ (Fin 3)) :
    ψ q ∈ N.middle.lowSide ↔ q 2 < 0 := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have hle := (h.mem_iff q).1 (subset_closure hq)
    refine lt_of_le_of_ne hle fun h0 => ?_
    have hcont : Continuous fun τ : ℝ => ψ (spacePoint (q 0) (q 1) τ) :=
      h.contMDiff.continuous.comp
        (continuous_spacePoint continuous_const continuous_const continuous_id)
    have hz : ψ (spacePoint (q 0) (q 1) 0) ∈ N.middle.lowSide := by
      rwa [← h0, spacePoint_eta]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hU.preimage hcont).mem_nhds (x := (0 : ℝ)) hz)
    have hδ2 := (h.mem_iff _).1 (subset_closure
      (hball (show δ / 2 ∈ ball (0 : ℝ) δ by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)))
    rw [spacePoint_two] at hδ2
    linarith
  · have hin := h.mem_interior hq
    rcases closure_eq_self_union_frontier N.middle.lowSide ▸ interior_subset hin with hm | hm
    · exact hm
    · exact absurd hin (disjoint_right.1 disjoint_interior_frontier
        ((Bridge.isSideBicollar_closure_lowSide N.middle).frontier_eq ▸ by
          rw [N.middle.closure_lowSide.1] at hm
          obtain ⟨⟨y, s⟩, ⟨-, rfl : s = 0⟩, hy⟩ := hm
          exact ⟨y, hy⟩))

/-- **Finger charts.**  An arc below the surface which is homotopic, in the side off the rest of
the knot, to the segment from `-1` to `0` of a disc has a finger chart for a moved knot for which
the diagram is arc placed at the same side. -/
theorem exists_fingerChart [ConnectedSpace M.carrier] {D : PointedDiagram} {z : Set D.Surface}
    {U : Set M.carrier} {e : D.Surface → M.carrier} {L : Knot.Link (𝓡 3) M.carrier 1}
    (h : IsArcPlaced D z (L.toCircle 0) U e) (hz : z.Finite) {χ : ℂ → D.Surface} {O : Set ℂ}
    (hχ : IsDisc χ O) (hO : closedBall 0 5 ⊆ O) {t t' : ℝ} (hlt : t < t')
    (ht : L.toCircle 0 (Circle.exp t) = e (χ (-1))) (ht' : L.toCircle 0 (Circle.exp t') = e (χ 0))
    (hin : ∀ s ∈ Ioo t t', L.toCircle 0 (Circle.exp s) ∈ U)
    (hG : IsAvoidingHomotopic (closure U) (range (L.toCircle 0)) (fun s => e (χ (-1 + s)))
      fun s => L.toCircle 0 (Circle.exp ((1 - s) * t + s * t'))) :
    ∃ (L' : Knot.Link (𝓡 3) M.carrier 1) (r : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M.carrier),
      IsArcPlaced D z (L'.toCircle 0) U e ∧ IsFingerChart (L'.toCircle 0) U e χ t t' r ψ ∧
      ∀ (D' : PointedDiagram) (z' : Set D'.Surface) (U' : Set M.carrier)
        (e' : D'.Surface → M.carrier), IsArcPlaced D' z' (L'.toCircle 0) U' e' →
          ∃ U'' e'', IsArcPlaced D' z' (L.toCircle 0) U'' e'' := by
  obtain ⟨N, Φ, T, L', rfl, hm, hL', hL'0, hrange, hTe, hpl, hst, hback⟩ := h.exists_straightened hz
  set m := N.middle with hmdef
  have hcl := Bridge.isSideBicollar_closure_lowSide m
  have hU : IsOpen m.lowSide := isOpen_of_isSide h.isSide
  obtain ⟨Φs, hΦs⟩ := exists_diffeomorph_middle m
    (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) h.contMDiff h.isEmbedding.injective
      h.injective_mfderiv) h.range_eq
  obtain ⟨σ, ε, hε, hσ, hσi, hσbox⟩ := exists_squeezedDisc Φs hχ hO
  have hT : ∀ s, T (L 0 s) = L' 0 s := fun s => (hm.eq_on s).trans (hL'0 s).symm
  -- the shadow
  have hσseg : ∀ x ∈ Icc (-1 : ℝ) 1,
      m.collar (σ !₂[x, 0], 0) = e (χ ((x - 1) / 2 : ℝ)) := fun x hx => by
    rw [hσbox !₂[x, 0] (by simp; linarith [abs_le.2 ⟨hx.1, hx.2⟩]) (by simpa using hε), hΦs]
    congr 2
    exact Complex.ext (by simp) (by simp)
  have hm1 : m.collar (σ !₂[-1, 0], 0) = e (χ (-1)) := by
    rw [hσseg (-1) (left_mem_Icc.2 (by norm_num))]; norm_num
  have hp1 : m.collar (σ !₂[1, 0], 0) = e (χ 0) := by
    rw [hσseg 1 (right_mem_Icc.2 (by norm_num))]; norm_num
  have hLt : L' 0 t = e (χ (-1)) := by
    rw [← hT, ← Knot.Link.toCircle_exp, ht, hTe]
  have hLt' : L' 0 t' = e (χ 0) := by
    rw [← hT, ← Knot.Link.toCircle_exp, ht', hTe]
  have hins : ∀ s ∈ Ioo t t', L' 0 s ∈ m.lowSide := fun s hs => by
    rw [← hT, ← Knot.Link.toCircle_exp]
    exact not_not.1 fun hn => (hm.mem_snd _).1 hn (hin s hs)
  have hfr : ∀ x : D.Surface, e x ∉ m.lowSide := fun x hx =>
    disjoint_left.1 disjoint_interior_frontier (hU.interior_eq.symm ▸ hx)
      (h.range_eq.le (mem_range_self x))
  have hπ := Real.two_pi_pos
  have hne : L' 0 t ≠ L' 0 t' := fun he => by
    rw [hLt, hLt'] at he
    have h2 := hχ.injOn (hO (by simp)) (hO (by simp))
      (h.isEmbedding.injective he)
    norm_num at h2
  have hper : t' < t + 2 * Real.pi := by
    by_contra! hge
    rcases hge.lt_or_eq with hlt' | heq
    · have := hins (t + 2 * Real.pi) ⟨by linarith, hlt'⟩
      rw [L'.periodic 0 t, hLt] at this
      exact hfr _ this
    · exact hne (heq ▸ (L'.periodic 0 t).symm)
  have hinjK : ∀ {a b : ℝ}, L' 0 a = L' 0 b → |a - b| < 2 * Real.pi → a = b :=
    fun {a b} he hab => by
      obtain ⟨-, j, hj⟩ := L'.injective he
      rw [hj, abs_mul, abs_of_pos hπ, mul_lt_iff_lt_one_left hπ, ← Int.cast_abs] at hab
      have : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hab)
      rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at hj
      exact hj
  -- just beyond its two ends the knot is outside the side
  have hexp : ∀ {θ : ℝ} {s : ℝ}, L'.toCircle 0 (Circle.exp θ) = L' 0 s →
      ∀ u, L'.toCircle 0 (Circle.exp (θ + u)) = L' 0 (s + u) := fun {θ s} he u => by
    rw [Knot.Link.toCircle_exp] at he ⊢
    obtain ⟨-, j, hj⟩ := L'.injective he
    rw [show θ + u = s + u + j • (2 * Real.pi) by
      rw [zsmul_eq_mul]; linarith]
    exact (L'.periodic 0).zsmul j _
  have hout : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      L' 0 (t - u) ∉ closure m.lowSide ∧ L' 0 (t' + u) ∉ closure m.lowSide := by
    have hside : ∀ {p : D.Surface} {s : ℝ}, L' 0 s = e p →
        (∀ᶠ u in 𝓝[>] (0 : ℝ), L' 0 (s + u) ∈ m.lowSide →
          L' 0 (s - u) ∉ closure m.lowSide) ∧
        ∀ᶠ u in 𝓝[>] (0 : ℝ), L' 0 (s - u) ∈ m.lowSide →
          L' 0 (s + u) ∉ closure m.lowSide := fun {p s} hs => by
      rcases hpl.mark_of_mem_range (x := p)
        ⟨Circle.exp s, (Knot.Link.toCircle_exp L' 0 s).trans hs⟩ with ⟨i, rfl⟩ | hp
      · obtain ⟨θ, hθ, hev⟩ := hpl.crossesOut i
        have he := hexp (hθ.trans hs.symm)
        constructor <;> filter_upwards [hev] with u hu
        · rw [he, sub_eq_add_neg, he, ← sub_eq_add_neg] at hu
          exact fun hmem => absurd (subset_closure hmem) hu.1
        · rw [he, sub_eq_add_neg, he, ← sub_eq_add_neg] at hu
          exact fun _ => hu.1
      · obtain ⟨θ, hθ, hev⟩ := hpl.crossesIn p hp
        have he := hexp (hθ.trans hs.symm)
        constructor <;> filter_upwards [hev] with u hu
        · rw [he, sub_eq_add_neg, he, ← sub_eq_add_neg] at hu
          exact fun _ => hu.2
        · rw [he, sub_eq_add_neg, he, ← sub_eq_add_neg] at hu
          exact fun hmem => absurd (subset_closure hmem) hu.2
    filter_upwards [(hside hLt).1, (hside hLt').2,
      Ioo_mem_nhdsGT (show (0 : ℝ) < t' - t by linarith)] with u h1 h2 hu
    exact ⟨h1 (hins _ ⟨by linarith [hu.1], by linarith [hu.2]⟩),
      h2 (hins _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)⟩
  obtain ⟨δ, hδ, hball⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.1 hout)
  replace hδ : (0 : ℝ) < δ := hδ
  -- the rest of the knot in the side
  set W : Set M.carrier :=
    (L' 0 '' Icc (t' + δ) (t + 2 * Real.pi - δ) ∩ closure m.lowSide)ᶜ with hWdef
  have hW : IsOpen W := ((isCompact_Icc.image (L'.contMDiff 0).continuous).isClosed.inter
    isClosed_closure).isOpen_compl
  have hrest : ∀ x ∈ range (L' 0), x ∈ closure m.lowSide → x ∈ W → x ∈ L' 0 '' Icc t t' := by
    rintro _ ⟨s₀, rfl⟩ hA hxW
    obtain ⟨s, hs, hse⟩ := (L'.periodic 0).exists_mem_Ioc hπ s₀ (t - δ)
    rw [hse] at hA hxW ⊢
    rcases lt_or_ge s t with h1 | h1
    · have := (hball (show t - s ∈ Ioc 0 δ from ⟨by linarith, by linarith [hs.1]⟩)).1
      rw [sub_sub_cancel] at this
      exact absurd hA this
    rcases le_or_gt s t' with h2 | h2
    · exact mem_image_of_mem _ ⟨h1, h2⟩
    rcases le_or_gt s (t' + δ) with h3 | h3
    · have := (hball (show s - t' ∈ Ioc 0 δ from ⟨by linarith, by linarith⟩)).2
      rw [add_sub_cancel] at this
      exact absurd hA this
    exact absurd ⟨mem_image_of_mem _ ⟨h3.le, by linarith [hs.2]⟩, hA⟩ hxW
  have harcW : ∀ s ∈ Icc t t', L' 0 s ∈ W := fun s hs hsW => by
    obtain ⟨⟨s', hs', he⟩, -⟩ := hsW
    have hab : |s' - s| < 2 * Real.pi :=
      abs_lt.2 ⟨by linarith [hs.2, hs'.1], by linarith [hs.1, hs'.2]⟩
    linarith [hinjK he hab, hs.2, hs'.1]
  -- the homotopy
  have hr0 : range (L'.toCircle 0) = range (L' 0) := L'.range_toCircle 0
  obtain ⟨G, hGc, hGe, hGs, hGA, hGoff⟩ :=
    hG.map_homeomorph T (fun x hx => (hm.mem_fst x).2 hx) fun s _ => hTe _
  rw [← hrange, hr0] at hGoff
  have hGt : ∀ τ ∈ Icc (0 : ℝ) 1, G (0, τ) = L' 0 t ∧ G (1, τ) = L' 0 t' := fun τ hτ => by
    rw [hLt, hLt', (hGs τ hτ).1, (hGs τ hτ).2]
    norm_num
  obtain ⟨η, ψ, hψ, hψW⟩ := exists_arcNormalChart_of_homotopy hcl L' hlt.ne
    (abs_lt.2 ⟨by linarith, by linarith⟩) hσ hσi (hLt.trans hm1.symm) (hLt'.trans hp1.symm)
    (fun s hs => interior_maximal subset_closure hU (hins _
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩))
    (hst _ ⟨t, hLt.trans hm1.symm⟩) (hst _ ⟨t', hLt'.trans hp1.symm⟩) hGc
    (fun s hs => ⟨by
      rw [(hGe s hs).1, hσseg _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      rw [show (2 * s - 1 - 1) / 2 = -1 + s by ring]
      push_cast; rfl, by
      rw [(hGe s hs).2, comp_apply, Knot.Link.toCircle_exp, hT]⟩)
    hGt hGA hGoff hW fun p hp => by
      by_cases hpK : G p ∈ range (L' 0)
      · rcases hp.1.1.eq_or_lt with h0 | h0
        · rw [← Prod.eta p, ← h0, (hGt _ hp.2).1]
          exact harcW t ⟨le_rfl, hlt.le⟩
        rcases hp.1.2.eq_or_lt with h1 | h1
        · rw [← Prod.eta p, h1, (hGt _ hp.2).2]
          exact harcW t' ⟨hlt.le, le_rfl⟩
        rcases hp.2.2.eq_or_lt with h2 | h2
        · rw [← Prod.eta p, h2, (hGe _ hp.1).2, comp_apply, Knot.Link.toCircle_exp, hT]
          exact harcW _ ⟨by nlinarith, by nlinarith⟩
        exact absurd hpK (hGoff p.1 ⟨h0, h1⟩ p.2 ⟨hp.2.1, h2⟩)
      · exact fun hw => hpK (image_subset_range _ _ hw.1)
  refine ⟨L', min (min η ε) (1 / 2), ψ, hpl, ?_, hback⟩
  refine
    { contMDiff := hψ.contMDiff
      isOpen_range := hψ.isOpen_range
      exists_leftInverse := hψ.exists_leftInverse
      r_pos := lt_min (lt_min hψ.eta_pos hε) (by norm_num)
      r_le := min_le_right _ _
      mem_iff := mem_lowSide_iff hψ hU
      mem_closure_iff := hψ.mem_iff
      eq_surface := fun x y hx hy => ?_
      arc := fun s hs => ?_
      only_arc := fun q hq hK => ?_ }
  · have hη : min (min η ε) (1 / 2) ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    have hεr : min (min η ε) (1 / 2) ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
    rw [hψ.eq_box _ (by rw [spacePoint_zero]; linarith) (by rw [spacePoint_one]; linarith)
      (by simpa using hψ.eta_pos),
      hσbox _ (by simp [horizontal]; linarith) (by simp [horizontal]; linarith), spacePoint_two,
      hΦs]
    simp [horizontal]
  · rw [Knot.Link.toCircle_exp]
    obtain ⟨q, hq, hqs⟩ := hψ.image_eq.ge (mem_image_of_mem (L' 0) (Icc_subset_uIcc hs))
    exact ⟨q, hqs, (bounds_of_mem_arcProfile hq).2.2.2⟩
  · obtain ⟨s, hs, hse⟩ :=
      hrest _ (hr0 ▸ hK) ((hψ.mem_iff q).2 hq) (hψW (mem_range_self q))
    obtain ⟨p, hp, hps⟩ := hψ.image_eq.ge (mem_image_of_mem (L' 0) (Icc_subset_uIcc hs))
    obtain ⟨g, hg, -⟩ := hψ.exists_leftInverse
    obtain rfl : p = q := by rw [← hg p, hps, hse, hg]
    obtain ⟨b0, b1, b2, -⟩ := bounds_of_mem_arcProfile hp
    exact ⟨b1, b0, b2, s, hs, by rw [Knot.Link.toCircle_exp, hse]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
