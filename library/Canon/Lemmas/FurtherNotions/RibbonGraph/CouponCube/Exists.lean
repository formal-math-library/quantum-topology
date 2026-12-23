/-
The cube round a coupon of a ribbon diagram over a surface.
-/
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Box
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.LegHeights

/-!
# The cube round a coupon exists

Every coupon of a ribbon diagram over a surface lies in the interior of a thin cube that meets the
diagram otherwise only in the first pieces of the legs of the coupon. The cube can be bent so that
these pieces are vertical in it, framed by its first coordinate direction, and leave it at given
points of its bottom and top face.

## Main definitions

* `FurtherNotions.CouponCube.farPart`: what the cube has to avoid.

## Main results

* `FurtherNotions.CouponCube.exists_isCouponCube`: the cube.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.CouponCube

/-- A positive number below finitely many positive numbers. -/
theorem exists_pos_lt {ι : Type*} [Finite ι] {m : ι → ℝ} (h : ∀ p, 0 < m p) {r : ℝ} (hr : 0 < r) :
    ∃ w > 0, w < r ∧ ∀ p, w < m p := by
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := (((eventually_all.2 fun p =>
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h p))).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨w, h3, h2, h1⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The other coupons of a diagram, and its ribbons at the distance `w` or more from their ends at
the coupon `c`. -/
def farPart (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) (w : ℝ) : Set (M × ℝ) :=
  (⋃ c' : {c' // c' ≠ c}, S.plaque c' '' unitSquare) ∪
    ⋃ r, S.strand r '' {s | s ∈ Icc 0 1 ∧ ∀ e top, (r, e) ∈ S.graph.legs c top → w ≤ |s - level e|}

/-- The part that the cube has to avoid is closed. -/
theorem isClosed_farPart [T2Space M] (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) (w : ℝ) :
    IsClosed (farPart S c w) := by
  refine (isClosed_iUnion_of_finite fun c' => ?_).union (isClosed_iUnion_of_finite fun r => ?_)
  · exact ((isCompact_Icc.prod isCompact_Icc).image (S.contMDiff_plaque c').continuous).isClosed
  · refine (IsCompact.image ?_ (S.contMDiff_strand r).continuous).isClosed
    have h : IsClosed {s : ℝ | ∀ e top, (r, e) ∈ S.graph.legs c top → w ≤ |s - level e|} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun top => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    exact isCompact_Icc.inter_right h

/-- The coupon does not meet the part that the cube has to avoid. -/
theorem plaque_notMem_farPart (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons) {w : ℝ}
    (hw : 0 < w) {q : ℝ × ℝ} (hq : q ∈ unitSquare) : S.plaque c q ∉ farPart S c w := by
  rintro (h | h)
  · obtain ⟨⟨c', hc'⟩, q', hq', h⟩ := mem_iUnion.1 h
    exact hc' (S.plaque_injective c' c q' q hq' hq h).1
  · obtain ⟨r, s, ⟨hs, hs'⟩, h⟩ := mem_iUnion.1 h
    obtain ⟨e, top, h1, h2, -⟩ := S.strand_plaque r c s q hs hq h
    have := hs' e top h1
    rw [h2, sub_self, abs_zero] at this
    linarith

/-- **The cube round a coupon**: every coupon of a ribbon diagram over a surface lies in a cube in
which its legs are vertical and leave through given points. -/
theorem exists_isCouponCube [T2Space M] (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons)
    {x : ∀ top, Fin (S.graph.legs c top).length → ℝ} (hx : ∀ top, StrictMono (x top))
    (hx1 : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1) : ∃ ε b' b, IsCouponCube S c x ε b' b := by
  obtain ⟨Ψ, r, hΨ⟩ := exists_squareChart S c
  have hr := hΨ.pos
  -- the legs are graphs over the height in a window, at the distance `τ` from their ends
  obtain ⟨d₀, -, a, u, v, f, τ', hd₀, -, -, ha, ha1, hu, hv, hf, hτ', hu0, hv0, hτ0, hleg', -⟩ :=
    exists_legHeights S c hΨ
  set τ : ∀ top, Fin (S.graph.legs c top).length → ℝ → ℝ := fun top i t =>
    τ' top i (level top + outward top * t) with hτdef
  have hτ : ∀ top i, ContDiff ℝ ∞ (τ top i) := fun top i => (hτ' top i).comp (by fun_prop)
  have hτ0 : ∀ top i, τ top i 0 = 0 := fun top i => by
    simp only [hτdef, mul_zero, add_zero, hτ0]
  obtain ⟨d, hd, hdd₀⟩ := exists_between hd₀
  have hleg : ∀ top i t, |t| ≤ d → 0 < deriv (τ top i) t ∧ _ := fun top i t ht => by
    have h1 : |level top + outward top * t - level top| < d₀ := by
      rw [add_sub_cancel_left, abs_mul]
      cases top <;> simpa [outward] using ht.trans_lt hdd₀
    obtain ⟨h2, h3, h4, h5⟩ := hleg' top i _ h1
    refine And.intro ?_ (And.intro h2 (And.intro h3 h5))
    have h6 : HasDerivAt (fun t => level top + outward top * t) (outward top) t := by
      simpa using ((hasDerivAt_id t).const_mul (outward top)).const_add (level top)
    have h7 := (((hτ' top i).differentiable (by simp) _).hasDerivAt.comp t h6).deriv
    have h8 : τ top i = τ' top i ∘ fun t => level top + outward top * t := rfl
    rw [h8, h7, mul_comm]
    exact h4
  have hmono : ∀ top i, StrictMonoOn (τ top i) (Icc (-d) d) := fun top i =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hτ top i).continuous.continuousOn fun t ht =>
      (hleg top i t (abs_le.2 (show t ∈ Icc (-d) d from interior_subset ht))).1
  have h0d : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have hdd : d ∈ Icc (-d) d := ⟨by linarith, le_rfl⟩
  have hτd : ∀ top i, 0 < τ top i d := fun top i => by
    rw [← hτ0 top i]
    exact hmono top i h0d hdd hd
  -- the rest of the diagram, and a neighbourhood of the coupon that avoids it
  obtain ⟨w, hw, hw2, hwτ⟩ := exists_pos_lt (ι := Σ top, Fin (S.graph.legs c top).length)
    (m := fun p => τ p.1 p.2 d) (fun p => hτd p.1 p.2) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hflat : ∀ q ∈ unitSquare, (0, q) ∈ thickSquare r := by
    rintro q ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, hr⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨r₁, hr₁, hV⟩ := exists_thickSquare_subset
    (V := thickSquare r ∩ Ψ ⁻¹' (farPart S c w)ᶜ)
    ((isOpen_thickSquare r).inter ((isClosed_farPart S c w).isOpen_compl.preimage
      hΨ.contMDiff.continuous))
    (fun q hq => ⟨hflat q hq, by
      show Ψ (0, q) ∉ farPart S c w
      rw [hΨ.square q (hflat q hq)]
      exact plaque_notMem_farPart S c hw hq⟩)
  -- the box in coordinates
  obtain ⟨ρ, hρ, hρ₁, hρw⟩ := exists_window (ι := Σ top, Fin (S.graph.legs c top).length)
    (l := fun _ => 0) (P := fun p t => τ p.1 p.2 t < w) (fun p =>
      (hτ p.1 p.2).continuous.continuousAt.eventually (gt_mem_nhds (by rw [hτ0]; exact hw)))
    (half_pos hr₁)
  obtain ⟨g, δ, hδ, hδρ, hδd, hg, hginj, hgdet, hgh, hgr, hgQ, hgleg⟩ := exists_box ha
    ha1 hx hx1 hd (fun top i => (hu top i).contDiffOn)
    (fun top i => (hv top i).contDiffOn) (fun top i => (hf top i).contDiffOn) hu0 hv0 hρ
  have hδ2 : 0 < 1 + 2 * δ := by linarith
  have hgmem : ∀ z ∈ Icc (0 : ℝ × ℝ × ℝ) 1, g z ∈ thickSquare r₁ := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hgr z hz
    have h4 := abs_le.1 h1
    have h5 : (0 : ℝ) ≤ z.2.2 := hz.1.2.2
    have h6 : z.2.2 ≤ 1 := hz.2.2.2
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hgh z]
    unfold boxHeight
    constructor <;> nlinarith
  have hgm : ∀ z ∈ Icc (0 : ℝ × ℝ × ℝ) 1, g z ∈ thickSquare r := fun z hz => (hV (hgmem z hz)).1
  have hΨd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Ψ p :=
    fun p => hΨ.contMDiff.mdifferentiableAt (by simp)
  have hε : ∀ z v, spaceDeriv (fun z => Ψ (g z)) z v = spaceDeriv Ψ (g z) (fderiv ℝ g z v) :=
    fun z v => spaceDeriv_comp_model (hΨd _) (hg.differentiable (by simp) z) v
  have hεinj : InjOn (fun z => Ψ (g z)) (Icc 0 1) := fun z hz z' hz' h =>
    hginj hz hz' (hΨ.injOn (hgm z hz) (hgm z' hz') h)
  have hout : ∀ p ∈ farPart S c w, p ∉ (fun z => Ψ (g z)) '' Icc 0 1 := by
    rintro p hp ⟨z, hz, rfl⟩
    exact (hV (hgmem z hz)).2 hp
  -- the heights of the legs in the box
  have hheight : ∀ (top : Bool) (t : ℝ), t ∈ Icc 0 δ → ∃ h ∈ Icc (0 : ℝ) 1,
      boxHeight δ h = level top + outward top * t ∧ |boxHeight δ h - level top| ≤ δ ∧
        (t = δ → h = level top) ∧ (t < δ → h ∈ Ioo (0 : ℝ) 1) := by
    intro top t ht
    have hb : boxHeight δ ((level top + outward top * t + δ) / (1 + 2 * δ)) =
        level top + outward top * t := by
      rw [boxHeight, mul_div_cancel₀ _ hδ2.ne']
      ring
    refine ⟨(level top + outward top * t + δ) / (1 + 2 * δ), ?_, hb, ?_, ?_, ?_⟩
    · cases top <;> simp only [level, outward, Bool.false_eq_true, if_true, if_false] <;>
        exact ⟨div_nonneg (by linarith [ht.1, ht.2]) hδ2.le,
          (div_le_one hδ2).2 (by linarith [ht.1, ht.2])⟩
    · rw [hb, add_sub_cancel_left, abs_mul]
      cases top <;> simpa [outward, abs_of_nonneg ht.1] using ht.2
    · rintro rfl
      cases top <;> simp only [level, outward, Bool.false_eq_true, if_true, if_false]
      · rw [div_eq_zero_iff]
        left
        ring
      · rw [div_eq_one_iff_eq hδ2.ne']
        ring
    · intro h
      cases top <;> simp only [level, outward, Bool.false_eq_true, if_true, if_false] <;>
        exact ⟨div_pos (by linarith [ht.1]) hδ2, (div_lt_one hδ2).2 (by linarith [ht.1])⟩
  have hcurve : ∀ top i t h, |t| ≤ d → boxHeight δ h = level top + outward top * t →
      |boxHeight δ h - level top| ≤ δ →
      S.strand ((S.graph.legs c top).get i).1 (fromEnd ((S.graph.legs c top).get i).2 (τ top i t)) =
        Ψ (g (1 / 2, x top i, h)) := by
    intro top i t h ht hh hh'
    rw [(hgleg top i h hh').1, hh]
    exact (hleg top i t ht).2.2.1
  have hIVT : ∀ top i s, s ∈ Icc 0 (τ top i δ) → ∃ t ∈ Icc 0 δ, τ top i t = s := by
    intro top i s hs
    rw [← hτ0 top i] at hs
    exact intermediate_value_Icc hδ.le (hτ top i).continuous.continuousOn hs
  obtain ⟨b', hb', hb'w, hb'm⟩ := exists_pos_lt (ι := Σ top, Fin (S.graph.legs c top).length)
    (m := fun p => τ p.1 p.2 δ) (fun p => by
      rw [← hτ0 p.1 p.2]
      exact hmono p.1 p.2 h0d ⟨by linarith, hδd.le⟩ hδ) hw
  refine ⟨fun z => Ψ (g z), b', w, ⟨?_, ?_, hεinj, fun z hz => ⟨?_, ?_, ?_⟩⟩, hb', hb'w, hw2,
    fun q hq => ?_, fun c' hc' q hq => ?_, fun r' s hs hs' => ?_, fun top i => ?_⟩
  · exact contMDiff_fst.comp (hΨ.contMDiff.comp hg.contMDiff)
  · exact (contMDiff_snd.comp (hΨ.contMDiff.comp hg.contMDiff)).contDiff
  · exact (hΨ.mem _ (hgm z hz)).1
  · exact Ioo_subset_Icc_self (hΨ.mem _ (hgm z hz)).2
  · obtain ⟨L, hL⟩ := exists_spaceDerivCLM Ψ (g z)
    rw [hε, hε, hε, ← hL, ← hL, ← hL, det3_map]
    refine mul_pos ?_ (hgdet z hz)
    rw [hL, hL, hL]
    exact hΨ.det3_pos _ (hgm z hz)
  · obtain ⟨z, hz, hzq⟩ := hgQ q hq
    have hzI : z ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := ⟨⟨hz.1.1.1.le, hz.1.2.1.le, hz.2.1.le⟩,
      ⟨hz.1.1.2.le, hz.1.2.2.le, hz.2.2.le⟩⟩
    refine ⟨z, hz, by rw [hzq]; exact hΨ.square q (hflat q hq), ?_⟩
    have hL := injective_of_det3_pos _ (hgdet z hzI)
    obtain ⟨w', hw'⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ g z).toLinearMap)).1 hL
      (0, 0, 1)
    have hw' : fderiv ℝ g z w' = (0, 0, 1) := hw'
    refine ⟨w', ?_, ?_⟩
    · have h1 := (hg.differentiable (by simp) z).hasFDerivAt.snd.snd
      have h0 : HasFDerivAt (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ)
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) z := hasFDerivAt_snd
      have h2 := (h0.snd.const_mul (1 + 2 * δ)).const_add (-δ)
      have h3 := congrArg (fun L => L w') (h1.unique (h2.congr_of_eventuallyEq
        (Eventually.of_forall hgh)))
      have h4 : (fderiv ℝ g z w').2.2 = (1 + 2 * δ) * w'.2.2 := h3
      rw [hw'] at h4
      have h5 : 0 < (1 + 2 * δ) * w'.2.2 := by
        rw [← h4]
        exact one_pos
      exact pos_of_mul_pos_right h5 hδ2.le
    · rw [hε, hw', hzq]
      have h1 : S.plaque c =ᶠ[𝓝 q] fun q => Ψ (0, q) := by
        filter_upwards [((isOpen_thickSquare r).preimage
          (show Continuous fun q : ℝ × ℝ => ((0 : ℝ), q) by fun_prop)).mem_nhds (hflat q hq)]
          with q' hq'
        exact (hΨ.square q' hq').symm
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((0 : ℝ), q))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q := hasFDerivAt_prodMk_right 0 q
      rw [spaceDeriv_congr h1, spaceDeriv_comp_model (g := Ψ) (hΨd _) h2.differentiableAt,
        h2.fderiv]
      rfl
  · exact hout _ (Or.inl (mem_iUnion.2 ⟨⟨c', hc'⟩, q, hq, rfl⟩))
  · exact hout _ (Or.inr (mem_iUnion.2 ⟨r', s, ⟨hs, hs'⟩, rfl⟩))
  · refine ⟨τ top i δ, ⟨hb'm ⟨top, i⟩, hρw ⟨top, i⟩ δ (by
      rw [sub_zero, abs_of_pos hδ]
      linarith)⟩, ?_, fun s hs => ?_, fun s hs t ht hst => ?_, fun s hs => ?_⟩
    · obtain ⟨h, hI, h1, h2, h3, -⟩ := hheight top δ ⟨hδ.le, le_rfl⟩
      rw [hcurve top i δ h (by rw [abs_of_pos hδ]; exact hδd.le) h1 h2, h3 rfl]
    · obtain ⟨t, ht, rfl⟩ := hIVT top i s (Ico_subset_Icc_self hs)
      obtain ⟨h, hI, h1, h2, -, h4⟩ := hheight top t ht
      refine ⟨h, h4 (lt_of_le_of_ne ht.2 ?_), ?_⟩
      · rintro rfl
        exact lt_irrefl _ hs.2
      · exact hcurve top i t h (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hδd.le) h1 h2
    · obtain ⟨t', ht', rfl⟩ := hIVT top i s hs
      obtain ⟨h, hI, h1, h2, -, -⟩ := hheight top t' ht'
      have ht'd : |t'| ≤ d := by rw [abs_of_nonneg ht'.1]; exact ht'.2.trans hδd.le
      have h3 := hcurve top i t' h ht'd h1 h2
      have hline : ∀ h ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), x top i, h) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
        fun h hh => ⟨⟨by norm_num, (hx1 top i).1.le, hh.1⟩, ⟨by norm_num, (hx1 top i).2.le, hh.2⟩⟩
      have h4 := hεinj (hline h hI) (hline t ht) (h3.symm.trans hst)
      obtain rfl : h = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h4
      obtain ⟨h5, k, hk, h6⟩ := hgleg top i h h2
      obtain ⟨-, -, -, m, hm, l, h7⟩ := hleg top i t' ht'd
      refine ⟨m / k, div_pos hm hk, l, ?_⟩
      obtain ⟨L, hL⟩ := exists_spaceDerivCLM Ψ (g (1 / 2, x top i, h))
      rw [h7, hε, h6, ← hL, map_smul, smul_smul, div_mul_cancel₀ _ hk.ne', hL, h5, h1]
    · have hw0 : s ∈ Icc (τ top i 0) (τ top i d) :=
        ⟨(hmono top i).monotoneOn h0d ⟨by linarith, hδd.le⟩ hδ.le |>.trans hs.1.le,
          hs.2.trans (hwτ ⟨top, i⟩).le⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hd.le (hτ top i).continuous.continuousOn hw0
      have hδt : δ < t := by
        by_contra hcon
        exact absurd hs.1 (not_lt.2 ((hmono top i).monotoneOn ⟨by linarith [ht.1], ht.2⟩
          ⟨by linarith, hδd.le⟩ (not_lt.1 hcon)))
      obtain ⟨-, h1, h2, -⟩ := hleg top i t (by rw [abs_of_nonneg ht.1]; exact ht.2)
      rintro ⟨z, hz, hzs⟩
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hΨ.injOn (hgm z hz) h1 (hzs.trans h2))
      have h4 : boxHeight δ z.2.2 = level top + outward top * t := (hgh z).symm.trans h3
      have h5 : (0 : ℝ) ≤ z.2.2 := hz.1.2.2
      have h6 : z.2.2 ≤ 1 := hz.2.2.2
      unfold boxHeight at h4
      cases top <;> simp only [level, outward, Bool.false_eq_true, if_true, if_false] at h4 <;>
        nlinarith

end FurtherNotions.CouponCube

end
