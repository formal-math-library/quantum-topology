import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Exists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Back
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Band
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Charts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Double
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Into
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Join
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Sections
import Canon.Manifold3.RationalHomologySphere

/-!
# A knot whose traces cancel a one-handle

In a cobordism of one- and two-handles a knot of the outgoing end is found which goes once across
a one-handle.  In the cobordism followed by the trace of any twist of its tube the one-handle and
the handle of the trace cancel.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_cancelling_tube`: the knot.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **A knot which cancels a one-handle.**  A cobordism of one- and two-handles with some
one-handle has a positive tube in its outgoing end such that, followed by a trace of a twist of
the tube, it is made of one- and two-handles with fewer one-handles. -/
theorem exists_cancelling_tube (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (F : BordismB.AdaptedMorseFunction W) (d : ℝ) (hd : BordismB.IsCollaredHeight W F.toFun d)
    (hidx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ ({1, 2} : Set ℕ))
    (hone : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1) :
    ∃ (K : Knot.Link (𝓡 3) N.carrier 1) (T : Knot.Tube K),
      T.PreservesOrientation N.orientation ∧
      ∀ (n : ℤ) (N' : BordismB.ClosedOrientedManifold 3) (ψ : N.carrier → N'.carrier)
        (V : BordismB N N') (FV : BordismB.AdaptedMorseFunction V) (dV : ℝ)
        (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) (L : ℝ × N.carrier → V.carrier)
        (e : ℂ × ℂ → V.carrier) (r : ℝ),
        Trace.IsTraceFlow ((Trace.twist T n).circleTube 0) ψ V FV dV Z L e r →
        Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier →
        ∃ (U : BordismB M N') (jW : W.carrier → U.carrier) (jV : V.carrier → U.carrier)
          (G : BordismB.AdaptedMorseFunction U),
          BordismB.IsGluing W V U jW jV ∧
          (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x →
            Manifold.morseIndexB (𝓡∂ 4) G.toFun x ∈ ({1, 2} : Set ℕ)) ∧
          {x | Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x ∧
              Manifold.morseIndexB (𝓡∂ 4) G.toFun x = 1}.ncard <
            {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
              Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1}.ncard := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have := connectedSpace_of_indices W F fun x hx h0 => by simpa [h0] using hidx x hx
  obtain ⟨w₀, hw₀, hw₀1⟩ := hone
  obtain ⟨F', hcrit', hidx', D, _, _, _, _, _, j, g, O, X, φ, b, ε, δ', hε, hεb, hbδ, -, hW, hj,
    hg, hgl, hφ, hgen, hlz, hout, hjN, hrN, hlN, hjM, hrM, hlM⟩ := exists_side W F hd
  have hb : 0 < b := hε.trans hεb
  have hδ8 := hW.le_eighth
  have hX : IsPseudoGradient g X := ⟨hgl.1, fun z hz => by
    obtain ⟨i, χ₀, hχ₀, hdiff⟩ := hgl.2.2 z hz
    have h0 : differential (𝓡 4) (𝓡 4) χ₀ z (X z) = 0 := by
      refine PiLp.ext fun l => ?_
      rw [hdiff z hχ₀.2.1 l, hχ₀.2.2.1]
      simp
    have h1 := mfderiv_symm_differential hχ₀.1 hχ₀.2.1 (X z)
    rw [h0, map_zero] at h1
    exact h1.symm, hgl.2.1⟩
  have hw₁ : Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w₀ := (hcrit' w₀).2 hw₀
  have hp1 : IsLinearZero X (j w₀) 1 := ((hidx' w₀ hw₀).trans hw₀1) ▸ hlz w₀ hw₁
  have hi' : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w →
      Manifold.morseIndexB (𝓡∂ 4) F'.toFun w ∈ ({1, 2} : Set ℕ) := fun w hw => by
    rw [hidx' w ((hcrit' w).1 hw)]
    exact hidx w ((hcrit' w).1 hw)
  have hjO : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w → j w ∈ O := fun w hw =>
    hj.eq_image.symm.subset ⟨w, hj.mem_Ioo w hw, rfl⟩
  obtain ⟨K, T, χ, ρ, δ, hT, hχ, hρ, hδ, ⟨R, hR, hρR⟩, hlowT, hgerm⟩ :=
    exists_loop hj.isMorse hgl hφ hgen hj.isBand (fun z hz hc => by
      obtain ⟨w, hw, rfl⟩ := hj.eq_image.subset hz
      have hwc := (hj.isCriticalPoint_iff w hw).1 hc
      rcases hi' w hwc with h | h
      · exact .inl (h ▸ hlz w hwc)
      · exact .inr (mem_singleton_iff.1 h ▸ hlz w hwc))
      N hjN hrN hlN M hjM hrM hlM (hjO w₀ hw₁) hp1
  refine ⟨K, T, hT, ?_⟩
  -- a level below the critical values
  have hfin : {w | Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w}.Finite :=
    (hj.isMorse.finite_setOf_isCriticalPoint.preimage hj.injective.injOn).subset fun w hw =>
      (hj.isCriticalPoint_iff w (hj.mem_Ioo w hw)).2 hw
  obtain ⟨b₁, hb₁, hb₁', hb₁c⟩ : ∃ b₁, b < b₁ ∧ b₁ < 1 / 2 ∧
      ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w → b₁ < F'.toFun w := by
    have h1 : ∀ᶠ t in 𝓝[>] b, t < 1 / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith : b < 1 / 2))
    have h2 : ∀ᶠ t in 𝓝[>] b, ∀ w ∈ {w | Manifold.IsCriticalPoint (𝓡∂ 4) F'.toFun w},
        t < F'.toFun w :=
      (eventually_all_finite hfin).2 fun w hw =>
        nhdsWithin_le_nhds (gt_mem_nhds (hj.mem_Ioo w hw).1)
    exact (eventually_mem_nhdsWithin.and (h1.and h2)).exists
  -- a cube above the level
  have hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := hj.isMorse.1
  obtain ⟨R₁, hR₁, hbox⟩ := exists_coordBox_subset (U := χ.target ∩ χ.symm ⁻¹' (O ∩ g ⁻¹' Ioi b₁))
    ((χ.isOpen_inter_preimage_symm (hj.isBand.isOpen.inter
      (isOpen_Ioi.preimage hgs.continuous))).mem_nhds ⟨hχ.map_center ▸ χ.map_source hχ.mem_source,
        by
          rw [mem_preimage, ← hχ.map_center, χ.left_inv hχ.mem_source]
          refine ⟨hjO w₀ hw₁, ?_⟩
          show b₁ < g (j w₀)
          rw [hj.apply_eq w₀ hw₁]
          exact hb₁c w₀ hw₁⟩)
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hρ₁R⟩ : ∃ ρ₁, 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ ρ₁ < R₁ / 2 :=
    ⟨min ρ (R₁ / 4), lt_min hρ (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  intro n N' ψ V FV dV Z L e r hflow hN'
  have : ConnectedSpace N'.carrier := hN'.2.2.2.2.1
  obtain ⟨U, jW, jV, hglue⟩ := BordismB.exists_isGluing W V
  obtain ⟨G, δU, μ, hU, hμ, hμd, hμ0, hμ1, hGW, hGV, hGcrit, hGidxW, hGidxV⟩ :=
    exists_join hglue F' FV hW hflow.height
  have hmono : StrictMono μ := strictMono_of_deriv_pos hμd
  have hGi : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) G.toFun x ∈ ({1, 2} : Set ℕ) := fun x hx => by
    rcases (hGcrit x).1 hx with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [hGidxW w hw]; exact hi' w hw
    · rw [hGidxV v hv, (hflow.isCriticalPoint_iff v).1 hv, hflow.morseIndexB_center]
      exact Or.inr rfl
  have := connectedSpace_of_indices U G fun x hx h0 => by simpa [h0] using hGi x hx
  -- the double and its field
  obtain ⟨Q, _, _, _, _, _, k, q₀, q, OQ, c, δ'', Y₀, hc, hcδ, hcl, hcu, hU', hk, hkq, hq0, hqM,
    hqband, hqinj, hqcrit, hY₀⟩ := exists_double U G hU (l := μ b) (u := μ (7 / 8) + 1 / 2)
      (hμ0 ▸ hmono hb) (by linarith [hmono (show (7 / 8 : ℝ) < 1 by norm_num)])
  have hc8 := hU'.le_eighth
  have hleft : LeftInverse (Function.invFun j) j := leftInverse_invFun hj.injective
  set a : D → Q := fun x => k (jW (Function.invFun j x))
  have ha : ∀ w, a (j w) = k (jW w) := fun w => congrArg (k ∘ jW) (hleft w)
  have hqs := hqM.1
  obtain ⟨hal, hai, -, Y, S, hY, hSo, hS, hSA, hSS, hSV⟩ := exists_composite_field hglue hW hflow
    hU' G.contMDiff_toFun.continuous hμ hμd (by rw [hμ0, hμ1, zero_add]) hGW hGV hb hj hg hX hgs
    hεb hbδ le_rfl hout hc hk hkq hY₀ hqs hcl hcu ha hb₁
  obtain ⟨η, hη⟩ := exists_isFlowOf hY.contMDiff_field
  have hwin : ∀ u, μ b₁ ≤ G.toFun u → G.toFun u ≤ μ (3 / 4) + 1 / 2 →
      G.toFun u ∈ Ioo c (1 - c) := fun u h1 h2 =>
    ⟨hcl.trans_lt ((hmono hb₁).trans_le h1),
      h2.trans_lt (by linarith [hmono (show (3 / 4 : ℝ) < 7 / 8 by norm_num)])⟩
  have hkl : ∀ u, μ b₁ ≤ G.toFun u → G.toFun u ≤ μ (3 / 4) + 1 / 2 →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡 4) ∞ k u := fun u h1 h2 =>
    hk.isLocalDiffeomorphAt u (hU'.isInteriorPoint
      ⟨hc.trans (hwin u h1 h2).1, (hwin u h1 h2).2.trans (by linarith)⟩)
  have hrise : ∀ z ∈ O, b₁ ≤ g z → ∀ t y, φ t z = j (W.outCollar (Manifold.halfLineMk b, y)) →
      ∀ v, 0 < v → v < 1 / 2 → ∃ s, η s (a z) = k (jV (L (v, y))) :=
    fun z hz hzb t y hzy v hv hv' => exists_rise hglue hW hflow hmono
      (by rw [hμ0, hμ1, zero_add]) hGW hGV hb hj hg hX hφ hεb hbδ le_rfl hout hkl ha hal hY hη hqs
      hSo hS hSA hSS hSV hz hzb hzy hv (by linarith) ⟨⟨hv.le, by linarith⟩, .inl hv'⟩
  -- the two charts
  set p := j w₀
  obtain ⟨χp, hχp, hχpT, hχps⟩ := exists_isLinearChart_image (Y := Y) (a := a) hχ hR₁
    (O := O ∩ a ⁻¹' S) (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hbox (openBox_subset hy)
      refine ⟨h1, h2, ?_⟩
      obtain ⟨w, hw, e⟩ := hj.eq_image.subset h2
      rw [mem_preimage, ← e, ha]
      rw [mem_preimage, ← e, mem_Ioi,
        show g (j w) = F'.toFun w from (hg w (Ioo_subset_Icc_self hw)).eq_of_nhds] at h3
      refine hS _ (by rw [hGW]; exact hmono.monotone h3.le) ?_
      rw [hGW]
      linarith [hmono (show F'.toFun w < 1 by linarith [hw.2]),
        hmono (show (0 : ℝ) < 3 / 4 by norm_num)])
    (fun z hz => hal z hz.1) (hai.mono inter_subset_left) fun z hz => hSA z hz.1 hz.2
  set r₂ := min r (1 / 4)
  have hr₂ : 0 < r₂ := lt_min hflow.radius_pos (by norm_num)
  have hval : ∀ u ∈ Metric.ball (0 : ℂ × ℂ) r₂, FV.toFun (e u) ∈ Ioo (0 : ℝ) (3 / 4) :=
      fun u hu => by
    have hu' := lt_min_iff.1 (mem_ball_zero_iff.1 hu)
    rw [hflow.height_coord u (mem_ball_zero_iff.2 hu'.1)]
    have h1 := (norm_fst_le u).trans_lt hu'.2
    have h2 := (norm_snd_le u).trans_lt hu'.2
    constructor <;> nlinarith [norm_nonneg u.1, norm_nonneg u.2]
  have hlev : ∀ {v}, FV.toFun v ∈ Ioo (0 : ℝ) (3 / 4) →
      μ b₁ ≤ G.toFun (jV v) ∧ G.toFun (jV v) ≤ μ (3 / 4) + 1 / 2 := fun {v} hv => by
    rw [hGV]
    constructor <;> linarith [hmono hv.1, hmono hv.2, hmono (show b₁ < 1 by linarith)]
  have hseam : ∀ {v}, 0 < FV.toFun v → v ∉ V.inCollar '' {p | p.1.1 0 = 0} := by
    rintro _ hv ⟨z, hz, rfl⟩
    have hz0 : z.1.1 0 = 0 := hz
    rw [hflow.height.inCollar z (by rw [hz0]; exact hflow.height.pos), hz0] at hv
    exact lt_irrefl _ hv
  obtain ⟨χq, hχq, hχqT, hχqs⟩ := exists_isLinearChart_coord (Y := Y) (κ := k ∘ jV) hflow hr₂
    (min_le_left _ _) (fun u hu => (hglue.isLocalDiffeomorphAt_right _ (hseam (hval u hu).1)).comp
      _ _ (hkl _ (hlev (hval u hu)).1 (hlev (hval u hu)).2))
    (hk.injective.comp hglue.injective_right) fun u hu => hSV _
      ⟨(hval u hu).1, (hval u hu).2.trans (by norm_num)⟩
      (hS _ (hlev (hval u hu)).1 (hlev (hval u hu)).2)
  set κ := ρ₁ / ρ
  have hκ : 0 < κ := div_pos hρ₁ hρ
  obtain ⟨r₀, hr₀, hr₀R, hr₀r⟩ : ∃ r₀, 0 < r₀ ∧ r₀ < r₂ / 4 ∧ r₀ < r₂ :=
    ⟨r₂ / 8, by linarith, by linarith, by linarith⟩
  -- the charts are matched at the seam
  have hmatch : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∃ s,
      η s (χp.symm (lowerSection ρ₁ z)) =
        χq.symm (upperSection r₀ (r₀ * κ) (r₀ * κ)⁻¹ z) := by
    have hmem : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), lowerSection ρ₁ z ∈ openBox R₁ :=
      (contDiff_lowerSection ρ₁).continuous.continuousAt.eventually_mem
        (isOpen_openBox.mem_nhds fun l => by
          fin_cases l <;> simp [lowerSection, hR₁, abs_of_pos hρ₁]
          linarith)
    filter_upwards [eventually_reach (x := fun y => j (W.outCollar (Manifold.halfLineMk b, y))) hχ
        hφ hX.contMDiff_field hR hρ₁ hρ₁ρ hρR hδ hgerm,
      eventually_line hflow hr₀ hr₀r hκ, hmem] with z ⟨s, hs⟩ ⟨v, hv, hv', hline⟩ hz
    obtain ⟨-, hzO, hzb⟩ := hbox (openBox_subset hz)
    rw [hχps, hχqs, comp_apply, hline]
    exact hrise _ hzO hzb.le s _ hs v hv hv'
  have hRq : coordBox (r₂ / 4) ⊆ χq.target := hχqT
  have hRp : coordBox (R₁ / 2) ⊆ χp.target := fun y hy =>
    hχpT.symm.subset fun l => (hy l).trans_lt (by linarith)
  obtain ⟨t₀, dly, η₀, hX'⟩ := exists_isCrossing hY hη hqs hχp hχq hRp hRq
    (show |ρ₁| < R₁ / 2 by rwa [abs_of_pos hρ₁]) (show |r₀| < r₂ / 4 by rwa [abs_of_pos hr₀])
    hρ₁.ne' hr₀.ne' (mul_pos hr₀ hκ).ne' (inv_pos.2 (mul_pos hr₀ hκ)).ne' hmatch
  -- all other orbits into the upper point come from below the level
  have hG0 : G.toFun (jV (e 0)) = μ (1 / 2) + 1 / 2 := by
    rw [hGV, hflow.height_coord 0 (Metric.mem_ball_self hflow.radius_pos)]
    simp
  have hinv : μ b < μ (F'.toFun w₀) ∧ μ (F'.toFun w₀) < 1 / 2 :=
    ⟨hmono (hj.mem_Ioo w₀ hw₁).1, hμ1 ▸ hmono (by linarith [(hj.mem_Ioo w₀ hw₁).2])⟩
  have hpO : a p ∈ OQ := by
    rw [ha]
    refine hk.eq_image.symm.subset ⟨_, ?_, rfl⟩
    rw [mem_ofPred_eq, hGW]
    exact ⟨hcl.trans_lt hinv.1, hinv.2.trans (by linarith)⟩
  have hqO : (k ∘ jV) (e 0) ∈ OQ := hk.eq_image.symm.subset ⟨_, hwin _
    (hlev (hval 0 (Metric.mem_ball_self hr₂))).1 (hlev (hval 0 (Metric.mem_ball_self hr₂))).2, rfl⟩
  have hinto : ∀ x z, z ∈ OQ → Canon.IsCriticalPoint (𝓡 4) q z → z ≠ (k ∘ jV) (e 0) →
      Tendsto (fun t => η t x) atBot (𝓝 z) →
      Tendsto (fun t => η t x) atTop (𝓝 ((k ∘ jV) (e 0))) →
      z = a p ∧ ∃ t, x = η t (χp.symm (lowerSection ρ₁ 0)) := fun x z hzO hzc hne h1 h2 => by
    refine eq_lower_of_into_upper (β := μ b₁) hY hη hqs hχp hχq hRp hRq
      (show |ρ₁| < R₁ / 2 by rwa [abs_of_pos hρ₁]) hr₀ hr₀R ?_ (fun θ hθ hθπ => ?_) ?_ hne h1 h2
    · refine ⟨t₀ + dly 0, (hX'.transit 0 (Metric.mem_ball_self hX'.radius_pos)).trans
        (congrArg χq.symm ?_)⟩
      ext l
      fin_cases l <;> simp [upperSection]
    · obtain ⟨v, α, hv, hv', hα, hαπ, hline⟩ := exists_line_circle hflow hr₀ hr₀r hθ hθπ
      obtain ⟨s, hs, hlt⟩ := hlowT α hα hαπ
      set y := T 0 (α, 0)
      obtain ⟨z', hz', hzb, t, ht⟩ := exists_level_point hW hb hj hg hX hφ hεb hbδ le_rfl hout
        (show j (W.outCollar (Manifold.halfLineMk b, y)) ∈ {x ∈ closure O | g x = 1 - b} from
          hrN ▸ mem_range_self y).2 hb₁ hb₁'.le hs hlt
      obtain ⟨σ, hσ⟩ := hrise z' hz' hzb.ge t y ht v hv hv'
      refine ⟨-σ, ?_⟩
      rw [hχqs, comp_apply, hline, ← hσ, ← hη.map_add, neg_add_cancel, hη.map_zero]
      obtain ⟨w, hw, rfl⟩ := hj.eq_image.subset hz'
      rw [show g (j w) = F'.toFun w from (hg w (Ioo_subset_Icc_self hw)).eq_of_nhds] at hzb
      rw [ha, show q (k (jW w)) = G.toFun (jW w) from
        (hkq _ (Ioo_subset_Icc_self (hwin _ (by rw [hGW, hzb]) (by
          rw [hGW, hzb]; linarith [hmono (show b₁ < 3 / 4 by linarith)])))).eq_of_nhds, hGW, hzb]
    · obtain ⟨u, hu, rfl⟩ := hk.eq_image.subset hzO
      rw [show q (k u) = G.toFun u from (hkq u (Ioo_subset_Icc_self hu)).eq_of_nhds]
      rcases (hGcrit u).1 ((hqcrit u hu).1 hzc) with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rw [hGW]; exact hmono (hb₁c w hw)
      · exact absurd (by rw [(hflow.isCriticalPoint_iff w).1 hw]; rfl) hne
  have hne : a p ≠ (k ∘ jV) (e 0) := fun h => by
    have h1 := congrArg G.toFun (hk.injective ((ha w₀).symm.trans h))
    rw [hGW, hG0] at h1
    linarith [hinv.2, hmono (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hpc : Canon.IsCriticalPoint (𝓡 4) q (a p) := by
    rw [ha, hqcrit _ (by rw [hGW]; exact ⟨hcl.trans_lt hinv.1, hinv.2.trans (by linarith)⟩)]
    exact (hGcrit _).2 (.inl ⟨w₀, hw₁, rfl⟩)
  obtain ⟨q', hq'M, hq'band, hq'out, hq'inj, hq'crit⟩ := hX'.exists_cancel_band hqM hqband hqinj
    hpO hqO (fun x z h1 h2 h3 h4 h5 => (hinto x z h1 h2 h3 h4 h5).1)
    fun x h4 h5 => (hinto x _ hpO hpc hne h4 h5).2
  obtain ⟨G', hG'crit, hG'idx⟩ := exists_adapted_of_band G hU' hc hcδ hk hq0 hkq hq'M hq'band
    hq'out hq'inj hq'crit
  refine ⟨U, jW, jV, G', hglue, fun x hx => ?_, ?_⟩
  · rw [hG'idx x hx]
    exact hGi x ((hG'crit x).1 hx).1
  have hfin₁ : {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x ∧
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1}.Finite :=
    hfin.subset fun x hx => (hcrit' x).2 hx.1
  refine ((ncard_le_ncard ?_ (hfin₁.sdiff.image jW)).trans (ncard_image_le hfin₁.sdiff)).trans_lt
    (ncard_sdiff_singleton_lt_of_mem (a := w₀) ⟨hw₀, hw₀1⟩ hfin₁)
  rintro x ⟨hx, hx1⟩
  rw [hG'idx x hx] at hx1
  obtain ⟨hxG, hxp, -⟩ := (hG'crit x).1 hx
  rcases (hGcrit x).1 hxG with ⟨w, hw, rfl⟩ | ⟨v, hv, rfl⟩
  · rw [hGidxW w hw, hidx' w ((hcrit' w).1 hw)] at hx1
    exact ⟨w, ⟨⟨(hcrit' w).1 hw, hx1⟩, fun h => hxp (by rw [mem_singleton_iff.1 h, ← ha])⟩, rfl⟩
  · rw [hGidxV v hv, (hflow.isCriticalPoint_iff v).1 hv, hflow.morseIndexB_center] at hx1
    exact absurd hx1 (by norm_num)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
