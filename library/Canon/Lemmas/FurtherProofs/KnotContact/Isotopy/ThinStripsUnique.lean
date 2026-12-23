/-
Thin strips of cobordisms near the trivial one are unique.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionParts
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.JoinedStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NormalStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripRates
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripWindows
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ThinStripsExist

/-!
# Thin strips are unique

For a cobordism near the trivial one, any two holomorphic strips between near chords agree up to the
symmetries of the half plane, if the chord of the limit is nondegenerate: after small dilations both
are near one map, and near this map there is only one holomorphic curve.

## Main result

* `KnotContact.IsNearTrivial.eventually_isMoved`: two strips agree.
-/

open Set Filter Topology Bornology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness
open Gluing (IsNearCurve bump discMotion isMotion_dilation jetDist)

/-- Dilations near infinity. -/
private theorem dilation_map (q : Fin 0 × Fin 2 ⊕ Unit → ℝ) (z : ℂ) :
    (discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).map q z =
      (1 + q (.inr ()) * (1 - bump 0 1 z) : ℝ) * z := by
  simp [discMotion, Gluing.Motion.ofFields]
  ring

/-- Rates are kept when both maps are changed away from an end. -/
private theorem isBigO_jetDist_congr {w g V u : ℂ → Phase} {l : Filter ℂ} {k : ℂ → ℝ} {P : Set ℂ}
    (hP : IsOpen P) (hl : ∀ᶠ z in l, z ∈ P ∩ upperHalf) (hw : EqOn w V (P ∩ upperHalf))
    (hg : EqOn g u (P ∩ upperHalf)) (h : (fun z => jetDist ‖z‖ V u z) =O[l] k) :
    (fun z => jetDist ‖z‖ w g z) =O[l] k := by
  refine h.congr' (hl.mono fun z hz => ?_) .rfl
  have h1 : P ∩ upperHalf ∈ 𝓝[upperHalf] z := inter_comm P _ ▸ inter_mem_nhdsWithin _
    (hP.mem_nhds hz.1)
  exact (Gluing.jetDist_congr hz.2 (hg.eventuallyEq_of_mem h1) (hw.eventuallyEq_of_mem h1)).symm

section Single

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {a : LinkChord K₁ p₁} {b : LinkChord K₀ p₀} {R δ r : ℝ}
  {φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {w g : ℂ → Phase} {D : C.Disc}

/-- The rate at the origin with which a strip tends to the joined map. -/
private theorem isBigO_zero (hD : D.IsStrip a b) (h0 : ∀ i, D.puncture i = 0) (hδ0 : 0 < δ)
    (hδ : Gluing.IsRate ⟨J₀, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₀ ∪ fibreCone p₀) R
      (fun z => b.cylinder false (halfLog z)) δ)
    (hR : ∀ z ∈ upperHalf, z ≠ 0 → ‖(D.toFun z).1‖ ≤ R)
    (h : Tendsto (fun z => relDist (D.toFun z) (b.cylinder false (halfLog z)))
      (𝓝[upperHalf \ {0}] 0) (𝓝 0))
    (hw : ∀ z ∈ upperHalf, z ≠ 0 → ‖z‖ ≤ 1 →
      cotangentLift φ (w z) = b.cylinder false (halfLog z))
    (hg : ∀ z ∈ upperHalf, ‖z‖ ≤ 1 → g z = cotangentLift φ.symm (D.toFun z)) :
    (fun z => jetDist ‖z‖ w g z) =O[𝓝[upperHalf \ {0}] 0] fun z => ‖z‖ ^ δ := by
  have hu := hD.isCurve h0
  have hl : ∀ᶠ z in 𝓝[upperHalf \ {0}] (0 : ℂ), z ∈ (Metric.ball 0 1 \ {0}) ∩ upperHalf := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)]
      with z hz hz' using ⟨⟨hz', hz.2⟩, hz.1⟩
  have hpow : Tendsto (fun z : ℂ => ‖z‖ ^ δ) (𝓝[upperHalf \ {0}] 0) (𝓝 0) := by
    simpa [Gluing.endPoint, Gluing.endFilter, Gluing.endExponent] using
      Gluing.tendsto_rpow_endExponent (e := some 0) hδ0
  have h1 := isBigO_jetDist_cotangentLift φ.symm b.isHomogeneous_cylinder (hl.mono fun z hz =>
    ⟨hz.2, hz.1.2, hu.differentiableWithinAt ⟨hz.1.2, hz.2⟩⟩) (C.isBigO_lower hδ hu hR h) hpow
  refine isBigO_jetDist_congr (Metric.isOpen_ball.sdiff isClosed_singleton) hl (fun z hz => ?_)
    (fun z hz => hg z hz.2 (mem_ball_zero_iff.1 hz.1.1).le) h1
  rw [Function.comp_apply, ← hw z hz.2 hz.1.2 (mem_ball_zero_iff.1 hz.1.1).le]
  exact (cotangentLift_apply_symm φ.symm (w z)).symm

/-- The rate at infinity. -/
private theorem isBigO_top (hD : D.IsStrip a b) (h0 : ∀ i, D.puncture i = 0) (hδ0 : 0 < δ)
    (hδ : Gluing.IsRate ⟨J₁, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₁ ∪ fibreCone p₁) R
      (fun z => a.cylinder false (halfLog z)) δ)
    (hR : ∀ z ∈ upperHalf, z ≠ 0 → ‖(cotangentLift C.map (D.toFun z)).1‖ ≤ R)
    (h : Tendsto (fun z => relDist (cotangentLift C.map (D.toFun z))
      (a.cylinder false (halfLog z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0))
    (hw : ∀ z ∈ upperHalf, z ≠ 0 → r ≤ ‖z‖ →
      cotangentLift φ (w z) = C.upperCylinder a false (halfLog z))
    (hg : ∀ z ∈ upperHalf, 2 ≤ ‖z‖ → g z = cotangentLift φ.symm (D.toFun z)) :
    (fun z => jetDist ‖z‖ w g z) =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ) := by
  have hu := hD.isCurve h0
  have hl : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf,
      z ∈ (Metric.closedBall 0 (max r 2))ᶜ ∩ upperHalf := by
    refine eventually_inf_principal.2 ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max r 2)] with z hz hz'
      using ⟨by simpa using hz, hz'⟩
  have h2 {z : ℂ} (hz : z ∈ (Metric.closedBall 0 (max r 2))ᶜ ∩ upperHalf) :
      r ≤ ‖z‖ ∧ 2 ≤ ‖z‖ ∧ z ≠ 0 := by
    have h3 : max r 2 < ‖z‖ := by simpa using hz.1
    have h4 := (le_max_right r 2).trans h3.le
    exact ⟨(le_max_left r 2).trans h3.le, h4, norm_pos_iff.1 (two_pos.trans_le h4)⟩
  have hpow : Tendsto (fun z : ℂ => ‖z‖ ^ (-δ)) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
    simpa [Gluing.endPoint, Gluing.endFilter, Gluing.endExponent] using
      Gluing.tendsto_rpow_endExponent (e := none) hδ0
  have hd (ψ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {z : ℂ} {v : ℂ → Phase}
      (hv : DifferentiableWithinAt ℝ v upperHalf z) :
      DifferentiableWithinAt ℝ (cotangentLift ψ ∘ v) upperHalf z :=
    ((contDiff_cotangentLift ψ).differentiable (by simp) _).comp_differentiableWithinAt z hv
  have h3 := isBigO_jetDist_cotangentLift C.map.symm a.isHomogeneous_cylinder (hl.mono fun z hz =>
    ⟨hz.2, (h2 hz).2.2, hd _ (hu.differentiableWithinAt ⟨(h2 hz).2.2, hz.2⟩)⟩)
      (C.isBigO_upper hδ hu hR h) hpow
  have h4 := isBigO_jetDist_cotangentLift φ.symm (a.isHomogeneous_cylinder.cotangentLift_comp
    C.map.symm) (hl.mono fun z hz => ⟨hz.2, (h2 hz).2.2, hd _ (hd _ (hu.differentiableWithinAt
      ⟨(h2 hz).2.2, hz.2⟩))⟩) h3 hpow
  refine isBigO_jetDist_congr Metric.isClosed_closedBall.isOpen_compl hl (fun z hz => ?_)
    (fun z hz => ?_) h4
  · have h5 := hw z hz.2 (h2 hz).2.2 (h2 hz).1
    rw [Cobordism.upperCylinder] at h5
    rw [Function.comp_apply, Function.comp_apply, ← h5]
    exact (cotangentLift_apply_symm φ.symm (w z)).symm
  · rw [hg z hz.2 (h2 hz).2.1]
    exact congrArg _ (cotangentLift_apply_symm C.map.symm (D.toFun z)).symm

end Single

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R R' : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {c : LinkChord K₀ p₀} {c₀ : ∀ n, LinkChord (K n) (p n)}
  {c₁ : ∀ n, LinkChord (K' n) (p' n)}

/-- **Normalised strips are near the joined map**, after small dilations. -/
private theorem IsNearTrivial.eventually_isNearCurve (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) (hlim : StructureTendsto R' J J₀)
    (hlim' : StructureTendsto R' J' J₀) (hc : c.IsNondegenerate)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) {r B δ δ' : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hδ' : δ < δ') {w : ℕ → ℂ → Phase}
    (hw : ∀ᶠ n in atTop, IsBoundedMap (conormalCone K₀ ∪ fibreCone p₀) {0} B (w n))
    (hends : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 →
      (‖z‖ ≤ 1 → cotangentLift (φ n) (w n z) = (c₀ n).cylinder false (halfLog z)) ∧
      (r ≤ ‖z‖ → cotangentLift (φ n) (w n z) = (C n).upperCylinder (c₁ n) false (halfLog z)))
    (hmid : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ r →
      relDist (w n z) (c.cylinder false (halfLog z)) ≤ η)
    (hrate : ∀ᶠ n in atTop, ∀ T ∈ cylindricalTargets (J n), Gluing.IsRate T
      (conormalCone (K n) ∪ fibreCone (p n)) (‖c.start.1‖ + c.length + 1)
        (fun z => (c₀ n).cylinder false (halfLog z)) δ')
    (hrate' : ∀ᶠ n in atTop, ∀ T ∈ cylindricalTargets (J' n), Gluing.IsRate T
      (conormalCone (K' n) ∪ fibreCone (p' n)) (‖c.start.1‖ + c.length + 1)
        (fun z => (c₁ n).cylinder false (halfLog z)) δ') {D : ∀ n, (C n).Disc}
    (hD : ∀ n, (D n).IsStrip (c₁ n) (c₀ n)) (hD0 : ∀ n i, (D n).puncture i = 0)
    (hD1 : ∀ n, ‖((D n).toFun Complex.I).2‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ (β : ℝ) (q : Fin 0 × Fin 2 ⊕ Unit → ℝ), 0 < β ∧
      IsNearCurve (conormalCone K₀ ∪ fibreCone p₀) (limitTarget C φ f n).acs {0} (w n)
        (discMotion Fin.elim0 1 1) δ η
          (fun z => cotangentLift (φ n).symm ((D n).toFun (β * z))) q := by
  have hcurve (n : ℕ) := (hD n).isCurve (hD0 n)
  have hnear (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ t > 0,
      IsNearTranslate (fun z => c.cylinder false (halfLog z)) η (D n).toFun 0 t (2 * t) := by
    filter_upwards [h.eventually_isNearTranslate_cylinder hC h₀ hfin hJ₀ hs₀ hl₀ hl₁ hD hη]
      with n hn
    obtain ⟨i, -⟩ := (hD n).exists_puncture
    exact hD0 n i ▸ hn i
  obtain ⟨h1, h2⟩ := h.uniformlyNear_cylinder hK hK' hp hp' h₀ hJ hJ' hJ₀ hlim hlim' hc hs₀ hl₀ hs₁
    hl₁ hcurve hnear hD1 hr
  have h3 := h.uniformlyNear_joined hC hs₀ hl₀ hs₁ hl₁ hends hmid hr h1 h2
  have hlen {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop (𝓝 c.length)) := hℓ.div_const Real.pi
  have hpos {ℓ : ℝ} (hℓ : 0 < ℓ) : ℓ / Real.pi ≠ 0 := (div_pos hℓ Real.pi_pos).ne'
  -- dilations at the two ends
  have : (𝓝[upperHalf \ {0}] (0 : ℂ)).NeBot := by simpa using Gluing.neBot_nhdsWithin_upperHalf 0
  have := Gluing.neBot_cobounded_upperHalf
  obtain ⟨β, hβ, hβ'⟩ := h1.exists_dilation (l := 𝓝[upperHalf \ {0}] 0)
    (fun n => (c₀ n).isHomogeneous_cylinder) (fun n => hpos (c₀ n).length_pos) (hlen hl₀)
    (hpos c.length_pos) (fun d hd => by simpa using Gluing.tendsto_affine_upperHalf hd 0 0)
    eventually_mem_nhdsWithin (by
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 hr)] with z hz hz'
        using ⟨hz.1, hz.2, by simpa using hz'⟩)
    fun n => (hD n).exists_tendsto_zero (hD0 n)
  obtain ⟨γ, hγ, hγ'⟩ := h2.exists_dilation (l := cobounded ℂ ⊓ 𝓟 upperHalf)
    (fun n => (c₁ n).isHomogeneous_cylinder) (fun n => hpos (c₁ n).length_pos) (hlen hl₁)
    (hpos c.length_pos) (fun d hd => Gluing.tendsto_mul_upperHalf hd)
    ((eventually_inf_principal.2 (.of_forall fun _ => id)).and
      ((eventually_ne_cobounded 0).filter_mono inf_le_left)) (eventually_inf_principal.2 (by
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop r] with z hz hz'
          using ⟨hz', hz⟩)) fun n => (hD n).exists_tendsto_top
  have hθ : Tendsto (fun n => γ n / β n - 1) atTop (𝓝 0) := by
    simpa using (hγ.div hβ one_ne_zero).sub_const 1
  obtain ⟨M, hM, hpart⟩ := isMotion_dilation.exists_norm_part_le
  obtain ⟨ε, hε, htri⟩ := exists_relDist_trans hη
  obtain ⟨ρ, hρ, hmove⟩ := IsBoundedMap.exists_relDist_le B hε
  have hsmall : Tendsto (fun n => |β n - 1| + β n * |γ n / β n - 1|) atTop (𝓝 0) := by
    simpa using (hβ.sub_const 1).abs.add (hβ.mul hθ.abs)
  have hsmall' : Tendsto (fun n => M * |γ n / β n - 1|) atTop (𝓝 0) := by
    simpa using hθ.abs.const_mul M
  filter_upwards [hw, hends, hrate, hrate', h3 ε hε, hnear (1 / 2) one_half_pos,
    eventually_relDist_cotangentLift_le h.tendsto_map (‖c.start.1‖ + c.length) one_half_pos,
    hsmall.eventually_le_const (lt_min hρ one_half_pos), hsmall'.eventually_le_const hη]
    with n hw hends hrate hrate' h3 hn hn' hsmall hsmall'
  obtain ⟨hβ0, hβ'⟩ := hβ' n
  obtain ⟨hγ0, hγ'⟩ := hγ' n
  set θ := γ n / β n - 1
  have hscale {E : (C n).Disc} {t : ℝ} (hE : ∃ q : ℝ, (∀ i, (D n).puncture i = q) ∧
      ∀ z, E.toFun z = (D n).toFun (t * z + q)) (z : ℂ) : E.toFun z = (D n).toFun (t * z) := by
    obtain ⟨q, hq, hE⟩ := hE
    obtain ⟨i, -⟩ := (hD n).exists_puncture
    rw [hE, ← hq i, hD0, Complex.ofReal_zero, add_zero]
  obtain ⟨E, hE, hE0, hEq⟩ := (hD n).exists_comp_affine hβ0
  obtain ⟨F, hF, hF0, hFq⟩ := (hD n).exists_comp_affine hγ0
  replace hEq := hscale hEq
  replace hFq := hscale hFq
  -- the points of the strip
  have hbound {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
      ‖((D n).toFun z).1‖ ≤ ‖c.start.1‖ + c.length + 1 ∧
        ‖(cotangentLift (C n).map ((D n).toFun z)).1‖ ≤ ‖c.start.1‖ + c.length + 1 := by
    obtain ⟨s, hs, h4⟩ := hn ‖z‖ (norm_pos_iff.2 h0)
    have h5 := h4 z hz (by simp) (by simp; linarith [norm_nonneg z])
    rw [Complex.ofReal_zero, sub_zero] at h5
    have h6 := c.norm_fst_cylinder_le_add hz h0
    have h7 := hn' _ (scaleFibre s (c.cylinder false (halfLog z))) h6
      (smul_ne_zero hs.ne' (c.snd_cylinder_ne_zero h0)) h5
    have h8 {x : Phase} {μ : ℝ} (hx : relDist x (scaleFibre s (c.cylinder false (halfLog z))) ≤ μ) :
        ‖x.1‖ ≤ ‖c.start.1‖ + c.length + μ := by
      have h9 : ‖x.1 - (c.cylinder false (halfLog z)).1‖ ≤ μ :=
        (le_add_of_nonneg_right (by positivity)).trans hx
      linarith [norm_le_norm_add_norm_sub' x.1 (c.cylinder false (halfLog z)).1]
    exact ⟨(h8 h5).trans (by linarith), (h8 h7).trans (by linarith)⟩
  have hscaled {t : ℝ} {z : ℂ} (ht : 0 < t) (hz : z ∈ upperHalf) : (t : ℂ) * z ∈ upperHalf := by
    simpa [upperHalf] using mul_nonneg ht.le hz
  have hpre : cotangentLift (φ n) ⁻¹' (conormalCone (K n) ∪ fibreCone (p n)) =
      conormalCone K₀ ∪ fibreCone p₀ := by
    rw [preimage_union, preimage_cotangentLift_conormalCone (φ n) (hC.map_knot n),
      preimage_cotangentLift_fibreCone (φ n) (hC.map_point n)]
  refine ⟨β n, fun _ => θ, hβ0, ?_, fun z => ?_, fun z hz => ?_, fun a ha => ⟨δ', hδ', ?_⟩,
    δ', hδ', ?_⟩
  · have h4 : {z : ℂ | ∀ a : ℝ, (a : ℂ) ∈ ({0} : Finset ℂ) →
        z ≠ (discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).map (fun _ => θ) a} = {0}ᶜ := by
      ext z
      simp [dilation_map]
    rw [h4]
    have h5 := isCurve_lift (φ n) (hE.isCurve hE0) hpre
    simp only [hEq] at h5
    exact h5
  · refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hpart z) ?_ (norm_nonneg _)
      hM)).trans hsmall'
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg θ)).2 fun _ => le_rfl
  · set t : ℝ := β n * (1 + θ * (1 - bump 0 1 z)) with ht
    have h4 : |t - 1| ≤ |β n - 1| + β n * |θ| := by
      have h5 : t - 1 = (β n - 1) + β n * (θ * (1 - bump 0 1 z)) := by ring
      have h6 : |1 - bump 0 1 z| ≤ 1 := by
        have h7 : bump 0 1 z ≤ 1 := Gluing.bump_le_one
        have h8 : 0 ≤ bump 0 1 z := Gluing.bump_nonneg
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [h5]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_mul, abs_of_pos hβ0]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) h6) hβ0.le
    have h5 : (β n : ℂ) * (discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).map (fun _ => θ) z = t * z := by
      rw [dilation_map]
      push_cast [ht]
      ring
    have h6 : 0 < t := by linarith [(abs_le.1 (h4.trans (hsmall.trans (min_le_right _ _)))).1]
    have h7 := hscaled h6 hz.1
    obtain ⟨h8, h9⟩ := hmove (by simp) hw z hz _ h7 (by
      rw [ScaledHalfPlane.scale_singleton, sub_zero, ← sub_one_mul, norm_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (h4.trans (hsmall.trans (min_le_left _ _))) (norm_nonneg z))
    rw [h5]
    exact htri (hw.fibre_ne_zero _ ⟨h7, h8⟩) (hw.fibre_ne_zero z hz)
      (h3 _ ⟨h7, by simpa using h8⟩) h9
  · obtain rfl : a = 0 := by simpa using ha
    have h4 := isBigO_zero (φ := φ n) (w := w n) hE hE0 (hδ.trans hδ')
      (hrate _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun z hz h0 => ?_) (by simpa only [hEq] using hβ')
      (fun z hz h0 => (hends z hz h0).1) (g := fun z => cotangentLift (φ n).symm ((D n).toFun
        (β n * (discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).map (fun _ => θ) z))) fun z hz h1 => ?_
    · simpa using h4
    · rw [hEq]
      exact (hbound (hscaled hβ0 hz) (mul_ne_zero (mod_cast hβ0.ne') h0)).1
    · have h5 : bump 0 1 z = 1 := Gluing.bump_eq_one one_pos (by simpa using h1)
      rw [dilation_map, h5, sub_self, mul_zero, add_zero, Complex.ofReal_one, one_mul, hEq]
  · refine isBigO_top (φ := φ n) (w := w n) (r := r) hF hF0 (hδ.trans hδ')
      (hrate' _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun z hz h0 => ?_)
      (by simpa only [hFq] using hγ') (fun z hz h0 => (hends z hz h0).2) fun z hz h1 => ?_
    · rw [hFq]
      exact (hbound (hscaled hγ0 hz) (mul_ne_zero (mod_cast hγ0.ne') h0)).2
    · have h5 : bump 0 1 z = 0 := Gluing.bump_eq_zero one_pos (by simpa using h1)
      rw [dilation_map, h5, hFq, sub_zero, mul_one, ← mul_assoc, ← Complex.ofReal_mul,
        show β n * (1 + θ) = γ n by simp [θ, mul_div_cancel₀, hβ0.ne']]

/-- Strips agree over chords of the limit on whose cone all cobordisms are targets. -/
private theorem IsNearTrivial.eventually_isMoved_of_isLimitFamily (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) (hlim : StructureTendsto R' J J₀)
    (hlim' : StructureTendsto R' J' J₀) (hc : c.IsNondegenerate)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) {D D' : ∀ n, (C n).Disc}
    (hD : ∀ n, (D n).IsStrip (c₁ n) (c₀ n)) (hD' : ∀ n, (D' n).IsStrip (c₁ n) (c₀ n)) :
    ∀ᶠ n in atTop, HalfMap.IsMoved ⊥ (D n).isDisc.halfMap (D' n).isDisc.halfMap := by
  choose E hE hE0 hE1 hDE using fun n => (hD n).exists_normal
  choose E' hE' hE0' hE1' hDE' using fun n => (hD' n).exists_normal
  obtain ⟨N, hN⟩ := exists_isRetraction K₀ h₀
  obtain ⟨δ₀, hδ₀, h1⟩ := Gluing.exists_isInvertible_cylinder hJ₀ h₀ hN hc
  obtain ⟨δ₁, hδ₁, hrate⟩ := Gluing.exists_eventually_isRate hK hp h₀ hJ hJ₀ hlim hc hs₀ hl₀
    (‖c.start.1‖ + c.length + 1)
  obtain ⟨δ₂, hδ₂, hrate'⟩ := Gluing.exists_eventually_isRate hK' hp' h₀ hJ' hJ₀ hlim' hc hs₁ hl₁
    (‖c.start.1‖ + c.length + 1)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  rw [lt_min_iff] at hδ'
  obtain ⟨k, B, M, hadm, hinv⟩ := h1 δ ⟨hδ, hδ'.1⟩
  obtain ⟨B', hB⟩ := c.exists_isBoundedMap hJ₀ h₀
  obtain ⟨r, u, hr, hu, huL, hends, hmid, hnear, hdef⟩ :=
    h.exists_joined hC h₀ hN hJ hJ' hJ₀ hs₀ hl₀ hs₁ hl₁ δ
  have hB' : IsBoundedMap (conormalCone K₀ ∪ fibreCone p₀) {0} (max B B')
      fun z => c.cylinder false (halfLog z) := ⟨hB.contDiffOn, hB.fibre_ne_zero,
    fun z hz => (hB.norm_le z hz).trans (le_max_right _ _),
    fun z hz => (hB.gradient_le z hz).trans (le_max_right _ _), hB.boundary⟩
  have hnear' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ (({0} : Finset ℂ) : Set ℂ), ∃ s : ℝ,
      0 < s ∧ jetDist (ScaledHalfPlane.scale {0} z)
        (fun y => scaleFibre s (c.cylinder false (halfLog y))) (u n) z ≤ η := by
    simpa [ScaledHalfPlane.scale_singleton] using hnear
  obtain ⟨η, hη, h2⟩ := Gluing.exists_eventually_eq_of_scaled hδ hC.isFamily
    (isLagrangianCone_union h₀) hN hC.mem hC.mem_limit hC.tendsto isMotion_dilation (by simp) hB'
    (hadm.mono le_rfl (le_max_left _ _)) hinv (by simpa using hu) (by simpa using huL) hnear' hdef
  have h3 {E : ∀ n, (C n).Disc} (hE : ∀ n, (E n).IsStrip (c₁ n) (c₀ n))
      (hE0 : ∀ n i, (E n).puncture i = 0) (hE1 : ∀ n, ‖((E n).toFun Complex.I).2‖ = 1) :=
    h.eventually_isNearCurve hC hK hK' hp hp' h₀ hfin hJ hJ' hJ₀ hlim hlim' hc hs₀ hl₀ hs₁ hl₁ hr hδ
      hδ'.2 ((hnear' (1 / 4) (by norm_num)).mono fun n hn => hB'.of_jetDist_le (by simpa using hu n)
        (by simpa using huL n) hn le_rfl) hends hmid
      (hrate.mono fun n hn T hT => (hn T hT).mono (min_le_left _ _))
      (hrate'.mono fun n hn T hT => (hn T hT).mono (min_le_right _ _)) hE hE0 hE1 hη
  filter_upwards [h2, h3 hE hE0 hE1, h3 hE' hE0' hE1'] with n h2 ⟨β, q, hβ, h4⟩ ⟨β', q', hβ', h5⟩
  obtain ⟨-, h6⟩ := h2 _ _ q q' h4 h5
  refine (HalfMap.isMoved_equivalence _).trans (hDE n) ((HalfMap.isMoved_equivalence _).trans
    (Cobordism.Disc.isMoved_of_eq (div_pos hβ hβ') 0 fun z hz => ?_)
      ((HalfMap.isMoved_equivalence _).symm (hDE' n)))
  have h7 := h6 (β'⁻¹ * z) (by simpa [upperHalf] using (mul_pos (inv_pos.2 hβ') hz).le)
    fun a ha => by
      obtain rfl : a = 0 := by simpa using ha
      have h8 : z ≠ 0 := by rintro rfl; simp at hz
      simpa [dilation_map, hβ'.ne'] using h8
  have h8 := congrArg (cotangentLift (φ n)) h7
  rw [cotangentLift_apply_symm, cotangentLift_apply_symm, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hβ'.ne',
    Complex.ofReal_one, one_mul, ← div_eq_mul_inv] at h8
  rw [← h8, Complex.ofReal_zero, add_zero]

/-- **Thin strips are unique.**  For a cobordism near the trivial one, all strips from a chord above
to a near chord below agree up to the symmetries of the half plane. -/
theorem IsNearTrivial.eventually_isMoved (h : IsNearTrivial C R J₀) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hfin : Finite (LinkChord K₀ p₀)) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) (hlim : StructureTendsto R' J J₀)
    (hlim' : StructureTendsto R' J' J₀) (hc : c.IsNondegenerate)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) :
    ∀ᶠ n in atTop, ∀ D D' : (C n).Disc, D.IsStrip (c₁ n) (c₀ n) → D'.IsStrip (c₁ n) (c₀ n) →
      HalfMap.IsMoved ⊥ D.isDisc.halfMap D'.isDisc.halfMap := by
  by_contra hn
  obtain ⟨ψ, hψ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  push Not at h1
  choose D D' hD hD' hDD' using h1
  have hψ' := hψ.tendsto_atTop
  obtain ⟨N, φ, f, κ, 𝒯, hC⟩ := (h.comp hψ).exists_isLimitFamily
    (fun m V hV => hψ'.eventually (hK m V hV)) (hp.comp hψ') h₀ (fun _ => hJ _) (fun _ => hJ' _) hJ₀
  have hN : Tendsto (fun n => ψ (n + N)) atTop atTop := hψ'.comp (tendsto_add_atTop_nat N)
  obtain ⟨n, hn⟩ := (((h.comp hψ).comp_add N).eventually_isMoved_of_isLimitFamily hC
    (fun m V hV => hN.eventually (hK m V hV)) (fun m V hV => hN.eventually (hK' m V hV))
    (hp.comp hN) (hp'.comp hN) h₀ hfin (fun _ => hJ _) (fun _ => hJ' _) hJ₀ (hlim.comp hN)
    (hlim'.comp hN) hc (hs₀.comp hN) (hl₀.comp hN) (hs₁.comp hN) (hl₁.comp hN)
    (fun n => hD (n + N)) fun n => hD' (n + N)).exists
  exact hDD' (n + N) hn

end KnotContact

end
