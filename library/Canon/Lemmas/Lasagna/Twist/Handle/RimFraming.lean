/-
Framing a handle in a ball so that the ball is crossed along the round unknot.
-/
import Canon.Lemmas.FoamCategories.Kirby.FlatSpotTorus.RimLog
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.GlTwo.Coned.DiagramRegion
import Canon.Lemmas.Lasagna.Twist.Handle.BaseField
import Canon.Lemmas.Lasagna.Twist.Handle.Codes
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Mathlib.Topology.TietzeExtension

/-!
# The framing at the rim of a handle

If a diagram meets a ball in the standard handle, positively at the rim, then the framing along
the rim winds like the field in the slice of the handle, whose image is transverse on the whole
punctured torus: zero times.  So the framing is turned, by an angle that vanishes on the boundary,
into the image of the constant field `e₂` at the rim, and an isotopic diagram crosses the sphere
of the ball along the round unknot.

## Main definitions and results

* `Lasagna.StandardHandle.rimPoint`: the plane of the rim.
* `Lasagna.Surface.rim_mem_frames_or`: the two senses of the rim.
* `Lasagna.Diagram.exists_crosses_rim`: the isotopic diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Bundle Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace StandardHandle

/-- The point of the plane of the rim with a complex coordinate. -/
def rimPoint : ℂ →L[ℝ] E4 :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

theorem rimPoint_apply (z : ℂ) : rimPoint z = !₂[z.re, z.im, 0, 0] := by
  ext i; fin_cases i <;> simp [rimPoint]

theorem norm_rimPoint (z : ℂ) : ‖rimPoint z‖ = ‖z‖ := by
  rw [rimPoint_apply, EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
  simp [Fin.sum_univ_four, sq]

theorem rimPoint_mem_carrier {z : ℂ} (h : 1 / 2 ≤ ‖z‖) (h' : ‖z‖ ≤ 1) :
    rimPoint z ∈ carrier :=
  (mem_carrier_iff_of_half_le (by rwa [norm_rimPoint])).2
    ⟨by rwa [norm_rimPoint], by simp [rimPoint_apply], by simp [rimPoint_apply]⟩

/-- The field in the slice rises by `10` at the rim. -/
theorem sliceField_rimPoint_two {z : ℂ} (hz : ‖z‖ = 1) : sliceField (rimPoint z) 2 = 10 := by
  have h0 : rimPoint z ≠ 0 := fun h => one_ne_zero (hz.symm.trans
    ((norm_rimPoint z).symm.trans ((congrArg norm h).trans norm_zero)))
  set y := uninvert (rimPoint z) with hy
  have hys := uninvert_ne_spot h0
  have hn : ‖y - spot‖ = 1 / 10 := by rw [hy, norm_uninvert_sub, norm_rimPoint, hz]; norm_num
  have h2 : y 2 = 1 := by simp [hy, uninvert, spot, rimPoint_apply]
  have hc : DifferentiableAt ℝ (fun x : E4 => (10 * ‖x - spot‖ ^ 2)⁻¹) y :=
    ((contDiffAt_const.mul (((contDiffAt_id (n := (1 : ℕ∞))).sub contDiffAt_const).norm_sq ℝ)).inv
      (show (10 : ℝ) * ‖y - spot‖ ^ 2 ≠ 0 by rw [hn]; norm_num)).differentiableAt (by simp)
  have h : HasFDerivAt invert _ y := hc.hasFDerivAt.smul ((hasFDerivAt_id y).sub_const spot)
  rw [sliceField, ← hy, h.fderiv]
  simp [h2, hn, rising, spot_apply]
  norm_num

/-- Two vectors of the plane of the rim span it. -/
theorem rimPoint_eq_combination {z : ℂ} (hz : z ≠ 0) (η : ℂ) :
    rimPoint η = (η / z).re • rimPoint z + (η / z).im • rimPoint (Complex.I * z) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  calc η = (η / z) * z := (div_mul_cancel₀ η hz).symm
    _ = ((η / z).re + (η / z).im * Complex.I) * z := by rw [Complex.re_add_im]
    _ = _ := by
      simp only [Complex.real_smul]
      ring

end StandardHandle

/-- Tangent vectors of the sphere of a ball. -/
theorem Ball.tangentMap_sphereMap_eq (b : Ball (Manifold.Orientation.euclidean 4))
    (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    tangentMap (𝓡 3) (𝓡 4) b.sphereMap v =
      ⟨b.toFun v.proj, fderiv ℝ b.toFun v.proj (sphereVec v)⟩ := by
  obtain ⟨U, hU, hUc, hb, -⟩ := b.exists_open'
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : DifferentiableAt ℝ b.toFun (v.proj : E4) :=
    ((contMDiffOn_iff_contDiffOn.1 hb).contDiffAt
      (hU.mem_nhds (hUc (sphere_subset_closedBall v.proj.2)))).differentiableAt (by simp)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 4) (b.toFun ∘ Subtype.val) v.proj v.2 = _
  rw [mfderiv_comp v.proj hd.mdifferentiableAt
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

namespace Surface

open StandardHandle

/-- **The tangent plane at the rim.**  If a ball puts the standard handle on a surface, it puts
the plane of the rim into the tangent planes at the rim. -/
theorem fderiv_rimPoint_mem_span (S : Surface (𝓡 4) E4)
    (b : Ball (Manifold.Orientation.euclidean 4))
    (hsub : b.toFun '' StandardHandle.carrier ⊆ S.carrier)
    {z : ℂ} (hz : ‖z‖ = 1) {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4}
    (hq : q ∈ S.frames) (hqp : q.1.proj = b.toFun (rimPoint z)) (η : ℂ) :
    fderiv ℝ b.toFun (rimPoint z) (rimPoint η) ∈
      Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
  obtain ⟨U, hU, hUc, hb, -⟩ := b.exists_open'
  set D : E4 → E4 →L[ℝ] E4 := fderiv ℝ b.toFun
  have hbd : HasFDerivAt b.toFun (D (rimPoint z)) (rimPoint z) :=
    (((contMDiffOn_iff_contDiffOn.1 hb).contDiffAt (hU.mem_nhds (hUc
      (mem_closedBall_zero_iff.2 (by rw [norm_rimPoint, hz]))))).differentiableAt
        (by simp)).hasFDerivAt
  have hHS : ∀ p ∈ StandardHandle.carrier, b.toFun p ∈ S.carrier := fun p hp =>
    hsub (mem_image_of_mem _ hp)
  have h1 : D (rimPoint z) (rimPoint z) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    refine S.mem_span_frames_of_hasDerivWithinAt (γ := fun s : ℝ => b.toFun (rimPoint (s • z)))
      (t := 1) (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)
      ⟨by norm_num, le_rfl⟩ ?_ (fun s hs => hHS _ (rimPoint_mem_carrier ?_ ?_)) hq (by simpa)
    · have h := rimPoint.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
      rw [one_smul] at h
      exact ((show HasFDerivAt b.toFun (D (rimPoint z)) (rimPoint ((1 : ℝ) • z)) by
        rw [one_smul]; exact hbd).comp_hasDerivAt (1 : ℝ) h).hasDerivWithinAt
    · rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]
      exact hs.1
    · rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]
      exact hs.2
  have h2 : D (rimPoint z) (rimPoint (Complex.I * z)) ∈
      Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    refine S.mem_span_frames_of_hasDerivWithinAt
      (γ := fun s : ℝ => b.toFun (rimPoint (Complex.exp (s * Complex.I) * z))) (t := 0)
      uniqueDiffWithinAt_univ (mem_univ 0) ?_
      (fun s _ => hHS _ (rimPoint_mem_carrier ?_ ?_)) hq (by simpa)
    · have he : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * z) (Complex.I * z) 0 := by
        simpa using
          ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.mul_const z)
      refine ((show HasFDerivAt b.toFun (D (rimPoint z))
        (rimPoint (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * z)) by
          simpa using hbd).comp_hasDerivAt (0 : ℝ)
        (rimPoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he)).hasDerivWithinAt
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hz]; norm_num
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hz]
  rw [rimPoint_eq_combination (z := z) (norm_ne_zero_iff.1 (by rw [hz]; norm_num)) η, map_add,
    map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- At the rim point `e₀` the pair (radial, direction of the unknot) or that with the direction
reversed is positive. -/
theorem rim_mem_frames_or (S : Surface (𝓡 4) E4)
    (b : Ball (Manifold.Orientation.euclidean 4))
    (hsub : b.toFun '' StandardHandle.carrier ⊆ S.carrier) :
    ∀ D : E4 →L[ℝ] E4, D = fderiv ℝ b.toFun (rimPoint 1) →
      ((⟨b.toFun (rimPoint 1), D (rimPoint 1)⟩ : TangentBundle (𝓡 4) E4),
        (⟨b.toFun (rimPoint 1), D (rimPoint Complex.I)⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames ∨
      ((⟨b.toFun (rimPoint 1), D (rimPoint 1)⟩ : TangentBundle (𝓡 4) E4),
        (⟨b.toFun (rimPoint 1), -D (rimPoint Complex.I)⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames := by
  rintro D rfl
  obtain ⟨U, V, gb, -, hUc, -, -, -, -, -, -, hDg, -⟩ := GlTwo.exists_ballInverse b
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hp := rimPoint_mem_carrier (z := 1) (by rw [h1]; norm_num) h1.le
  have hx := hsub (mem_image_of_mem b.toFun hp)
  obtain ⟨W, T₁, T₂, hW, -, -, hT⟩ := S.exists_local_frames hx
  have hq := hT _ ⟨hx, mem_of_mem_nhds hW⟩
  obtain ⟨v, hvc, hvn, hvt⟩ := S.exists_framingField
  obtain ⟨m, -, hm⟩ := S.exists_partner hvc hvt
  have he := S.fderiv_rimPoint_mem_span b hsub h1 hq rfl
  have hinj : ∀ w, fderiv ℝ gb (b.toFun (rimPoint 1)) (fderiv ℝ b.toFun (rimPoint 1) w) = w :=
    hDg _ (hUc (mem_closedBall_zero_iff.2 (by rw [norm_rimPoint, h1])))
  have hne := vol_ne_zero_of_mem_span (hm _ hq).ne' (he 1) (he Complex.I) fun α β hαβ => by
    simp only [← map_smul, ← map_add] at hαβ
    have h := congrArg (fderiv ℝ gb (b.toFun (rimPoint 1))) hαβ
    rw [hinj, map_zero] at h
    have h' := congrArg norm h
    rw [norm_rimPoint, norm_zero, norm_eq_zero] at h'
    exact ⟨by simpa using congrArg Complex.re h', by simpa using congrArg Complex.im h'⟩
  rcases hne.lt_or_gt with hlt | hgt
  · refine .inr (mem_frames_of_vol_pos hm hq rfl (he 1) (Submodule.neg_mem _ (he _)) ?_)
    refine lt_of_lt_of_eq (neg_pos.2 hlt) ?_
    simp only [Lasagna.vol_eq, PiLp.neg_apply]
    ring
  · exact .inl (mem_frames_of_vol_pos hm hq rfl (he 1) (he _) hgt)

end Surface

namespace Diagram

open StandardHandle

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **A handle is crossed along the round unknot.**  Let the surface meet the ball `b` in the
standard handle, off the boundary, with (radial, direction of the unknot) positive at the rim
point `e₀`, and let a smooth field extend the framing on the boundary.  Then a diagram with the
same points and bases, isotopic rel boundary, crosses the sphere of `b` along the round unknot. -/
theorem exists_crosses_rim (E : Diagram L T) (b : Ball (Manifold.Orientation.euclidean 4))
    (hin : E.surface.carrier ∩ b.image = b.toFun '' StandardHandle.carrier)
    (hdis : Disjoint b.image E.surface.boundary)
    {O : Set E4} {u : E4 → E4} (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O)
    (hub : ∀ x ∈ E.surface.boundary, x ∈ O ∧
      (⟨x, u x⟩ : TangentBundle (𝓡 4) E4) ∈ E.surface.normal)
    (hor : ((⟨b.toFun (rimPoint 1), fderiv ℝ b.toFun (rimPoint 1) (rimPoint 1)⟩ :
        TangentBundle (𝓡 4) E4),
      (⟨b.toFun (rimPoint 1), fderiv ℝ b.toFun (rimPoint 1) (rimPoint Complex.I)⟩ :
        TangentBundle (𝓡 4) E4)) ∈ E.surface.frames) :
    ∃ E' : Diagram L T, E'.ball = E.ball ∧ E'.surface.carrier = E.surface.carrier ∧
      E'.surface.frames = E.surface.frames ∧ E.IsIsotopicRel E' ∧
      E'.surface.Crosses b roundUnknot := by
  obtain ⟨U, V, gb, hU, hUc, hV, hVU, hbs, hgs, hgb, hbg, hDg, -⟩ := GlTwo.exists_ballInverse b
  set S := E.surface
  set D : E4 → E4 →L[ℝ] E4 := fderiv ℝ b.toFun
  have hbd : ∀ p ∈ U, HasFDerivAt b.toFun (D p) p := fun p hp =>
    ((hbs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hDc : ContDiffOn ℝ ∞ D U := hbs.fderiv_of_isOpen hU (by simp)
  have hbV : ∀ p ∈ U, b.toFun p ∈ V := fun p hp => hVU ▸ mem_image_of_mem _ hp
  have hHU : StandardHandle.carrier ⊆ U := fun z hz =>
    hUc (mem_closedBall_zero_iff.2 (mem_carrier_iff.1 hz).2.1)
  have hHS : ∀ z ∈ StandardHandle.carrier, b.toFun z ∈ S.carrier := fun z hz =>
    (hin.symm.subset (mem_image_of_mem _ hz)).1
  have hframe : ∀ x ∈ S.carrier, ∃ q ∈ S.frames, q.1.proj = x := fun x hx => by
    obtain ⟨W, T₁, T₂, hW, -, -, hT⟩ := S.exists_local_frames hx
    exact ⟨_, hT x ⟨hx, mem_of_mem_nhds hW⟩, rfl⟩
  -- the tangent plane at a point of the rim
  have hrimU : ∀ z : ℂ, ‖z‖ = 1 → rimPoint z ∈ U := fun z hz =>
    hHU (rimPoint_mem_carrier (by rw [hz]; norm_num) hz.le)
  have hspan : ∀ z : ℂ, ‖z‖ = 1 → ∀ q ∈ S.frames, q.1.proj = b.toFun (rimPoint z) → ∀ η : ℂ,
      D (rimPoint z) (rimPoint η) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) :=
    fun z hz q hq hqp η => Surface.fderiv_rimPoint_mem_span S b
      (fun x hx => (hin.symm.subset hx).1) hz hq hqp η
  -- a point of the handle is inside or on the rim
  have hsplit : ∀ p ∈ StandardHandle.carrier, ‖p‖ < 1 ∨ ∃ z : ℂ, ‖z‖ = 1 ∧ p = rimPoint z := by
    intro p hp
    rcases (mem_carrier_iff.1 hp).2.1.lt_or_eq with h | h
    · exact .inl h
    obtain ⟨-, h2, h3⟩ := (mem_carrier_iff_of_half_le (by rw [h]; norm_num)).1 hp
    refine .inr ⟨⟨p 0, p 1⟩, ?_, ?_⟩
    · rw [← norm_rimPoint, ← h]
      congr 1
      ext i; fin_cases i <;> simp [rimPoint_apply, h2, h3]
    · ext i; fin_cases i <;> simp [rimPoint_apply, h2, h3]
  -- the image of the field in the slice is off the surface
  have hoff : ∀ p ∈ StandardHandle.carrier, ∀ q ∈ S.frames, q.1.proj = b.toFun p →
      D p (sliceField p) ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro p hp q hq hqp hmem
    obtain ⟨α, β, e⟩ := Submodule.mem_span_pair.1 hmem
    rcases hsplit p hp with hlt | ⟨z, hz, rfl⟩
    · set F : E4 → ℝ := torusEq ∘ uninvert
      have hFd : DifferentiableAt ℝ F p := (contDiff_torusEq.contDiffAt.comp p
        (contDiffAt_uninvert (mem_carrier_iff.1 hp).1)).differentiableAt (by simp)
      have hx : q.1.proj ∈ V := hqp ▸ hbV p (hHU hp)
      have hgx : gb q.1.proj = p := hqp ▸ hgb p (hHU hp)
      have hgd := (hgs.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
      have hzero : ∀ᶠ x in 𝓝 q.1.proj, x ∈ S.carrier → (F ∘ gb) x = 0 := by
        have hcont := (hgs.continuousOn.continuousAt (hV.mem_nhds hx))
        filter_upwards [hV.mem_nhds hx, hcont.norm.eventually (gt_mem_nhds (hgx.symm ▸ hlt))]
          with x hxV hxn hxS
        obtain ⟨p', hp', hxe⟩ := hin.subset
          ⟨hxS, gb x, mem_closedBall_zero_iff.2 (le_of_lt hxn), hbg x hxV⟩
        show torusEq (uninvert (gb x)) = 0
        rw [← hxe, hgb p' (hHU hp')]
        exact (mem_carrier_iff.1 hp').2.2.2
      have hk := S.fderiv_frames_eq_zero hq (f := F ∘ gb)
        ((show DifferentiableAt ℝ F (gb q.1.proj) by rw [hgx]; exact hFd).comp _ hgd) hzero
      rw [fderiv_comp _ (by rw [hgx]; exact hFd) hgd, hgx] at hk
      have hpos := fderiv_torusEq_uninvert_sliceField_pos hp
      rw [← hDg p (hHU hp) (sliceField p), ← hqp] at hpos
      change 0 < fderiv ℝ F p (fderiv ℝ gb q.1.proj (D p (sliceField p))) at hpos
      have e' : α • fibreVec q.1 + β • fibreVec q.2 = D p (sliceField p) := e
      rw [← e', map_add, map_smul, map_smul, map_add, map_smul, map_smul] at hpos
      have k1 : fderiv ℝ F p (fderiv ℝ gb q.1.proj (fibreVec q.1)) = 0 := hk.1
      have k2 : fderiv ℝ F p (fderiv ℝ gb q.1.proj (fibreVec q.2)) = 0 := hk.2
      rw [k1, k2] at hpos
      simp at hpos
    · set w := sliceField (rimPoint z)
      -- the three images are independent
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; norm_num)
      have hinj : Injective (D (rimPoint z)) := fun v v' h => by
        rw [← hDg _ (hrimU z hz) v, ← hDg _ (hrimU z hz) v']
        exact congrArg _ h
      have hli : LinearIndependent ℝ
          ![D (rimPoint z) (rimPoint z), D (rimPoint z) (rimPoint (Complex.I * z))] := by
        refine LinearIndependent.pair_iff.2 fun s t hst => ?_
        simp only [← map_smul, ← map_add] at hst
        have h' : rimPoint (s • z + t • (Complex.I * z)) = 0 := hinj (hst.trans (map_zero _).symm)
        have h'' : (s + t * Complex.I) * z = 0 := by
          have := congrArg norm h'
          rw [norm_rimPoint, norm_zero, norm_eq_zero] at this
          rw [← this, Complex.real_smul, Complex.real_smul]
          ring
        have h3 := (mul_eq_zero.1 h'').resolve_right hz0
        exact ⟨by simpa using congrArg Complex.re h3, by simpa using congrArg Complex.im h3⟩
      have heq : Submodule.span ℝ (range
          ![D (rimPoint z) (rimPoint z), D (rimPoint z) (rimPoint (Complex.I * z))]) =
          Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
        refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
        · rintro _ ⟨k, rfl⟩
          fin_cases k
          exacts [hspan z hz q hq hqp _, hspan z hz q hq hqp _]
        · rw [finrank_span_eq_card hli, Fintype.card_fin]
          have hset : ({fibreVec q.1, fibreVec q.2} : Set E4) =
              range ![fibreVec q.1, fibreVec q.2] := by simp [Set.pair_comm]
          have hle := finrank_range_le_card (R := ℝ) ![fibreVec q.1, fibreVec q.2]
          rw [Set.finrank, ← hset, Fintype.card_fin] at hle
          exact hle
      rw [← heq, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
        singleton_union, Submodule.mem_span_pair] at hmem
      obtain ⟨s, t, hst⟩ := hmem
      simp only [← map_smul, ← map_add] at hst
      have h2 : rimPoint (s • z + t • (Complex.I * z)) 2 = w 2 :=
        congrArg (fun v : E4 => v 2) (hinj hst)
      rw [show w 2 = 10 from sliceField_rimPoint_two hz, rimPoint_apply] at h2
      simp at h2
  -- the framing and its partner
  obtain ⟨v, hvc, hvn, hvt⟩ := S.exists_framingField
  obtain ⟨m, hms, hm⟩ := S.exists_partner hvc hvt
  have hmc : ContinuousOn m S.carrier := hms.continuous.continuousOn
  have huv : ∀ x ∈ S.boundary, v x = u x := fun x hx => by
    have h := (hub x hx).2
    rw [hvn] at h
    obtain ⟨y, -, hy⟩ := h
    obtain rfl : y = x := congrArg Bundle.TotalSpace.proj hy
    exact eq_of_heq (Bundle.TotalSpace.mk.inj hy).2
  -- the code of the field in the slice
  have hKc : IsCompact (b.toFun '' StandardHandle.carrier) :=
    isCompact_carrier.image_of_continuousOn (hbs.continuousOn.mono hHU)
  have hKV : b.toFun '' StandardHandle.carrier ⊆ V := fun _ ⟨p, hp, e⟩ => e ▸ hbV p (hHU hp)
  have hfield : ContinuousOn (fun x => D (gb x) (sliceField (gb x)))
      (b.toFun '' StandardHandle.carrier) := by
    have hmaps : MapsTo gb (b.toFun '' StandardHandle.carrier) StandardHandle.carrier :=
      fun _ ⟨p, hp, e⟩ => e ▸ (hgb p (hHU hp)).symm ▸ hp
    exact (hDc.continuousOn.comp (hgs.continuousOn.mono hKV) fun x hx => hHU (hmaps hx)).clm_apply
      (continuousOn_sliceField.comp (hgs.continuousOn.mono hKV) hmaps)
  obtain ⟨hext, hhext⟩ := ContinuousMap.exists_restrict_eq hKc.isClosed
    ⟨_, hfield.domRestrict⟩
  have hhv : ∀ p ∈ StandardHandle.carrier, hext (b.toFun p) = D p (sliceField p) := fun p hp => by
    have h : hext (b.toFun p) = D (gb (b.toFun p)) (sliceField (gb (b.toFun p))) :=
      DFunLike.congr_fun hhext ⟨_, mem_image_of_mem _ hp⟩
    rw [h, hgb p (hHU hp)]
  obtain ⟨g, hgc, hg⟩ := S.exists_code hm (v := hext) hvc hmc hext.continuous.continuousOn
  have hg0 : ∀ p ∈ StandardHandle.carrier, g (b.toFun p) ≠ 0 := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := hframe _ (hHS p hp)
    rw [← hqp]
    refine hg.ne_zero hq ?_
    rw [hqp, hhv p hp]
    exact hoff p hp q hq hqp
  -- its logarithm along the rim
  let slice : FoamCat.FlatSpotTorus.punctured → E4 := fun y =>
    !₂[y.1.1.1, y.1.1.2.1, y.1.1.2.2, 0]
  have hslice : ∀ y, slice y ∈ torusSet ∧ 1 / 10 ≤ ‖slice y - spot‖ := fun y => by
    refine ⟨⟨by simp [slice], ?_⟩, ?_⟩
    · rw [torusEq_eq]
      exact y.1.2
    · refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      have := y.2
      simp only [FoamCat.FlatSpotTorus.punctured, mem_ofPred_eq] at this
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, slice, spot]
      linarith
  have hslicec : Continuous slice := by
    have hy : Continuous fun y : FoamCat.FlatSpotTorus.punctured => y.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [hy.fst, hy.snd.fst, hy.snd.snd, continuous_const]
  have hinvc : ContinuousOn (fun y => b.toFun (StandardHandle.invert y))
      {y | y ∈ torusSet ∧ 1 / 10 ≤ ‖y - spot‖} := fun y hy =>
    ((hbs.continuousOn.continuousAt (hU.mem_nhds (hHU (mem_image_of_mem _ hy)))).comp
      (contDiffAt_invert (ne_spot_of_far hy.2)).continuousAt).continuousWithinAt
  obtain ⟨l, hlc, hl⟩ := FoamCat.FlatSpotTorus.exists_log_rim
    (fun y => g (b.toFun (StandardHandle.invert (slice y))))
    (hgc.comp_continuous (hinvc.comp_continuous hslicec hslice)
      fun y => hHS _ (mem_image_of_mem _ (hslice y)))
    fun y => hg0 _ (mem_image_of_mem _ (hslice y))
  obtain ⟨lc, hlce⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := (0 : ℂ)) (ε := 1))
    ⟨l, hlc⟩
  have hlog : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (lc z) = g (b.toFun (rimPoint z)) := fun z hz => by
    have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
    rw [show lc z = l ⟨z, hzs⟩ from DFunLike.congr_fun hlce ⟨z, hzs⟩, hl]
    congr 2
    have hrim : slice (FoamCat.FlatSpotTorus.rim ⟨z, hzs⟩) =
        !₂[2 + z.re / 10, z.im / 10, 1, 0] := rfl
    have hn : ‖(!₂[2 + z.re / 10, z.im / 10, 1, 0] : E4) - spot‖ ^ 2 = 1 / 100 := by
      have h1 : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spot]
      nlinarith
    rw [hrim, StandardHandle.invert, hn]
    ext i; fin_cases i <;> simp [rimPoint_apply, spot] <;> ring
  -- the angle
  set R : Set E4 := (fun z => b.toFun (rimPoint z)) '' sphere (0 : ℂ) 1
  have hRim : R ⊆ b.image := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2
      (by rw [norm_rimPoint, mem_sphere_zero_iff_norm.1 hz]))
  have hRc : IsCompact R := (isCompact_sphere 0 1).image_of_continuousOn
    (hbs.continuousOn.comp rimPoint.continuous.continuousOn
      fun z hz => hrimU z (mem_sphere_zero_iff_norm.1 hz))
  have hBc : IsClosed S.boundary := by
    obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, -, -, -, -, -, -, hb, -, -⟩ := S.exists_parametrization'
    rw [hb]
    exact (((𝓡∂ 2).isClosed_boundary (M := X) (n := ∞) (by simp)).isCompact.image
      hi.continuous).isClosed
  have hdisR : Disjoint S.boundary R := (hdis.mono_left hRim).symm
  classical
  let θ₀ : E4 → ℝ := fun x => if x ∈ R then (lc ⟨gb x 0, gb x 1⟩).im else 0
  have hθ₀ : ContinuousOn θ₀ (S.boundary ∪ R) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hBc hRc.isClosed
    · exact continuousOn_const.congr fun x hx =>
        if_neg (fun h => hdisR.ne_of_mem hx h rfl)
    · refine ContinuousOn.congr ?_ fun x hx => if_pos hx
      refine Complex.continuous_im.comp_continuousOn (lc.continuous.comp_continuousOn ?_)
      have hgR : ContinuousOn gb R := hgs.continuousOn.mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact hbV _ (hrimU z (mem_sphere_zero_iff_norm.1 hz)))
      exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (((contDiff_coord 0).continuous.comp_continuousOn hgR).prodMk
          ((contDiff_coord 1).continuous.comp_continuousOn hgR))
  obtain ⟨θ, hθ⟩ := ContinuousMap.exists_restrict_eq (hBc.union hRc.isClosed)
    ⟨_, hθ₀.domRestrict⟩
  have hθeq : ∀ x ∈ S.boundary ∪ R, θ x = θ₀ x := fun x hx => DFunLike.congr_fun hθ ⟨x, hx⟩
  -- the prescribed field
  obtain ⟨O₁, O₂, hO₁, hO₂, hB₁, hR₂, hO₁₂⟩ :=
    normal_separation hBc hRc.isClosed hdisR
  let w : E4 → E4 := fun x =>
    if x ∈ O₁ then u x else D (gb x) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
  have hw : ContDiffOn ℝ ∞ w ((O₁ ∩ O) ∪ (O₂ ∩ (V ∩ gb ⁻¹' U))) := by
    have hW : IsOpen (V ∩ gb ⁻¹' U) := hgs.continuousOn.isOpen_inter_preimage hV hU
    refine ContDiffOn.union_of_isOpen ?_ ?_ (hO₁.inter hO) (hO₂.inter hW)
    · exact (hu.mono inter_subset_right).congr fun x hx => if_pos hx.1
    · refine (((hDc.comp (hgs.mono inter_subset_left) fun x hx => hx.2).mono
        inter_subset_right).clm_apply contDiffOn_const).congr fun x hx =>
          if_neg fun h => hO₁₂.ne_of_mem h hx.1 rfl
  have hwR : ∀ z : ℂ, ‖z‖ = 1 → w (b.toFun (rimPoint z)) =
      D (rimPoint z) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := fun z hz => by
    have hmem : b.toFun (rimPoint z) ∈ R := mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
    simp only [w]
    rw [if_neg fun h => hO₁₂.ne_of_mem h (hR₂ hmem) rfl, hgb _ (hrimU z hz)]
  have hwA : ∀ q ∈ S.frames, q.1.proj ∈ S.boundary ∪ R → ∃ a c r : ℝ, 0 < r ∧
      w q.1.proj = a • fibreVec q.1 + c • fibreVec q.2 +
        r • Surface.turnField v m θ q.1.proj := by
    rintro q hq (hx | ⟨z, hz, hqp⟩)
    · refine ⟨0, 0, 1, one_pos, ?_⟩
      have h0 : θ q.1.proj = 0 := by
        rw [hθeq _ (.inl hx)]; exact if_neg fun h => hdisR.ne_of_mem hx h rfl
      simp [w, if_pos (hB₁ hx), Surface.turnField, h0, huv _ hx]
    · have hz1 := mem_sphere_zero_iff_norm.1 hz
      have hp := rimPoint_mem_carrier (by rw [hz1]; norm_num) hz1.le
      have hθz : θ q.1.proj = (lc z).im := by
        rw [hθeq _ (.inr ⟨z, hz, hqp⟩)]
        simp only [θ₀, ← hqp]
        rw [if_pos (mem_image_of_mem _ hz), hgb _ (hrimU z hz1)]
        simp [rimPoint_apply]
      obtain ⟨α, β, hαβ⟩ := hg q hq
      set p := sliceField (rimPoint z)
      obtain ⟨a', c', he'⟩ := Submodule.mem_span_pair.1 (hspan z hz1 q hq hqp.symm ⟨p 0, p 1⟩)
      refine ⟨(1 / 10) * (α - a'), (1 / 10) * (β - c'), (1 / 10) * Real.exp (lc z).re,
        by positivity, ?_⟩
      have hsum : p =
          rimPoint ⟨p 0, p 1⟩ + (10 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
        have h2 : p 2 = 10 := sliceField_rimPoint_two hz1
        have h3 : p 3 = 0 := sliceField_three hp
        ext i
        fin_cases i <;> simp [rimPoint_apply, h2, h3]
      have hcode : g q.1.proj = Complex.exp (lc z) := by rw [hlog z hz1, ← hqp]
      rw [hcode, Complex.exp_re, Complex.exp_im] at hαβ
      rw [← hqp, hhv _ hp] at hαβ
      rw [← hqp, hwR z hz1]
      have hDp : D (rimPoint z) p = D (rimPoint z) (rimPoint ⟨p 0, p 1⟩) +
          (10 : ℝ) • D (rimPoint z) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
        conv_lhs => rw [hsum]
        rw [map_add, map_smul]
      have he'' : a' • fibreVec q.1 + c' • fibreVec q.2 =
          D (rimPoint z) (rimPoint ⟨p 0, p 1⟩) := he'
      rw [hDp, ← he''] at hαβ
      have h10 : ∀ X : E4, X = (1 / 10 : ℝ) • ((10 : ℝ) • X) := fun X => by
        rw [smul_smul]; norm_num
      rw [h10 (D (rimPoint z) _), eq_sub_of_add_eq' hαβ]
      simp only [Surface.turnField, ← hθz, hqp]
      module
  have hbA : ∀ x ∈ S.boundary, x ∈ S.boundary ∪ R ∧ w x = v x := fun x hx =>
    ⟨.inl hx, by simp [w, if_pos (hB₁ hx), huv x hx]⟩
  obtain ⟨N, E', -, hNA, hEb, hEc, -, hEf, hEn, -, hiso⟩ := E.exists_prescribed hvn hvc hm hmc
    θ.continuous.continuousOn
    (fun x hx => (hθeq x (.inl hx)).trans (if_neg fun h => hdisR.ne_of_mem hx h rfl))
    (hBc.union hRc.isClosed) ((hO₁.inter hO).union (hO₂.inter
      (hgs.continuousOn.isOpen_inter_preimage hV hU)))
    (union_subset_union (fun x hx => ⟨hB₁ hx, (hub x hx).1⟩) (by
      rintro _ ⟨z, hz, rfl⟩
      have hzU := hrimU z (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨hR₂ (mem_image_of_mem _ hz), hbV _ hzU, by
        show gb _ ∈ U
        rw [hgb _ hzU]; exact hzU⟩))
    hw hwA hbA
  refine ⟨E', hEb, hEc, hEf, hiso, ?_⟩
  -- the round unknot
  have hcirc : ∀ t : ℝ, ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4) =
      rimPoint (Complex.exp (t * Complex.I)) := fun t => by
    rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply, rimPoint_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hone : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  refine ⟨?_, ?_, ?_⟩
  · rw [hEc]
    ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      obtain ⟨p', hp', he⟩ := hin.subset ⟨hx, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
      have hpU : (p : E4) ∈ U := hUc (sphere_subset_closedBall p.2)
      have hpe : p' = (p : E4) := by
        rw [← hgb p' (hHU hp'), he]
        exact hgb _ hpU
      subst hpe
      rcases hsplit _ hp' with h | ⟨z, hz, hpz⟩
      · exact absurd (mem_sphere_zero_iff_norm.1 p.2) h.ne
      refine ⟨p, ⟨_, ⟨z.arg, 1, one_pos, rfl⟩, ?_⟩, rfl⟩
      refine Subtype.ext ?_
      show ((Knot.SphereTube.greatCircle 0 z.arg : sphere (0 : E4) 1) : E4) = _
      rw [hcirc, hpz]
      congr 1
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, Complex.ofReal_one, one_mul]
    · rintro ⟨p, ⟨_, ⟨t, c, -, rfl⟩, rfl⟩, rfl⟩
      refine ⟨?_, mem_range_self _⟩
      show b.toFun ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4) ∈ _
      rw [hcirc]
      exact hHS _ (rimPoint_mem_carrier (by rw [hone]; norm_num) (hone t).le)
  · -- the bases along the rim have one sign
    have hne : ∀ t : ℝ, vol (D (rimPoint (Complex.exp (t * Complex.I)))
          (rimPoint (Complex.exp (t * Complex.I))))
        (D (rimPoint (Complex.exp (t * Complex.I)))
          (rimPoint (Complex.I * Complex.exp (t * Complex.I))))
        (v (b.toFun (rimPoint (Complex.exp (t * Complex.I)))))
        (m (b.toFun (rimPoint (Complex.exp (t * Complex.I))))) ≠ 0 := by
      intro t
      set z := Complex.exp (t * Complex.I)
      have hp := rimPoint_mem_carrier (z := z) (by rw [hone]; norm_num) (hone t).le
      obtain ⟨q, hq, hqp⟩ := hframe _ (hHS _ hp)
      refine vol_ne_zero_of_mem_span ((hqp ▸ hm q hq).ne') (hspan z (hone t) q hq hqp z)
        (hspan z (hone t) q hq hqp _) fun a c hac => ?_
      simp only [← map_smul, ← map_add] at hac
      have h0 := congrArg (fderiv ℝ gb (b.toFun (rimPoint z))) hac
      rw [hDg _ (hrimU z (hone t)), map_zero] at h0
      have h1 := congrArg norm h0
      rw [norm_rimPoint, norm_zero, norm_eq_zero] at h1
      have h2 : ((a : ℂ) + c * Complex.I) * z = 0 := by
        rw [← h1, Complex.real_smul, Complex.real_smul]; ring
      have h3 := (mul_eq_zero.1 h2).resolve_right (Complex.exp_ne_zero _)
      exact ⟨by simpa using congrArg Complex.re h3, by simpa using congrArg Complex.im h3⟩
    have hcont : Continuous fun t : ℝ => vol (D (rimPoint (Complex.exp (t * Complex.I)))
          (rimPoint (Complex.exp (t * Complex.I))))
        (D (rimPoint (Complex.exp (t * Complex.I)))
          (rimPoint (Complex.I * Complex.exp (t * Complex.I))))
        (v (b.toFun (rimPoint (Complex.exp (t * Complex.I)))))
        (m (b.toFun (rimPoint (Complex.exp (t * Complex.I))))) := by
      rw [← continuousOn_univ]
      have hz : Continuous fun t : ℝ => Complex.exp (t * Complex.I) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      have hzU : MapsTo (fun t : ℝ => rimPoint (Complex.exp (t * Complex.I))) univ U :=
        fun t _ => hrimU _ (hone t)
      have hD := hDc.continuousOn.comp (rimPoint.continuous.comp hz).continuousOn hzU
      have hbz := hbs.continuousOn.comp (rimPoint.continuous.comp hz).continuousOn hzU
      refine continuousOn_vol (hD.clm_apply (rimPoint.continuous.comp hz).continuousOn)
        (hD.clm_apply (rimPoint.continuous.comp (continuous_const.mul hz)).continuousOn)
        (hvc.comp hbz fun t _ => ?_) (hms.continuous.comp_continuousOn hbz)
      exact hHS _ (rimPoint_mem_carrier (by rw [hone]; norm_num) (hone t).le)
    have hpos : ∀ t : ℝ, 0 < vol (D (rimPoint (Complex.exp (t * Complex.I)))
          (rimPoint (Complex.exp (t * Complex.I))))
        (D (rimPoint (Complex.exp (t * Complex.I)))
          (rimPoint (Complex.I * Complex.exp (t * Complex.I))))
        (v (b.toFun (rimPoint (Complex.exp (t * Complex.I)))))
        (m (b.toFun (rimPoint (Complex.exp (t * Complex.I))))) := by
      intro t
      by_contra hle
      have h0 := hm _ hor
      obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
        hcont.continuousOn ⟨not_lt.1 hle, le_of_lt (by simpa using h0)⟩
      exact hne s hs
    rintro _ ⟨t, c, hc, rfl⟩
    set z := Complex.exp (t * Complex.I)
    have hp := rimPoint_mem_carrier (z := z) (by rw [hone]; norm_num) (hone t).le
    obtain ⟨q, hq, hqp⟩ := hframe _ (hHS _ hp)
    refine ⟨rimPoint z, ?_, ?_⟩
    · show 0 < inner ℝ (rimPoint z) ((Knot.SphereTube.greatCircle 0 t : sphere (0 : E4) 1) : E4)
      rw [hcirc, real_inner_self_eq_norm_sq, norm_rimPoint, hone]
      norm_num
    · have h := S.mem_frames_of_combination
        (Surface.mem_frames_of_vol_pos hm hq hqp (hspan z (hone t) q hq hqp z)
          (hspan z (hone t) q hq hqp (Complex.I * z)) (hpos t))
        (a := 1) (b := 0) (c := 0) (d := c) (by simpa using hc)
      rw [hEf]
      refine Eq.mp (congrArg (· ∈ S.frames) ?_) h
      refine Prod.ext ?_ ?_
      · refine Bundle.TotalSpace.ext (congrArg b.toFun (hcirc t).symm) (heq_of_eq ?_)
        show (1 : ℝ) • D (rimPoint z) (rimPoint z) + (0 : ℝ) • _ = mfderiv (𝓡 4) (𝓡 4) b.toFun _ _
        rw [mfderiv_eq_fderiv, hcirc, one_smul, zero_smul, add_zero]
        rfl
      · rw [Ball.tangentMap_sphereMap_eq]
        refine Bundle.TotalSpace.ext (congrArg b.toFun (hcirc t).symm) (heq_of_eq ?_)
        show (0 : ℝ) • _ + c • D (rimPoint z) (rimPoint (Complex.I * z)) = D _ _
        have hvec : sphereVec (⟨Knot.SphereTube.greatCircle 0 t,
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩ :
            TangentBundle (𝓡 3) (sphere (0 : E4) 1)) = c • rimPoint (Complex.I * z) := by
          refine (FlatDisc.mfderiv_coe_greatCircle t c).trans ?_
          rw [map_smul, FlatDisc.plane_apply, rimPoint_apply]
          simp [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          rfl
        rw [zero_smul, zero_add, ← map_smul, hvec, hcirc]
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have h := FlatDisc.tangentMap_coe_coreField t
    have hp : (((Knot.SphereTube.tube 0).coreField 1 0 t).proj : E4) =
        rimPoint (Complex.exp (t * Complex.I)) := (congrArg (fun x : sphere (0 : E4) 1 => (x : E4))
          (Knot.Tube.proj_coreField _ _ _ _)).trans (hcirc t)
    have hv : sphereVec ((Knot.SphereTube.tube 0).coreField 1 0 t) =
        EuclideanSpace.single (2 : Fin 4) (1 : ℝ) :=
      eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2
    rw [Ball.tangentMap_sphereMap_eq, hEn, hp, hv]
    have hR : b.toFun (rimPoint (Complex.exp (t * Complex.I))) ∈ R :=
      mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (hone t))
    refine ⟨b.toFun (rimPoint (Complex.exp (t * Complex.I))),
      hHS _ (rimPoint_mem_carrier (by rw [hone]; norm_num) (hone t).le),
      congrArg (fun X : E4 =>
        (⟨b.toFun (rimPoint (Complex.exp (t * Complex.I))), X⟩ : TangentBundle (𝓡 4) E4)) ?_⟩
    rw [hNA (.inr hR), hwR _ (hone t)]

end Diagram

end Lasagna

end
