/-
The reading of a shell moved to the readings through the view of a concentric ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.BallMap
import Canon.Lemmas.Lasagna.GlTwo.Reading.Agree
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellBend

/-!
# Stages from the reading of a shell to the view of a ball

In a first stage the cone point of a shell is moved to the height of the place, the crossing is
pressed towards height `0` and space is scaled.  In a second stage the time and the factor are bent
into those of the straightened view, stretched by a large factor.

## Main definitions and results

* `IsShellOver.rescaled`: the first stage.
* `Lasagna.GlTwo.BendBounds`: numbers that serve for the second stage, with
  `ShellWidths.exists_bendBounds`; `BendBounds.maps`: the second stage.
* `BendBounds.sphereValue_maps`: at their end the value is that of the reading of the shell.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Similarities about the origin scale the points of space under the sphere. -/
theorem similarity_zero_skyPoint {s : ℝ} (hs : 0 < s) (x : R3) :
    similarity 0 s hs (skyPoint x) = skyPoint (s • x) := by
  simp [skyPoint]

/-- The radial blend. -/
def radialBlend : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := exists_radialBlend.choose

/-- Its map of space. -/
def radialBlendMap : ℝ → R3 → R3 := exists_radialBlend.choose_spec.choose

theorem radialBlend_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => radialBlend q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => (radialBlend q.1).symm q.2) ∧
      (∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
        (radialBlend u)) ∧
      (∀ u x, radialBlend u (skyPoint x) = skyPoint (radialBlendMap u x)) ∧
      (∀ u x, ‖x‖ ≤ 2 * ‖radialBlendMap u x‖) ∧
      (∀ u x, ‖x‖ ≤ 1 → radialBlendMap u x =
        (1 + Real.smoothTransition u * ((1 + √2) / (1 + √(1 + ‖x‖ ^ 2)) - 1)) • x) ∧
      ∀ u ≤ 0, ∀ x, radialBlend u x = x := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, -, h9, h10⟩ := exists_radialBlend.choose_spec.choose_spec
  refine ⟨h1, h2, h3, fun u x => ?_, h7, h9, h10⟩
  show radialBlend u (Knot.stereoInv (Knot.mirrorMap x)) = Knot.stereoInv _
  rw [show radialBlend u = exists_radialBlend.choose u from rfl, h5, h6]
  rfl

/-- A differential of a map of `σ` and space-time along the transition. -/
theorem fderiv_transition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × (R3 × ℝ) → V} {u : ℝ} {z : R3 × ℝ}
    (hf : DifferentiableAt ℝ f (Real.smoothTransition u, z)) (v : R3 × ℝ) :
    fderiv ℝ (fun q : ℝ × (R3 × ℝ) => f (Real.smoothTransition q.1, q.2)) (u, z) (0, v) =
      fderiv ℝ f (Real.smoothTransition u, z) (0, v) := by
  have h1 : HasFDerivAt (fun x : ℝ => Real.smoothTransition x)
      (fderiv ℝ (fun x : ℝ => Real.smoothTransition x) u) u :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) u).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × (R3 × ℝ) => Real.smoothTransition q.1) _ (u, z) :=
    HasFDerivAt.comp (g := fun x : ℝ => Real.smoothTransition x) (u, z) h1
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, z)))
  have hg : HasFDerivAt (fun q : ℝ × (R3 × ℝ) => (Real.smoothTransition q.1, q.2)) _ (u, z) :=
    h2.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, z)))
  rw [(show HasFDerivAt (fun q : ℝ × (R3 × ℝ) => f (Real.smoothTransition q.1, q.2)) _ (u, z) from
    HasFDerivAt.comp (g := f) (u, z) hf.hasFDerivAt hg).fderiv]
  simp

/-- An injective endomorphism of a space of finite dimension is onto. -/
theorem surjective_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →L[ℝ] V) (hf : Injective f) : Surjective f :=
  (LinearMap.injective_iff_surjective (f := (f : V →ₗ[ℝ] V))).1 hf

/-- The scale of a shell with cone point at `c` is at most a multiple of the height over it. -/
theorem shellScale_div_le {c t : ℝ} (hc : c < 0) (ht : c < t) :
    shellScale (t / -c) ≤ 8 / min (-c) 1 * min (t - c) 1 := by
  have hc' : 0 < -c := neg_pos.2 hc
  have hm : 0 < min (-c) 1 := lt_min hc' one_pos
  have hδ : 0 < t - c := sub_pos.2 ht
  have h1 : 1 ≤ 8 / min (-c) 1 := by
    rw [le_div_iff₀ hm]; linarith [min_le_right (-c) 1]
  rcases le_or_gt (t / -c) (-7 / 8) with hle | hgt
  · rw [shellScale_of_le hle]
    rcases le_total (t - c) 1 with h2 | h2
    · rw [min_eq_left h2, div_add_one hc'.ne', ← sub_eq_add_neg, div_mul_eq_mul_div,
        div_le_div_iff₀ hc' hm]
      nlinarith [min_le_left (-c) 1, mul_pos hδ hm]
    · rw [min_eq_right h2, mul_one]
      exact le_trans (by linarith) h1
  · refine (shellScale_le_one _).trans ?_
    rw [lt_div_iff₀ hc'] at hgt
    rw [div_mul_eq_mul_div, le_div_iff₀ hm, one_mul]
    rcases le_total (t - c) 1 with h2 | h2
    · rw [min_eq_left h2]; linarith [min_le_left (-c) 1]
    · rw [min_eq_right h2]; linarith [min_le_right (-c) 1]

namespace IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)

omit h in
theorem norm_le_of_carrier {x : R3} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hm : (x, τ) ∈ S.carrier) :
    ‖x‖ ≤ surfaceBound S :=
  (exists_surface_bound S).choose_spec.2 (x, τ) ⟨hm, hτ⟩

include h in
theorem norm_le_of_skyPoint_inner {x : R3} (hx : skyPoint x ∈ K.carrier) :
    ‖x‖ ≤ surfaceBound S := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  exact norm_le_of_carrier (left_mem_Icc.2 zero_le_one)
    ((hb 0 hε).1 x |>.2 ((h.skyPoint_mem_inner_iff x).1 hx))

include h in
theorem norm_le_of_skyPoint_outer {x : R3} (hx : skyPoint x ∈ T.carrier) :
    ‖x‖ ≤ surfaceBound S := by
  obtain ⟨ε, hε, hb⟩ := S.top'
  exact norm_le_of_carrier (right_mem_Icc.2 zero_le_one)
    ((hb 1 (by linarith)).1 x |>.2 ((h.skyPoint_mem_outer_iff x).1 hx))

/-! ### The first stage -/

/-- The numbers of the first stage at a parameter: from `a` to `b`. -/
private def along (a b v : ℝ) : ℝ := a + Real.smoothTransition v * (b - a)

private theorem contDiff_along (a b : ℝ) : ContDiff ℝ ∞ (along a b) :=
  contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)

private theorem min_le_along {a b : ℝ} (v : ℝ) : min a b ≤ along a b v := by
  have h0 := Real.smoothTransition.nonneg v
  have h1 := Real.smoothTransition.le_one v
  rw [along]
  nlinarith [min_le_left a b, min_le_right a b, mul_nonneg h0 (sub_nonneg.2 (min_le_right a b)),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (min_le_left a b))]

private theorem along_le_along {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (v : ℝ) :
    along a b v ≤ along a' b' v := by
  have h0 := Real.smoothTransition.nonneg v
  have h1 := Real.smoothTransition.le_one v
  rw [along, along]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)]

variable {c η s : ℝ}

/-- **The first stage**: the cone point goes from `-1` to `c`, the crossing is pressed into
`[-η, 0]` and space is scaled by `s`. -/
def rescaled (hc : c < 0) (hη : 0 < η) (hηc : η ≤ -c) (hs : 0 < s) : ShellMaps h :=
  have hd : ∀ v, 0 < -along (-1) c v := fun v => by
    have := along_le_along (a := -1) (b := c) (a' := max (-1) c) (b' := max (-1) c)
      (le_max_left _ _) (le_max_right _ _) v
    simp only [along, sub_self, mul_zero, add_zero] at this ⊢
    linarith [max_lt (show (-1 : ℝ) < 0 by norm_num) hc]
  have hf : ∀ v, min 1 s ≤ along 1 s v := min_le_along
  have hf0 : ∀ v, 0 < along 1 s v := fun v => (lt_min one_pos hs).trans_le (hf v)
  have hr : ∀ v, 0 < along 1 η v := fun v => (lt_min one_pos hη).trans_le (min_le_along v)
  have hrd : ∀ v, along 1 η v ≤ -along (-1) c v := fun v =>
    (along_le_along le_rfl hηc v).trans_eq (by simp only [along]; ring)
  have hw : ∀ v, 8 * surfaceBound S / (min 1 (-c) * min 1 s) * min (-along (-1) c v) 1 *
      along 1 s v ≥ 8 * surfaceBound S := fun v => by
    have hm : min 1 (-c) ≤ min (-along (-1) c v) 1 := le_min
      ((le_of_eq (by norm_num)).trans ((min_le_along (a := 1) (b := -c) v).trans_eq
        (by simp only [along]; ring))) (min_le_left _ _)
    have hp : 0 < min 1 (-c) * min 1 s :=
      mul_pos (lt_min one_pos (neg_pos.2 hc)) (lt_min one_pos hs)
    rw [ge_iff_le, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm (hf v) (lt_min one_pos hs).le
      (le_min (hd v).le zero_le_one)) (by linarith [surfaceBound_nonneg S])
  { depth := along (-1) c
    depth_contDiff' := contDiff_along _ _
    width := max 1 (8 * surfaceBound S / (min 1 (-c) * min 1 s))
    width_pos' := zero_lt_one.trans_le (le_max_left _ _)
    dom := {q | along (-1) c q.1 < q.2.2}
    isOpen_dom' := isOpen_lt ((contDiff_along _ _).continuous.comp continuous_fst)
      continuous_snd.snd
    depth_lt' := fun _ hq => hq
    mem_dom' := fun _ hq _ => hq
    time := fun q => shellTime (q.2.2 / along 1 η q.1)
    spot := fun q => (along 1 s q.1 / shellScale (q.2.2 / -along (-1) c q.1)) • q.2.1
    time_contDiff' := (contDiff_shellTime.comp ((contDiff_snd.comp contDiff_snd).div
      ((contDiff_along _ _).comp contDiff_fst) fun q => (hr q.1).ne')).contDiffOn
    spot_contDiff' := (((contDiff_along _ _).comp contDiff_fst).contDiffOn.div
      ((contDiff_shellScale.comp ((contDiff_snd.comp contDiff_snd).div
        ((contDiff_along _ _).comp contDiff_fst).neg fun q => (hd q.1).ne')).contDiffOn)
      fun q hq => (shellScale_pos (by
        show -1 < q.2.2 / -along (-1) c q.1
        rw [lt_div_iff₀ (hd q.1)]
        linarith [show along (-1) c q.1 < q.2.2 from hq])).ne').smul
      (contDiff_fst.comp contDiff_snd).contDiffOn
    time_mem' := fun _ _ => shellTime_mem_Icc _
    mem_cone' := fun q hq hm => by
      have hsp : 0 < shellScale (q.2.2 / -along (-1) c q.1) := shellScale_pos (by
        rw [lt_div_iff₀ (hd q.1)]
        linarith [show along (-1) c q.1 < q.2.2 from hq])
      have hb := norm_le_of_carrier (shellTime_mem_Icc _) hm
      rw [norm_smul, norm_div, Real.norm_of_nonneg (hf0 q.1).le, Real.norm_of_nonneg hsp.le,
        div_mul_eq_mul_div, div_le_iff₀ hsp] at hb
      have hS := shellScale_div_le (t := q.2.2) (neg_pos.1 (hd q.1)) hq
      have hm0 : 0 < min (-along (-1) c q.1) 1 := lt_min (hd q.1) one_pos
      have hδ : 0 ≤ min (q.2.2 - along (-1) c q.1) 1 := le_min (sub_pos.2 hq).le zero_le_one
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
      refine le_of_mul_le_mul_left ?_ (mul_pos (hf0 q.1) hm0)
      calc along 1 s q.1 * min (-along (-1) c q.1) 1 * ‖q.2.1‖
          ≤ min (-along (-1) c q.1) 1 * (surfaceBound S * (8 / min (-along (-1) c q.1) 1 *
            min (q.2.2 - along (-1) c q.1) 1)) := by
            rw [mul_comm (along 1 s q.1), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hb.trans
              (mul_le_mul_of_nonneg_left hS (surfaceBound_nonneg S))) hm0.le
        _ = 8 * surfaceBound S * min (q.2.2 - along (-1) c q.1) 1 := by field_simp
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (hw q.1) hδ]
    regular' := fun q hq _ => by
      have hsp : 0 < shellScale (q.2.2 / -along (-1) c q.1) := shellScale_pos (by
        rw [lt_div_iff₀ (hd q.1)]
        linarith [show along (-1) c q.1 < q.2.2 from hq])
      set a := along 1 s q.1 / shellScale (q.2.2 / -along (-1) c q.1)
      have ha : a ≠ 0 := (div_pos (hf0 q.1) hsp).ne'
      set f : ℝ × (R3 × ℝ) → ℝ :=
        fun q => along 1 s q.1 / shellScale (q.2.2 / -along (-1) c q.1)
      set τ : ℝ × (R3 × ℝ) → ℝ := fun q => shellTime (q.2.2 / along 1 η q.1)
      have h1 : DifferentiableAt ℝ (fun q : ℝ × (R3 × ℝ) => q.2.2) q := differentiableAt_snd.snd
      have h2 : DifferentiableAt ℝ (fun q : ℝ × (R3 × ℝ) => -along (-1) c q.1) q :=
        (DifferentiableAt.comp (g := along (-1) c) q
          ((contDiff_along (-1) c).differentiable (by simp) q.1) differentiableAt_fst).neg
      have hden : DifferentiableAt ℝ
          (fun q : ℝ × (R3 × ℝ) => q.2.2 / -along (-1) c q.1) q :=
        (h1.mul (h2.inv (hd q.1).ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
      have hnum : DifferentiableAt ℝ (fun q : ℝ × (R3 × ℝ) => along 1 s q.1) q :=
        DifferentiableAt.comp (g := along 1 s) q ((contDiff_along 1 s).differentiable (by simp) q.1)
          differentiableAt_fst
      have hsc : DifferentiableAt ℝ
          (fun q : ℝ × (R3 × ℝ) => shellScale (q.2.2 / -along (-1) c q.1)) q :=
        DifferentiableAt.comp (g := shellScale) q
          (contDiff_shellScale.differentiable (by simp) _) hden
      have hf' : DifferentiableAt ℝ f q :=
        (hnum.mul (hsc.inv hsp.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
      have hY : HasFDerivAt (fun q : ℝ × (R3 × ℝ) => f q • q.2.1) _ q :=
        hf'.hasFDerivAt.smul
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
      have hx : ∀ u : R3, fderiv ℝ f q (0, (u, 0)) = 0 := fun u => by
        have hl : HasFDerivAt (fun y : R3 => f (q.1, (y, q.2.2))) _ q.2.1 :=
          HasFDerivAt.comp (g := f) (f := fun y : R3 => ((q.1, (y, q.2.2)) : ℝ × (R3 × ℝ))) q.2.1
            hf'.hasFDerivAt ((hasFDerivAt_const q.1 q.2.1).prodMk
              ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const q.2.2 q.2.1)))
        exact (DFunLike.congr_fun (hl.unique (show HasFDerivAt (fun y : R3 => f (q.1, (y, q.2.2)))
          (0 : R3 →L[ℝ] ℝ) q.2.1 from hasFDerivAt_const (f (q.1, ((0 : R3), q.2.2))) q.2.1)) u :)
      have hYv : ∀ v : R3 × ℝ, fderiv ℝ (fun q : ℝ × (R3 × ℝ) => f q • q.2.1) q (0, v) =
          a • v.1 + fderiv ℝ f q (0, v) • q.2.1 := fun v => by
        rw [hY.fderiv]
        simp [a, f]
      rcases deriv_shellTime_ne_or (q.2.2 / along 1 η q.1) with hne | hrest
      · refine Or.inr (surjective_of_injective ((fderiv ℝ (fun q => f q • q.2.1) q).prod
          (fderiv ℝ τ q) |>.comp (ContinuousLinearMap.inr ℝ ℝ (R3 × ℝ))) fun u v e => ?_)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.prod_apply, Prod.mk.injEq, hYv] at e
        have hτ : ∀ w : R3 × ℝ, fderiv ℝ τ q (0, w) =
            deriv shellTime (q.2.2 / along 1 η q.1) / along 1 η q.1 * w.2 := fun w => by
          have hl : HasFDerivAt (fun z : R3 × ℝ => τ (q.1, z))
              ((fderiv ℝ τ q).comp (ContinuousLinearMap.inr ℝ ℝ (R3 × ℝ))) q.2 :=
            HasFDerivAt.comp (g := τ) (f := fun z : R3 × ℝ => (q.1, z)) q.2
              ((contDiff_shellTime.comp ((contDiff_snd.comp contDiff_snd).div
                ((contDiff_along 1 η).comp contDiff_fst) fun q => (hr q.1).ne')).differentiable
                  (by simp) q).hasFDerivAt (hasFDerivAt_prodMk_right q.1 q.2)
          have hl' : HasFDerivAt (fun z : R3 × ℝ => τ (q.1, z))
              ((deriv shellTime (q.2.2 / along 1 η q.1) / along 1 η q.1) •
                ContinuousLinearMap.snd ℝ R3 ℝ) q.2 :=
            ((((contDiff_shellTime.differentiable (by simp) _).hasDerivAt.comp q.2.2
              ((hasDerivAt_id q.2.2).div_const (along 1 η q.1))).congr_deriv
                (show _ = deriv shellTime (q.2.2 / along 1 η q.1) / along 1 η q.1 by
                  simp [div_eq_mul_inv])).comp_hasFDerivAt q.2
              (hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)) :)
          simpa using DFunLike.congr_fun (hl.unique hl') w
        rw [hτ, hτ] at e
        have e2 : u.2 = v.2 := mul_left_cancel₀ (div_ne_zero hne (hr q.1).ne') e.2
        have e1 := e.1
        have hsplit : ∀ w : R3 × ℝ,
            fderiv ℝ f q (0, w) = w.2 * fderiv ℝ f q (0, ((0 : R3), 1)) := fun w => by
          rw [show ((0 : ℝ), w) = ((0 : ℝ), (w.1, (0 : ℝ))) + w.2 • ((0 : ℝ), ((0 : R3), (1 : ℝ)))
            by simp, map_add, map_smul, hx, zero_add, smul_eq_mul]
        rw [hsplit u, hsplit v, e2, add_left_inj] at e1
        exact Prod.ext (smul_right_injective R3 ha e1) e2
      · refine Or.inl ⟨?_, fun b => ⟨a⁻¹ • b, ?_⟩⟩
        · rcases hrest with hh | hh
          · rw [shellTime_of_le hh]; exact zero_mem_productTimes S
          · rw [shellTime_of_ge hh]; exact one_mem_productTimes S
        · show fderiv ℝ (fun q => f q • q.2.1) q (0, (a⁻¹ • b, 0)) = b
          rw [hYv, hx, zero_smul, add_zero, smul_inv_smul₀ ha]
    radius := fun v => min 1 (-along (-1) c v / 8)
    radius_continuous' := continuous_const.min ((contDiff_along _ _).continuous.neg.div_const 8)
    radius_pos' := fun v => lt_min one_pos (div_pos (hd v) (by norm_num))
    radius_le' := fun v => min_le_left _ _
    depth_add_neg' := fun v => by linarith [hd v, min_le_right 1 (-along (-1) c v / 8)]
    input := fun v => similarity 0 (along 1 s v * -along (-1) c v) (mul_pos (hf0 v) (hd v))
    input_preserves' := fun v => preserves_similarity _ _
    input_contMDiff' := contMDiff_similarity_family (v := fun _ => 0)
      (s := fun v => along 1 s v * -along (-1) c v) contDiff_const
      ((contDiff_along _ _).mul (contDiff_along _ _).neg) fun v => mul_pos (hf0 v) (hd v)
    input_symm_contMDiff' := contMDiff_similarity_family_symm (v := fun _ => 0)
      (s := fun v => along 1 s v * -along (-1) c v) contDiff_const
      ((contDiff_along _ _).mul (contDiff_along _ _).neg) fun v => mul_pos (hf0 v) (hd v)
    germ' := fun q hq hd' => by
      have hq' : along (-1) c q.1 < q.2.2 := hq
      have h2 : |q.2.2 - along (-1) c q.1| < min 1 (-along (-1) c q.1 / 8) :=
        (le_max_right _ _).trans_lt hd'
      have h3 := (le_abs_self _).trans_lt (h2.trans_le (min_le_right _ _))
      have hle : q.2.2 / -along (-1) c q.1 ≤ -7 / 8 := by
        rw [div_le_iff₀ (hd q.1)]; linarith
      refine ⟨shellTime_of_le ((div_le_iff₀ (hr q.1)).2 ?_), ?_⟩
      · nlinarith [hrd q.1, hr q.1, hd q.1]
      rw [similarity_zero_skyPoint, shellScale_of_le hle, slopeFrom, sub_zero, smul_smul]
      congr 2
      rw [div_add_one (hd q.1).ne', ← sub_eq_add_neg]
      have := (hd q.1).ne'
      have := (sub_pos.2 hq').ne'
      field_simp
    input_mem' := fun v x hx => by
      rw [similarity_zero_skyPoint] at hx
      have hb := h.norm_le_of_skyPoint_inner hx
      rw [norm_smul, Real.norm_of_nonneg (mul_pos (hf0 v) (hd v)).le] at hb
      refine le_trans ?_ (le_max_right _ _)
      refine le_of_mul_le_mul_left ?_ (mul_pos (hf0 v) (hd v))
      nlinarith [hw v, surfaceBound_nonneg S, mul_le_mul_of_nonneg_left
        (min_le_left (-along (-1) c v) 1)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (surfaceBound_nonneg S))
          (mul_pos (lt_min one_pos (neg_pos.2 hc)) (lt_min one_pos hs)).le) (hf0 v).le)]
    output := fun v => similarity 0 (along 1 s v) (hf0 v)
    output_preserves' := fun v => preserves_similarity _ _
    output_contMDiff' := contMDiff_similarity_family (v := fun _ => 0) (s := along 1 s)
      contDiff_const (contDiff_along _ _) hf0
    output_symm_contMDiff' := contMDiff_similarity_family_symm (v := fun _ => 0) (s := along 1 s)
      contDiff_const (contDiff_along _ _) hf0
    top' := fun q _ hq0 => by
      refine ⟨shellTime_of_ge (le_trans (by norm_num) (div_nonneg hq0 (hr q.1).le)), ?_⟩
      rw [similarity_zero_skyPoint, shellScale_of_ge (le_trans (by norm_num)
        (div_nonneg hq0 (hd q.1).le)), div_one]
    output_mem' := fun v x hx => by
      rw [similarity_zero_skyPoint] at hx
      have hb := h.norm_le_of_skyPoint_outer hx
      rw [norm_smul, Real.norm_of_nonneg (hf0 v).le] at hb
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (le_min (hd v).le zero_le_one))
      refine le_of_mul_le_mul_left ?_ (hf0 v)
      nlinarith [hw v, surfaceBound_nonneg S] }

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {d : Unit → ℤ} {m : ℤ}

/-- At the start of the first stage the value is that of the reading of the shell. -/
theorem sphereValue_rescaled (hc : c < 0) (hη : 0 < η) (hηc : η ≤ -c) (hs : 0 < s)
    (e : ∑ i, d i = m) : (h.rescaled hc hη hηc hs).reading.sphereValue B Bp 0 e =
      (h.reading ℝ).sphereValue B Bp 0 e := by
  set R₁ := h.rescaled hc hη hηc hs
  have ha : ∀ a b, along a b 0 = a := fun a b => by
    rw [along, Real.smoothTransition.zero, zero_mul, add_zero]
  have hmap : ∀ z : R3 × ℝ, R₁.reading.toFun (0, z) = shellMap r z := fun z => by
    show shellSpot r ((along 1 s 0 / shellScale (z.2 / -along (-1) c 0)) • z.1,
      shellTime (z.2 / along 1 η 0)) = _
    rw [ha, ha, ha, neg_neg, div_one, one_div]
    rfl
  refine Reading.sphereValue_congr (Ψ := h.reading ℝ) (Ψ' := R₁.reading) B Bp ?_ ?_ ?_ ?_ ?_ e
  · exact fun _ => Prod.ext rfl (ha (-1) c).symm
  · intro z
    rw [hmap]
    show -1 < z.2 ∧ _ ↔ along (-1) c 0 < z.2 ∧ _
    rw [ha]
    exact Iff.rfl
  · exact fun z _ _ => Eventually.of_forall fun w => hmap w
  · intro i
    have : R₁.input 0 = Diffeomorph.refl (𝓡 3) S3 ∞ :=
      (similarity_congr rfl (by rw [ha, ha]; norm_num)).trans (similarity_zero_one one_pos)
    show AgreeRound (Diffeomorph.refl (𝓡 3) S3 ∞) (R₁.input 0) (R₁.input 0 ⁻¹' K.carrier)
    rw [this]
    exact .refl_preimage_carrier _ K
  · have : R₁.output 0 = Diffeomorph.refl (𝓡 3) S3 ∞ :=
      (similarity_congr rfl (ha 1 s)).trans (similarity_zero_one one_pos)
    show AgreeRound (Diffeomorph.refl (𝓡 3) S3 ∞) (R₁.output 0) (R₁.output 0 ⁻¹' T.carrier)
    rw [this]
    exact .refl_preimage_carrier _ T

end IsShellOver

/-! ### The second stage -/

open IsShellOver (surfaceBound)

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} {h : IsShellOver E r S}

/-- Numbers that serve for the second stage, whatever the stretch. -/
structure BendBounds (W : ShellWidths h) where
  /-- The crossing of the shell. -/
  rise : ℝ
  /-- It is positive. -/
  rise_pos' : 0 < rise
  /-- It is over the place. -/
  rise_le' : rise ≤ -centreHeight
  /-- The view has begun to rise there. -/
  viewTime_pos' : ∀ t ∈ Icc (-rise) 0, 0 < W.viewTime ((0 : R3), t)
  /-- The height of the linear part. -/
  near : ℝ
  /-- It is positive. -/
  near_pos' : 0 < near
  /-- It is at most `1`. -/
  near_le' : near ≤ 1
  /-- It is below height `0`. -/
  near_depth' : 8 * near ≤ -centreHeight
  /-- There the view is linear. -/
  near_radius' : 4 * near ≤ W.radius
  /-- Also round the axis. -/
  near_rate' : 4 * (centreRate * near) ≤ W.radius
  /-- The width of the cones. -/
  slope : ℝ
  /-- It is positive. -/
  slope_pos' : 0 < slope
  /-- The cones are narrow against the rate. -/
  slope_rate' : 2 * slope ≤ centreRate
  /-- In them the view goes down. -/
  down' : ∀ z : R3 × ℝ, centreHeight < z.2 →
    ‖z.1‖ < 2 * slope * min (z.2 - centreHeight) 1 → viewDown r W.radius z < 0
  /-- In them the combinations are regular. -/
  regular' : ∀ u : ℝ, ∀ z : R3 × ℝ, centreHeight < z.2 →
    ‖z.1‖ < 2 * slope * min (z.2 - centreHeight) 1 →
    (W.bendTime rise (Real.smoothTransition u, z) ∈ productTimes S ∧
      Injective fun a : R3 => fderiv ℝ W.bendPlace (Real.smoothTransition u, z) (0, (a, 0))) ∨
    Injective fun v : R3 × ℝ => fderiv ℝ (fun q => (W.bendPlace q, W.bendTime rise q))
      (Real.smoothTransition u, z) (0, v)
  /-- A lower bound for the factor. -/
  low : ℝ
  /-- It is positive. -/
  low_pos' : 0 < low
  /-- In the cones the factor is bounded below against the height. -/
  low_le' : ∀ u : ℝ, ∀ z : R3 × ℝ, centreHeight < z.2 →
    ‖z.1‖ < 2 * slope * min (z.2 - centreHeight) 1 →
    low ≤ W.bendFactor (Real.smoothTransition u, z) * min (z.2 - centreHeight) 1
  /-- The bound of space against its view. -/
  back : ℝ
  /-- It is positive. -/
  back_pos' : 0 < back
  /-- Only cones are seen near `0`. -/
  back_le' : ∀ z : R3 × ℝ, viewDown r W.radius z < 0 → ‖viewSpot r W.radius z‖ ≤ 1 / 2 →
    ‖z.1‖ ≤ back * ‖viewSpot r W.radius z‖ * min (z.2 - centreHeight) 1

/-- **Such numbers exist.** -/
theorem ShellWidths.exists_bendBounds (W : ShellWidths h) : Nonempty (BendBounds W) := by
  obtain ⟨e, a, C, he, ha, hC, hcone, hback⟩ :=
    exists_axialBounds h.radius_pos W.radius_pos W.radius_le_one'
  have hc := neg_pos.2 centreHeight_neg
  have hρ := W.radius_pos
  have hk := centreRate_pos
  -- the rise
  have hcont : ContinuousAt (fun t => W.viewTime ((0 : R3), t)) 0 :=
    ((((contDiff_pushProfile W.width).continuous.continuousAt.comp
      (W.contDiffAt_viewNorm (z := ((0 : R3), (0 : ℝ))) centreHeight_neg
        (W.viewDown_axis centreHeight_neg)).continuousAt).const_mul r).sub continuousAt_const
          |>.div_const _).comp (continuousAt_const.prodMk continuousAt_id)
  have h1 : 0 < W.viewTime ((0 : R3), (0 : ℝ)) := by
    rw [(W.view_of_nonneg (z := ((0 : R3), (0 : ℝ))) le_rfl).2]; exact one_pos
  obtain ⟨ν, hν, hνp⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_const_lt h1)
  set η := min (ν / 2) (-centreHeight)
  have hη : 0 < η := lt_min (half_pos hν) hc
  have hpos : ∀ t ∈ Icc (-η) 0, 0 < W.viewTime ((0 : R3), t) := fun t ht => hνp (by
    rw [Real.dist_0_eq_abs, abs_of_nonpos ht.2]
    linarith [ht.1, min_le_left (ν / 2) (-centreHeight)])
  set δ₀ := min (min 1 (-centreHeight / 8)) (min (W.radius / 4) (W.radius / (4 * centreRate)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min one_pos (by linarith)) (lt_min (by linarith) (by positivity))
  have hδc : 8 * δ₀ ≤ -centreHeight := by
    linarith [(min_le_left _ _ : δ₀ ≤ _).trans (min_le_right 1 (-centreHeight / 8))]
  have hδρ : 4 * δ₀ ≤ W.radius := by
    linarith [(min_le_right _ _ : δ₀ ≤ _).trans
      (min_le_left (W.radius / 4) (W.radius / (4 * centreRate)))]
  have hδk : 4 * (centreRate * δ₀) ≤ W.radius := by
    have := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _ : δ₀ ≤ _).trans (min_le_right (W.radius / 4)
        (W.radius / (4 * centreRate))))
    linarith
  obtain ⟨ε, hε, hreg⟩ := W.exists_bend_regular hη hpos hδ₀ hδc hδρ hδk
    (by linarith [min_le_right (ν / 2) (-centreHeight)])
  set sl := min (min e ε) centreRate / 2
  have hse : 2 * sl ≤ e ∧ 2 * sl ≤ ε ∧ 2 * sl ≤ centreRate := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [sl] <;>
      linarith [min_le_left (min e ε) centreRate, min_le_right (min e ε) centreRate,
        min_le_left e ε, min_le_right e ε]
  have hne : ∀ z : R3 × ℝ, centreHeight < z.2 → ∀ {b : ℝ}, 2 * sl ≤ b →
      ‖z.1‖ < 2 * sl * min (z.2 - centreHeight) 1 →
      ‖z.1‖ < b * min (z.2 - centreHeight) 1 := fun z ht b hb hx =>
    hx.trans_le (mul_le_mul_of_nonneg_right hb (le_min (sub_pos.2 ht).le zero_le_one))
  set M := bendStretch * (min (-centreHeight) 1 / 8)
  refine ⟨⟨η, hη, min_le_right _ _, hpos, δ₀, hδ₀,
    (min_le_left _ _).trans (min_le_left _ _), hδc, hδρ, hδk, sl,
    half_pos (lt_min (lt_min he hε) hk), hse.2.2,
    fun z ht hx => (hcone z ht (hne z ht hse.1 hx)).1,
    fun u z ht hx => hreg u z ht (hne z ht hse.2.1 hx), min a M,
    lt_min ha (mul_pos bendStretch_pos (div_pos (lt_min hc one_pos) (by norm_num))),
    fun u z ht hx => ?_, C, hC, hback⟩⟩
  obtain ⟨-, h2⟩ := hcone z ht (hne z ht hse.1 hx)
  set m := min (z.2 - centreHeight) 1
  set σ := Real.smoothTransition u
  have h3 : M ≤ bendStretch / shellScale (z.2 / -centreHeight) * m := by
    have hsp : 0 < shellScale (z.2 / -centreHeight) :=
      shellScale_pos (by rw [lt_div_iff₀ hc]; linarith)
    have hS := shellScale_div_le centreHeight_neg ht
    have hm' : 0 < min (-centreHeight) 1 := lt_min hc one_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hsp]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm'] at hS
    show bendStretch * (min (-centreHeight) 1 / 8) * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hS bendStretch_pos.le]
  show min a M ≤ ((1 - σ) * (bendStretch / shellScale (z.2 / -centreHeight)) +
    σ * viewFactor r W.radius z) * m
  nlinarith [mul_le_mul_of_nonneg_left ((min_le_right a M).trans h3)
      (sub_nonneg.2 (Real.smoothTransition.le_one u)),
    mul_le_mul_of_nonneg_left ((min_le_left a M).trans h2) (Real.smoothTransition.nonneg u)]

namespace BendBounds

variable {W : ShellWidths h} (G : BendBounds W)

/-- The stretch is large against the bounds. -/
structure IsLarge (Λ : ℝ) : Prop where
  /-- It is above the bound of the surface. -/
  bound_lt : surfaceBound S < Λ
  /-- Against the factor. -/
  low : surfaceBound S ≤ Λ * (G.low * G.slope)
  /-- Against the blend. -/
  blend : surfaceBound S ≤ Λ * (G.slope / (2 * centreRate * (1 + √2)))
  /-- Against the top. -/
  top : surfaceBound S ≤ Λ * (G.slope * min bendStretch 1 * min (-centreHeight) 1)
  /-- Against the first stage. -/
  start : surfaceBound S ≤ Λ * (bendStretch * G.slope * min (-centreHeight) 1 / 8)
  /-- Against the view. -/
  view : surfaceBound S ≤ Λ * (G.slope / G.back)
  /-- The view is near `0`. -/
  half : surfaceBound S ≤ Λ * (1 / 2)

/-- **Large stretches exist.** -/
theorem exists_isLarge : ∃ Λ, 0 < Λ ∧ G.IsLarge Λ := by
  have key : ∀ q : ℝ, 0 < q → ∀ᶠ Λ in atTop, surfaceBound S ≤ Λ * q := fun q hq =>
    (tendsto_id.atTop_mul_const hq).eventually_ge_atTop _
  have h1 := G.slope_pos'
  have h2 := G.low_pos'
  have h3 := G.back_pos'
  have h4 : 0 < min (-centreHeight) 1 := lt_min (neg_pos.2 centreHeight_neg) one_pos
  have h5 := bendStretch_pos
  have h6 : 0 < min bendStretch 1 := lt_min h5 one_pos
  have h7 := centreRate_pos
  obtain ⟨Λ, a, b, c, d, e, f, g, i⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop (surfaceBound S)).and ((key _ (mul_pos h2 h1)).and
      ((key _ (by positivity : 0 < G.slope / (2 * centreRate * (1 + √2)))).and
        ((key _ (mul_pos (mul_pos h1 h6) h4)).and
          ((key _ (by positivity : 0 < bendStretch * G.slope * min (-centreHeight) 1 / 8)).and
            ((key _ (div_pos h1 h3)).and (key (1 / 2) one_half_pos)))))))).exists
  exact ⟨Λ, a, b, c, d, e, f, g, i⟩

variable {Λ : ℝ} (hΛ : 0 < Λ) (hL : G.IsLarge Λ)

/-- The outer factor. -/
def topFactor (u : ℝ) : ℝ :=
  Λ * ((1 - Real.smoothTransition u) * bendStretch + Real.smoothTransition u)

include hΛ in
theorem topFactor_pos (u : ℝ) : 0 < topFactor (Λ := Λ) u := by
  refine mul_pos hΛ ?_
  rcases (Real.smoothTransition.le_one u).eq_or_lt with e | hlt
  · rw [e]; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) bendStretch_pos)
      (Real.smoothTransition.nonneg u)

theorem contDiff_topFactor : ContDiff ℝ ∞ (topFactor (Λ := Λ)) :=
  contDiff_const.mul (((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    Real.smoothTransition.contDiff)

/-- **The second stage.** -/
def maps : ShellMaps h :=
  have hin : ∀ u, 0 < Λ / (1 + √2) := fun _ => div_pos hΛ (by positivity)
  have hdom : ∀ q : ℝ × (R3 × ℝ), centreHeight < q.2.2 →
      ‖q.2.1‖ < 2 * G.slope * min (q.2.2 - centreHeight) 1 →
      (Real.smoothTransition q.1, q.2) ∈ W.bendDom := fun q ht hx => ⟨ht, G.down' q.2 ht hx⟩
  have hσ : ContDiff ℝ ∞ fun q : ℝ × (R3 × ℝ) => (Real.smoothTransition q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  { depth := fun _ => centreHeight
    depth_contDiff' := contDiff_const
    width := G.slope
    width_pos' := G.slope_pos'
    dom := {q | centreHeight < q.2.2 ∧ ‖q.2.1‖ < 2 * G.slope * min (q.2.2 - centreHeight) 1}
    isOpen_dom' := (isOpen_lt continuous_const continuous_snd.snd).inter
      (isOpen_lt continuous_snd.fst.norm
        (continuous_const.mul ((continuous_snd.snd.sub continuous_const).min continuous_const)))
    depth_lt' := fun _ hq => hq.1
    mem_dom' := fun q ht hx => ⟨ht, hx.trans_lt (by
      nlinarith [G.slope_pos', lt_min (sub_pos.2 ht) one_pos])⟩
    time := fun q => W.bendTime G.rise (Real.smoothTransition q.1, q.2)
    spot := fun q => Λ • W.bendPlace (Real.smoothTransition q.1, q.2)
    time_contDiff' := (W.contDiffOn_bendTime G.rise).comp hσ.contDiffOn fun q hq =>
      hdom q hq.1 hq.2
    spot_contDiff' := (W.contDiffOn_bendPlace.comp hσ.contDiffOn fun q hq =>
      hdom q hq.1 hq.2).const_smul Λ
    time_mem' := fun q _ => W.bendTime_mem
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _ _
    mem_cone' := fun q hq hm => by
      have hb := IsShellOver.norm_le_of_carrier
        (W.bendTime_mem ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _ _) hm
      have hl := G.low_le' q.1 q.2 hq.1 hq.2
      set m := min (q.2.2 - centreHeight) 1
      have hm0 : 0 < m := lt_min (sub_pos.2 hq.1) one_pos
      have hA : 0 < W.bendFactor (Real.smoothTransition q.1, q.2) :=
        pos_of_mul_pos_left (G.low_pos'.trans_le hl) hm0.le
      rw [ShellWidths.bendPlace, smul_smul, norm_smul, Real.norm_of_nonneg (mul_pos hΛ hA).le] at hb
      refine le_of_mul_le_mul_left ?_ (mul_pos hΛ G.low_pos')
      calc Λ * G.low * ‖q.2.1‖
          ≤ Λ * (W.bendFactor (Real.smoothTransition q.1, q.2) * m) * ‖q.2.1‖ := by gcongr
        _ = Λ * W.bendFactor (Real.smoothTransition q.1, q.2) * ‖q.2.1‖ * m := by ring
        _ ≤ surfaceBound S * m := mul_le_mul_of_nonneg_right hb hm0.le
        _ ≤ Λ * (G.low * G.slope) * m := mul_le_mul_of_nonneg_right hL.low hm0.le
        _ = Λ * G.low * (G.slope * m) := by ring
    regular' := fun q hq _ => by
      obtain ⟨u, z⟩ := q
      set σ := Real.smoothTransition u
      have hd := hdom (u, z) hq.1 hq.2
      have hY : DifferentiableAt ℝ W.bendPlace (σ, z) :=
        (W.contDiffOn_bendPlace.contDiffAt (W.isOpen_bendDom.mem_nhds hd)).differentiableAt
          (by simp)
      have hT : DifferentiableAt ℝ (W.bendTime G.rise) (σ, z) :=
        ((W.contDiffOn_bendTime G.rise).contDiffAt (W.isOpen_bendDom.mem_nhds hd)).differentiableAt
          (by simp)
      have hsp : ∀ v, fderiv ℝ (fun q : ℝ × (R3 × ℝ) =>
          Λ • W.bendPlace (Real.smoothTransition q.1, q.2)) (u, z) (0, v) =
            Λ • fderiv ℝ W.bendPlace (σ, z) (0, v) := fun v => by
        have hh : HasFDerivAt (fun q => Λ • W.bendPlace q) (Λ • fderiv ℝ W.bendPlace (σ, z))
            (σ, z) := hY.hasFDerivAt.const_smul Λ
        rw [fderiv_transition (f := fun q => Λ • W.bendPlace q) (hY.const_smul Λ) v, hh.fderiv]
        rfl
      rcases G.regular' u z hq.1 hq.2 with ⟨hp, hi⟩ | hi
      · refine Or.inl ⟨hp, ?_⟩
        simp only [hsp]
        exact surjective_of_injective (Λ • (fderiv ℝ W.bendPlace (σ, z)).comp
          ((ContinuousLinearMap.inr ℝ ℝ (R3 × ℝ)).comp (ContinuousLinearMap.inl ℝ R3 ℝ)))
          fun a b e => hi (smul_right_injective R3 hΛ.ne' e)
      · refine Or.inr ?_
        simp only [hsp, fderiv_transition hT]
        refine surjective_of_injective ((Λ • (fderiv ℝ W.bendPlace (σ, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (R3 × ℝ))).prod ((fderiv ℝ (W.bendTime G.rise) (σ, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (R3 × ℝ)))) fun a b e => hi ?_
        show fderiv ℝ (fun q => (W.bendPlace q, W.bendTime G.rise q)) (σ, z) (0, a) =
          fderiv ℝ (fun q => (W.bendPlace q, W.bendTime G.rise q)) (σ, z) (0, b)
        rw [(hY.hasFDerivAt.prodMk hT.hasFDerivAt).fderiv]
        exact Prod.ext (smul_right_injective R3 hΛ.ne' (congrArg Prod.fst e))
          (congrArg Prod.snd e :)
    radius := fun _ => G.near
    radius_continuous' := continuous_const
    radius_pos' := fun _ => G.near_pos'
    radius_le' := fun _ => G.near_le'
    depth_add_neg' := fun _ => by linarith [G.near_depth', G.near_pos']
    input := fun u => ((similarity 0 centreRate⁻¹ (inv_pos.2 centreRate_pos)).trans
      (radialBlend u)).trans (similarity 0 (Λ / (1 + √2)) (hin u))
    input_preserves' := fun u => ((preserves_similarity 0 _).diffeomorph_trans
      (radialBlend_spec.2.2.1 u)).diffeomorph_trans (preserves_similarity 0 _)
    input_contMDiff' := (similarity 0 (Λ / (1 + √2)) (hin 0)).contMDiff.comp
      (radialBlend_spec.1.comp (contMDiff_fst.prodMk
        ((similarity 0 centreRate⁻¹ (inv_pos.2 centreRate_pos)).contMDiff.comp contMDiff_snd)))
    input_symm_contMDiff' :=
      (similarity 0 centreRate⁻¹ (inv_pos.2 centreRate_pos)).symm.contMDiff.comp
        (radialBlend_spec.2.1.comp (contMDiff_fst.prodMk
          ((similarity 0 (Λ / (1 + √2)) (hin 0)).symm.contMDiff.comp contMDiff_snd)))
    germ' := fun q hq hd => by
      obtain ⟨u, x, t⟩ := q
      obtain ⟨ht : centreHeight < t, hx⟩ := hq
      set δ := t - centreHeight
      have hδ : 0 < δ := sub_pos.2 ht
      have hd' : max ‖x‖ |δ| < G.near := by
        simpa [Prod.dist_eq, dist_eq_norm, δ] using hd
      have hδn : δ ≤ G.near := (le_abs_self δ).trans ((le_max_right _ _).trans hd'.le)
      have hn : 4 * ‖((x, t) : R3 × ℝ) - ((0 : R3), centreHeight)‖ ≤ W.radius := by
        rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, Real.norm_eq_abs]
        linarith [G.near_radius']
      have hk : 0 < centreRate * δ := mul_pos centreRate_pos hδ
      have hS : ‖(centreRate * δ)⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_iff₀ hk, mul_one]
        refine hx.le.trans ?_
        nlinarith [G.slope_rate', G.slope_pos', min_le_left δ 1, lt_min hδ one_pos,
          centreRate_pos]
      refine ⟨?_, ?_⟩
      · show (1 - _) * shellTime (t / G.rise) + _ * W.viewTime (x, t) = 0
        rw [(W.view_of_near (z := (x, t)) ht hn).2.2, shellTime_of_le (by
          rw [div_le_iff₀ G.rise_pos']
          linarith [G.near_depth', G.rise_le', centreHeight_neg]), mul_zero, mul_zero, add_zero]
      · show skyPoint (Λ • W.bendPlace (_, (x, t))) = similarity 0 _ (hin u) (radialBlend u
          (similarity 0 _ (inv_pos.2 centreRate_pos)
            (skyPoint (slopeFrom (0, centreHeight) (x, t)))))
        rw [similarity_zero_skyPoint, radialBlend_spec.2.2.2.1, similarity_zero_skyPoint,
          show centreRate⁻¹ • slopeFrom ((0 : R3), centreHeight) (x, t) =
            (centreRate * δ)⁻¹ • x by rw [slopeFrom, sub_zero, smul_smul, mul_inv],
          radialBlend_spec.2.2.2.2.2.1 u _ hS,
          W.bendPlace_of_near (z := (x, t)) ht hn (by linarith [G.near_depth']), smul_smul,
          ← div_eq_mul_inv]
    input_mem' := fun u x hx => by
      rw [show ((similarity 0 centreRate⁻¹ _).trans (radialBlend u)).trans _ (skyPoint x) =
        similarity 0 _ (hin u) (radialBlend u (similarity 0 _ (inv_pos.2 centreRate_pos)
          (skyPoint x))) from rfl, similarity_zero_skyPoint, radialBlend_spec.2.2.2.1,
        similarity_zero_skyPoint] at hx
      have hb := h.norm_le_of_skyPoint_inner hx
      rw [norm_smul, Real.norm_of_nonneg (hin u).le] at hb
      have h2 := radialBlend_spec.2.2.2.2.1 u (centreRate⁻¹ • x)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg centreRate_pos.le] at h2
      have h3 : ‖x‖ ≤ 2 * centreRate * ‖radialBlendMap u (centreRate⁻¹ • x)‖ := by
        rw [inv_mul_le_iff₀ centreRate_pos] at h2; linarith
      refine h3.trans (le_of_mul_le_mul_left ?_ (hin u))
      calc Λ / (1 + √2) * (2 * centreRate * ‖radialBlendMap u (centreRate⁻¹ • x)‖)
          = 2 * centreRate * (Λ / (1 + √2) * ‖radialBlendMap u (centreRate⁻¹ • x)‖) := by ring
        _ ≤ 2 * centreRate * (Λ * (G.slope / (2 * centreRate * (1 + √2)))) :=
          mul_le_mul_of_nonneg_left (hb.trans hL.blend) (by linarith [centreRate_pos])
        _ = Λ / (1 + √2) * G.slope := by
          have := centreRate_pos.ne'
          field_simp
    output := fun u => similarity 0 (topFactor (Λ := Λ) u) (topFactor_pos hΛ u)
    output_preserves' := fun u => preserves_similarity _ _
    output_contMDiff' := contMDiff_similarity_family (v := fun _ => 0) (s := topFactor (Λ := Λ))
      contDiff_const contDiff_topFactor (topFactor_pos hΛ)
    output_symm_contMDiff' := contMDiff_similarity_family_symm (v := fun _ => 0)
      (s := topFactor (Λ := Λ)) contDiff_const contDiff_topFactor (topFactor_pos hΛ)
    top' := fun q _ hq0 => by
      obtain ⟨hf, ht⟩ := W.view_of_nonneg hq0
      refine ⟨?_, ?_⟩
      · show (1 - _) * shellTime (q.2.2 / G.rise) + _ * W.viewTime q.2 = 1
        rw [ht, shellTime_of_ge (le_trans (by norm_num) (div_nonneg hq0 G.rise_pos'.le))]
        ring
      · rw [similarity_zero_skyPoint, ShellWidths.bendPlace, ShellWidths.bendFactor, hf,
          shellScale_of_ge (le_trans (by norm_num) (div_nonneg hq0
            (neg_pos.2 centreHeight_neg).le)), smul_smul, topFactor]
        simp
    output_mem' := fun u x hx => by
      rw [similarity_zero_skyPoint] at hx
      have hb := h.norm_le_of_skyPoint_outer hx
      rw [norm_smul, Real.norm_of_nonneg (topFactor_pos hΛ u).le] at hb
      have hlow : Λ * min bendStretch 1 ≤ topFactor (Λ := Λ) u := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ.le
        nlinarith [mul_le_mul_of_nonneg_left (min_le_left bendStretch 1)
          (sub_nonneg.2 (Real.smoothTransition.le_one u)),
          mul_le_mul_of_nonneg_left (min_le_right bendStretch 1) (Real.smoothTransition.nonneg u)]
      refine le_of_mul_le_mul_left ?_ (mul_pos hΛ (lt_min bendStretch_pos one_pos))
      calc Λ * min bendStretch 1 * ‖x‖ ≤ topFactor (Λ := Λ) u * ‖x‖ := by gcongr
        _ ≤ surfaceBound S := hb
        _ ≤ Λ * (G.slope * min bendStretch 1 * min (-centreHeight) 1) := hL.top
        _ = _ := by ring }

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m)

/-- At the start of the second stage the value is that of the reading of the shell. -/
theorem sphereValue_maps_zero :
    (G.maps hΛ hL).reading.sphereValue B Bp 0 e = (h.rescaled centreHeight_neg G.rise_pos'
      G.rise_le' (mul_pos hΛ bendStretch_pos)).reading.sphereValue B Bp 1 e := by
  set R₁ := h.rescaled centreHeight_neg G.rise_pos' G.rise_le' (mul_pos hΛ bendStretch_pos)
  have hs1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hs0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have ha : ∀ a b, IsShellOver.along a b 1 = b := fun a b => by
    rw [IsShellOver.along, hs1, one_mul, add_sub_cancel]
  have htime : ∀ z : R3 × ℝ, R₁.time (1, z) = shellTime (z.2 / G.rise) := fun z => by
    show shellTime (z.2 / IsShellOver.along 1 G.rise 1) = _
    rw [ha]
  have hspot : ∀ z : R3 × ℝ,
      R₁.spot (1, z) = (Λ * bendStretch / shellScale (z.2 / -centreHeight)) • z.1 := fun z => by
    show (IsShellOver.along 1 (Λ * bendStretch) 1 /
      shellScale (z.2 / -IsShellOver.along (-1) centreHeight 1)) • z.1 = _
    rw [ha, ha]
  have hmap : ∀ z : R3 × ℝ, (G.maps hΛ hL).reading.toFun (0, z) = R₁.reading.toFun (1, z) :=
    fun z => by
      show shellSpot r (Λ • W.bendPlace (Real.smoothTransition 0, z),
        W.bendTime G.rise (Real.smoothTransition 0, z)) =
          shellSpot r (R₁.spot (1, z), R₁.time (1, z))
      rw [hs0, htime, hspot, ShellWidths.bendPlace, ShellWidths.bendFactor, ShellWidths.bendTime]
      simp only [sub_zero, one_mul, zero_mul, add_zero, smul_smul, mul_div_assoc]
  refine Reading.sphereValue_congr (Ψ := R₁.reading) (Ψ' := (G.maps hΛ hL).reading) B Bp ?_ ?_ ?_
    ?_ ?_ e
  · exact fun _ => Prod.ext rfl (ha (-1) centreHeight)
  · intro z
    rw [hmap]
    refine ⟨fun ⟨hz, hm⟩ => ⟨?_, hm⟩, fun ⟨hz, hm⟩ => ⟨?_, hm⟩⟩
    · have hz' : centreHeight < z.2 :=
        (ha (-1) centreHeight).symm.trans_lt (R₁.depth_lt' (1, z) hz)
      refine (G.maps hΛ hL).mem_dom' (0, z) hz' ?_
      have hsp : 0 < shellScale (z.2 / -centreHeight) := shellScale_pos (by
        rw [lt_div_iff₀ (neg_pos.2 centreHeight_neg)]; linarith)
      have hb := IsShellOver.norm_le_of_carrier (R₁.time_mem' (1, z) hz)
        ((R₁.mem_surface_iff hz).1 hm)
      rw [hspot, norm_smul, norm_div, Real.norm_of_nonneg (mul_pos hΛ bendStretch_pos).le,
        Real.norm_of_nonneg hsp.le, div_mul_eq_mul_div, div_le_iff₀ hsp] at hb
      have hS := shellScale_div_le centreHeight_neg hz'
      have hm' : 0 < min (-centreHeight) 1 := lt_min (neg_pos.2 centreHeight_neg) one_pos
      set mz := min (z.2 - centreHeight) 1
      show ‖z.1‖ ≤ G.slope * mz
      refine le_of_mul_le_mul_left ?_ (mul_pos hΛ bendStretch_pos)
      calc Λ * bendStretch * ‖z.1‖
          ≤ surfaceBound S * (8 / min (-centreHeight) 1 * mz) :=
            hb.trans (mul_le_mul_of_nonneg_left hS (IsShellOver.surfaceBound_nonneg S))
        _ ≤ Λ * (bendStretch * G.slope * min (-centreHeight) 1 / 8) *
            (8 / min (-centreHeight) 1 * mz) :=
            mul_le_mul_of_nonneg_right hL.start (mul_nonneg (by positivity)
              (le_min (sub_pos.2 hz').le zero_le_one))
        _ = _ := by field_simp
    · show IsShellOver.along (-1) centreHeight 1 < z.2
      rw [ha]
      exact hz.1
  · exact fun z _ _ => Eventually.of_forall fun w => hmap w
  · intro i
    have hi : R₁.input 1 = similarity 0 (Λ * bendStretch * -centreHeight)
        (mul_pos (mul_pos hΛ bendStretch_pos) (neg_pos.2 centreHeight_neg)) :=
      similarity_congr rfl (by rw [ha, ha])
    have he : similarity 0 (Λ * bendStretch * -centreHeight)
          (mul_pos (mul_pos hΛ bendStretch_pos) (neg_pos.2 centreHeight_neg)) =
        (similarity 0 centreRate⁻¹ (inv_pos.2 centreRate_pos)).trans
          (similarity 0 (Λ / (1 + √2)) (div_pos hΛ (by positivity))) := by
      rw [similarity_trans]
      refine similarity_congr (by simp) ?_
      have := centreRate_pos.ne'
      have := centreHeight_neg.ne
      have : (0 : ℝ) < 1 + √2 := by positivity
      rw [bendStretch]
      field_simp
    have : (G.maps hΛ hL).input 0 = R₁.input 1 := by
      rw [hi, he]
      exact Diffeomorph.ext fun x => congrArg (fun y => similarity 0 (Λ / (1 + √2))
        (div_pos hΛ (by positivity)) y) (radialBlend_spec.2.2.2.2.2.2 0 le_rfl _)
    show AgreeRound (R₁.input 1) ((G.maps hΛ hL).input 0) ((G.maps hΛ hL).input 0 ⁻¹' K.carrier)
    rw [this]
    exact .refl_preimage_carrier (R₁.input 1) K
  · have : (G.maps hΛ hL).output 0 = R₁.output 1 :=
      similarity_congr rfl (by rw [ha, topFactor, hs0]; ring)
    show AgreeRound (R₁.output 1) ((G.maps hΛ hL).output 0) ((G.maps hΛ hL).output 0 ⁻¹' T.carrier)
    rw [this]
    exact .refl_preimage_carrier (R₁.output 1) T

/-- **At the end of the second stage the value is that of the reading of the shell.** -/
theorem sphereValue_maps :
    (G.maps hΛ hL).reading.sphereValue B Bp 1 e = (h.reading ℝ).sphereValue B Bp 0 e := by
  rw [Reading.sphereValue_eq _ B Bp 1 0 e, sphereValue_maps_zero,
    Reading.sphereValue_eq _ B Bp 1 0 e, h.sphereValue_rescaled]

end BendBounds

end Lasagna.GlTwo

end
