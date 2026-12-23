/-
A slide along a circle that makes a radius of a crossing band cover given points of the circle.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RadiusLift
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.RealMaps
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StripChange
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Sliding a circle along itself

Let the middle radius of a band lie on the core of a second band, which we orient along it.  A
slide in the second band along its core moves the middle of this radius over all points of the
core off it.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_increasingLift`: the orientation along the radius.
* `FloerTheory.TorsionNonvanishing.exists_radiusSlide`: the slide.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G H : ℝ × ℝ → S}

/-- **The orientation along a radius.**  Possibly run backwards, a core is run forwards by a
radius which it contains. -/
theorem exists_increasingLift (hG : IsBand G) (hH : IsBand H)
    (hr : ∀ t : ℝ, |t| < 1 → ∃ s, H (s, 0) = G (0, t)) :
    ∃ (H' : ℝ × ℝ → S) (u : ℝ → ℝ), IsBand H' ∧ (∀ p, ∃ q : ℝ × ℝ, q.2 = p.2 ∧ H' p = H q) ∧
      (range fun s => H' (s, 0)) = (range fun s => H (s, 0)) ∧
      ContinuousOn u (Ioo (-1) 1) ∧ StrictMonoOn u (Ioo (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, H' (u t, 0) = G (0, t) := by
  obtain ⟨u, hu, hueq, h | h⟩ := exists_radiusLift hG hH hr
  · exact ⟨H, u, hH, fun p => ⟨p, rfl, rfl⟩, rfl, hu.continuousOn,
      strictMonoOn_of_deriv_pos (convex_Ioo _ _) hu.continuousOn (by simpa using h), hueq⟩
  · refine ⟨fun p => H (-p.1, p.2), fun t => -u t, (isBand_flip hH).1,
      fun p => ⟨(-p.1, p.2), rfl, rfl⟩, (Equiv.neg ℝ).surjective.range_comp (fun s => H (s, 0)),
      hu.continuousOn.neg, ?_, fun t ht => by simpa using hueq t ht⟩
    have hanti := strictAntiOn_of_deriv_neg (convex_Ioo _ _) hu.continuousOn (by simpa using h)
    exact fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)

/-- **The slide.**  A diffeomorphism supported in the second band and isotopic to the identity keeps
its core and takes the middle of the radius over all points of the core off it, preserving the
direction. -/
theorem exists_radiusSlide (hG : IsBand G) (hH : IsBand H) {u : ℝ → ℝ}
    (huc : ContinuousOn u (Ioo (-1) 1)) (hu : StrictMonoOn u (Ioo (-1) 1))
    (hueq : ∀ t ∈ Ioo (-1 : ℝ) 1, H (u t, 0) = G (0, t)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ (ψ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (u' : ℝ → ℝ), Manifold.IsSmoothlyIsotopicRefl ψ ∧
      (∀ x, (∀ p : ℝ × ℝ, |p.2| < 1 → H p ≠ x) → ψ x = x) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → ∃ q : ℝ × ℝ, |q.2| < 1 ∧ ψ (H p) = H q) ∧
      (ψ '' range fun s => H (s, 0)) = (range fun s => H (s, 0)) ∧
      ContinuousOn u' (Ioo (-1) 1) ∧ StrictMonoOn u' (Ioo (-1) 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, H (u' t, 0) = ψ (G (0, t))) ∧
      ∀ x ∈ range fun s => H (s, 0), (∀ t : ℝ, |t| ≤ r → G (0, t) ≠ x) →
        ∃ t : ℝ, |t| < r ∧ ψ (G (0, t)) = x := by
  have hsub : Icc (-r) r ⊆ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmr : -r ∈ Ioo (-1 : ℝ) 1 := hsub ⟨le_rfl, by linarith⟩
  have hpr : r ∈ Ioo (-1 : ℝ) 1 := hsub ⟨by linarith, le_rfl⟩
  set a := u (-r) with ha
  set b := u r with hb
  have hab : a < b := hu hmr hpr (by linarith)
  have hlen : b < a + 2 * π := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith : -r ≤ r) (huc.mono hsub)
      (show a + 2 * π ∈ Icc a b from ⟨by linarith [Real.pi_pos], hlt⟩)
    have e : G (0, t) = G (0, -r) := by
      rw [← hueq t (hsub ht), hte, hH.periodic, ha, hueq _ hmr]
    have h2 : t = -r := (hG.injective (0, t) (0, -r) (abs_lt.2 (hsub ht)) (abs_lt.2 hmr) e).1
    rw [h2, ← ha] at hte
    linarith [Real.pi_pos]
  -- the arc onto its complement
  set κ : ℝ := (a + 2 * π - b) / (b - a) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκb : b + κ * (b - a) = a + 2 * π := by
    rw [hκ, div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
    ring
  obtain ⟨f, hf, hf', hfp, hfv⟩ := exists_circleLift (v := fun s => b + κ * (s - a))
    (p := a - 1) (q := b + 1) (by fun_prop) (fun s _ => by
      rw [((((hasDerivAt_id' s).sub_const a).const_mul κ).const_add b).deriv]
      linarith) (by linarith) hab.le
    (by linarith) hlen (by rw [sub_self, mul_zero, add_zero, hκb]; linarith)
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  have hgp : Periodic (fun s => f s - s) (2 * π) := fun s => by simp [hfp]
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  obtain ⟨ψ, hψi, hψ, hψfix⟩ := exists_slideIsotopy hH (δ := 1 / 4) (by norm_num) χ.contDiff
    (fun t => ⟨χ.nonneg, χ.le_one⟩)
    (fun t ht => χ.zero_of_le_dist (show (1 / 4 : ℝ) ≤ dist t 0 by simpa [Real.dist_eq] using ht))
    (g := fun s => f s - s) (hf.sub contDiff_id) hgp
    (fun s => by
      rw [deriv_fun_sub (hf.differentiable (by simp) _) differentiableAt_fun_id, deriv_id'']
      linarith [hf' s])
  have hψ0 : ∀ s, ψ (H (s, 0)) = H (f s, 0) := fun s => by
    rw [hψ (s, 0) (by simp), χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]), one_mul,
        add_sub_cancel]
  have hfs : Surjective f := fun y => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|y - f 0| / (2 * π))
    rw [div_lt_iff₀ Real.two_pi_pos] at hn
    have hper : ∀ m : ℤ, f (0 + m * (2 * π)) = f 0 + m * (2 * π) := fun m => by
      have := hgp.int_mul m 0
      linarith
    have h1 := hper (-(n : ℤ))
    have h2 := hper n
    push_cast at h1 h2
    have hy := abs_lt.1 hn
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := 0 + -(n : ℝ) * (2 * π))
      (b := 0 + (n : ℝ) * (2 * π)) (by nlinarith [Real.pi_pos, n.cast_nonneg (α := ℝ)])
      hf.continuous.continuousOn
      (show y ∈ Icc _ _ from ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩)
    exact ⟨x, hx⟩
  refine ⟨ψ, f ∘ u, hψi, fun x hx => hψfix x fun p hp => hx p (hp.trans (by norm_num)),
    fun p hp => ⟨(p.1 + χ p.2 * (f p.1 - p.1), p.2), hp, hψ p hp⟩, ?_,
        hf.continuous.comp_continuousOn huc,
    hfm.comp_strictMonoOn hu, fun t ht => by rw [comp_apply, ← hψ0, hueq t ht],
    fun x hx hoff => ?_⟩
  · rw [← range_comp, show ψ ∘ (fun s => H (s, 0)) = (fun s => H (s, 0)) ∘ f from funext hψ0,
      hfs.range_comp]
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨y, hy, hye⟩ := Periodic.exists_mem_Ico (f := fun s => H (s, 0))
      (fun s => hH.periodic s 0) Real.two_pi_pos s a
    dsimp only at hye hoff ⊢
    rw [hye] at hoff ⊢
    have hby : b < y := by
      by_contra hle
      push Not at hle
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith : -r ≤ r) (huc.mono hsub)
        (show y ∈ Icc a b from ⟨hy.1, hle⟩)
      exact hoff t (abs_le.2 ht) (by rw [← hueq t (hsub ht), hte])
    have hfa : f a = b := by rw [hfv ⟨le_rfl, hab.le⟩]; simp
    have hfb : f b = a + 2 * π := by rw [hfv ⟨hab.le, le_rfl⟩]; simpa using hκb
    obtain ⟨w, hw, hwe⟩ := intermediate_value_Ioo hab.le hf.continuous.continuousOn
      (show y ∈ Ioo (f a) (f b) from ⟨by rw [hfa]; exact hby, by rw [hfb]; exact hy.2⟩)
    obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo (by linarith : -r ≤ r) (huc.mono hsub) hw
    refine ⟨t, abs_lt.2 ht, ?_⟩
    rw [← hueq t (hsub (Ioo_subset_Icc_self ht)), hte, hψ0, hwe]

end FloerTheory.TorsionNonvanishing

end
