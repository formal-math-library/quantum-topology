/-
Twins along runs with regular projection.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Regular
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin

/-!
# Twins along regular runs

Along a run with regular projection the double points move without meeting and each keeps the
order of its two heights.  So two families with one shadow that are twins at one time of the run
are twins at every time, with the marks that move along.

## Main results

* `FurtherProofs.LasagnaBraid.isTwinAt_of_regular`: **twins stay twins.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks FloerLinks.Sweep
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ}

/-- A continuous function without zeros on an interval keeps its sign. -/
theorem pos_iff_pos_of_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, f t ≠ 0) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    0 < f s ↔ 0 < f t := by
  have key : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → 0 < f s → 0 < f t := fun {s t} hs ht h' => by
    by_contra hn
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Icc.intermediate_value ht hs hf ⟨not_lt.1 hn, h'.le⟩
    exact h r hr hr0
  exact ⟨key hs ht, key ht hs⟩

/-- **Twins stay twins** along a run with regular projection, the marks moving along. -/
theorem isTwinAt_of_regular {Q R : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R) {x y : ℝ}
    (hreg : ∀ u ∈ Icc x y, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q u))
    (hshadow : ∀ u ∈ Icc x y, ∀ i θ, planeProj (R u i θ) = planeProj (Q u i θ))
    {A : Fin 2 → Fin n} {μ : Fin 2 → ℝ → ℝ} (hμ : ∀ e, ContinuousOn (μ e) (Icc x y))
    (hdouble : ∀ u ∈ Icc x y, ∀ e, IsDouble (Q u) (Q u (A e) (μ e u))) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc x y) (h : IsTwinAt (Q u₀) (R u₀) fun e => (A e, μ e u₀)) {u : ℝ}
    (hu : u ∈ Icc x y) : IsTwinAt (Q u) (R u) fun e => (A e, μ e u) := by
  rcases eq_or_lt_of_le (hu.1.trans hu.2) with hxy | hxy
  · obtain rfl : u = u₀ := by linarith [hu.1, hu.2, hu₀.1, hu₀.2]
    exact h
  let w : ℝ → ℝ := fun r => x + r * (y - x)
  have hw : MapsTo w (Icc 0 1) (Icc x y) := fun r hr => by
    constructor <;> nlinarith [hr.1, hr.2]
  have hsurj : ∀ v ∈ Icc x y, ∃ r ∈ Icc (0 : ℝ) 1, w r = v := fun v hv =>
    ⟨(v - x) / (y - x), ⟨div_nonneg (by linarith [hv.1]) (by linarith),
      div_le_one_of_le₀ (by linarith [hv.2]) (by linarith)⟩,
      by simp [w, div_mul_cancel₀ _ (sub_ne_zero.2 hxy.ne')]⟩
  obtain ⟨r₀, hr₀, rfl⟩ := hsurj u₀ hu₀
  obtain ⟨r, hr, rfl⟩ := hsurj u hu
  have hwc : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hsm : ∀ {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, Link.IsLinkFamily Q → ∀ i,
      ContDiff ℝ ∞ fun p : ℝ × ℝ => Q (w p.1) i p.2 := fun {Q} hQ i => by
    have hc := Link.IsLinkFamily.comp hQ hwc i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hc
  obtain ⟨G, φ, hG, hG0, hφ, hφc, hφ0, hGF⟩ := PlanarStep.exists_planeMotion
    (F := fun r => Q (w r)) (hsm hQ) fun r hr => hreg _ (hw hr)
  obtain ⟨P₀, hP₀⟩ := hreg _ (hw (left_mem_Icc.2 zero_le_one))
  obtain ⟨D, g, hu', hap, hd⟩ := Picture.exists_drawnLink_of_isProjectionOf hP₀
  have hdraws : ∀ r ∈ Icc (0 : ℝ) 1, Draws D (Q (w r)) (g.trans (G r)) := fun r hr =>
    PlanarStep.draws_motion hd (fun i => (hsm hQ i).continuous) (fun r hr => hreg _ (hw hr)) hG
      hG0 hφ hφc hφ0 hGF hr
  have hpc : Continuous planeProj := by unfold planeProj; fun_prop
  -- each mark stays over one crossing
  choose q hq using fun c : Fin D.numCrossings => Placement.exists_crossPoint (D := D) c
  have hmark : ∀ e, ∃ z, ∀ r ∈ Icc (0 : ℝ) 1,
      planeProj (Q (w r) (A e) (μ e (w r))) = G r (g z) := by
    intro e
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∃ c,
        planeProj (Q (w r) (A e) (μ e (w r))) = G r (g (q c)) := fun r hr => by
      obtain ⟨hx, v, hv, hne, hxv⟩ := hdouble _ (hw hr) e
      obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double (hdraws r hr) hx hv hne.symm hxv.symm
      refine ⟨c, ?_⟩
      rw [← Placement.crossPoint_unique hc (hq c).1]
      exact ((g.trans (G r)).apply_symm_apply _).symm
    obtain ⟨c, hc⟩ := hmem 0 (left_mem_Icc.2 zero_le_one)
    refine ⟨q c, fun r hr => eq_of_forall_exists_eq isPreconnected_Icc
      (hpc.comp_continuousOn ((hsm hQ (A e)).continuous.comp_continuousOn
        (continuousOn_id.prodMk ((hμ e).comp hwc.continuous.continuousOn hw))))
      (c := fun c r => G r (g (q c)))
      (fun c => (hG.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (fun t _ c c' he => Placement.crossPoint_injective (hq c).1
        (((G t).injective.comp g.injective) he ▸ (hq c').1))
      hmem (left_mem_Icc.2 zero_le_one) hc hr⟩
  choose z hz using hmark
  refine ⟨hshadow _ hu, hdouble _ hu, fun he => h.ne ?_, fun i s j t hst hlt => ?_⟩
  · rw [hz 0 r hr, hz 1 r hr] at he
    rw [hz 0 r₀ hr₀, hz 1 r₀ hr₀, (G r).injective he]
  -- the double point is followed from time to time
  obtain ⟨s₀, rfl⟩ := (hφ r i).surjective s
  obtain ⟨t₀, rfl⟩ := (hφ r j).surjective t
  rw [← hGF r hr, ← hGF r hr] at hst
  have hst₀ : planeProj (Q (w 0) i s₀) = planeProj (Q (w 0) j t₀) := (G r).injective hst
  have hproj : ∀ v ∈ Icc (0 : ℝ) 1,
      planeProj (Q (w v) i (φ v i s₀)) = planeProj (Q (w v) j (φ v j t₀)) := fun v hv => by
    rw [← hGF v hv, ← hGF v hv, hst₀]
  have hsame : ∀ {v}, Diagram.SameParam i j (φ v i s₀) (φ v j t₀) →
      Diagram.SameParam i j s₀ t₀ := by
    rintro v ⟨rfl, k, hk⟩
    refine ⟨rfl, k, ?_⟩
    have : s₀ = t₀ + k * (2 * Real.pi) := (hφ v i).strictMono.injective
      (by rw [(hφ v i).add_int_mul]; linarith)
    linarith
  have hne₀ : ¬ Diagram.SameParam i j s₀ t₀ := by
    rintro ⟨rfl, k, hk⟩
    rw [show s₀ = t₀ + k * (2 * Real.pi) by linarith, (hφ r i).add_int_mul,
      ((Q (w r)).periodic i).int_mul] at hlt
    exact lt_irrefl _ hlt
  -- over each other the two points have different heights, so their order is kept
  have hswap : ∀ F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, ∀ v,
      planeProj (F (w v) i (φ v i s₀)) = planeProj (F (w v) j (φ v j t₀)) →
      F (w v) i (φ v i s₀) 2 ≠ F (w v) j (φ v j t₀) 2 := fun F v hp he => by
    refine hne₀ (hsame (v := v) ((F (w v)).injective (PiLp.ext fun l => ?_)))
    simp only [planeProj, Prod.ext_iff] at hp
    fin_cases l
    exacts [hp.1, hp.2, he]
  have hsign : ∀ {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, Link.IsLinkFamily F →
      (∀ v ∈ Icc (0 : ℝ) 1, planeProj (F (w v) i (φ v i s₀)) = planeProj (F (w v) j (φ v j t₀))) →
      (F (w r) i (φ r i s₀) 2 < F (w r) j (φ r j t₀) 2 ↔
        F (w r₀) i (φ r₀ i s₀) 2 < F (w r₀) j (φ r₀ j t₀) 2) := fun {F} hF hp => by
    have hc : ∀ l a, Continuous fun v => F (w v) l (φ v l a) 2 := fun l a =>
      (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp ((hsm hF l).continuous.comp
        (continuous_id.prodMk ((hφc l).comp (continuous_id.prodMk continuous_const))))
    have := pos_iff_pos_of_ne_zero (f := fun v => F (w v) j (φ v j t₀) 2 - F (w v) i (φ v i s₀) 2)
      ((hc j t₀).sub (hc i s₀)).continuousOn
      (fun v hv h0 => hswap F v (hp v hv) (sub_eq_zero.1 h0).symm) hr hr₀
    simpa only [sub_pos] using this
  have hR' : ∀ v ∈ Icc (0 : ℝ) 1,
      planeProj (R (w v) i (φ v i s₀)) = planeProj (R (w v) j (φ v j t₀)) := fun v hv => by
    rw [hshadow _ (hw hv), hshadow _ (hw hv), hproj v hv]
  have flip : ∀ v ∈ Icc (0 : ℝ) 1, R (w v) j (φ v j t₀) 2 < R (w v) i (φ v i s₀) 2 ↔
      ¬ R (w v) i (φ v i s₀) 2 < R (w v) j (φ v j t₀) 2 := fun v hv =>
    ⟨lt_asymm, fun h => lt_of_le_of_ne (not_lt.1 h) (hswap R v (hR' v hv)).symm⟩
  rw [flip r hr, hsign hR hR', ← flip r₀ hr₀,
    h.reversed i _ j _ (hproj r₀ hr₀) ((hsign hQ hproj).1 hlt)]
  refine exists_congr fun e => ?_
  rw [hz e r hr, hz e r₀ hr₀, ← hGF r hr, ← hGF r₀ hr₀, (G r₀).injective.eq_iff,
    (G r).injective.eq_iff]

end FurtherProofs.LasagnaBraid

end
