/-
Cuts of the second curve out of the band of the meridian, for the labels of the three steps.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalLevels
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductFirst
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductPush
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductSecond
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductThird

/-!
# The cut of the labels

A cut between the windows `i` and `i + 1` lies between the foot of the finger and the meridian of
the next window, and there the second curve is out of the middle half of the band of the meridian.
So near the cut the points of the band of the push off the curve are off the families of all three
steps, out of the tunnels and fixed by the push.  The segment of the radius of the basepoints is
fixed too if the push avoids it, and it misses the pushed family.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_cut`: the points beside a cut.
* `KnotFloer.SurgeryFormula.IsFingerPush.radius_notMem_pushed`: the segment of the radius.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- A point off the middle halves of all bands is on no family of waves whose curve lies there. -/
theorem notMem_waveFamily {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) {γ : Circle → S} {p : S}
    (hp : p ∉ halfBands F) (hγ : p ∉ range γ) : p ∉ circleSet (waveFamily F v γ) := fun h => by
  obtain ⟨j, hj'⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self] at hj'
    exact hγ hj'
  · obtain ⟨u, rfl⟩ := hj'
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hj] at hp
    exact hp (band_mem_halfBands hj (p := (x, wave v x)) ((abs_wave_le v x).trans hv))

variable [RiemannSurface S] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν : ℝ} {γ δ : Circle → S}
  {i : ℤ} {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

omit [RiemannSurface S] in
/-- **The cut of the labels.**  A cut in the gap after the window `i` is in the interval of the
third step, and near it the points of the band of the push off the curve are fixed by the push,
out of the middle half of the band of the meridian and off the families and tunnels of each of
the three steps. -/
theorem IsTwistedSystem.exists_cut (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hκ : 0 ≤ κ) (hν : 0 < ν)
    (hκν : κ + ν < 1 / 8) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4))) :
    cutPosition x₀ q i ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν))
        (windowParam a₀ δ₀ q (i + 1) 0) ∧
      ∃ ρ ∈ Ioo (0 : ℝ) (1 / 4), ∀ v : ℝ, v ≠ 0 → |v| ≤ ρ →
        e (G (cutPosition x₀ q i, v)) = G (cutPosition x₀ q i, v) ∧
        G (cutPosition x₀ q i, v) ∉ F.band F.μ '' {p | |p.2| ≤ 1 / 2} ∧
        G (cutPosition x₀ q i, v) ∈
          tripleOutside F (fractionalFamily F δ) F.core (dipFamily F κ) ∧
        G (cutPosition x₀ q i, v) ∈
          tripleOutside F (fractionalFamily F δ) (dipFamily F κ) (pushedFamily F κ ν e) ∧
        G (cutPosition x₀ q i, v) ∈ tripleOutside F (fractionalFamily F δ)
          (waveFamily F (0, 1 / 16) (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
          F.core := by
  have : T2Space S := F.isOfType.t2Space
  have hq : 0 < q := D.second.strands.pos
  have hδ₀ := D.second.frame.pos
  have hδ₁ := D.second.frame.le_one
  have hν8 : ν < 1 / 8 := by linarith
  have hπ := Real.pi_gt_three
  obtain ⟨hx₁, hx₂⟩ := hx₀
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ₀ hδ₁ hν hν8
  obtain ⟨houtA, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ₀ hδ₁ hν hν8
  set y₀ := cutPosition x₀ q i with hy₀def
  have hy₀ : y₀ ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν))
      (windowParam a₀ δ₀ q (i + 1) 0) := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [hy₀def, cutPosition, windowParam, mem_Ioo, div_lt_div_iff_of_pos_right hq']
    push_cast
    constructor <;> nlinarith
  refine ⟨hy₀, ?_⟩
  set W := F.band F.μ '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hW : IsClosed W := (F.isBand F.μ).isClosed_image_middle
  have hoff : G (y₀, 0) ∉ W := by
    rintro ⟨⟨s, θ⟩, ⟨-, hθ⟩, he⟩
    rw [← P.apply_zero] at he
    obtain ⟨l, hl, -⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
      D.second.injective ((abs_le.2 hθ).trans (by norm_num)) he.symm
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hl
    have hk : x₀ - a₀ + δ₀ * θ = ((l - i + j * q : ℤ) : ℝ) * (2 * π) := by
      simp only [hy₀def, cutPosition] at hj
      field_simp at hj
      push_cast
      linarith
    have hlo : 0 < x₀ - a₀ + δ₀ * θ := by nlinarith [hθ.1]
    have hhi : x₀ - a₀ + δ₀ * θ < 2 * π := by nlinarith [hθ.2]
    rw [hk] at hlo hhi
    have h0 : (0 : ℤ) < l - i + j * q := by
      exact_mod_cast (pos_of_mul_pos_left hlo Real.two_pi_pos.le)
    have h1 : l - i + j * q < (1 : ℤ) := by
      exact_mod_cast (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hhi
    omega
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((P.isBand.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds (x := (0 : ℝ))
      (hW.isOpen_compl.mem_nhds hoff))
  refine ⟨min (r / 2) (1 / 8), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun v hv0 hv => ?_⟩
  have hvW : G (y₀, v) ∉ W := hball (by
    rw [Real.dist_eq, sub_zero]
    exact (hv.trans (min_le_left _ _)).trans_lt (by linarith))
  have hv8 : |v| ≤ 1 / 8 := hv.trans (min_le_right _ _)
  have hv1 : |v| < 1 := hv8.trans_lt (by norm_num)
  have hspan : y₀ ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hfix : e (G (y₀, v)) = G (y₀, v) := P.fixes _ fun ⟨p, hp, hpe⟩ => by
    obtain ⟨h1, h2⟩ := fingerBox_subset hp
    have := congrArg Prod.snd (P.eq_of_span hq hδ₀ hδ₁ hν hν8 h1 h2 (p' := (y₀, v)) hspan hv1 hpe)
    simp only at this
    linarith [hp.2.1, (abs_le.1 hv8).2]
  have hthird := P.mem_tripleOutside hq hδ₀ hδ₁ hν hν8 (p := (y₀, v)) hspan hv1 hv0
    (by
      rw [houtA v hv1 fun h => by linarith [h.1, (abs_le.1 hv8).2]]
      exact hy₀.1.ne') hy₀.2.ne
  have hhb : G (y₀, v) ∉ halfBands F := P.tunnels (y₀, v) hv1
  have hgraph : ∀ {h : ℝ → ℝ}, Periodic h (2 * π) → (∀ s, |h s| < 1 / 2) →
      G (y₀, v) ∉ range (graphCircle (F.band F.μ) h) := fun {h} hp hb ⟨u, hu⟩ => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp)] at hu
    exact hvW (hu ▸ mem_image_of_mem _ ⟨mem_univ _, abs_le.1 (hb s).le⟩)
  obtain ⟨⟨-, hfp⟩, -, hgp⟩ := moveHeight_spec κ ν F.s₀
  have hdip : G (y₀, v) ∉ circleSet (dipFamily F κ) :=
    notMem_waveFamily (by norm_num [dipWave]) hhb (hgraph hfp fun s =>
      (moveHeight_mem hκ hν.le hκν F.s₀ s).1)
  have hpush : G (y₀, v) ∉ circleSet (pushedFamily F κ ν e) :=
    notMem_waveFamily (by norm_num [lowWave]) hhb fun ⟨u, hu⟩ => hgraph hgp
      (fun s => (moveHeight_mem hκ hν.le hκν F.s₀ s).2.1) ⟨u, e.injective (hu.trans hfix.symm)⟩
  exact ⟨hfix, fun ⟨p, hp, hpe⟩ => hvW ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, hpe⟩,
    ⟨fun h => h.elim (fun h => h.elim (fun h => hthird.1 (Or.inl (Or.inl h)))
      fun h => hthird.1 (Or.inr h)) hdip, hthird.2⟩,
    ⟨fun h => h.elim (fun h => h.elim (fun h => hthird.1 (Or.inl (Or.inl h))) hdip) hpush,
      hthird.2⟩, hthird⟩

omit [RiemannSurface S] in
/-- **The segment of the radius of the basepoints misses the pushed family**, and the push fixes
it, if it is among the points that the band of the push avoids: at that radius the lowered height
is below `-1 / 4`. -/
theorem IsFingerPush.radius_notMem_pushed (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8) {r : ℝ} (hr : |r| ≤ 1 / 4) (hZ : F.band F.μ (F.s₀, r) ∈ Z) :
    e (F.band F.μ (F.s₀, r)) = F.band F.μ (F.s₀, r) ∧
      F.band F.μ (F.s₀, r) ∉ circleSet (pushedFamily F κ ν e) := by
  have hr1 : |r| < 1 := hr.trans_lt (by norm_num)
  have hfix : e (F.band F.μ (F.s₀, r)) = F.band F.μ (F.s₀, r) := P.fixes _ fun ⟨p, hp, hpe⟩ =>
    P.misses p (fingerBox_subset hp).1 (fingerBox_subset hp).2 (hpe ▸ hZ)
  refine ⟨hfix, notMem_waveFamily (by norm_num [lowWave]) (fun h => ?_) fun ⟨u, hu⟩ => ?_⟩
  · obtain ⟨j, hj, p, hp, hpe⟩ := mem_iUnion₂.1 h
    exact hj (F.band_disjoint j F.μ p (F.s₀, r) (hp.trans_lt (by norm_num)) hr1 hpe)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨-, -, hgp⟩ := moveHeight_spec κ ν F.s₀
  have h1 := e.injective (hu.trans hfix.symm)
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hgp)] at h1
  have hb := (productHeight_mem hκ hν.le (s - (F.s₀ + π))).2
  obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (s, lowHeight κ ν F.s₀ s) (F.s₀, r)
    (by
      simp only [lowHeight]
      exact abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩) hr1 h1
  have he : lowHeight κ ν F.s₀ s = -(1 / 4) - κ - ν := by
    rw [show s = F.s₀ + (k : ℝ) * (2 * π) by simp only at hk; linarith, hgp.int_mul k, lowHeight,
      show F.s₀ - (F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (productHeight_spec κ ν).2.2.int_mul (-1) π, productHeight_pi.2]
  simp only at h2
  rw [he] at h2
  obtain ⟨h3, -⟩ := abs_le.1 hr
  linarith

end KnotFloer.SurgeryFormula

end
