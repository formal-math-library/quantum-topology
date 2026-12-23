import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.TestPoints
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.QuarterTurn
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrameTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnStrip

/-!
# The bounds of the spirals

On one frame a map to the circle that turns along the longitude has bounded logarithms along the
lower circles and the bands and logarithms in thin strips, and marks tell the crossings apart.
So one width, one depth and one bound serve all strands, and for every number of turns of the
push every very negative framing puts all levels near a quarter of its turns on the falling part
of each twist.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_spiralBounds`: the map, the marks,
  the widths and the bounds.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.transport_map_spec`: they are those of a
  frame carried along.
-/

open scoped Manifold ContDiff Real

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}

/-- **The bounds of the spirals on one frame.**  All but the number `N₀` are free of the number
`a` of turns of the push and of the framing `N`. -/
theorem exists_spiralBounds [CompactSpace S] (F : TriangleFrame S t)
    (hab : IsTransversePair F.lower F.coreLongitude)
    (hdet : (intersectionMatrix F.lower F.coreLongitude).det ≠ 0) {c W₀ L : ℝ} (hW₀ : 0 < W₀)
    (hc : |c| < F.radius / 2)
    (hsq : ∀ e ∈ ({0, 1 / 2} : Set ℝ), ∀ x : ℝ × ℝ, |x.1| ≤ W₀ → |x.2| ≤ W₀ →
      F.torus (c + e + x.1, x.2) ∉ circleSet F.lower)
    {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ}
    (hstrand : ∀ W, 0 < W → W ≤ W₀ →
      ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p)) :
    ∃ (f : C(S, Circle)) (μ : ℤ) (W₁ W₂ W w b Cb : ℝ) (U V : ℝ × ℝ → ℝ)
      (La : Fin (t + 1) → C(ℝ, ℝ)) (Bl : Fin t → C(ℝ × ℝ, ℝ)) (Wit : Fin (t + 1) → Finset ℝ),
      μ ≠ 0 ∧ 0 < w ∧ w < b ∧ b < W ∧ W < W₂ ∧ W ≤ W₁ ∧ W ≤ W₀ ∧
      W₂ < F.radius ∧ W₂ ≤ W₀ ∧
      (∀ k, ∀ r ∈ Wit k,
        (∀ i u y, |y| ≤ W₂ → F.lower k (Circle.exp r) ≠ F.band i (u, y)) ∧
        (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₂ → F.lower k (Circle.exp r) ≠ F.torus x) ∧
        ∀ x : ℝ × ℝ, |x.2| ≤ W₂ → F.lower k (Circle.exp r) ≠ F.torus x) ∧
      (∀ k (s s' : ℝ), F.lower k (Circle.exp s) ∈ circleSet F.coreLongitude →
        F.lower k (Circle.exp s') ∈ circleSet F.coreLongitude →
        (∀ r ∈ Wit k, crossCount r s s' = 0) → Circle.exp s = Circle.exp s') ∧
      0 < W₁ ∧ |c| + W₁ < F.radius ∧
      ContinuousOn U {x | |x.2| ≤ W₁} ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x)) ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * μ) ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * μ * x.1| ≤ Cb) ∧
      ContinuousOn V {x | |x.1 - c| ≤ W₁ ∧ |x.2| ≤ 1} ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → Circle.exp (V x) = f (F.torus x)) ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → |V x| ≤ Cb) ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ W₁ → U x = V x) ∧
      (∀ k s, Circle.exp (La k s) = f (F.lower k (Circle.exp s)) ∧
        La k (s + 2 * π) = La k s ∧ |La k s| ≤ Cb) ∧
      (∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Circle.exp (Bl i p) = f (F.band i p) ∧
        Bl i (p.1 + 2 * π, p.2) = Bl i p ∧ |Bl i p| ≤ Cb) ∧
      0 ≤ Cb ∧ (∀ p, ∀ y ∈ Icc 0 w, |gam p y| ≤ Cb) ∧ (∀ p, |gam p 0| ≤ Cb) ∧
      ∀ a : ℕ, ∃ N₀ : ℕ, ∀ N : ℤ, N ≤ -(N₀ : ℤ) →
        let R := (2 * t + 4) * Cb + 2 * π * |(μ : ℝ)| * (Cb + a + 3)
        let σ := fun u => N * Real.periodicStep 0 (2 * W) id u
        N < 0 ∧ (N : ℝ) < -(8 * R + 8) ∧
        (∀ p, AntitoneOn (fun u => c + σ u - gam p (-u)) (Icc (-b) b)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ 2 * R + Cb + 5 →
          (∀ p, (j : ℝ) ∈ Ioo (3 / 10 * ε + (c + σ 0 - gam p 0))
            (3 / 10 * ε + (c + σ (-w) - gam p w))) ∧
          (j : ℝ) ∈ Ioo (3 / 10 * ε + σ 0) (3 / 10 * ε + σ (-w)) := by
  obtain ⟨f, hlow, hcore, hlong⟩ := exists_longitudeMap F hab hdet
  obtain ⟨μ, W₁, C₀, U, V, hW₁, hW₁r, hμ, hUc, hUe, hUp, hUb, hVc, hVe, hVb, hUV⟩ :=
    exists_stripLifts F f hc
  obtain ⟨C₁, La, hLa⟩ := exists_lowerLifts F f hlow
  obtain ⟨C₂, Bl, hBl⟩ := exists_bandLifts F f hcore
  have hc0 : F.torus (c, 0) ∉ circleSet F.lower := by
    simpa using hsq 0 (by simp) (0, 0) (by simp [hW₀.le]) (by simp [hW₀.le])
  obtain ⟨Wit, Wt, hWt, hWit, hsep⟩ :=
    F.exists_testWitnesses (c := c) (by linarith [F.radius_pos]) hc0
  set W₂ := min (min Wt W₀) (F.radius / 2) with hW₂def
  have hW₂ : 0 < W₂ := lt_min (lt_min hWt hW₀) (half_pos F.radius_pos)
  have hW₂t : W₂ ≤ Wt := (min_le_left _ _).trans (min_le_left _ _)
  have hW₂0 : W₂ ≤ W₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hW₂r : W₂ < F.radius := (min_le_right _ _).trans_lt (half_lt_self F.radius_pos)
  set W := min W₁ W₂ / 2
  have hW : 0 < W := half_pos (lt_min hW₁ hW₂)
  have hWlt : W < min W₁ W₂ := half_lt_self (lt_min hW₁ hW₂)
  have hWW₁ : W ≤ W₁ := hWlt.le.trans (min_le_left _ _)
  have hWW₂ : W < W₂ := hWlt.trans_le (min_le_right _ _)
  have hWW₀ : W ≤ W₀ := hWW₂.le.trans hW₂0
  have hW2 : W < 1 / 2 := by linarith [F.radius_lt]
  obtain ⟨w, b, hw, hwb, hbW, hquarter⟩ := exists_quarterTurn hW hW2
  have hgam : ∀ p, ∃ B, ∀ y ∈ Icc 0 w, ‖gam p y‖ ≤ B := fun p => by
    obtain ⟨η, hp⟩ := hstrand W hW hWW₀ p
    exact isCompact_Icc.exists_bound_of_continuousOn fun y hy =>
      (hp.differentiableAt y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
  choose B hB using hgam
  obtain ⟨C₃, hC₃⟩ := Finite.bddAbove_range B
  set Cb := max (max (max C₀ C₁) (max C₂ C₃)) 0
  have hC0 : C₀ ≤ Cb := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC1 : C₁ ≤ Cb := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC2 : C₂ ≤ Cb := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hC3 : C₃ ≤ Cb := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hCb : 0 ≤ Cb := le_max_right _ _
  have hgb : ∀ p, ∀ y ∈ Icc 0 w, |gam p y| ≤ Cb := fun p y hy =>
    (hB p y hy).trans ((hC₃ ⟨p, rfl⟩).trans hC3)
  refine ⟨f, μ, W₁, W₂, W, w, b, Cb, U, V, La, Bl, Wit, hμ ▸ hlong, hw, hwb, hbW, hWW₂, hWW₁,
    hWW₀, hW₂r, hW₂0, fun k r hr => ?_, hsep, hW₁, hW₁r, hUc, hUe, hUp,
    fun x hx => (hUb x hx).trans hC0, hVc, hVe, fun x hx hx' => (hVb x hx hx').trans hC0, hUV,
    fun k s => ⟨(hLa k s).1, (hLa k s).2.1, (hLa k s).2.2.trans hC1⟩,
    fun i p hp => ⟨(hBl i p hp).1, (hBl i p hp).2.1, (hBl i p hp).2.2.trans hC2⟩,
    hCb, hgb, fun p => hgb p 0 ⟨le_rfl, hw.le⟩, fun a => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hWit k r hr
    exact ⟨fun i u y hy => h1 i u y (hy.trans hW₂t), fun x hx => h2 x (hx.trans hW₂t),
      fun x hx => h3 x (hx.trans hW₂t)⟩
  set R := (2 * t + 4) * Cb + 2 * π * |(μ : ℝ)| * (Cb + a + 3)
  obtain ⟨N₁, hN₁⟩ := hquarter (max L 0) (|c| + Cb) (2 * R + Cb + 5)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 * R + 8)
  refine ⟨max N₁ (N₂ + 1), fun N hN => ?_⟩
  have hN' : N ≤ -(N₁ : ℤ) := hN.trans (by simp)
  have hNR : (N : ℝ) < -(8 * R + 8) := by
    have h : N ≤ -((N₂ + 1 : ℕ) : ℤ) :=
      hN.trans (neg_le_neg (by exact_mod_cast le_max_right N₁ (N₂ + 1)))
    have : (N : ℝ) ≤ -((N₂ : ℝ) + 1) := by exact_mod_cast h
    linarith
  have hp : ∀ p, (∀ y ∈ Ioo (-W) W, DifferentiableAt ℝ (gam p) y ∧ |deriv (gam p) y| ≤ max L 0) ∧
      |c - gam p 0| ≤ |c| + Cb ∧ |c - gam p w| ≤ |c| + Cb := fun p => by
    obtain ⟨η, hp⟩ := hstrand W hW hWW₀ p
    exact ⟨fun y hy => ⟨hp.differentiableAt y hy, (hp.deriv_le y hy).trans (le_max_left _ _)⟩,
      (abs_sub _ _).trans (add_le_add le_rfl (hgb p 0 ⟨le_rfl, hw.le⟩)),
      (abs_sub _ _).trans (add_le_add le_rfl (hgb p w ⟨hw.le, le_rfl⟩))⟩
  refine ⟨?_, hNR, fun p => (hN₁ N hN' c (gam p) (hp p).1 (hp p).2.1 (hp p).2.2).1,
    fun ε hε hε' j hj =>
      ⟨fun p => (hN₁ N hN' c (gam p) (hp p).1 (hp p).2.1 (hp p).2.2).2 ε hε hε' j hj, ?_⟩⟩
  · have hR : 0 ≤ R := by positivity
    have : (N : ℝ) < 0 := by linarith
    exact_mod_cast this
  · have h0 : |(0 : ℝ) - 0| ≤ |c| + Cb := by
      simpa using add_nonneg (abs_nonneg c) hCb
    simpa using (hN₁ N hN' 0 (fun _ => 0)
      (fun y _ => ⟨differentiableAt_const _, by simp⟩) h0 h0).2 ε hε hε' j hj

/-- **A map and its frame carried along.**  The map carried along reads on the carried circles,
bands and coordinates what the map reads on the frame, and the coincidences are the same. -/
theorem transport_map_spec {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (F : TriangleFrame S t)
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (f : C(S, Circle)) :
    let F' := F.transport e hpos
    let f' := f.comp ⟨e.symm, e.symm.continuous⟩
    (∀ x, f' (F'.torus x) = f (F.torus x)) ∧ (∀ k z, f' (F'.lower k z) = f (F.lower k z)) ∧
      (∀ i p, f' (F'.band i p) = f (F.band i p)) ∧
      (∀ k z i p, F'.lower k z = F'.band i p ↔ F.lower k z = F.band i p) ∧
      (∀ k z x, F'.lower k z = F'.torus x ↔ F.lower k z = F.torus x) ∧
      ∀ k z, F'.lower k z ∈ circleSet F'.coreLongitude ↔
        F.lower k z ∈ circleSet F.coreLongitude := by
  intro F' f'
  refine ⟨fun x => congrArg f (e.symm_apply_apply _), fun k z => congrArg f (e.symm_apply_apply _),
    fun i p => congrArg f (e.symm_apply_apply _), fun k z i p => e.injective.eq_iff,
    fun k z x => e.injective.eq_iff, fun k z => ?_⟩
  rw [circleSet_coreLongitude, circleSet_coreLongitude]
  simp only [F', TriangleFrame.transport, mem_union, mem_iUnion, mem_range, comp_apply,
    EmbeddingLike.apply_eq_iff_eq]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
