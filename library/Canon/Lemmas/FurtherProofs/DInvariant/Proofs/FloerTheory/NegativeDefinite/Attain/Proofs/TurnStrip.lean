import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.TurnMap

/-!
# Logarithms on the strips

A map to the circle that reads the turns along the longitude has, on the strip about the
longitude, a logarithm that grows by `2 π m` along a period, `m` being the degree, and on a short
piece of the strip about a parallel of the meridian a bounded logarithm that agrees with it.  Along
circles and bands on which the degree is zero the logarithms are periodic, hence bounded.  Nothing
here depends on a twist.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_longitudeMap`: the map.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_stripLifts`: the logarithms about
  the longitude and parallel.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_lowerLifts`, `exists_bandLifts`:
  those along circles and bands. -/

open scoped Manifold ContDiff Real

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame Bruschlinsky

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

/-- A map of the plane to the circle has a logarithm, which turns with a period in the first
coordinate as often as along the first axis. -/
theorem exists_planeLift {p : ℝ} (g : C(ℝ × ℝ, Circle))
    (hg : ∀ x : ℝ × ℝ, g (x.1 + p, x.2) = g x) {f : C(Circle, Circle)}
    (hf : ∀ s : ℝ, f (Circle.exp s) = g (s / (2 * π) * p, 0)) :
    ∃ U : C(ℝ × ℝ, ℝ), (∀ x, Circle.exp (U x) = g x) ∧
      ∀ x : ℝ × ℝ, U (x.1 + p, x.2) = U x + 2 * π * (Circle.degree f : ℤ) := by
  obtain ⟨U, hU⟩ := isNull_of_contractibleSpace g
  refine ⟨U, fun x => (hU x).symm, fun x => ?_⟩
  have h0 := Circle.lift_add_two_pi (F := fun s => U (s / (2 * π) * p, 0)) (f := f) (by fun_prop)
    (fun s => (hU _).symm.trans (hf s).symm) 0
  simp only [zero_add, zero_div, zero_mul, div_self Real.two_pi_pos.ne', one_mul] at h0
  refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun x : ℝ × ℝ => U (x.1 + p, x.2))
    (g₂ := fun x : ℝ × ℝ => U x + 2 * π * (Circle.degree f : ℤ))
    (by fun_prop) (by fun_prop) (funext fun x => ?_) (0, 0) ?_) x
  · simp only [comp_apply, Circle.exp_add, ← hU, hg]
    rw [mul_comm (2 * π), Circle.exp_int_mul_two_pi, mul_one]
  · show U (0 + p, 0) = _
    rw [zero_add, h0]
    ring

/-- A continuous function that is periodic in the first coordinate is bounded on strips. -/
theorem exists_bound_of_periodic {p : ℝ} (hp : 0 < p) (K : ℝ) {h : ℝ × ℝ → ℝ} (hc : Continuous h)
    (hper : ∀ x : ℝ × ℝ, h (x.1 + p, x.2) = h x) :
    ∃ C, ∀ x : ℝ × ℝ, |x.2| ≤ K → |h x| ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := p)).prod
    (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨u, hu, he⟩ :=
    Periodic.exists_mem_Ico₀ (f := fun u => h (u, x.2)) (fun u => hper (u, x.2)) hp x.1
  rw [show h x = h (u, x.2) from he]
  exact hC (u, x.2) ⟨Ico_subset_Icc_self hu, abs_le.1 hx⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The cores of the tunnels with the longitude are embedded. -/
theorem isSmoothEmbedding_coreLongitude [RiemannSurface S] (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.coreLongitude k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [coreLongitude, Fin.snoc_last]
    exact F.isSmoothEmbedding_longitudeChart contDiff_const (fun _ => ⟨0, by simp⟩)
      fun u => F.longitude_mem_cross _
  | cast i =>
    simp only [coreLongitude, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp

/-- **The map that reads the turns along the longitude.** -/
theorem exists_longitudeMap [RiemannSurface S] [CompactSpace S]
    (hab : IsTransversePair F.lower F.coreLongitude)
    (hdet : (intersectionMatrix F.lower F.coreLongitude).det ≠ 0) :
    ∃ f : C(S, Circle),
      (∀ k, Circle.degree
        (f.comp ⟨F.lower k, (F.lower_isSmoothEmbedding k).isEmbedding.continuous⟩) = 0) ∧
      (∀ i : Fin t, Circle.degree (f.comp ⟨F.coreLongitude i.castSucc,
        (isSmoothEmbedding_coreLongitude F i.castSucc).isEmbedding.continuous⟩) = 0) ∧
      Circle.degree (f.comp ⟨F.coreLongitude (Fin.last t),
        (isSmoothEmbedding_coreLongitude F (Fin.last t)).isEmbedding.continuous⟩) ≠ 0 :=
  exists_lastDegreeMap F (isSmoothEmbedding_coreLongitude F) hab hdet

/-- **The logarithms about the longitude and about a parallel of the meridian.** -/
theorem exists_stripLifts [RiemannSurface S] (f : C(S, Circle)) {c : ℝ}
    (hc : |c| < F.radius / 2) :
    ∃ (m : ℤ) (W₁ C : ℝ) (U V : ℝ × ℝ → ℝ), 0 < W₁ ∧ |c| + W₁ < F.radius ∧
      m = Circle.degree (f.comp ⟨F.coreLongitude (Fin.last t),
        (isSmoothEmbedding_coreLongitude F (Fin.last t)).isEmbedding.continuous⟩) ∧
      ContinuousOn U {x | |x.2| ≤ W₁} ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x)) ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * m) ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * m * x.1| ≤ C) ∧
      ContinuousOn V {x | |x.1 - c| ≤ W₁ ∧ |x.2| ≤ 1} ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → Circle.exp (V x) = f (F.torus x)) ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → |V x| ≤ C) ∧
      ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ W₁ → U x = V x := by
  have hr := F.radius_pos
  set W₁ := F.radius / 4 with hW₁
  have hW : -W₁ ≤ W₁ := by linarith
  have hP : Continuous fun x : ℝ => (projIcc (-W₁) W₁ hW x : ℝ) := by fun_prop
  have hP' : ∀ x : ℝ, |(projIcc (-W₁) W₁ hW x : ℝ)| ≤ W₁ := fun x => abs_le.2 (projIcc _ _ hW x).2
  have hPid : ∀ {x : ℝ}, |x| ≤ W₁ → (projIcc (-W₁) W₁ hW x : ℝ) = x := fun hx => by
    rw [projIcc_of_mem hW (abs_le.1 hx)]
  -- the maps on the two pieces
  have hcrossU : ∀ x : ℝ × ℝ, (x.1, (projIcc (-W₁) W₁ hW x.2 : ℝ)) ∈ cross F.radius := fun x =>
    mem_cross.2 (Or.inr ⟨0, by
      simp only [Int.cast_zero, sub_zero]
      linarith [hP' x.2]⟩)
  have hcrossV : ∀ x : ℝ × ℝ, (c + (projIcc (-W₁) W₁ hW (x.1 - c) : ℝ), x.2) ∈ cross F.radius :=
    fun x => mem_cross.2 (Or.inl ⟨0, by
      simp only [Int.cast_zero, sub_zero]
      linarith [hP' (x.1 - c), abs_add_le c (projIcc (-W₁) W₁ hW (x.1 - c) : ℝ)]⟩)
  have hcont : ∀ {p : ℝ × ℝ → ℝ × ℝ}, Continuous p → (∀ x, p x ∈ cross F.radius) →
      Continuous fun x => f (F.torus (p x)) := fun hp hx =>
    continuous_iff_continuousAt.2 fun x => f.continuous.continuousAt.comp
      ((F.torus_isLocalDiffeomorphAt _ (hx x)).contMDiffAt.continuousAt.comp hp.continuousAt)
  set g : C(ℝ × ℝ, Circle) := ⟨_, hcont (by fun_prop) hcrossU⟩
  set γ : C(Circle, S) := ⟨F.coreLongitude (Fin.last t),
    (isSmoothEmbedding_coreLongitude F (Fin.last t)).isEmbedding.continuous⟩
  have hγ : ∀ s : ℝ, γ (Circle.exp s) = F.torus (s / (2 * π), 0) := fun s => by
    show F.coreLongitude (Fin.last t) (Circle.exp s) = _
    simp only [coreLongitude, Fin.snoc_last, graphCircle]
    exact circleDescent_exp (F.periodic_longitudeChart (h := fun _ => 0) fun _ => ⟨0, by simp⟩) s
  obtain ⟨U, hU, hUp⟩ := exists_planeLift (p := 1) g
    (fun x => congrArg f (by simpa using F.torus_periodic (x.1, _) 1 0))
    (f := f.comp γ) fun s => by
      show f (γ (Circle.exp s)) = f (F.torus _)
      rw [hγ, hPid (by simpa using (show (0 : ℝ) ≤ W₁ by linarith)), mul_one]
  set m := Circle.degree (f.comp γ)
  obtain ⟨V₀, hV₀⟩ := isNull_of_contractibleSpace
    (⟨_, hcont (by fun_prop) hcrossV⟩ : C(ℝ × ℝ, Circle))
  -- shift the second logarithm onto the first
  obtain ⟨k, hk⟩ : ∃ k : ℤ, U (c, 0) = V₀ (c, 0) + k * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    rw [hU, ← hV₀]
    show f (F.torus (c, _)) = f (F.torus (c + _, _))
    rw [sub_self, hPid (by simpa using (show (0 : ℝ) ≤ W₁ by linarith)), add_zero]
  set V : ℝ × ℝ → ℝ := fun x => V₀ x + k * (2 * π) with hVdef
  have hV : Continuous V := by fun_prop
  have hVexp : ∀ x, Circle.exp (V x) =
      f (F.torus (c + (projIcc (-W₁) W₁ hW (x.1 - c) : ℝ), x.2)) := fun x => by
    rw [hVdef, Circle.exp_add, ← hV₀, Circle.exp_int_mul_two_pi, mul_one]
    rfl
  obtain ⟨C₁, hC₁⟩ := exists_bound_of_periodic one_pos W₁ (h := fun x => U x - 2 * π * m * x.1)
    (by fun_prop) fun x => by
      simp only [hUp]
      ring
  obtain ⟨C₂, hC₂⟩ := ((isCompact_Icc (a := c - W₁) (b := c + W₁)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hV.continuousOn
  refine ⟨m, W₁, max C₁ C₂, U, V, by linarith, by linarith, rfl, U.continuous.continuousOn,
    fun x hx => ?_, fun x _ => hUp x, fun x hx => (hC₁ x hx).trans (le_max_left _ _),
    hV.continuousOn, fun x hx _ => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · rw [hU]
    show f (F.torus (x.1, _)) = _
    rw [hPid hx]
  · rw [hVexp, hPid hx, add_sub_cancel]
  · refine le_trans ?_ (le_max_right C₁ C₂)
    obtain ⟨h₁, h₂⟩ := abs_le.1 hx
    exact hC₂ x ⟨⟨by linarith, by linarith⟩, abs_le.1 hx'⟩
  · -- on the square both are logarithms, and they agree at its centre
    set P : ℝ × ℝ → ℝ × ℝ := fun y =>
      (c + (projIcc (-W₁) W₁ hW (y.1 - c) : ℝ), (projIcc (-W₁) W₁ hW y.2 : ℝ))
    have hPc : P (c, 0) = (c, 0) := by
      simp only [P, sub_self, hPid (abs_zero.le.trans (show (0 : ℝ) ≤ W₁ by linarith)), add_zero]
    have h := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun y => U (P y))
      (g₂ := fun y => V (P y)) (by fun_prop) (by fun_prop) (funext fun y => ?_) (c, 0) ?_) x
    · simpa [P, hPid hx, hPid hx'] using h
    · simp only [comp_apply, hU, hVexp]
      show f (F.torus ((P y).1, _)) = _
      simp only [P, add_sub_cancel_left, hPid (hP' _)]
    · simp only [hPc, hVdef, hk]

/-- **Bounded periodic logarithms along circles of degree zero.** -/
theorem exists_lowerLifts [RiemannSurface S] (f : C(S, Circle))
    (h0 : ∀ k, Circle.degree
      (f.comp ⟨F.lower k, (F.lower_isSmoothEmbedding k).isEmbedding.continuous⟩) = 0) :
    ∃ (C : ℝ) (L : Fin (t + 1) → C(ℝ, ℝ)), ∀ k s,
      Circle.exp (L k s) = f (F.lower k (Circle.exp s)) ∧ L k (s + 2 * π) = L k s ∧
        |L k s| ≤ C := by
  have hex : ∀ k, ∃ (C : ℝ) (L : C(ℝ, ℝ)), ∀ s, Circle.exp (L s) = f (F.lower k (Circle.exp s)) ∧
      L (s + 2 * π) = L s ∧ |L s| ≤ C := fun k => by
    set γ : C(Circle, S) := ⟨F.lower k, (F.lower_isSmoothEmbedding k).isEmbedding.continuous⟩
    obtain ⟨L, hL⟩ :=
      isNull_of_contractibleSpace ((f.comp γ).comp ⟨Circle.exp, Circle.exp.continuous⟩)
    have hper : ∀ s, L (s + 2 * π) = L s := fun s => by
      have := Circle.lift_add_two_pi (f := f.comp γ) L.continuous (fun u => (hL u).symm) s
      rwa [h0 k, Int.cast_zero, zero_mul, add_zero] at this
    obtain ⟨C, hC⟩ := exists_bound_of_periodic Real.two_pi_pos 0 (h := fun x => L x.1)
      (by fun_prop) fun x => hper x.1
    exact ⟨C, L, fun s => ⟨(hL s).symm, hper s, hC (s, 0) (by simp)⟩⟩
  choose C L h using hex
  obtain ⟨B, hB⟩ := Finite.bddAbove_range C
  exact ⟨B, L, fun k s => ⟨(h k s).1, (h k s).2.1, (h k s).2.2.trans (hB ⟨k, rfl⟩)⟩⟩

/-- **Bounded periodic logarithms on the bands of degree zero.** -/
theorem exists_bandLifts [RiemannSurface S] (f : C(S, Circle))
    (h0 : ∀ i : Fin t, Circle.degree (f.comp ⟨F.coreLongitude i.castSucc,
      (isSmoothEmbedding_coreLongitude F i.castSucc).isEmbedding.continuous⟩) = 0) :
    ∃ (C : ℝ) (B : Fin t → C(ℝ × ℝ, ℝ)), ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 →
      Circle.exp (B i p) = f (F.band i p) ∧ B i (p.1 + 2 * π, p.2) = B i p ∧ |B i p| ≤ C := by
  have hex : ∀ i, ∃ (C : ℝ) (B : C(ℝ × ℝ, ℝ)), ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 →
      Circle.exp (B p) = f (F.band i p) ∧ B (p.1 + 2 * π, p.2) = B p ∧ |B p| ≤ C := fun i => by
    set γ : C(Circle, S) := ⟨F.coreLongitude i.castSucc,
      (isSmoothEmbedding_coreLongitude F i.castSucc).isEmbedding.continuous⟩
    obtain ⟨B, hB, hper⟩ := exists_planeLift (p := 2 * π)
      (f.comp ⟨F.band i, (F.isBand i).contMDiff.continuous⟩)
      (fun x => congrArg f ((F.isBand i).periodic x.1 x.2)) (f := f.comp γ) fun s => by
        show f (F.coreLongitude i.castSucc (Circle.exp s)) = f (F.band i _)
        simp only [coreLongitude, Fin.snoc_castSucc, graphCircle,
          div_mul_cancel₀ _ Real.two_pi_pos.ne']
        exact congrArg f (circleDescent_exp ((F.isBand i).periodic_graph (h := fun _ => 0)
          fun _ => rfl) s)
    have h0' : Circle.degree (f.comp γ) = 0 := h0 i
    simp only [h0', Int.cast_zero, mul_zero, add_zero] at hper
    obtain ⟨C, hC⟩ := exists_bound_of_periodic Real.two_pi_pos (1 / 2) B.continuous hper
    exact ⟨C, B, fun p hp => ⟨hB p, hper p, hC p hp⟩⟩
  choose C B h using hex
  obtain ⟨K, hK⟩ := Finite.bddAbove_range C
  exact ⟨K, B, fun i p hp =>
    ⟨(h i p hp).1, (h i p hp).2.1, (h i p hp).2.2.trans (hK ⟨i, rfl⟩)⟩⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
