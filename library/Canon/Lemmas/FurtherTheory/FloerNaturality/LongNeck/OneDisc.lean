/-
Maps near a long neck with at most one disc.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Gaps
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Index
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces

/-!
# One disc in a long neck

Let all non-constant discs in the windows at a long neck be discs of translates of the family
between its two paths.  Then there is at most one, since the windows drift apart, and up to the end
the maps are near the disc at the place of the family, the constant one if there is none.

## Main results

* `FloerAnalysis.MultiAnalyticData.NeckWindows.length_le_one`: at most one disc.
* `FloerAnalysis.MultiAnalyticData.NeckWindows.exists_disc_near`: the maps near the end.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Continuation (IsPathJoining translates discs)

/-- Translates of a map of the disc by nearby times are near, uniformly on the strip. -/
theorem eventually_dist_stripForm_lt {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W]
    {e : X → W} (he : Continuous e) (w : C(closedBall (0 : ℂ) 1, X)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      dist (e (stripForm w (s, t + η))) (e (stripForm w (s, t))) < δ := by
  have hc : Continuous fun η : ℝ => (⟨e, he⟩ : C(X, W)).comp (w.comp (diskShift η)) :=
    (ContinuousMap.continuous_postcomp _).comp
      (continuous_comp_diskShift.comp (Continuous.prodMk_left w))
  filter_upwards [hc.continuousAt.eventually (ball_mem_nhds _ hδ)] with η hη s hs t
  have h := (ContinuousMap.dist_apply_le_dist (GLUB.stripPointIn ⟨s, hs⟩ t)).trans_lt hη
  have h1 := GLUB.translate_stripPointIn η w ⟨s, hs⟩ t
  have h0 := GLUB.translate_stripPointIn 0 w ⟨s, hs⟩ t
  rw [translate_eq_comp_diskShift, GLUB.apply_stripPointIn w] at h1 h0
  rw [add_zero] at h0
  exact h0 ▸ h1 ▸ h

/-- A constant disc solves the equation of every family. -/
theorem const_mem_discs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {x : X}
    {S : ℝ → EndomorphismPath 𝓘(ℝ, E) X} {J J' : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}
    (hS : IsPathJoining S J J' T) (hx : x ∈ T₁ ∩ T₀) :
    ∃ φ, ContinuousMap.const _ x ∈ discs S T₁ T₀ x x φ := by
  have hw : IsWhitneyDisk T₁ T₀ x x (ContinuousMap.const _ x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension (ContinuousMap.const _ x) z = x := fun z hz => by
    simp [diskExtension, dif_pos (ball_subset_closedBall hz)]
  refine ⟨Quot.mk _ ⟨_, hw⟩, hS.isAlmostComplexFamily, hw, rfl, contMDiffOn_const.congr hev,
    fun z hz => ?_⟩
  rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
  exact (map_zero (S (stripTime z) (stripCoordinate z)
    (diskExtension (ContinuousMap.const _ x) z))).symm

namespace MultiAnalyticData.NeckWindows

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {Δ : MultiAnalyticData D} {κ : Type*}
  {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)} {W : Type*} [NormedAddCommGroup W]
  {e : SymmetricProductSpace D.Surface D.d → W} {r : ℂ} {σ : ℝ} {c : ℕ → ℝ}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {x₀ x₁ : D.Generator a b} {δ : ℝ}

/-- **At most one disc** of the family between the two paths is in the neck. -/
theorem length_le_one (L : Δ.NeckWindows h e r σ S J J' (fun n => (c n : EReal)) u x₀ x₁ δ)
    (hreal : ∀ k, ∃ τ : ℝ, L.param (L.place k) = τ) : L.length ≤ 1 := by
  by_contra! hL
  obtain ⟨τ, hτ⟩ := hreal ⟨0, by omega⟩
  obtain ⟨τ', hτ'⟩ := hreal ⟨1, hL⟩
  have hlim : ∀ {k : Fin L.length} {τ : ℝ}, L.param (L.place k) = τ →
      Tendsto (fun n => c n + L.time n (L.place k)) atTop (𝓝 τ) := fun {k τ} hk => by
    have := L.tendsto_param (L.place k)
    rw [hk] at this
    simpa only [← EReal.coe_add, EReal.tendsto_coe] using this
  refine not_tendsto_nhds_of_tendsto_atTop (L.drift _ _ (L.strictMono
    (show (⟨0, by omega⟩ : Fin L.length) < ⟨1, hL⟩ by simp [Fin.lt_def]))) (τ' - τ) ?_
  exact ((hlim hτ').sub (hlim hτ)).congr fun n => by ring

/-- **The maps near the end of a long neck** are near one disc of the family, at the place of the
family, and before it near the first corner. -/
theorem exists_disc_near {T' : ℝ} (hS : IsPathJoining S J J' T') (he : Continuous e)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (L : Δ.NeckWindows h e r 1 S J J' (fun n => ((-(2 * T n) : ℝ) : EReal)) u x₀ x₁ δ)
    (hB : ∀ i, L.points i = ∅) (hreal : ∀ k, ∃ τ : ℝ, L.param (L.place k) = τ) (hδ : 0 < δ)
    {C : ∀ p q : D.Generator a b, D.DiscClass p q → Prop}
    (h0 : ∀ h, C x₀ x₀ (Quot.mk _ ⟨ContinuousMap.const _ x₀.1, h⟩))
    (hC : ∀ k, C _ _ (Quot.mk _ ⟨_, L.isWhitneyDisk k⟩)) :
    ∃ φ : D.DiscClass x₀ x₁, ∃ w ∈ discs S (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      x₀.1 x₁.1 φ, C x₀ x₁ φ ∧
      ∃ R > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ t →
        (t ≤ T n → dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e x₀.1) < δ) ∧
        (T n ≤ t → dist (e (cornerForm r (diskExtension (u n)) (s, t)))
          (e (stripForm w (s, t - 2 * T n))) < 2 * δ) := by
  obtain ⟨R, hR, hfar⟩ := L.eventually_dist_lt hB hδ
  obtain hl | h1 : L.length = 0 ∨ L.length = 1 := by
    have := L.length_le_one hreal
    omega
  · -- no disc
    obtain rfl : x₀ = x₁ :=
      L.first.symm.trans ((congrArg L.corner (Fin.ext (by simp [hl]))).trans L.last)
    obtain ⟨φ, hφ⟩ := const_mem_discs (T₀ := torus (range ∘ D.curve b))
      (T₁ := torus (range ∘ D.curve a)) hS x₀.2
    have hnone : ∀ k : Fin L.length, False := fun k => by
      have := k.2
      omega
    refine ⟨φ, _, hφ, ?_, R, hR, ?_⟩
    · obtain ⟨-, hW, hφ', -⟩ := hφ
      exact hφ' ▸ h0 hW
    · filter_upwards [hfar] with n hn s hs t ht
      have := hn 0 t (by simpa using ht) (fun k => (hnone k).elim) (fun k => (hnone k).elim) s hs
      rw [L.first] at this
      refine ⟨fun _ => this, fun _ => ?_⟩
      have hc : stripForm (ContinuousMap.const (closedBall (0 : ℂ) 1) x₀.1) (s, t - 2 * T n) =
          x₀.1 := (GLUB.apply_stripPointIn _ ⟨s, hs⟩ _).symm
      rw [hc]
      linarith
  · -- one disc, at the time `c n` from the place of the family
    let k₀ : Fin L.length := ⟨0, by omega⟩
    have hk : ∀ k, k = k₀ := fun k => Fin.ext (by have := k.2; simp only [k₀]; omega)
    have e₀ : L.corner k₀.castSucc = x₀ :=
      (congrArg L.corner (Fin.ext (by simp [k₀]))).trans L.first
    have e₁ : L.corner k₀.succ = x₁ :=
      (congrArg L.corner (Fin.ext (by simp [k₀, h1]))).trans L.last
    have hw : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x₀.1 x₁.1
        (L.disc (L.place k₀)) := by
      have := L.isWhitneyDisk k₀
      rwa [e₀, e₁] at this
    obtain ⟨τ, hτ⟩ := hreal k₀
    have hsol := L.sol (L.place k₀)
    rw [hτ] at hsol
    have hclass : ∀ {p q : D.Generator a b}, p = x₀ → q = x₁ → ∀ h : IsWhitneyDisk
        (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p.1 q.1 (L.disc (L.place k₀)),
        C p q (Quot.mk _ ⟨_, h⟩) → C x₀ x₁ (Quot.mk _ ⟨_, hw⟩) := by
      rintro _ _ rfl rfl h hC
      exact hC
    obtain ⟨R₂, hR₂⟩ := exists_halfLine_dist_lt_of_vertex he (L.disc (L.place k₀)) norm_one
      (Or.inl rfl) (x := x₁.1) (fun z hz => hw.2.1 z (by rw [hz]; push_cast; ring)) hδ
    obtain ⟨R₃, hR₃⟩ := exists_halfLine_dist_lt_of_vertex he (L.disc (L.place k₀)) norm_one
      (Or.inr rfl) (x := x₀.1) (fun z hz => hw.1 z (by rw [hz]; push_cast; ring)) hδ
    rw [← stripForm_eq_cornerForm] at hR₂ hR₃
    set K : ℝ := max R (max (R₂ + 1) (R₃ + 1))
    have hKR : R ≤ K := le_max_left _ _
    have hK₂ : R₂ + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hK₃ : R₃ + 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hlim : Tendsto (fun n => -(2 * T n) + L.time n (L.place k₀)) atTop (𝓝 τ) := by
      have := L.tendsto_param (L.place k₀)
      rw [hτ] at this
      simpa only [← EReal.coe_add, EReal.tendsto_coe] using this
    have hlim0 : Tendsto (fun n => τ - (-(2 * T n) + L.time n (L.place k₀))) atTop (𝓝 0) := by
      simpa using hlim.const_sub τ
    refine ⟨_, _, hsol.translate_mem_discs hw hS, hclass e₀ e₁ _ (hC k₀), R, hR, ?_⟩
    filter_upwards [hfar, L.eventually_window_dist_lt (hB (L.place k₀)) K hδ,
      hlim0.eventually (eventually_dist_stripForm_lt he (L.disc (L.place k₀)) hδ),
      hlim0.eventually (eventually_abs_sub_lt 0 one_pos),
      (hlim.add_atTop hT).eventually_ge_atTop R] with n hfar hwin hshift hone hlate s hs t ht
    have hlow : t ≤ L.time n (L.place k₀) - R →
        dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e x₀.1) < δ := fun h => by
      have := hfar 0 t (by simpa using ht) (fun k hk => absurd hk (Fin.not_lt_zero _))
        (fun k _ => by rwa [hk k]) s hs
      rwa [L.first] at this
    refine ⟨fun hT' => hlow (by linarith), fun hT' => ?_⟩
    have hval : stripForm (translate (-τ) (L.disc (L.place k₀))) (s, t - 2 * T n) =
        stripForm (L.disc (L.place k₀)) (s, t - 2 * T n - τ) := by
      have := GLUB.translate_stripPointIn (-τ) (L.disc (L.place k₀)) ⟨s, hs⟩ (t - 2 * T n)
      rwa [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, ← sub_eq_add_neg] at this
    rw [hval]
    simp only [sub_zero, abs_lt] at hone
    rcases le_or_gt |t - L.time n (L.place k₀)| K with h | h
    · have h₁ := hwin (s, t - L.time n (L.place k₀)) ⟨hs, abs_le.1 h⟩
      have h₂ := hshift s hs (t - 2 * T n - τ)
      rw [show t - 2 * T n - τ + (τ - (-(2 * T n) + L.time n (L.place k₀))) =
        t - L.time n (L.place k₀) by ring] at h₂
      simp only [sub_add_cancel] at h₁
      linarith [dist_triangle (e (cornerForm r (diskExtension (u n)) (s, t)))
        (e (stripForm (L.disc (L.place k₀)) (s, t - L.time n (L.place k₀))))
        (e (stripForm (L.disc (L.place k₀)) (s, t - 2 * T n - τ)))]
    · rcases lt_abs.1 h with h | h
      · have h₁ := hfar (Fin.last _) t (by simpa using ht) (fun k _ => by rw [hk k]; linarith)
          (fun k hk => absurd hk (Fin.castSucc_lt_last k).not_ge) s hs
        rw [L.last] at h₁
        have h₂ := hR₂ (s, t - 2 * T n - τ) ⟨hs, show R₂ ≤ 1 * _ by linarith [hone.1, hone.2]⟩
        linarith [dist_triangle_right (e (cornerForm r (diskExtension (u n)) (s, t)))
          (e (stripForm (L.disc (L.place k₀)) (s, t - 2 * T n - τ))) (e x₁.1)]
      · have h₁ := hlow (by linarith)
        have h₂ := hR₃ (s, t - 2 * T n - τ) ⟨hs, show R₃ ≤ -1 * _ by linarith [hone.1, hone.2]⟩
        linarith [dist_triangle_right (e (cornerForm r (diskExtension (u n)) (s, t)))
          (e (stripForm (L.disc (L.place k₀)) (s, t - 2 * T n - τ))) (e x₀.1)]

end MultiAnalyticData.NeckWindows

end FloerAnalysis
