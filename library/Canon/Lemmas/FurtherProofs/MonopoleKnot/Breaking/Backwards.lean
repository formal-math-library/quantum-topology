/-
Broken limits of monopole trajectories between two places, forwards or backwards in time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Middle

/-!
# Paths between two places which are trajectories in one of the two directions

On a neck of a four-manifold the times may run in both directions.  So the paths of the slices are
trajectories either forwards or backwards in time.  In both cases they have broken limits if they
converge at the two ends of the neck, at the last one after gauge transformations.

## Main results

* `FurtherProofs.MonopoleKnot.TendsToBroken.shift`: translates of broken limits.
* `FurtherProofs.MonopoleKnot.timeDeriv_comp_sub`: the velocity of a path run backwards.
* `FurtherProofs.MonopoleKnot.fieldNorm_timeDeriv_gaugeField_sub`: its speed after a gauge
  transformation.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToBroken_of_sign`: broken limits between two
  places.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Translates of broken limits.** -/
theorem TendsToBroken.shift {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {N : ℕ} {J : ℕ → Set ℝ}
    {τ : Fin N → ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : Fin N → ℝ → MonopoleFloer.Field Y}
    {x : Fin (N + 1) → MonopoleFloer.Field Y} (h : TendsToBroken e J τ z w x) (c : ℕ → ℝ) :
    TendsToBroken e (fun n => {s | s - c n ∈ J n}) (fun i n => τ i n + c n)
      (fun n s => z n (s - c n)) w x where
  mem i n := by simpa using h.mem i n
  tendsto_sub i j hij := (h.tendsto_sub i j hij).congr fun n => by ring
  tendsToPath i := by
    have h1 (n : ℕ) (s : ℝ) : τ i n + c n + s - c n = τ i n + s := by ring
    simpa only [mem_ofPred_eq, h1] using h.tendsToPath i
  tendsto_between k ε hε := (h.tendsto_between k ε hε).imp fun R hR => hR.mono
    fun n hn i s hs h1 h2 => hn i _ hs (fun j hj => by linarith [h1 j hj]) fun j hj => by
      linarith [h2 j hj]

/-- The velocity of a path run backwards. -/
theorem timeDeriv_comp_sub {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) (c t : ℝ) :
    timeDeriv 1 (fun s => z (c - s)) t = -timeDeriv 1 z (c - t) := by
  simp only [timeDeriv_one]
  exact Prod.ext (funext fun y => deriv_comp_const_sub (fun s => (z s).1 y) c t)
    (funext fun y => deriv_comp_const_sub (fun s => (z s).2 y) c t)

/-- The speed of a gauge transform of a path run backwards. -/
theorem fieldNorm_timeDeriv_gaugeField_sub {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ x, u x ≠ 0) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (c t : ℝ) :
    fieldNorm e 0 (timeDeriv 1 (fun s => gaugeField he u g (z (c - s))) t) =
      fieldNorm e 0 (timeDeriv 1 z (c - t)) := by
  have h1 : IsSmoothFamily fun s => z (c - s) :=
    isSmoothFamily_comp hz (contDiff_const.sub contDiff_id)
  rw [timeDeriv_gaugeField he g h1 t, fieldNorm_zero_turnField hu0 hg, timeDeriv_comp_sub,
    ← neg_one_smul ℝ, fieldNorm_smul he 0
      (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) _), abs_neg, abs_one,
    one_mul]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω) {σ A t₀ : ℝ} (hσ : σ * σ = 1) {ℓ : ℕ → ℝ}
  (hℓ : Tendsto ℓ atTop atTop) (hℓ₀ : ∀ n, 2 * t₀ ≤ ℓ n) {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsFlowIn he u q Ω {t | σ * t ∈ Icc (t₀ - 3) (ℓ n - t₀ + 3)} fun t => z n (σ * t))
  (hE : ∀ n, ∫ t in (t₀ - 3)..(ℓ n - t₀ + 3), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ A)
include hu hu0 hq hM hσ hℓ hℓ₀ hz hE

/-- **Paths between two places** which are trajectories forwards or backwards in time. -/
theorem IsMorse.exists_tendsToBroken_of_sign {w w' : ℝ → MonopoleFloer.Field Y}
    (hw : IsSmoothFamily w) (hw' : IsSmoothFamily w')
    (h : TendsToPath e (Icc 0 1) (fun n s => z n (t₀ + s)) w) {g : ℕ → Y → ℂ}
    (hg : ∀ n, g n ∈ gaugeGroup Y)
    (h' : TendsToPath e (Icc (-1) 0) (fun n s => gaugeField he u (g n) (z n (ℓ n - t₀ + s))) w') :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (τ : Fin (m + 2) → ℕ → ℝ) (v : Fin (m + 2) → ℝ → MonopoleFloer.Field Y)
      (x : Fin (m + 3) → MonopoleFloer.Field Y) (k : Y → ℂ), StrictMono ψ ∧
      TendsToBroken e (fun n => Icc t₀ (ℓ (ψ n) - t₀)) τ (fun n => z (ψ n)) v x ∧
      (∀ i, IsSmoothFamily (v i)) ∧ (∀ i, IsSmoothField (x i)) ∧ (∀ n, τ 0 n = t₀) ∧
      (∀ n, τ (Fin.last _) n = ℓ (ψ n) - t₀) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last _ → ∃ s, v i s ≠ v i 0) ∧ k ∈ gaugeGroup Y ∧
      ∀ j, IsSupClose e univ j atTop (fun n => g (ψ n)) fun _ => k := by
  have hsm (n : ℕ) : IsSmoothFamily (z n) := by
    have h1 := isSmoothFamily_comp (hz n).1.1 (f := fun t : ℝ => σ * t)
      (contDiff_const.mul contDiff_id)
    simpa only [← mul_assoc, hσ, one_mul] using h1
  have hmono (n : ℕ) (a : ℝ) {b : ℝ} (ha : t₀ - 3 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ n - t₀ + 3) :
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤
        ∫ t in (t₀ - 3)..(ℓ n - t₀ + 3), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 :=
    intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ fun t => sq_nonneg _)
      (((continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv (hsm n) 1)
        0).pow 2).intervalIntegrable _ _)
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · refine hM.exists_tendsToBroken_between hu hu0 hq hℓ (A := A) (fun n => ?_) (fun n => ?_) hw hw'
      h hg h'
    · simpa only [one_mul] using (hz n).mono (I' := Icc (t₀ - 2) (ℓ n - t₀ + 3)) fun t ht => by
        simp only [one_mul, mem_ofPred_eq]
        exact ⟨by linarith [ht.1], ht.2⟩
    · exact (hmono n _ (by linarith) (by linarith [hℓ₀ n]) le_rfl).trans (hE n)
  · have hn := SeibergWitten.contMDiff_direction he u hu hu0
    have hinv {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (y : MonopoleFloer.Field Y) :
        gaugeField he u (fun y => (g y)⁻¹) (gaugeField he u g y) = y := by
      have h1 (y : Y) : g y * (g y)⁻¹ = 1 :=
        mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
      simp only [gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hg) hg, h1, gaugeField_one]
    -- the paths run backwards are trajectories
    set y : ℕ → ℝ → MonopoleFloer.Field Y := fun n s =>
      gaugeField he u (g n) (z n (ℓ n - s)) with hy
    have hys (n : ℕ) : IsSmoothFamily (y n) := isSmoothFamily_gaugeField he hu hu0
      (isSmoothFamily_comp (hsm n) (contDiff_const.sub contDiff_id)) (G := fun _ => g n)
        ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
    have hyf (n : ℕ) : IsFlowIn he u q Ω (Icc (t₀ - 2) (ℓ n - t₀ + 3)) (y n) := by
      have h1 := ((hz n).shift (-ℓ n)).gaugeField hM.toIsRegion hu hu0 hq (hg n)
      have h2 (s : ℝ) : -1 * (s + -ℓ n) = ℓ n - s := by ring
      simp only [h2] at h1
      exact h1.mono fun t ht => by
        simp only [mem_preimage, mem_ofPred_eq, h2]
        constructor <;> linarith [ht.1, ht.2]
    have hye (n : ℕ) : ∫ t in (t₀ - 2)..(ℓ n - t₀ + 3), fieldNorm e 0 (timeDeriv 1 (y n) t) ^ 2 ≤
        A := by
      simp only [hy, fieldNorm_timeDeriv_gaugeField_sub he hu0 (hg n) (hsm n)]
      rw [intervalIntegral.integral_comp_sub_left fun t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2]
      exact (hmono n _ (by linarith) (by linarith [hℓ₀ n]) (by linarith)).trans (hE n)
    have e1 (n : ℕ) (s : ℝ) : y n (t₀ + s) = gaugeField he u (g n) (z n (ℓ n - t₀ + -s)) :=
      congrArg (fun t => gaugeField he u (g n) (z n t)) (by ring)
    have e2 (n : ℕ) (s : ℝ) : gaugeField he u (fun y => (g n y)⁻¹) (y n (ℓ n - t₀ + s)) =
        z n (t₀ + -s) := (hinv (hg n) _).trans (congrArg (z n) (by ring))
    have hgz (n : ℕ) : IsSmoothFamily fun s => gaugeField he u (g n) (z n (ℓ n - t₀ + s)) :=
      isSmoothFamily_gaugeField he hu hu0 (isSmoothFamily_comp (hsm n)
        (contDiff_const.add contDiff_id)) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
          fun _ => (hg n).2
    obtain ⟨ψ, m, τ, v, x, k, hψ, h1, hv, hx, hfirst, hlast, hmoves, hk, hlim⟩ :=
      hM.exists_tendsToBroken_between hu hu0 hq hℓ hyf hye (w := fun s => w' (-s))
        (w' := fun s => w (-s)) (isSmoothFamily_comp hw' contDiff_neg)
        (isSmoothFamily_comp hw contDiff_neg) (by
          simp only [e1]
          exact (h'.neg he hgz hw').mono fun s hs => by
            simp only [mem_ofPred_eq]
            constructor <;> linarith [hs.1, hs.2])
        (fun n => inv_mem_gaugeGroup (hg n)) (by
          simp only [e2]
          exact (h.neg he (fun n => isSmoothFamily_comp (hsm n) (contDiff_const.add contDiff_id))
            hw).mono fun s hs => by
              simp only [mem_ofPred_eq]
              constructor <;> linarith [hs.1, hs.2])
    have hvk (i) : IsSmoothFamily fun s => gaugeField he u k (v i s) :=
      isSmoothFamily_gaugeField he hu hu0 (hv i) (G := fun _ => k) (hk.1.comp contMDiff_snd)
        fun _ => hk.2
    -- back to the paths themselves
    have h2 := ((h1.gaugeField he (fun n => hys (ψ n)) hv hx hu hu0
      (fun n => inv_mem_gaugeGroup (hg (ψ n))) hk fun J v v₀ hv hv₀ h =>
        tendsToPath_gaugeField he hu hu0 (fun n => inv_mem_gaugeGroup (hg (ψ n))) hk hlim hv hv₀
          h).neg he (fun n => isSmoothFamily_gaugeField he hu hu0 (hys (ψ n))
            (G := fun _ y => (g (ψ n) y)⁻¹) ((inv_mem_gaugeGroup (hg (ψ n))).1.comp contMDiff_snd)
              fun _ => (inv_mem_gaugeGroup (hg (ψ n))).2) hvk).shift fun n => ℓ (ψ n)
    have h3 : (fun n => {s : ℝ | s - ℓ (ψ n) ∈ {s | -s ∈ Icc t₀ (ℓ (ψ n) - t₀)}}) =
        fun n => Icc t₀ (ℓ (ψ n) - t₀) := by
      refine funext fun n => ext fun s => ?_
      simp only [mem_ofPred_eq, mem_Icc]
      constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
    have h4 : (fun n s => gaugeField he u (fun y => (g (ψ n) y)⁻¹) (y (ψ n) (-(s - ℓ (ψ n))))) =
        fun n => z (ψ n) := by
      refine funext fun n => funext fun s => (hinv (hg (ψ n)) _).trans (congrArg (z (ψ n)) ?_)
      ring
    rw [h3, h4] at h2
    refine ⟨ψ, m, _, _, _, fun y => (k y)⁻¹, hψ, h2, fun i => isSmoothFamily_comp (hvk i.rev)
      contDiff_neg, fun i => isSmoothField_gaugeField hn hk (hx _), fun n => ?_, fun n => ?_,
      fun i hi hi' => ?_, inv_mem_gaugeGroup hk, fun j => ?_⟩
    · simp [hlast]
    · simp [hfirst, sub_eq_neg_add]
    · obtain ⟨s, hs⟩ := hmoves i.rev (fun h => hi' (by rw [← Fin.rev_rev i, h, Fin.rev_zero]))
        fun h => hi (by rw [← Fin.rev_rev i, h, Fin.rev_last])
      refine ⟨-s, fun h => hs ?_⟩
      have h5 := congrArg (gaugeField he u fun y => (k y)⁻¹) h
      rwa [hinv hk, hinv hk, neg_neg, neg_zero] at h5
    · have h5 := (hlim j).clm he (fun n => (inv_mem_gaugeGroup (hg (ψ n))).1) (fun _ => hk.1)
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      have h6 {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (y : Y) :
          (Complex.conjCLE : ℂ →L[ℝ] ℂ) (g y) = (g y)⁻¹ := (inv_eq_conj hg y).symm
      simpa only [h6 hk, h6 (inv_mem_gaugeGroup (hg _)), inv_inv] using h5

end FurtherProofs.MonopoleKnot
