/-
The first disc of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitRadii

/-!
# The first disc of a building

In coordinates in which the half disc of radius one about zero is heavy a cluster has a subsequence
that converges to a disc off small half discs.  The disc has energy, so in the small half disc with
the end of negative action, and in all of them without such an end, the actions are smaller.

## Main results

* `KnotContact.Compactness.IsCluster.exists_isDiscLimit`: the first disc of a building.
-/

open Set Filter Topology MeasureTheory Metric Bornology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι}

/-- The limit of a normalised cluster with one small end has energy. -/
theorem HasLimit.exists_density_ne_zero [Fintype κ] {δ : ℝ} {T' : Target} {w : ℂ → Phase} {a : ℝ}
    {f : κ → ℝ} (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    (hl : HasLimit 𝒯 L R V T u x ρ c p r e δ T' w {a} f)
    (hδ : 0 < δ) (hw : Tendsto (T'.halfAction w 0) atTop (𝓝 (V.action c))) :
    ∃ z ∈ upperHalf, z ≠ (a : ℂ) ∧ T'.density upperHalf w z ≠ 0 := by
  by_contra! hcon
  have h1 : ∀ τ > 1 / 2 + |a|, T'.halfAction w 0 τ ≤ V.action c - δ / 2 := fun τ hτ => by
    have hτ0 : 0 < τ := by linarith [abs_nonneg a]
    obtain ⟨h1, h2⟩ := h.isFamily.energy_eq h.isLagrangianCone hl.mem_target
      hl.isBoundedCurve_limit.toIsCurve (κ := Unit) (x := 0) (r := τ) (p := fun _ => a)
      (s := fun _ => 1 / 2) hτ0 (fun _ => one_half_pos) (fun _ => by rw [sub_zero]; linarith)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) fun z hz b hb hzb => hz.1.2
        (mem_iUnion.2 ⟨(), by
          rw [hzb, Finset.mem_singleton.1 hb]
          exact mem_ball_self one_half_pos⟩)
    set D := ball ((0 : ℝ) : ℂ) τ \ ⋃ _ : Unit, closedBall (a : ℂ) (1 / 2)
    have hm : MeasurableSet (D ∩ upperHalf) := (measurableSet_ball.diff (MeasurableSet.iUnion
      fun _ => measurableSet_closedBall)).inter isClosed_upperHalf.measurableSet
    have h3 : T'.energy upperHalf D w = 0 := (setLIntegral_congr_fun hm fun z hz => by
      rw [hcon z hz.2 fun hza => hz.1.2 (mem_iUnion.2 ⟨(), hza ▸ mem_closedBall_self
        one_half_pos.le⟩), ENNReal.ofReal_zero]).trans lintegral_zero
    rw [h2, ENNReal.ofReal_eq_zero] at h3
    have h4 := hl.halfAction_le_sub h (a := a) one_half_pos (fun i hi =>
      (Finset.mem_singleton.1 (hl.mem_points i)).symm.trans (hl.eq_zero_of_neg hi)) (fun b hb => by
      rw [Finset.mem_singleton.1 hb, sub_self, abs_zero]; exact one_half_pos.ne) le_rfl
    simp only [Finset.univ_unique, Finset.sum_singleton] at h3
    linarith
  linarith [le_of_tendsto hw ((eventually_gt_atTop _).mono h1)]

/-- **The first disc of a building.**  If a cluster has energy, and at most one small end of
negative action, a subsequence converges to a disc off small half discs, in which it is again a
cluster.  The action of its large end is positive if it has no small end of negative action, and
smaller if no other small half disc has one. -/
theorem IsCluster.exists_isDiscLimit (h : IsSetting 𝒯 L R V) [Finite κ]
    (hc : IsCluster 𝒯 L R V T u x ρ c p r e) (hside : IsSided V u x ρ p r e)
    (hi : ∀ i, (∀ j, V.action (e j) < 0 → j = i) → V.action (e i) ≠ V.action c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (y σ s t : ℕ → ℝ), ∃ T' ∈ 𝒯, ∃ (Z : Finset ℝ) (e' : ℝ → ι)
      (w : ℂ → Phase) (f : κ → ℝ), IsDiscLimit L R V (fun n => T (φ n)) (fun n => u (φ n))
          (fun n => x (φ n)) (fun n => ρ (φ n)) c y σ s t T' Z e' w ∧ (∀ i, f i ∈ Z) ∧
        ∀ a ∈ Z, ((∀ j, V.action (e j) < 0 → f j ≠ a) → 0 < V.action (e' a)) ∧
          ((∀ j, V.action (e j) < 0 → f j = a) → V.action (e' a) < V.action c) ∧
          IsCluster 𝒯 L R V (κ := {i // f i = a}) (fun n => (T (φ n)).scale (s n)⁻¹)
            (fun n z => scaleFibre (s n) (u (φ n) (y n + σ n * z))) (fun _ => a) t (e' a)
            (fun n i => (p (φ n) i - y n) / σ n) (fun n i => r (φ n) i / σ n) (fun i => e i) ∧
          IsSided V (κ := {i // f i = a})
            (fun n z => scaleFibre (s n) (u (φ n) (y n + σ n * z))) (fun _ => a) t
            (fun n i => (p (φ n) i - y n) / σ n) (fun n i => r (φ n) i / σ n) (fun i => e i) := by
  have := Fintype.ofFinite κ
  have : Nonempty ι := ⟨c⟩
  obtain ⟨δ, hδ⟩ := h.exists_gap
  obtain ⟨y, σ, s, hσ, hs, hn⟩ :=
    hc.exists_isNormalised (h.isLimitSetting hc.mem) hside.subsingleton hi hδ
  obtain ⟨φ, T', w, Z, f, hφ, hl⟩ := hn.exists_hasLimit (h.isLimitSetting hn.mem) hδ
  have h' := h.isLimitSetting hl.mem
  have hside' := (hside.comp_affine (y := y) hσ hs).comp hφ
  obtain ⟨hw, hwc⟩ := hl.exists_infinity h' hδ
  have hend := fun a (ha : a ∈ Z) => hl.exists_end h' hside' hδ.1 ha
  choose! e' hpos' hlt hact hws using hend
  have hD : ∀ a ∈ Z, ∀ᶠ n in atTop, closedBall (a : ℂ) 1 ⊆
      {z | ‖z - ((x (φ n) - y (φ n)) / σ (φ n) : ℝ)‖ ≤ ρ (φ n) / σ (φ n)} := fun a _ => by
    filter_upwards [hl.large (|a| + 1) (by linarith [abs_nonneg a])] with n hn z hz
    set b := (x (φ n) - y (φ n)) / σ (φ n)
    have h1 := norm_sub_le_norm_sub_add_norm_sub z (a : ℂ) b
    rw [← Complex.ofReal_sub a, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [mem_ofPred_eq]
    nlinarith [mem_closedBall_iff_norm.1 hz, abs_sub a b, abs_nonneg a, abs_nonneg b]
  obtain ⟨t, ht0, hnear, hclu⟩ := hl.exists_isCluster h' hD
    (fun τ hτ η hη => hl.eventually_relDist_le_of_isSetting h hδ hτ hη)
    fun a ha => ⟨hact a ha, hws a ha⟩
  refine ⟨φ, hφ, fun n => y (φ n), fun n => σ (φ n), fun n => s (φ n), t, T', hl.mem_target, Z, e',
    w, f, ⟨fun n => ⟨hσ _, hs _⟩, fun Λ => ?_, ⟨hl.isBoundedCurve_limit, hwc, hw, hws, hact⟩,
      fun hZ => ?_, hl.tendsto_target, ht0, fun η hη => (hnear η hη).mono
        fun n hn z hz hzx => hn z hz ?_⟩, hl.mem_points, fun a ha =>
          ⟨hpos' a ha, hlt a ha, hclu a ha, hl.isSided hside' ht0 a⟩⟩
  · filter_upwards [hl.large _ (le_max_right Λ 1)] with n hn
    have hσn := hσ (φ n)
    rw [lt_div_iff₀ hσn, mul_assoc, add_mul, abs_div, abs_of_pos hσn, div_mul_cancel₀ _ hσn.ne',
      one_mul, abs_sub_comm] at hn
    exact (mul_le_mul_of_nonneg_right (le_max_left Λ 1)
      (add_nonneg (abs_nonneg _) hσn.le)).trans hn.le
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hZ
    simpa using hl.exists_density_ne_zero h' hδ.1 hw
  · have hσ0 : (σ (φ n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hσ _).ne'
    have h1 : (z - ((x (φ n) - y (φ n)) / σ (φ n) : ℝ)) * σ (φ n) =
        y (φ n) + σ (φ n) * z - x (φ n) := by
      push_cast
      field_simp
      ring
    rwa [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ _).le, ← le_div_iff₀ (hσ _)]
      at hzx

end KnotContact.Compactness
