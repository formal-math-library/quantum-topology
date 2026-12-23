/-
The holonomies along the loops in a strip of tori span the imaginary quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Anticommutator
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Holonomy

/-!
# Holonomies in a strip span

A connection of finite energy has little energy on some of the tori at late times.  If the
quaternions of the two translations anticommute, the holonomies along the three loops in such a
torus nearly anticommute, so their imaginary parts are linearly independent.

## Main results

* `FurtherProofs.PropertyP.TorusStrip.exists_linearIndependent_holonomy`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold MeasureTheory FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {t r : ℝ}

namespace TorusStrip

variable (Φ : TorusStrip e G)

/-- The curvature in the coordinates of the strip is bounded by the energy density. -/
theorem exists_norm_formCurvature_le (he : IsLocalFrameOn I E ∞ e univ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (A : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ), IsConnection I q A → 1 < p 0 →
      (∀ k : Fin 3, |p k.succ| ≤ 2) → ∀ (m m' : Fin 3) (η : ℝ), 0 < η →
        ‖formCurvature (Φ.form he A) p (direction m) (direction m')‖ ≤
          C * (η + η⁻¹ * energyDensity he A (Φ.coord p)) := by
  have hc : Continuous fun (y : Fin 3 → ℝ) (m : Fin 3) (i : Fin 4) =>
      ∑ k, direction m k * Φ.matrix y k i := continuous_pi fun m => continuous_pi fun i =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (Φ.contDiff_matrix k i).continuous
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 2).exists_bound_of_continuousOn
    hc.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_two))
  refine ⟨16 * (B * B), by positivity, fun A p hA hp hp2 m m' η hη => ?_⟩
  have hF := contMDiff_extendTime Φ.contMDiffOn_coord
  have h1 : ∀ m i, |∑ k, direction m k * Φ.matrix (fun k => p k.succ) k i| ≤ B := fun m i =>
    (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ m).trans (hB _ (mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg zero_le_two).2 hp2))))
  have h2 : ∀ i j, ‖curvature he A i j (extendTime Φ.coord p)‖ ≤
      η + η⁻¹ * energyDensity he A (Φ.coord p) := fun i j => by
    rw [extendTime_of_one_le hp.le]
    have h3 := sq_norm_curvature_le he A i j (Φ.coord p)
    set c := ‖curvature he A i j (Φ.coord p)‖
    have h4 : c ≤ η + η⁻¹ * c ^ 2 := by
      have h5 : 0 ≤ η⁻¹ * (c - η) ^ 2 := by positivity
      have h6 : η⁻¹ * (c - η) ^ 2 = η⁻¹ * c ^ 2 - 2 * c + η := by
        field_simp
        ring
      linarith [norm_nonneg (curvature he A i j (Φ.coord p))]
    exact h4.trans (by gcongr)
  rw [form, curvature_formPullback isOpen_univ hF.contMDiffOn (fun i => (hA i).1) (mem_univ p)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)).trans_eq (b := ∑ i : Fin 4, ∑ j : Fin 4, B * B *
      (η + η⁻¹ * energyDensity he A (Φ.coord p))) ?_)
  · have h3 : ∀ m i, ‖he.coeff i (extendTime Φ.coord p) (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I
        (extendTime Φ.coord) p (direction m))‖ ≤ B := fun m i =>
      (congrArg norm (coeff_apply_eq_sum he (Φ.mfderiv_extendTime_coord hp)
        (direction m) i)).trans_le (h1 m i)
    refine (norm_smul _ _).trans_le (mul_le_mul ((norm_mul _ _).trans_le
      (mul_le_mul (h3 m i) (h3 m' j) (norm_nonneg _) hB0)) (h2 i j) (norm_nonneg _) (by positivity))
  · simp
    ring

/-- An estimate of an integral over a square. -/
theorem integral_integral_le_add {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (h : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f z ≤ a + b * g z) :
    ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, f (s, s') ≤
      a + b * ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, g (s, s') := by
  have h1 : ∀ {v u : ℝ → ℝ}, Continuous v → Continuous u → (∀ s ∈ Icc (0 : ℝ) 1,
      v s ≤ a + b * u s) → ∫ s in (0 : ℝ)..1, v s ≤ a + b * ∫ s in (0 : ℝ)..1, u s :=
    fun {v u} hv hu h => by
    have h2 : Continuous fun s => b * u s := continuous_const.mul hu
    refine (intervalIntegral.integral_mono_on zero_le_one (hv.intervalIntegrable _ _)
      ((continuous_const.add h2).intervalIntegrable _ _) h).trans_eq ?_
    have h3 := intervalIntegral.integral_add (μ := volume) (a := 0) (b := 1)
      (intervalIntegrable_const (c := a)) (h2.intervalIntegrable 0 1)
    refine h3.trans ?_
    rw [intervalIntegral.integral_const_mul]
    simp
  have h2 : ∀ {u : ℝ × ℝ → ℝ}, Continuous u → Continuous fun s => ∫ s' in (0 : ℝ)..1, u (s, s') :=
    fun hu =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by exact hu) _ _
  exact h1 (h2 hf) (h2 hg) fun s hs => h1 (hf.comp (Continuous.prodMk_right s))
    (hg.comp (Continuous.prodMk_right s)) fun s' hs' => h (s, s') ⟨hs, hs'⟩

/-- The integral of a periodic function over a torus in two other ways. -/
theorem integral_shear {k : ℝ → ℝ → ℝ} (hk : Continuous fun z : ℝ × ℝ => k z.1 z.2)
    (h1 : ∀ s s', k (s + 1) s' = k s s') (h2 : ∀ s s', k s (s' + 1) = k s s') :
    (∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, k (s + s') s =
      ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, k s s') ∧
    ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, k s (s + s') =
      ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, k s s' := by
  simp only [integral_add_of_periodic (h2 _), and_true,
    fun s => integral_add_of_periodic (f := fun s' => k s' s) (fun s' => h1 s' s)]
  refine (intervalIntegral_intervalIntegral_swap (F := k) ?_).symm
  exact (hk.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

/-- **The holonomies along the loops span** the imaginary quaternions at some places at late times,
for every connection of finite energy. -/
theorem exists_linearIndependent_holonomy [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hab : q Φ.first * q Φ.second = -(q Φ.second * q Φ.first)) (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e)) (T : ℝ) :
    ∃ (t x r : ℝ) (h2 : 2 ≤ t) (hr : r ≤ 1 / 8), T ≤ t ∧ |x| < 1 / 2 ∧ 0 < r ∧
      ∀ p ∈ cube t x r,
        LinearIndependent ℝ fun m => ((Φ.loops m x h2 hr).holonomy q A p).im := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨C, hC0, hC⟩ := Φ.exists_norm_formCurvature_le (q := q) he
  set η : ℝ := (4 * (C + 1))⁻¹ with hη
  have hη0 : 0 < η := by positivity
  have hE' := hA.continuous_energyDensity (he := he)
  obtain ⟨t, x, hTt, ht1, hx, hε⟩ := Φ.exists_integral_torus_le he hE' (energyDensity_nonneg he A)
    (hA.energyDensity_smul ht) hE (max T 2) (pow_pos hη0 2)
  have h2 : 2 ≤ t := (le_max_right _ _).trans hTt
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ → ℝ, ∀ s s', energyDensity he A (Φ.coord ![t, x, s, s']) = k s s' :=
    ⟨_, fun _ _ => rfl⟩
  simp only [hk] at hε
  set p : Fin 4 → ℝ := ![t, x, 0, 0] with hp
  set c : Fin 3 → (Fin 4 → ℝ) → ℍ[ℝ] := fun m =>
    (Φ.loops m x h2 (le_refl (1 / 8))).holonomy q A with hc
  have hkc : Continuous fun z : ℝ × ℝ => k z.1 z.2 := by
    have h3 : ∀ s s', k s s' = energyDensity he A (extendTime Φ.coord ![t, x, s, s']) :=
      fun s s' => by rw [extendTime_of_one_le (by exact ht1.le), hk]
    simp only [h3]
    exact hE'.comp ((contMDiff_extendTime Φ.contMDiffOn_coord).continuous.comp (by fun_prop))
  have hF : Continuous fun y => (Φ.form he A y, fderiv ℝ (Φ.form he A) y) := by
    have h3 : ContDiff ℝ ∞ (Φ.form he A) := contDiffOn_univ.1 (Φ.isConnectionOn_form hA).contDiffOn
    exact h3.continuous.prodMk (h3.continuous_fderiv (by simp))
  have key : ∀ {m m' : Fin 3} (a b : ℝ × ℝ → ℝ), m ≠ m' → Continuous a → Continuous b →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |a z| ≤ 2 ∧ |b z| ≤ 2) →
      (∀ z : ℝ × ℝ, p + z.1 • direction m + z.2 • direction m' = ![t, x, a z, b z]) →
      ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, k (a (s, s')) (b (s, s')) ≤ η ^ 2 →
      ‖c m p * c m' p + c m' p * c m p‖ ≤ 1 / 2 := fun {m m'} a b hmm' ha hb hab2 hy hint => by
    refine (Φ.norm_anticommutator_le (he := he) ht hA (ht.anticommute hab m m' hmm') x h2 le_rfl
      (p := p) ht1).trans ?_
    have h3 := integral_integral_le_add (f := fun z => ‖formCurvature (Φ.form he A)
      (p + z.1 • direction m + z.2 • direction m') (direction m) (direction m')‖)
      (g := fun z => k (a z) (b z)) (a := C * η) (b := C * η⁻¹) ?_
      (hkc.comp (ha.prodMk hb)) fun z hz => ?_
    · refine h3.trans ?_
      have h4 : C * η⁻¹ * (η ^ 2) = C * η := by
        field_simp
      have h5 := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ C * η⁻¹)
      have h6 : C * η ≤ 1 / 4 := by
        rw [hη, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      linarith
    · have h4 : Continuous fun z : ℝ × ℝ => p + z.1 • direction m + z.2 • direction m' := by
        fun_prop
      have h5 := hF.comp h4
      have h6 := continuous_fst.comp h5
      have h7 := continuous_snd.comp h5
      simp only [Function.comp_def] at h6 h7
      simp only [formCurvature, Ring.lie_def]
      fun_prop
    · have h4 := hC A ![t, x, a z, b z] hA ht1 (fun i => ?_) m m' η hη0
      · simp only [hy]
        rwa [mul_assoc, ← mul_add, ← hk]
      · fin_cases i
        · exact hx.le.trans (by norm_num)
        · exact (hab2 z hz).1
        · exact (hab2 z hz).2
  have hk1 : ∀ s s', k (s + 1) s' = k s s' := fun s s' => by
    have h3 : ![t, x, s + 1, s'] = ![t, x, s, s'] + Pi.single 2 1 := by
      ext i
      fin_cases i <;> simp
    rw [← hk, ← hk, h3, Φ.coord_add_first (p := ![t, x, s, s']) (one_pos.trans ht1),
      hA.energyDensity_smul ht]
  have hk2 : ∀ s s', k s (s' + 1) = k s s' := fun s s' => by
    have h3 : ![t, x, s, s' + 1] = ![t, x, s, s'] + Pi.single 3 1 := by
      ext i
      fin_cases i <;> simp
    rw [← hk, ← hk, h3, Φ.coord_add_second (p := ![t, x, s, s']) (one_pos.trans ht1),
      hA.energyDensity_smul ht]
  have hsh := integral_shear hkc hk1 hk2
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, |s| ≤ 1 := fun s hs => abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  have hd0 : direction 0 = ![0, 0, 1, 0] := by
    ext i
    fin_cases i <;> simp [direction]
  have hd1 : direction 1 = ![0, 0, 0, 1] := by
    ext i
    fin_cases i <;> simp [direction]
  have hd2 : direction 2 = ![0, 0, 1, 1] := by
    ext i
    fin_cases i <;> simp [direction]
  have h01 : ‖c 0 p * c 1 p + c 1 p * c 0 p‖ ≤ 1 / 2 := by
    refine key Prod.fst Prod.snd (by decide) continuous_fst continuous_snd (fun z hz =>
      ⟨(hI _ hz.1).trans one_le_two, (hI _ hz.2).trans one_le_two⟩) (fun z => ?_) hε
    simp [hp, hd0, hd1]
  have h20 : ‖c 2 p * c 0 p + c 0 p * c 2 p‖ ≤ 1 / 2 := by
    refine key (fun z => z.1 + z.2) Prod.fst (by decide) (by fun_prop) continuous_fst (fun z hz =>
      ⟨(abs_add_le _ _).trans (by linarith [hI _ hz.1, hI _ hz.2]), (hI _ hz.1).trans one_le_two⟩)
        (fun z => ?_) (hsh.1.trans_le hε)
    simp [hp, hd0, hd2]
  have h21 : ‖c 2 p * c 1 p + c 1 p * c 2 p‖ ≤ 1 / 2 := by
    refine key Prod.fst (fun z => z.1 + z.2) (by decide) continuous_fst (by fun_prop) (fun z hz =>
      ⟨(hI _ hz.1).trans one_le_two, (abs_add_le _ _).trans (by linarith [hI _ hz.1, hI _ hz.2])⟩)
        (fun z => ?_) (hsh.2.trans_le hε)
    simp [hp, hd1, hd2]
  have hli := linearIndependent_im_of_anticommutator (c := fun m => c m p)
    (fun m => PathFamily.norm_holonomy (ht.norm_eq_one _) hA p) fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact (congrArg norm (add_comm _ _)).trans_le h20
      · exact (congrArg norm (add_comm _ _)).trans_le h01
      · exact absurd rfl hij
      · exact (congrArg norm (add_comm _ _)).trans_le h21
      · exact h20
      · exact h21
      · exact absurd rfl hij
  have hcont : Continuous fun y m => (c m y).im := continuous_pi fun m =>
    Quaternion.continuous_im.comp (PathFamily.contDiff_holonomy hA).continuous
  obtain ⟨r, hr, hrp⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.eventually hli.eventually)
  exact ⟨t, x, min r (1 / 8), h2, min_le_right _ _, (le_max_left _ _).trans hTt, hx,
    lt_min hr (by norm_num), fun y hy => hrp (ball_subset_ball (min_le_left _ _) hy)⟩

end TorusStrip

end FurtherProofs.PropertyP
