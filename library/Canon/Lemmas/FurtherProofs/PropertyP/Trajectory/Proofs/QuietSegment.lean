/-
Twisted gradient lines of the perturbed Chern-Simons function with little energy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietTimes
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.TwistedCritical

/-!
# Twisted gradient lines with little energy

Let the twisted critical points of the perturbed Chern-Simons function represent finitely many
classes, without twisted kernels.  Then a gradient line with little energy is, in one twisted gauge,
exponentially close to one of them away from the ends of its interval.

## Main results

* `FurtherProofs.PropertyP.IsRegularSystem.exists_velocity_decay`: the decay of the velocity.
* `FurtherProofs.PropertyP.IsRegularSystem.exists_near_segment`: the distance from the critical
  point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField hessian l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A curve whose speed grows exponentially moves little before. -/
theorem norm_sub_le_of_exp_growth {f f' : ℝ → ℍ[ℝ]} {p t K δ b : ℝ} (hδ : 0 < δ) (hp : p ≤ t)
    (hf : ∀ s ∈ Icc p t, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc p t, ‖f' s‖ ≤ K * Real.exp (-δ * (b - s))) :
    ‖f t - f p‖ ≤ K / δ * Real.exp (-δ * (b - t)) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb p ⟨le_rfl, hp⟩))
    (Real.exp_pos _)
  refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f p)
    (f' := f') (a := p) (b := t) (B := fun s => K / δ * (Real.exp (-δ * (b - s)) -
      Real.exp (-δ * (b - p)))) (B' := fun s => K * Real.exp (-δ * (b - s)))
    (fun s hs => ((hf s hs).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun s hs => ((hf s (Ico_subset_Icc_self hs)).sub_const _).hasDerivWithinAt) (by simp)
    (fun s => ?_) (fun s hs => hb s (Ico_subset_Icc_self hs)) (right_mem_Icc.2 hp)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (by positivity))
  have h1 : HasDerivAt (fun s => Real.exp (-δ * (b - s))) (Real.exp (-δ * (b - s)) * δ) s := by
    simpa using (((hasDerivAt_id s).const_sub b).const_mul (-δ)).exp
  refine ((h1.sub_const _).const_mul (K / δ)).congr_deriv ?_
  field_simp

/-- A curve whose speed falls exponentially moves little after. -/
theorem norm_sub_le_of_exp_decay {f f' : ℝ → ℍ[ℝ]} {t p K δ a : ℝ} (hδ : 0 < δ) (hp : t ≤ p)
    (hf : ∀ s ∈ Icc t p, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc t p, ‖f' s‖ ≤ K * Real.exp (-δ * (s - a))) :
    ‖f t - f p‖ ≤ K / δ * Real.exp (-δ * (t - a)) := by
  have h : ∀ s ∈ Icc (-p) (-t), -s ∈ Icc t p := fun s hs => ⟨le_neg.1 hs.2, neg_le.1 hs.1⟩
  have h1 := norm_sub_le_of_exp_growth (f := fun s => f (-s)) (f' := fun s => -f' (-s)) (K := K)
    (b := -a) hδ (neg_le_neg hp) (fun s hs => ((hf (-s) (h s hs)).scomp s
      (hasDerivAt_neg s)).congr_deriv (neg_one_smul ℝ _)) fun s hs => by
        rw [norm_neg, neg_sub_comm]
        exact hb (-s) (h s hs)
  simpa only [neg_neg, neg_sub_neg] using h1

/-- A curve whose speed falls exponentially into an interval moves little from its middle. -/
theorem norm_sub_midpoint_le {f f' : ℝ → ℍ[ℝ]} {a b c d K δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc c d, ‖f' s‖ ≤ K * Real.exp (-δ * min (s - a) (b - s)))
    (hm : (a + b) / 2 ∈ Icc c d) {t : ℝ} (ht : t ∈ Icc c d) :
    ‖f t - f ((a + b) / 2)‖ ≤ K / δ * Real.exp (-δ * min (t - a) (b - t)) := by
  have hmin : ∀ s, (a + b) / 2 ≤ s → min (s - a) (b - s) = b - s := fun s hs =>
    min_eq_right (by linarith)
  have hmin' : ∀ s, s ≤ (a + b) / 2 → min (s - a) (b - s) = s - a := fun s hs =>
    min_eq_left (by linarith)
  rcases le_total ((a + b) / 2) t with h1 | h1
  · rw [hmin t h1]
    exact norm_sub_le_of_exp_growth hδ h1 (fun s _ => hf s) fun s hs => by
      rw [← hmin s hs.1]
      exact hb s ⟨hm.1.trans hs.1, hs.2.trans ht.2⟩
  · rw [hmin' t h1]
    exact norm_sub_le_of_exp_decay hδ h1 (fun s _ => hf s) fun s hs => by
      rw [← hmin' s hs.2]
      exact hb s ⟨ht.1.trans hs.1, hs.2.trans hm.2⟩

namespace IsRegularSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {G κ : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {x : κ → Form M} [Finite G] [Finite κ]

/-- **The velocity decays** into the segments with little energy. -/
theorem exists_velocity_decay (h : IsRegularSystem P π q x) (ht : IsTwist e.toFun q) :
    ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ A, IsConnectionPath (𝓡 3) q A → ∀ a b,
      (∀ s ∈ Ioo a b, formVelocity A s = vectorField P π (A s)) →
        ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε →
          ∀ t ∈ Icc (a + 1) (b - 1), ∀ i y,
            ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * min (t - a) (b - t)) := by
  have := Fintype.ofFinite κ
  choose R hR C hC hacc using fun j =>
    exists_velocity_le_acceleration (P := P) (π := π) ht (h.isConnection j).closed (h.eq_zero j)
  obtain ⟨R₀, hR₀, hR₀' : 0 < R₀⟩ := ((eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hR j))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set D := 1 + ∑ j, C j
  have hC0 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).le
  have hD : 0 < D := by positivity
  have hCD : ∀ j, C j ≤ D := fun j => (Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨S, hS, hSb⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨ε₁, hε₁, hnear⟩ := h.exists_near_of_energy ht 2 (ρ := R₀ / (S + 1)) (by positivity)
  obtain ⟨ε₂, hε₂, C₂, hC₂, hslow⟩ := exists_slow_of_energy P π
  obtain ⟨ε₃, hε₃, B, hjets⟩ := exists_jets_of_energy P π
  obtain ⟨L, hL⟩ := exists_velocity_le_of_gauge (e := e) B
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_norm_pow_twelve_le e L
  obtain ⟨K₀, hK₀, hdec⟩ := exists_decay_of_acceleration P
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set v := 1 / (D * (K₀ * (1 + P.norm π) + 1))
  have hv : 0 < v := by positivity
  set r := √(1 / D)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrv : r ^ 2 + K₀ * (1 + P.norm π) * v ≤ 4 / D := by
    have h1 : K₀ * (1 + P.norm π) * v ≤ 1 / D := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hD]
      nlinarith
    rw [Real.sq_sqrt (by positivity)]
    have h2 : 4 / D = 1 / D + 1 / D + 2 / D := by ring
    have h3 : 0 ≤ 2 / D := by positivity
    linarith
  set W := 3 * v * v * (frameVolume e.toFun).real univ
  set K := max 1 (K₁ * (W * (2 * Real.exp r)))
  refine ⟨min ε₁ (min ε₂ (min ε₃ (v ^ 2 / C₂))), by positivity, r / 12, by positivity, K,
    zero_le_one.trans (le_max_left _ _), fun A hA a b hflow hE t htab i y => ?_⟩
  have hA' := fun t => (hA.isConnection t).closed
  have hwin : ∀ s ∈ Icc (a + 1) (b - 1), (∀ r ∈ Ioo (s - 1) (s + 1),
      formVelocity A r = vectorField P π (A r)) ∧ ∫ r in Icc (s - 1) (s + 1),
        l2Inner e (formVelocity A r) (formVelocity A r) ≤
          min ε₁ (min ε₂ (min ε₃ (v ^ 2 / C₂))) := fun s hs =>
    ⟨fun r hr => hflow r ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩,
      (setIntegral_mono_set (continuous_energy e hA.contMDiff).integrableOn_Icc
        (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc (by linarith [hs.1])
          (by linarith [hs.2])).eventuallyLE).trans hE⟩
  have hsup : ∀ s ∈ Icc (a + 1) (b - 1), ∀ i y, ‖formVelocity A s i y‖ ≤ v := fun s hs i y => by
    obtain ⟨h1, h2⟩ := hwin s hs
    have h3 := hslow A hA.contMDiff hA' s _ h1 ((min_le_right _ _).trans (min_le_left _ _)) h2 s
      (by norm_num) i y
    refine le_of_sq_le_sq (h3.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) hC₂.le).trans_eq ?_)) hv.le
    field_simp
  have hl2 : ∀ s ∈ Icc (a + 1) (b - 1),
      l2Inner e (formVelocity A s) (formVelocity A s) ≤ W := fun s hs =>
    (le_abs_self _).trans (abs_l2Inner_le hv.le (hsup s hs) (hsup s hs))
  have h1 := hdec π A hA.contMDiff hA' (a + 1) (b - 1) D v r
    (fun s hs => hflow s ⟨by linarith [hs.1], by linarith [hs.2]⟩) hD hv
    (fun s hs => hsup s (Ioo_subset_Icc_self hs)) (fun s hs => ?_) hrv t htab
  · obtain ⟨h2, h3⟩ := hwin t htab
    obtain ⟨g, hg, hb⟩ := hjets A hA.contMDiff hA' t h2
      (h3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    obtain ⟨h4, -, h5⟩ := hL A hA.contMDiff g hg t (hb t ⟨by linarith, by linarith⟩)
    have h6 := hK₁' (A t) _ (hA' t) (isConnection_formVelocity hA.contMDiff hA' t) h4 h5 i y
    have hexp : ∀ m, min (t - a) (b - t) ≤ m + 1 → Real.exp (-r * m) ≤
        Real.exp r * Real.exp (-(r / 12) * min (t - a) (b - t)) ^ 12 := fun m hm => by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hm hr.le]
    have hab : a + 1 ≤ b - 1 := htab.1.trans htab.2
    have hW : 0 ≤ W := by positivity
    refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by positivity) (h6.trans ?_)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (h1.trans (add_le_add
      (mul_le_mul (hl2 _ (left_mem_Icc.2 hab)) (hexp _ (by linarith [min_le_left (t - a) (b - t)]))
        (Real.exp_pos _).le hW)
      (mul_le_mul (hl2 _ (right_mem_Icc.2 hab))
        (hexp _ (by linarith [min_le_right (t - a) (b - t)])) (Real.exp_pos _).le hW)))
        hK₁).trans ?_
    calc _ = K₁ * (W * (2 * Real.exp r)) *
          Real.exp (-(r / 12) * min (t - a) (b - t)) ^ 12 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))) (by positivity)
  · obtain ⟨h2, h3⟩ := hwin s (Ioo_subset_Icc_self hs)
    obtain ⟨j, u, hu, huj⟩ := hnear A hA s h2 (h3.trans (min_le_left _ _))
    refine (hacc j A hA s ?_ ⟨u, hu, fun i y => ?_⟩).trans
      (mul_le_mul_of_nonneg_right (hCD j) (l2Inner_self_nonneg _))
    · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        using hflow r ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · refine (hSb _ ((((hA.isConnection s).gaugeTransform ht e.isFrame hu i).1.sub
        (h.isConnection j i).1)) y).trans ((mul_le_mul_of_nonneg_left (huj i) hS).trans ?_)
      refine le_trans ?_ (hR₀ j)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

/-- **Segments with little energy are slow and near a critical point** in one twisted gauge. -/
theorem exists_near_segment (h : IsRegularSystem P π q x) (ht : IsTwist e.toFun q) :
    ∃ ε > 0, ∃ δ > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ A, IsConnectionPath (𝓡 3) q A → ∀ a b, a + 2 ≤ b →
      (∀ s ∈ Ioo a b, formVelocity A s = vectorField P π (A s)) →
        ∫ s in Icc a b, l2Inner e (formVelocity A s) (formVelocity A s) ≤ ε →
          ∃ j, ∃ w ∈ gaugeGroup (𝓡 3) q, ∀ t ∈ Icc (a + 1) (b - 1), ∀ i y,
            ‖formVelocity A t i y‖ ≤ K * Real.exp (-δ * min (t - a) (b - t)) ∧
            ‖gaugeTransform e.toFun w (A t) i y - x j i y‖ ≤
              K * Real.exp (-δ * min (t - a) (b - t)) := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  choose r hr C hC hdist using fun j => exists_l2Inner_le_vectorField (P := P) (π := π) ht
    (h.isConnection j).closed (h.vectorField_eq j) (h.eq_zero j)
  obtain ⟨S, hS, hSb⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  -- a bound of the critical points
  have := Fintype.ofFinite κ
  have hX : ∃ X : ℝ, 0 ≤ X ∧ ∀ j i y, ‖x j i y‖ ≤ X := by
    choose X hX using fun j i => isCompact_univ.exists_bound_of_continuousOn
      ((h.isConnection j) i).1.continuous.continuousOn
    refine ⟨∑ j, ∑ i, |X j i|, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      abs_nonneg _, fun j i y => (hX j i y (mem_univ y)).trans ((le_abs_self _).trans ?_)⟩
    exact (Finset.single_le_sum (f := fun i => |X j i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun j => ∑ i, |X j i|)
        (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j))
  obtain ⟨X, hX0, hX⟩ := hX
  obtain ⟨η, hη, hη0 : 0 < η⟩ := ((eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (show 0 < min 1 (r j) / (S + 1) by
        have := hr j; positivity))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose ρ hρ hslice using fun j => exists_twisted_coulombGauge (P := P) (π := π) ht
    (h.isConnection j) (h.vectorField_eq j) hη0
  obtain ⟨ρ₀, hρ₀, hρ₀' : 0 < ρ₀⟩ := ((eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hρ j))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨ε₁, hε₁, hnear⟩ := h.exists_near_of_energy ht 3 hρ₀'
  obtain ⟨ε₂, hε₂, δ, hδ, K, hK, hdec⟩ := h.exists_velocity_decay ht
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_norm_pow_twelve_le e (1 + 2 * X)
  set D := ∑ j, C j
  have hCD : ∀ j, C j ≤ D := fun j => Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_univ j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => (hC j).le
  set W := 3 * K * K * (frameVolume e.toFun).real univ
  refine ⟨min ε₁ ε₂, by positivity, δ / 6, by positivity,
    K + (K / δ + max 1 (K₁ * (D * W))), by positivity, fun A hA a b hab hflow hE => ?_⟩
  have hA' := fun t => (hA.isConnection t).closed
  have hV := hdec A hA a b hflow (hE.trans (min_le_right _ _))
  set m := (a + b) / 2
  have hm : m ∈ Icc (a + 1) (b - 1) := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  -- the gauge in the middle
  obtain ⟨j, u, hu, huj⟩ := hnear A hA m
    (fun s hs => hflow s ⟨by linarith [hm.1, hs.1], by linarith [hm.2, hs.2]⟩)
    ((setIntegral_mono_set (continuous_energy e hA.contMDiff).integrableOn_Icc
      (.of_forall fun s => l2Inner_self_nonneg _) (Icc_subset_Icc (by linarith [hm.1])
        (by linarith [hm.2])).eventuallyLE).trans (hE.trans (min_le_left _ _)))
  obtain ⟨w', hw', hco, hc3⟩ := hslice j _ ((hA.isConnection m).gaugeTransform ht e.isFrame hu)
    fun i => (huj i).trans (hρ₀ j)
  have hw : u * w' ∈ gaugeGroup (𝓡 3) q := mul_mem hu hw'
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hw'.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hu)] at hco hc3
  set w := u * w'
  have hAw := (hA.isConnection m).gaugeTransform ht e.isFrame hw
  set c := gaugeTransform e.toFun w (A m) - x j with hc
  have hcc : IsConnection (𝓡 3) q c := fun i =>
    ⟨(hAw i).1.sub (h.isConnection j i).1, fun y => by
      simp [c, (hAw i).2.1 y, (h.isConnection j i).2.1 y], (hAw i).2.2.sub (h.isConnection j i).2.2⟩
  have hSη : S * η ≤ min 1 (r j) := by
    refine (mul_le_mul_of_nonneg_left (hη j) hS).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := hr j
    nlinarith [show (0 : ℝ) < min 1 (r j) by positivity]
  have hcs : ∀ i y, ‖c i y‖ ≤ min 1 (r j) := fun i y => (hSb _ (hcc i).1 y).trans
    ((mul_le_mul_of_nonneg_left ((jetNorm_mono (by norm_num) _).trans (hc3 i)) hS).trans hSη)
  have hcE : ∀ i y, ‖c i y‖ ≤ max 1 (K₁ * (D * W)) * Real.exp (-(δ / 6) * ((b - a) / 2)) := by
    intro i y
    have h1 : ∀ i k y, ‖InstantonFloer.Closed.covDeriv e (x j) (c i) k y‖ ≤ 1 + 2 * X :=
      fun i k y => by
        have h2 : ‖e.deriv k (c i) y‖ ≤ 1 := (hSb _ (e.contMDiff_deriv k (hcc i).1) y).trans
          ((mul_le_mul_of_nonneg_left ((jetNorm_frameDeriv_le 2 _ k).trans (hc3 i)) hS).trans
            (hSη.trans (min_le_left _ _)))
        have h3 : ‖⁅x j k y, c i y⁆‖ ≤ 2 * X := by
          have h4 : ‖x j k y‖ * ‖c i y‖ ≤ X := (mul_le_mul (hX j k y)
            ((hcs i y).trans (min_le_left _ _)) (norm_nonneg _) hX0).trans_eq (mul_one X)
          rw [Ring.lie_def, two_mul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rwa [norm_mul]
          · rwa [norm_mul, mul_comm]
        exact (norm_add_le _ _).trans (add_le_add h2 h3)
    have h2 := hK₁' (x j) c (h.isConnection j).closed hcc.closed
      (fun i y => (hcs i y).trans ((min_le_left _ _).trans (by linarith))) h1 i y
    have h3 := hdist j c hcc hco fun i y => (hcs i y).trans (min_le_right _ _)
    have h4 : vectorField P π (x j + c) = vectorField P π (gaugeTransform e.toFun w (A m)) := by
      rw [hc, add_sub_cancel]
    have h5 : l2Inner e (vectorField P π (x j + c)) (vectorField P π (x j + c)) =
        l2Inner e (formVelocity A m) (formVelocity A m) := by
      rw [h4, hflow m ⟨by linarith [hm.1], by linarith [hm.2]⟩]
      simp only [l2Inner, real_inner_self_eq_norm_sq]
      exact integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
        (norm_vectorField_gaugeTransform P π (hA' m) (mem_closed_gaugeGroup hw) i y))
    have h6 : min (m - a) (b - m) = (b - a) / 2 := by
      rw [show m - a = (b - a) / 2 by simp only [m]; ring,
        show b - m = (b - a) / 2 by simp only [m]; ring, min_self]
    have h7 : l2Inner e (formVelocity A m) (formVelocity A m) ≤
        W * Real.exp (-(δ / 6) * ((b - a) / 2)) ^ 12 := by
      have h8 := hV m hm
      rw [h6] at h8
      refine ((le_abs_self _).trans (abs_l2Inner_le (by positivity) h8 h8)).trans_eq ?_
      rw [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * (-(δ / 6) * ((b - a) / 2)) =
        -δ * ((b - a) / 2) + -δ * ((b - a) / 2) by push_cast; ring, Real.exp_add]
      ring
    refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by positivity) (h2.trans ?_)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul (hCD j) (h5.trans_le h7)
      (l2Inner_self_nonneg _) hD)) hK₁).trans ?_
    rw [← mul_assoc, ← mul_assoc, mul_assoc K₁]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num))) (by positivity)
  refine ⟨j, w, hw, fun t htab i y => ?_⟩
  have hmove : ‖A t i y - A m i y‖ ≤ K / δ * Real.exp (-δ * min (t - a) (b - t)) :=
    norm_sub_midpoint_le hδ (fun s => hasDerivAt_formVelocity hA.contMDiff s i y)
      (fun s hs => hV s hs i y) hm htab
  have h1 : gaugeTransform e.toFun w (A t) i y - x j i y =
      (w y)⁻¹ * (A t i y - A m i y) * w y + c i y := by
    simp only [hc, gaugeTransform, Pi.sub_apply, mul_sub, sub_mul]
    abel
  have h2 : min (t - a) (b - t) ≤ (b - a) / 2 := by
    rcases le_total (t - a) (b - t) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have h3 : 0 ≤ min (t - a) (b - t) := le_min (by linarith [htab.1]) (by linarith [htab.2])
  have h4 : Real.exp (-δ * min (t - a) (b - t)) ≤ Real.exp (-(δ / 6) * min (t - a) (b - t)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h5 : 0 ≤ (K / δ + max 1 (K₁ * (D * W))) * Real.exp (-(δ / 6) * min (t - a) (b - t)) := by
    positivity
  have h6 : 0 ≤ K * Real.exp (-(δ / 6) * min (t - a) (b - t)) := by positivity
  rw [add_mul K]
  refine ⟨((hV t htab i y).trans (mul_le_mul_of_nonneg_left h4 hK)).trans
    (le_add_of_nonneg_right h5), le_add_of_nonneg_of_le h6 ?_⟩
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((hcE i y).trans ?_))
  · rw [norm_mul, norm_mul, norm_inv, hw.2.1, inv_one, one_mul, mul_one]
    exact hmove.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith

end IsRegularSystem

end FurtherProofs.PropertyP
