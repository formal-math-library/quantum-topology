/-
Solutions with little energy on an infinite end are close to one constant connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndlessGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClosedGap

/-!
# Calm ends

A solution of the equation of anti-self-duality with a slice term has little energy on one half of
the cylinder over a closed three-manifold.  Then in one gauge it tends exponentially to one critical
connection.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.exists_hasGap`: critical connections have a
  gap.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_norm_sub_le_of_calm`: pieces of the cylinder, with
  times of either sign.
* `FurtherProofs.InstantonKnot.SliceTerm.exists_norm_sub_le_of_calmEnd`: infinite ends.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Critical connections have no parallel sections. -/
theorem IsRegular.eq_zero_of_covForm (hS : S.IsRegular) (hX : S.IsCritical X) {φ : N → ℍ[ℝ]}
    (hφ : F.IsTest φ) (h : F.covForm X φ = 0) : φ = 0 := by
  set u : SmoothSection F.imaginaryPairs := .mk F.imaginaryPairs
    (fun x => ⟨WithLp.toLp 2 (φ x, 0), hφ.re_eq_zero x, fun _ => rfl⟩)
    (isSmooth_imaginaryPairs.2 ⟨hφ.isSmooth, MetricBundle.isSmooth_zero⟩)
  have h0 : S.hessian hX.1 (formPair isConnection_zero) = 0 :=
    (congrArg _ (show formPair isConnection_zero = 0 from rfl)).trans (map_zero _)
  have h1 : S.hessian hX.1 u = 0 := by
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · refine ((add_zero _).trans (hessian_fst hX.1.1 u x)).trans ?_
      exact (S.hessian_formPair_fst hX.1 isConnection_zero x).symm.trans
        (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.fst) h0)
    · refine PiLp.ext fun i => (congrArg (· + S.deriv X 0 x i) ((hessian_snd hX.1.1 u x i).trans
        (sub_eq_self.2 ?_))).trans ((S.hessian_formPair_snd hX.1 isConnection_zero x i).symm.trans
          (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd i) h0))
      exact congrArg (fun a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a x i) h
  exact funext fun x => congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.fst)
    (hS X hX u h1)

/-- **Critical connections have a gap.** -/
theorem IsRegular.exists_hasGap (hS : S.IsRegular) (hX : S.IsCritical X) :
    ∃ c : ℝ≥0, F.HasGap X c :=
  hX.1.exists_hasGap fun _ hφ => hS.eq_zero_of_covForm hX hφ

variable [ConnectedSpace N]

/-- **Calm pieces of a cylinder**, with times of either sign. -/
theorem exists_norm_sub_le_of_calm (hS : S.IsRegular) : ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ r : ℝ,
    ∀ A σ a b, σ * σ = 1 → S.IsSolutionOn {t | σ * t ∈ Ioo a b} A → a + r ≤ b →
      (∀ t, a ≤ t → t + 1 ≤ b → ∫ s in t..(t + 1), F.sliceEnergy A (σ * s) ≤ ε) →
        ∃ X, S.IsCritical X ∧ ∃ g ∈ F.cylinder.gaugeGroup, ∀ t ∈ Icc (a + 1) (b - 1), ∀ y,
          ‖S.gradient (timeSlice A (σ * t)) y‖ ≤ C * Real.exp (-δ * min (t - a) (b - t)) ∧
            ‖F.cylinder.gaugeTransform g A (σ * t, y) - liftForm (X y)‖ ≤
              C * Real.exp (-δ * min (t - a) (b - t)) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, r, h⟩ := S.exists_norm_sub_le_of_windows hS
  refine ⟨ε, hε, δ, hδ, C, hC, r, fun A σ a b hσ hA hab hw => ?_⟩
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul] at hA hw ⊢
    exact h A a b hA hab hw
  · obtain ⟨X, hX, g, hg, hgX⟩ := h A (-b) (-a) (hA.mono fun t ht => ⟨by linarith [ht.2],
      by linarith [ht.1]⟩) (by linarith) fun t ht ht' => by
        have h1 := hw (-(t + 1)) (by linarith) (by linarith)
        simp only [neg_one_mul, intervalIntegral.integral_comp_neg] at h1
        ring_nf at h1 ⊢
        exact h1
    refine ⟨X, hX, g, hg, fun t ht y => ?_⟩
    have h1 := hgX (-1 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
    rwa [show min (-1 * t - -b) (-a - -1 * t) = min (t - a) (b - t) by
      rw [min_comm]; congr 1 <;> ring] at h1

/-- **Calm ends.**  A solution with little energy in each window of length one of an infinite end is
close to one constant critical connection, in one gauge. -/
theorem exists_norm_sub_le_of_calmEnd (hS : S.IsRegular) : ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ r : ℝ,
    ∀ A σ a, σ * σ = 1 → S.IsSolutionOn {t | a < σ * t} A →
      (∀ t, a ≤ t → ∫ s in t..(t + 1), F.sliceEnergy A (σ * s) ≤ ε) →
        ∃ x : S.CriticalClass, ∃ g ∈ F.cylinder.gaugeGroup, ∀ t, a + r ≤ t → ∀ y,
          ‖S.gradient (timeSlice A (σ * t)) y‖ ≤ C * Real.exp (-δ * (t - a)) ∧
            ‖F.cylinder.gaugeTransform g A (σ * t, y) - liftForm (x.out.1 y)‖ ≤
              C * Real.exp (-δ * (t - a)) := by
  obtain ⟨ε, hε, δ, hδ, C, hC, r, h⟩ := exists_norm_sub_le_of_calm hS
  have := S.finite_criticalClass hS
  choose c hc using fun x : S.CriticalClass => hS.exists_hasGap x.out.2
  choose C' hC' η hη h' using fun x : S.CriticalClass => (hc x).exists_endlessGauge x.out.2.1
  obtain ⟨K, hK⟩ := (finite_range C').bddAbove
  obtain ⟨r', hr', hr1⟩ : ∃ r', (∀ x, C * Real.exp (-(δ * r')) ≤ η x) ∧ 1 ≤ r' := by
    have h1 : Tendsto (fun r' => C * Real.exp (-(δ * r'))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul C
    rw [mul_zero] at h1
    exact ((eventually_all.2 fun x => h1.eventually_le_const (hη x)).and
      (eventually_ge_atTop 1)).exists
  refine ⟨ε, hε, δ, hδ, (1 + |K|) * C, by positivity, r', fun A σ a hσ hA hw => ?_⟩
  -- the solution on long pieces
  have hn (n : ℕ) : ∃ X, S.IsCritical X ∧ ∃ g ∈ F.cylinder.gaugeGroup,
      ∀ t ∈ Icc (a + 1) (a + 1 + n), ∀ y,
        ‖S.gradient (timeSlice A (σ * t)) y‖ ≤ C * Real.exp (-δ * (t - a)) ∧
          ‖F.cylinder.gaugeTransform g A (σ * t, y) - liftForm (X y)‖ ≤
            C * Real.exp (-δ * (t - a)) := by
    obtain ⟨X, hX, g, hg, hgX⟩ := h A σ a (a + |r| + 2 * n + 2) hσ (hA.mono fun t ht => ht.1)
      (by linarith [le_abs_self r, n.cast_nonneg (α := ℝ)]) fun t ht _ => hw t ht
    refine ⟨X, hX, g, hg, fun t ht y => ?_⟩
    have h1 := hgX t ⟨ht.1, by linarith [ht.2, abs_nonneg r, n.cast_nonneg (α := ℝ)]⟩ y
    rwa [min_eq_left (by linarith [ht.2, abs_nonneg r])] at h1
  choose X hX g hg hgX using hn
  obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber fun n => (⟦⟨X n, hX n⟩⟧ : S.CriticalClass)
  have hlong (n : ℕ) : ∃ m, n ≤ m ∧ (⟦⟨X m, hX m⟩⟧ : S.CriticalClass) = x := by
    obtain ⟨m, hm, hnm⟩ := (infinite_coe_iff.1 hx).exists_gt n
    exact ⟨m, hnm.le, hm⟩
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ F.cylinder.gaugeGroup, ∀ t, a + r' ≤ t → ∀ y,
      ‖F.cylinder.gaugeTransform u A (σ * t, y) - liftForm (x.out.1 y)‖ ≤
        C' x * (C * Real.exp (-δ * (t - a))) := by
    refine h' x A σ (a + r') (fun t => C * Real.exp (-δ * (t - a))) hA.isConnection.2 hσ
      (fun t ht => le_trans ?_ (hr' x)) fun n => ?_
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC.le
    · obtain ⟨m, hm, hmx⟩ := hlong (n + ⌈r'⌉₊)
      obtain ⟨v, hv, hvX⟩ : F.IsGaugeEquivalent (X m) x.out.1 :=
        Quotient.exact (hmx.trans x.out_eq.symm)
      refine ⟨g m * fun p => v p.2, mul_mem (hg m) (static_mem_gaugeGroup hv), fun t ht y => ?_⟩
      have h1 := (hgX m t ⟨by linarith [ht.1], ?_⟩ y).2
      · rwa [gaugeTransform_mul (hg m) (static_mem_gaugeGroup hv), ← hvX,
          norm_gaugeTransform_static_sub hv]
      · have h1 := Nat.le_ceil r'
        have h2 : ((n + ⌈r'⌉₊ : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hm
        push_cast at h2
        linarith [ht.2]
  refine ⟨x, u, hu, fun t ht y => ⟨?_, (hux t ht y).trans ?_⟩⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
    refine (hgX n t ⟨by linarith, by linarith⟩ y).1.trans (mul_le_mul_of_nonneg_right ?_
      (Real.exp_pos _).le)
    exact le_mul_of_one_le_left hC.le (by linarith [abs_nonneg K])
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC.le) (Real.exp_pos _).le
    linarith [hK (mem_range_self x), le_abs_self K]

end FurtherProofs.InstantonKnot.SliceTerm
