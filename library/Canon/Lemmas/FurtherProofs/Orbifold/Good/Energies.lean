/-
The energies of the instantons of the perturbed Chern-Simons function are discrete.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Limits

/-!
# Energies

The energy of an instanton is determined by its charge and by the values of the perturbation at its
limits.  The charge is determined by the limits up to half an integer.  So the energies of the
instantons are discrete.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.charge_eq_energy`: the charge of an instanton.
* `FurtherProofs.Orbifold.SliceDatum.exists_int_energy_eq`: its energy.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_finite_energies`: the energies of all
  instantons.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

open FurtherProofs.InstantonKnot (pathForm timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J} {A : ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass}

/-- The value of the slice term at a critical class. -/
theorem value_mk (b : {b // N.term.IsCritical b}) : N.value ⟦b⟧ = N.term.function b.1 := by
  obtain ⟨u, hu, h⟩ : N.bundle.IsGaugeEquivalent (⟦b⟧ : N.CriticalClass).out.1 b.1 :=
    Quotient.exact (Quotient.out_eq (⟦b⟧ : N.CriticalClass))
  rw [value, ← h, N.term.function_gaugeTransform (⟦b⟧ : N.CriticalClass).out.2.1 hu]

omit [J.Boundaryless] in
/-- Solutions solve the equations of both ends. -/
theorem exists_isSolutionAfter (hA : N.term.IsSolutionOn univ A) (k : Fin 1 ⊕ Fin 1) :
    ∃ R, (N.cylinder.toEnd k).IsSolutionAfter A R :=
  ⟨0, fun t y _ i => by
    rcases k with k | k
    exacts [hA.selfDualCurvature_add (t + -1) (mem_univ _) y i,
      hA.selfDualCurvature_add (t + 1) (mem_univ _) y i]⟩

/-- **The charge of an instanton** is determined by its energy and its limits. -/
theorem charge_eq_energy [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (hA : N.term.IsInstanton A) (hx : A ∈ N.cylinder.withLimits (limits s s')) :
    N.bundle.cylinder.charge A = (Real.pi ^ 2)⁻¹ *
      ((∫ t, N.bundle.sliceEnergy A t) + (N.value s' - N.value s)) := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have hs := exists_isSolutionAfter hA.toIsSolutionOn
  have hi := Ends.integrable_chargeDensity hN' hA.isConnection hx hs
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hn
  have he := hA.integrable
  have h1 : N.IsSegment atTop (fun _ : ℕ => A) (fun n => -n) (fun n => n) s s' := by
    refine ⟨fun _ => hA.isConnection, fun r => .of_forall fun n => hA.toIsSolutionOn.mono
      (subset_univ _), .of_forall fun n => by linarith [n.cast_nonneg (α := ℝ)], ⟨fun {r} hr => ?_,
        fun {δ} hδ => ?_⟩, fun {r} hr => ?_, fun {δ} hδ => ?_⟩
    · have h2 (c : ℝ) := intervalIntegral_tendsto_integral_Iic 0 he.integrableOn
        (tendsto_atBot_add_const_right atTop c hn')
      refine (sub_self (∫ t in Iic 0, N.bundle.sliceEnergy A t) ▸ (h2 (-r)).sub (h2 r)).congr
        fun n => sub_eq_iff_eq_add.2 ?_
      exact (intervalIntegral.integral_add_adjacent_intervals he.intervalIntegrable
        he.intervalIntegrable).symm
    · obtain ⟨R, hR⟩ := Ends.exists_isNearAfter hA.isConnection hx hs hδ
      filter_upwards [hn.eventually_ge_atTop (R + 1)] with n hn
      have h2 : N.IsNear δ (timeSlice A (-n + 1 + -1)) s :=
        hR (.inl 0) (-n + 1) (by
          change R ≤ -1 * (-n + 1)
          linarith)
      rwa [add_neg_cancel_right] at h2
    · have h2 (c : ℝ) := intervalIntegral_tendsto_integral_Ioi 0 he.integrableOn
        (tendsto_atTop_add_const_right atTop c hn)
      refine (sub_self (∫ t in Ioi 0, N.bundle.sliceEnergy A t) ▸ (h2 r).sub (h2 (-r))).congr
        fun n => sub_eq_iff_eq_add'.2 ?_
      exact (intervalIntegral.integral_add_adjacent_intervals he.intervalIntegrable
        he.intervalIntegrable).symm
    · obtain ⟨R, hR⟩ := Ends.exists_isNearAfter hA.isConnection hx hs hδ
      filter_upwards [hn.eventually_ge_atTop (R + 1)] with n hn
      have h2 : N.IsNear δ (timeSlice A (n - 1 + 1)) s' :=
        hR (.inr 0) (n - 1) (by
          change R ≤ 1 * (n - 1)
          linarith)
      rwa [sub_add_cancel] at h2
  have h2 := h1.tendsto_charge (intervalIntegral_tendsto_integral hA.integrable hn' hn)
  refine tendsto_nhds_unique ?_ h2
  rw [MetricFrame.volume_cylinder] at hi
  rw [charge, MetricFrame.volume_cylinder, integral_prod _ hi]
  exact (intervalIntegral_tendsto_integral hi.integral_prod_left hn' hn).const_mul _

/-- **The energy of an instanton** is determined by its limits up to an integral multiple of
`π ^ 2 / 2`. -/
theorem exists_int_energy_eq [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) (hA : N.term.IsInstanton A) {b b' : {b // N.term.IsCritical b}}
    (hx : A ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b'⟧)) :
    ∃ k : ℤ, ∫ t, N.bundle.sliceEnergy A t = Real.pi ^ 2 *
      (N.bundle.chernSimonsDifference 0 b'.1 - N.bundle.chernSimonsDifference 0 b.1 + k / 2) -
        (N.term.function b'.1 - N.term.function b.1) := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have hs := exists_isSolutionAfter hA.toIsSolutionOn
  obtain ⟨B, hB, h1, h2⟩ := N.exists_isConnection_cylinder b.2.1 b'.2.1
  have hBc (k : Fin 1 ⊕ Fin 1) :
      (N.cylinder.toEnd k).IsConstantAfter B (limits ⟦b⟧ ⟦b'⟧ k) 3 := by
    rcases k with k | k
    · exact ⟨b, rfl, fun t y ht => h1 (t + -1) y (by linarith [show 3 < -1 * t from ht])⟩
    · exact ⟨b', rfl, fun t y ht => h2 (t + 1) y (by linarith [show 3 < 1 * t from ht])⟩
  have hBx : B ∈ N.cylinder.withLimits (limits ⟦b⟧ ⟦b'⟧) := ⟨B, 3, hB, .of_isNear (.refl _ B), hBc⟩
  have hBs (k : Fin 1 ⊕ Fin 1) : ∃ R, (N.cylinder.toEnd k).IsSolutionAfter B R :=
    ⟨_, (hBc k).isSolutionAfter hB⟩
  obtain ⟨k, hk⟩ := N.cylinder.exists_int_charge_eq_of_mem_withLimits (ν := 2)
    (fun _ => SliceDatum.hasIndexStep _) (by norm_num) hB hA.isConnection hBx hx
    (Ends.hasBoundedEnergy hB hBx hBs) (Ends.hasBoundedEnergy hA.isConnection hx hs)
    (Ends.integrable_chargeDensity hN' hB hBx hBs)
    (Ends.integrable_chargeDensity hN' hA.isConnection hx hs)
  refine ⟨k, ?_⟩
  replace hk : N.bundle.cylinder.charge A = N.bundle.cylinder.charge B + k / 2 := by
    push_cast at hk
    linarith
  rw [charge_eq_energy hN hA hx, N.charge_eq b.2.1 b'.2.1 hB h1 h2, value_mk, value_mk,
    inv_mul_eq_iff_eq_mul₀ (by positivity)] at hk
  linarith

/-- The energies of the instantons are discrete. -/
private theorem exists_finite_energies [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) (e : ℝ) : ∃ 𝓔 : Set ℝ, 𝓔.Finite ∧ ∀ S : SliceTerm N.bundle,
      S.IsRegular → (∀ X, S.IsCritical X ↔ N.term.IsCritical X) → (∀ X Y, N.term.IsCritical X →
        N.term.IsCritical Y → S.function X - S.function Y = N.term.function X - N.term.function Y) →
      ∀ A, S.IsInstanton A → ∫ t, N.bundle.sliceEnergy A t ≤ e →
        ∫ t, N.bundle.sliceEnergy A t ∈ 𝓔 := by
  have := N.term.finite_criticalClass hN
  let c (x y : N.CriticalClass) : ℝ := Real.pi ^ 2 *
    (N.bundle.chernSimonsDifference 0 y.out.1 - N.bundle.chernSimonsDifference 0 x.out.1) -
      (N.term.function y.out.1 - N.term.function x.out.1)
  refine ⟨⋃ x, ⋃ y, (fun k : ℤ => c x y + Real.pi ^ 2 / 2 * k) ''
    {k | c x y + Real.pi ^ 2 / 2 * k ∈ Icc 0 e}, finite_iUnion fun x => finite_iUnion fun y =>
      Set.Finite.image _ ?_, fun S hS hc hf A hA he => ?_⟩
  · have h0 : 0 < Real.pi ^ 2 / 2 := by positivity
    refine (finite_Icc ⌈-c x y / (Real.pi ^ 2 / 2)⌉ ⌊(e - c x y) / (Real.pi ^ 2 / 2)⌋).subset
      fun k hk => ⟨Int.ceil_le.2 ((div_le_iff₀' h0).2 ?_), Int.le_floor.2 ((le_div_iff₀' h0).2 ?_)⟩
    · linarith [hk.1]
    · linarith [hk.2]
  · let M : SliceDatum J := { N with term := S }
    have key (s : M.CriticalClass) : ∃ x : N.CriticalClass,
        (⟦⟨x.out.1, (hc _).2 x.out.2⟩⟧ : M.CriticalClass) = s := by
      obtain ⟨X, rfl⟩ := Quotient.exists_rep s
      have h1 : N.bundle.IsGaugeEquivalent (⟦⟨X.1, (hc _).1 X.2⟩⟧ : N.CriticalClass).out.1 X.1 :=
        Quotient.exact (Quotient.out_eq (⟦⟨X.1, (hc _).1 X.2⟩⟧ : N.CriticalClass))
      exact ⟨_, Quotient.sound h1⟩
    obtain ⟨s, s', hx⟩ := SliceTerm.IsInstanton.exists_mem_withLimits (N := M) hS hA
    obtain ⟨x, rfl⟩ := key s
    obtain ⟨y, rfl⟩ := key s'
    obtain ⟨k, hk⟩ := exists_int_energy_eq (N := M) hS hA hx
    have h1 : ∫ t, N.bundle.sliceEnergy A t = c x y + Real.pi ^ 2 / 2 * k := by
      refine hk.trans ((congrArg _ (hf _ _ y.out.2 x.out.2)).trans ?_)
      simp only [c]
      ring
    refine mem_iUnion₂.2 ⟨x, y, k, ?_, h1.symm⟩
    change c x y + Real.pi ^ 2 / 2 * k ∈ Icc 0 e
    rw [← h1]
    exact ⟨integral_nonneg (N.bundle.sliceEnergy_nonneg A), he⟩

end SliceDatum

variable {N : Type} [TopologicalSpace N] [OrbifoldSpace J N] [IsNearlyDouble J N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame J N 3}
  {F : QuaternionBundle T} {S : SliceTerm F}

/-- **The energies of the instantons are discrete**, also for all terms together which have the same
critical connections and the same differences of values at them. -/
theorem SliceTerm.IsRegular.exists_finite_energies [ConnectedSpace N]
    (hS : S.IsRegular) (e : ℝ) :
    ∃ 𝓔 : Set ℝ, 𝓔.Finite ∧ ∀ S' : SliceTerm F, S'.IsRegular →
      (∀ X, S'.IsCritical X ↔ S.IsCritical X) → (∀ X Y, S.IsCritical X → S.IsCritical Y →
        S'.function X - S'.function Y = S.function X - S.function Y) →
      ∀ A, S'.IsInstanton A → ∫ t, F.sliceEnergy A t ≤ e → ∫ t, F.sliceEnergy A t ∈ 𝓔 := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  exact SliceDatum.exists_finite_energies (N := ⟨N, T, F, S⟩) hS e

end FurtherProofs.Orbifold

end
