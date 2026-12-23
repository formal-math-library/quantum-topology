/-
The boundary of a cylinder of parameters, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Level
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular

/-!
# The boundary of a cylinder of parameters over orbifolds

A family with one more parameter `t` does not depend on `t` near `t = 1` and near `t = -1`.  The
solutions with `t ^ 2 = 1` are those of the two families without `t`, and they count with opposite
signs.  More generally, the boundary is given by `h + t ^ 2 = 1`, where the function `h` does not
depend on `t` and vanishes near the parameters of all solutions which count.

## Main results

* `FurtherProofs.Orbifold.Problem.isRegularTo_level`: these solutions are regular.
* `FurtherProofs.Orbifold.Problem.number_level_eq_sum`: their number.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.Orbifold.Problem

open FurtherProofs.InstantonKnot (isInvertible_withParameter_iff withParameter)

open FurtherProofs.InstantonKnot (withParameter_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {R : Problem 𝒯 (Λ × ℝ) Φ} {P : ℤˣ → Problem 𝒯 Λ Φ} {h : Λ → ℝ} {X : Set (M → V)}

private theorem sq_cast (i : ℤˣ) : ((i : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num

private theorem two_mul_cast_ne_zero (i : ℤˣ) : 2 * ((i : ℤ) : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or i with rfl | rfl <;> norm_num

omit [NormedSpace ℝ Λ] in
/-- The parameters on the boundary. -/
private theorem exists_cast_eq {l : Λ} {t : ℝ} (hl : h =ᶠ[𝓝 l] 0) (h1 : h l + t ^ 2 - 1 = 0) :
    ∃ i : ℤˣ, ((i : ℤ) : ℝ) = t := by
  rw [hl.self_of_nhds, Pi.zero_apply, zero_add, sub_eq_zero, sq, mul_self_eq_one_iff] at h1
  rcases h1 with h1 | h1
  · exact ⟨1, by rw [h1]; norm_num⟩
  · exact ⟨-1, by rw [h1]; norm_num⟩

-- Near `t = 1` and `t = -1` the problem `R` is one of the problems `P 1` and `P (-1)` without `t`.
variable (hP : ∀ i l, R.AgreesNear ((P i).comp Prod.fst) (l, ((i : ℤ) : ℝ)))
include hP

/-- The linearised problem on the boundary. -/
private theorem exists_isLinearization_iff {i : ℤˣ} {l : Λ} {A : M → V} (hl : h =ᶠ[𝓝 l] 0)
    (p : ((Λ × ℝ) × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ) → Prop) :
    (∃ L, (R.level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0).IsLinearization ((l, ((i : ℤ) : ℝ)), A) L ∧
      p L) ↔ ∃ L, (P i).IsLinearization (l, A) L ∧ p (withParameter L (2 * ((i : ℤ) : ℝ))) := by
  have h1 : HasFDerivAt (fun p : Λ × ℝ => p.2 ^ 2 - 1) ((2 * ((i : ℤ) : ℝ)) • .snd ℝ Λ ℝ)
      (l, ((i : ℤ) : ℝ)) := by
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := (l, ((i : ℤ) : ℝ)))).pow 2 |>.sub_const 1
  refine (hP i l).exists_isLinearization_level_iff (h1.congr_of_eventuallyEq ?_)
  filter_upwards [(continuous_fst.tendsto (l, ((i : ℤ) : ℝ))).eventually hl] with p hp
  rw [hp, Pi.zero_apply, zero_add]

variable (hh : ∀ z ∈ R.solutions {z | z.2 ∈ X}, ∀ d ≤ 1, R.HasDimension z d → h =ᶠ[𝓝 z.1.1] 0)
include hh

/-- **Regular solutions on the boundary.** -/
theorem isRegularTo_level (hr : ∀ i, (P i).IsRegularTo {z | z.2 ∈ X} 0) :
    (R.level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0).IsRegularTo {z | z.2 ∈ X} 0 := by
  rintro ⟨⟨l, t⟩, A⟩ hz L hL hF hd
  obtain ⟨h1, h2⟩ := mem_solutions_level.1 hz
  have h3 := HasDimension.of_level ⟨L, hL, hF, rfl⟩
  have h4 := hh _ h1 _ (by linarith) h3
  obtain ⟨i, rfl⟩ := exists_cast_eq h4 h2
  obtain ⟨L', hL', rfl⟩ := (exists_isLinearization_iff hP h4 (· = L)).1 ⟨L, hL, rfl⟩
  obtain ⟨L₁, hL₁, hF₁, hd₁⟩ := (hP i l).hasDimension_iff.1 h3
  obtain rfl := hL₁.eq hL'
  intro y
  obtain ⟨x, hx⟩ := hr i (l, A) ⟨(hP i l).isSolution_iff.1 h1.1, h1.2⟩ L₁ hL₁ hF₁ (hd₁.trans_le hd)
    (y.1, y.2.1)
  refine ⟨((x.1, (2 * ((i : ℤ) : ℝ))⁻¹ * y.2.2), x.2), ?_⟩
  rw [withParameter_apply]
  exact congrArg₂ (fun (p : Lp D 2 T.volume × Φ) (t : ℝ) => (p.1, p.2, t)) hx
    (mul_inv_cancel_left₀ (two_mul_cast_ne_zero i) y.2.2)

/-- **The number of solutions on the boundary** is the difference of the numbers for `P 1` and
`P (-1)`.  The sign `s` depends on the dimensions alone. -/
theorem number_level_eq_sum
    {σ : ℤˣ → Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ}
    (hσ : ∀ i, (P i).IsCounted {z | z.2 ∈ X} fun z => σ i z ((P i).linearization z))
    {sgn : (Λ × ℝ) × (M → V) → ((Λ × ℝ) × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ × ℝ) → ℤ}
    {s : ℤ} (hs : ∀ i, ∀ z ∈ (P i).solutions {z | z.2 ∈ X}, ∀ L, (P i).IsLinearization z L →
      L.IsInvertible → sgn ((z.1, ((i : ℤ) : ℝ)), z.2) (withParameter L (2 * ((i : ℤ) : ℝ))) =
        s * i * σ i z L) :
    (R.level (fun p _ => h p.1 + p.2 ^ 2 - 1) 0).number {z | z.2 ∈ X} sgn =
      s * ∑ i : ℤˣ, (i : ℤ) * (P i).number {z | z.2 ∈ X} (σ i) := by
  have h1 {i : ℤˣ} (c : ℤ) (σ : Λ × (M → V) → ℤ) : (P i).count {z | z.2 ∈ X} (fun z => c * σ z) =
      c * (P i).count {z | z.2 ∈ X} σ := by
    rw [count, count, ← smul_eq_mul, smul_finsum]
    exact finsum_congr fun _ => by split_ifs <;> simp
  rw [number, count_eq_sum_count (ι := ℤˣ) (P := P) (K := fun i => {z | z.2 ∈ X})
    (σ := fun i z => s * (i * σ i z ((P i).linearization z)))
    (fun i l => (l, ((i : ℤ) : ℝ))) ?_ ?_ ?_ ?_]
  · simp only [h1, Finset.mul_sum, number]
  · exact fun i => ⟨fun z hz w hw h1 h2 h3 => ((hσ i).1 z hz w hw h1 h2 h3).imp_right fun h4 => by
      simp only [h4], (hσ i).2⟩
  · intro i z hz hr
    have h2 := (hP i z.1).isSolution_iff.2 hz.1
    have h3 := hh _ ⟨h2, hz.2⟩ 1 le_rfl ((hP i z.1).hasDimension_iff.2 hr.hasDimension)
    obtain ⟨L, hL, hi⟩ := hr
    obtain ⟨L', hL', rfl⟩ := (exists_isLinearization_iff hP (A := z.2) h3
      (· = withParameter L (2 * ((i : ℤ) : ℝ)))).2 ⟨L, hL, rfl⟩
    refine ⟨mem_solutions_level.2 ⟨⟨h2, hz.2⟩, ?_⟩,
      ⟨_, hL', (isInvertible_withParameter_iff (two_mul_cast_ne_zero i)).2 hi⟩, ?_⟩
    · simp only
      rw [h3.self_of_nhds, sq_cast, Pi.zero_apply, zero_add, sub_self]
    · rw [hL'.linearization_eq, hL.linearization_eq, hs i z hz L hL hi, mul_assoc]
  · rintro ⟨⟨l, t⟩, A⟩ hz hr
    obtain ⟨h1, h2⟩ := mem_solutions_level.1 hz
    have h3 := hh _ h1 1 le_rfl hr.hasDimension.of_level
    obtain ⟨i, rfl⟩ := exists_cast_eq h3 h2
    obtain ⟨L, hL, hi⟩ := (exists_isLinearization_iff hP h3 ContinuousLinearMap.IsInvertible).1 hr
    exact ⟨i, l, rfl, ⟨L, hL, (isInvertible_withParameter_iff (two_mul_cast_ne_zero i)).1 hi⟩,
      fun B hB => ⟨(hP i l).isSolution_iff.1 (mem_solutions_level.1 hB).1.1, hB.2⟩⟩
  · rintro i z hz - j w hw - h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact ⟨Units.ext (Int.cast_injective h3), h2⟩

end FurtherProofs.Orbifold.Problem
