/-
Sections over the regular part of an orbifold, in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LoopGauge
import Canon.Lemmas.FurtherProofs.SplitCircles.Extension
import Canon.Lemmas.FurtherProofs.SplitCircles.SheetForms
import Canon.Lemmas.FurtherProofs.SplitCircles.Slice

/-!
# Sections in split coordinates

Off two circles an orbifold may have two angles and a height as coordinates.  A twisted function of
these coordinates is a smooth section of the bundle over the regular part.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.exists_pullForm_eq`: the components of
  a one-form are values of the form along a flat sheet.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_isSmooth`: sections from twisted
  functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

namespace SplitCircles

variable {D : Set (ℝ × ℝ)}

/-- The frontier of a set which repeats after a turn repeats after a turn. -/
theorem add_mem_frontier_iff (hD : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (y z : ℝ) :
    (y + 2 * Real.pi, z) ∈ frontier D ↔ (y, z) ∈ frontier D := by
  have h := (Homeomorph.addRight ((2 * Real.pi, 0) : ℝ × ℝ)).preimage_frontier D
  have h' : Homeomorph.addRight ((2 * Real.pi, 0) : ℝ × ℝ) ⁻¹' D = D := by
    ext ⟨y, z⟩
    simpa using hD y z
  rw [h'] at h
  simpa using Set.ext_iff.1 h (y, z)

theorem add_mem_wide_iff (hD : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (t y z : ℝ) :
    (t, y + 2 * Real.pi, z) ∈ wide D ↔ (t, y, z) ∈ wide D :=
  or_congr Iff.rfl (add_mem_frontier_iff hD y z).not

end SplitCircles

/-- The components of one-forms are the values of the forms along a flat sheet on some vector. -/
theorem InstantonKnot.QuaternionBundle.IsFlatSheet.exists_pullForm_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {s : Set V} {q : V → N}
    {U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsFlatSheet s q U) {p : V} (hp : p ∈ s) (i : Fin n) :
    ∃ v, ∀ a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ], T.pullForm q U a p v = U p (a (q p) i) := by
  obtain ⟨v, hv⟩ := (h.bijective_mfderiv hp).2 (T.frame i (q p))
  exact ⟨v, fun a => congrArg (U p) ((congrArg (T.value (a (q p)) (q p)) hv).trans
    (T.value_frame _ _ i))⟩

namespace Orbifold.QuaternionBundle.IsSplit

open OrbifoldSpace SplitCircles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {D : Set (ℝ × ℝ)}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsSplit D q U)
  (hD : IsOpen D) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
include h hD

/-- After a turn of the first angle the gauges are conjugate. -/
theorem apply_add {x : ℝ × ℝ} (hx : x ∉ frontier D) (t : ℝ) (a : ℍ[ℝ]) :
    U (t + 2 * Real.pi, x) a = star (turnUnit D x) * U (t, x) a * turnUnit D x := by
  by_cases hxD : x ∈ D
  · rw [h.apply_add_of_mem a hxD, turnUnit_of_mem hxD, star_one, one_mul, mul_one]
  · rw [h.apply_add_of_notMem a (notMem_closure hD hx hxD), turnUnit_of_notMem hxD]
    rfl

include hD'

/-- A twisted function has one value at each regular point. -/
private theorem symm_apply_eq {f : ℝ × ℝ × ℝ → ℍ[ℝ]} (hf : IsTwisted D f) {p p' : ℝ × ℝ × ℝ}
    (hp : p ∈ wide D) (hp' : p' ∈ wide D) (hq : q p = q p') :
    (U p').symm (f p') = (U p).symm (f p) := by
  obtain ⟨k, l, rfl⟩ := (h.eq_iff hp hp').1 hq
  obtain ⟨t, y, z⟩ := p
  simp only [Prod.mk_add_mk, add_zero] at hp' ⊢
  -- turns of the second angle
  have h1 : Function.Periodic (fun y => (t + k * (2 * Real.pi), y, z) ∈ wide D) (2 * Real.pi) :=
    fun y => propext (add_mem_wide_iff hD' _ y z)
  have h2 : (t + k * (2 * Real.pi), y, z) ∈ wide D := (h1.int_mul l y).mp hp'
  have h3 : Function.Periodic (fun y => (wide D).indicator (fun p => (U p).symm (f p))
      (t + k * (2 * Real.pi), y, z)) (2 * Real.pi) := fun y => by
    dsimp only
    by_cases hp : (t + k * (2 * Real.pi), y, z) ∈ wide D
    · rw [indicator_of_mem hp, indicator_of_mem ((h1 y).mpr hp), LinearIsometryEquiv.symm_apply_eq,
        h.apply_turn _ hp, hf.turn hp, LinearIsometryEquiv.apply_symm_apply]
    · rw [indicator_of_notMem hp, indicator_of_notMem (mt (h1 y).mp hp)]
  have h4 := h3.int_mul l y
  rw [indicator_of_mem hp', indicator_of_mem h2] at h4
  rw [h4]
  -- turns of the first angle
  by_cases hx : (y, z) ∈ frontier D
  · have h5 := (hp.resolve_right fun h => h hx).1
    have h6 := (h2.resolve_right fun h => h hx).1
    have h7 : k = 0 := by
      have h8 : (k : ℝ) < 1 := by nlinarith [h5.1, h6.2, Real.two_pi_pos]
      have h9 : (-1 : ℝ) < k := by nlinarith [h5.2, h6.1, Real.two_pi_pos]
      have h8 : k < 1 := by exact_mod_cast h8
      have h9 : -1 < k := by exact_mod_cast h9
      omega
    rw [h7, Int.cast_zero, zero_mul, add_zero]
  · have h5 : Function.Periodic (fun t => (U (t, y, z)).symm (f (t, y, z))) (2 * Real.pi) :=
      fun t => by
        rw [LinearIsometryEquiv.symm_apply_eq, h.apply_add hD hx, hf.add hD t hx,
          LinearIsometryEquiv.apply_symm_apply]
    exact h5.int_mul k t

/-- **A twisted function is a smooth section** over the regular part. -/
theorem exists_isSmooth [I.Boundaryless] {f : ℝ × ℝ × ℝ → ℍ[ℝ]} (hf : IsTwisted D f) :
    ∃ u : RegularPart I X → ℍ[ℝ], F.onRegular.IsSmooth u ∧ (∀ p ∈ wide D, U p (u (q p)) = f p) ∧
      ∀ p ∈ wide D, ∀ v, T.onRegular.pullForm q U (F.onRegular.gradient u) p v = fderiv ℝ f p v := by
  choose P hP hqP using h.exists_eq
  have h1 (p : ℝ × ℝ × ℝ) (hp : p ∈ wide D) : U p ((U (P (q p))).symm (f (P (q p)))) = f p := by
    rw [h.symm_apply_eq hD hD' hf hp (hP _) (hqP _).symm, LinearIsometryEquiv.apply_symm_apply]
  have h2 (p : ℝ × ℝ × ℝ) (hp : p ∈ wide D) := h.toIsFlatSheet.isSmoothAt hp hf.contDiffOn
    (u := fun x => (U (P x)).symm (f (P x)))
    (eventually_of_mem ((isOpen_wide D).mem_nhds hp) h1)
  refine ⟨_, InstantonKnot.MetricBundle.isSmooth_iff.2 fun x => ?_, h1, fun p hp => (h2 p hp).2⟩
  obtain ⟨p, hp, rfl⟩ := h.exists_eq x
  exact (h2 p hp).1

end Orbifold.QuaternionBundle.IsSplit

end FurtherProofs
