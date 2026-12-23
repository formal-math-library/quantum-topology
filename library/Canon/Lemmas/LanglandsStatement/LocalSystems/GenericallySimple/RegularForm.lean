import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionChart
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict

/-!
# Serre duality with a regular form

A vector bundle of degree zero on a curve with a nondegenerate regular form is its own dual, so it
has as many sections as classes of the first cohomology with values in the differentials.

## Main results

* `CurveField.formOrder_eq_zero`: the divisor of the differential of a coordinate.
* `CurveField.finrank_H1_twist_formDivisor`: duality.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K]

/-- A differential that generates those of the functions regular away from the poles of `t` has no
zeros and no poles where `t` has no pole. -/
theorem formOrder_eq_zero {t : K} (ht : Transcendental k t) {ω : Ω[K⁄k]}
    (hω : ∃ f, IsRegularAway k t f ∧ D k K f = ω)
    (h : ∀ f, IsRegularAway k t f → ∃ u, IsRegularAway k t u ∧ D k K f = u • ω) {x : Place k K}
    (hx : t ∈ x.ring) : ω ≠ 0 ∧ formOrder x ω = 0 := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  obtain ⟨p, hp, hp'⟩ := exists_strong_approximation_ord ht {x} (by simpa using hx) (fun _ ↦ π) 2
  have hp1 : ord x p = 1 := by
    rcases hp x (by simp) with h | h
    · rw [sub_eq_zero.1 h, hπ]
    · rcases eq_or_ne (p - π) 0 with h0 | h0
      · rw [sub_eq_zero.1 h0, hπ]
      · rw [← add_sub_cancel π p, (ord_add_eq_of_lt x hπ0 h0 (by push_cast at h; omega)).2, hπ]
  have hpr : IsRegularAway k t p := fun y hy ↦ by
    by_cases hyx : y = x
    · exact hyx ▸ mem_ring_of_ord_nonneg x (by omega)
    · exact hp' y hy (by simpa using hyx)
  obtain ⟨u, hu, hu'⟩ := h p hpr
  have hp0 := D_ne_zero_of_ord_eq_one x hp1
  have hω0 : ω ≠ 0 := fun h ↦ hp0 (by rw [hu', h, smul_zero])
  have hu0 : u ≠ 0 := fun h ↦ hp0 (by rw [hu', h, zero_smul])
  obtain ⟨f, hf, hf'⟩ := hω
  refine ⟨hω0, ?_⟩
  have h1 : (1 : K) ∈ ordGE x (-formOrder x ω) := (smul_mem_regularForms_iff x hω0 1).1
    (by rw [one_smul, ← hf']; exact D_mem_regularForms (hf x hx))
  have h2 : p⁻¹ * u ∉ ordGE x (-formOrder x ω) := fun h ↦ by
    have h3 := (smul_mem_regularForms_iff x hω0 _).2 h
    rw [mul_smul, ← hu', smul_D_mem_regularForms_iff x hp1] at h3
    have h4 := (mem_ring_iff x (inv_ne_zero (fun h ↦ by simp [h] at hp1))).1 h3
    rw [ord_inv, hp1] at h4
    omega
  have hp00 : p⁻¹ ≠ 0 := inv_ne_zero fun h ↦ by simp [h] at hp1
  rw [mem_ordGE, not_or, ord_mul x hp00 hu0, ord_inv, hp1] at h2
  rw [mem_ordGE, or_iff_right one_ne_zero, ord_one] at h1
  have := (mem_ring_iff x hu0).1 (hu x hx)
  omega

/-- The divisor of a multiple of a differential. -/
theorem formOrder_smul {f : K} (hf : f ≠ 0) {η : Ω[K⁄k]} (hη : η ≠ 0) (x : Place k K) :
    formOrder x (f • η) = ord x f + formOrder x η := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h (n : ℤ) : -formOrder x (f • η) ≤ n ↔ -formOrder x η ≤ n + ord x f := by
    have hz := zpow_ne_zero n hπ0
    have h1 := smul_mem_regularForms_iff x (smul_ne_zero hf hη) (π ^ n)
    rw [smul_smul, smul_mem_regularForms_iff x hη, mem_ordGE, mem_ordGE, or_iff_right hz,
      or_iff_right (mul_ne_zero hz hf), ord_mul x hz hf, ord_zpow, hπ, mul_one] at h1
    exact h1.symm
  have h1 := (h (-formOrder x (f • η))).1 le_rfl
  have h2 := (h (-formOrder x η - ord x f)).2 (by omega)
  omega

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V}

/-- A regular form bounds the sections of a twist by the first cohomology of the complementary
twist. -/
theorem finrank_H0_twist_le_finrank_H1 (hL : IsLatticeFamily L) {ω : Ω[K⁄k]} (hω : ω ≠ 0)
    {B : V →ₗ[K] Dual K V} (hB : Function.Injective B)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, B v w ∈ x.ring) (E : Place k K →₀ ℤ) :
    finrank k (H0 (twist L E)) ≤ finrank k (H1 (twist L (formDivisor ω - E))) := by
  have hL' := hL.twist (formDivisor ω - E)
  have := hL'.isFiniteFamily.2
  let e := LinearEquiv.ofBijective _ (bijective_dualityPairing hL')
  have : Module.Finite k (dualForms (twist L (formDivisor ω - E))) := Module.Finite.equiv e.symm
  rw [← finrank_dualForms hL']
  let f : V →ₗ[k] V →ₗ[K] Ω[K⁄k] :=
    ((LinearMap.toSpanSingleton K Ω[K⁄k] ω).compRight K ∘ₗ B).restrictScalars k
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun v hv ↦
    hB ((LinearMap.ext fun w ↦ (smul_eq_zero.1 (LinearMap.congr_fun hv w)).resolve_right hω).trans
      (map_zero B).symm)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := f.restrict (p := H0 (twist L E)) fun v hv x w hw ↦ ?_) fun v w h ↦
      Subtype.ext (hf (congrArg Subtype.val h))
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h := hreg x _ (mem_H0.1 hv x (π ^ E x) (.inr (by rw [ord_zpow, hπ, mul_one]))) _
    (hw (π ^ (formDivisor ω - E) x) (.inr (by rw [ord_zpow, hπ, mul_one])))
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← zpow_add₀ hπ0, smul_eq_mul] at h
  refine (smul_mem_regularForms_iff x hω _).2 (or_iff_not_imp_left.2 fun h0 ↦ ?_)
  have hz := zpow_ne_zero ((formDivisor ω - E) x + E x) hπ0
  have h1 := (mem_ring_iff x (mul_ne_zero hz h0)).1 h
  rw [ord_mul x hz h0, ord_zpow, hπ, Finsupp.sub_apply, formDivisor_apply] at h1
  omega

/-- **Serre duality with a regular form.** If a bundle of degree zero has a nondegenerate regular
form, its sections are as many as the classes with values in the differentials. -/
theorem finrank_H1_twist_formDivisor [FiniteDimensional K V] (hL : IsLatticeFamily L) {ω : Ω[K⁄k]}
    (hω : ω ≠ 0) {B : V →ₗ[K] Dual K V} (hB : Function.Injective B)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ w ∈ L x, B v w ∈ x.ring)
    (hchi : chi L = finrank K V * (1 - genus k K : ℤ)) :
    finrank k (H1 (twist L (formDivisor ω))) = finrank k (H0 L) := by
  have h0 : twist L 0 = L := funext fun x ↦ by
    simpa using twist_smul_eq hL (D := 0) (x := x) rfl 1
  have h1 := finrank_H0_twist_le_finrank_H1 hL hω hB hreg 0
  have h2 := finrank_H0_twist_le_finrank_H1 hL hω hB hreg (formDivisor ω)
  have h3 := chi_twist_eq hL (formDivisor ω)
  rw [hchi, degree_formDivisor hω] at h3
  rw [sub_zero, h0] at h1
  rw [sub_self, h0] at h2
  rw [chi] at h3 hchi
  zify at h1 h2 ⊢
  have h4 : (finrank K V : ℤ) * (1 - genus k K) + finrank K V * (2 * genus k K - 2) =
    -(finrank K V * (1 - genus k K)) := by ring
  omega

end CurveField
