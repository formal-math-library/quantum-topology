/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.AdjointFunctions
import Canon.Lemmas.FurtherProofs.TwistedModuli.TwistedBundles

/-!
# Homomorphisms between flat bundles

The homomorphisms between flat bundles with poles in a set `D` are matrices over the ring of
functions with poles in `D`, so they can be added, composed and inverted.

## Main results

* `UnitaryBundles.IsChart.exists_eq_of_generators`: invariant functions are in the ring of a chart.
* `TwistedModuli.IsScalarFrame.exists_eq_conj`: endomorphisms in a frame.
-/

noncomputable section

open Matrix UpperHalfPlane FlatConnection UnitaryBundles
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open scoped MatrixGroups

namespace UnitaryBundles

variable {D D' : Set ℍ}

/-- The restriction of a function with poles. -/
theorem HasPoles.restrict (hD : D ⊆ D') {k : ℕ} {u : {z // z ∉ D} → ℂ} (hu : HasPoles k u) :
    HasPoles k fun z : {z // z ∉ D'} => u ⟨z.1, fun h => z.2 (hD h)⟩ := by
  obtain ⟨f, hf, ha, hm⟩ := hu
  refine ⟨f, fun z => hf _, fun z hz => ha z fun h => hz (hD h), fun z _ => ?_⟩
  by_cases hz : z ∈ D
  · exact hm z hz
  · exact ⟨(ha z hz).meromorphicAt, le_trans (WithTop.coe_le_coe.2 (neg_nonpos.2 k.cast_nonneg))
      (ha z hz).meromorphicOrderAt_nonneg⟩

/-- A function with poles that the generators of the group do not change is in the ring of the
chart. -/
theorem IsChart.exists_eq_of_generators {g : ℕ} {j : RelatorGroup g →* SL(2, ℝ)} {E : Type}
    [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} (hv : IsChart j D v)
    (u : TwistedModuli.polarFunctions D)
    (hu : ∀ x (z z' : {z // z ∉ D}), j (.of x) • z.1 = z' → u.1 z' = u.1 z) :
    ∃ a, ∀ z, v z a = u.1 z := by
  obtain ⟨k, hk⟩ := u.2
  refine (hv.existsUnique k u.1 hk fun γ => ?_).exists
  induction (PresentedGroup.closure_range_of {FreeGroup.mk (surfaceWord g)}).ge
    (Subgroup.mem_top γ) using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    exact hu x
  | one => exact fun z z' h => congrArg u.1 (Subtype.ext (h.symm.trans (by simp)))
  | mul a b _ _ ha hb =>
    intro z z' h
    rw [ha ⟨j b • z.1, fun h' => z.2 ((hv.smul_mem_iff b _).1 h')⟩ z'
      (by rw [← h, map_mul, mul_smul]), hb z _ rfl]
  | inv a _ ha => exact fun z z' h => (ha z' z (by rw [← h, map_inv, smul_inv_smul])).symm

end UnitaryBundles

namespace TwistedModuli

variable {g n : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {j : RelatorGroup g →* SL(2, ℝ)} {ρ₀ ρ ρ' : centralHolonomyVariety g _ ζ} {D : Set ℍ}
  {f f' : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ}

/-- The restriction of a homomorphism. -/
theorem IsFlatHom.restrict {D' : Set ℍ} (hf : IsFlatHom j ρ₀ ρ f) (hD : D ⊆ D') :
    IsFlatHom j ρ₀ ρ fun z : {z // z ∉ D'} => f ⟨z, fun h => z.2 (hD h)⟩ :=
  ⟨fun a b => (hf.exists_hasPoles a b).imp fun _ h => h.restrict hD,
    fun x _ _ hz => hf.apply_smul x _ _ hz⟩

/-- A homomorphism is a matrix over the ring of functions with poles. -/
theorem IsFlatHom.exists_matrix (h : IsFlatHom j ρ₀ ρ f) :
    ∃ F : Matrix (Fin n) (Fin n) (polarFunctions D), f = fun z => valueAt z F :=
  ⟨of fun a b => ⟨fun z => f z a b, h.exists_hasPoles a b⟩, rfl⟩

/-- The composition of two homomorphisms. -/
theorem IsFlatHom.mul (h : IsFlatHom j ρ ρ' f) (h' : IsFlatHom j ρ₀ ρ f') :
    IsFlatHom j ρ₀ ρ' fun z => f z * f' z := by
  obtain ⟨F, rfl⟩ := h.exists_matrix
  obtain ⟨F', rfl⟩ := h'.exists_matrix
  refine ⟨fun a b => ?_, fun x z z' hz => ?_⟩
  · simp only [← map_mul]
    exact ((F * F') a b).2
  · rw [mul_assoc, h'.apply_smul x z z' hz, ← mul_assoc, h.apply_smul x z z' hz, mul_assoc]

variable {E : Type} [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}

/-- The determinant of a homomorphism is a function on the chart. -/
theorem IsFlatHom.exists_det_eq (h : IsFlatHom j ρ₀ ρ f) (hv : IsChart j D v) :
    ∃ a, ∀ z, v z a = (f z).det := by
  obtain ⟨F, rfl⟩ := h.exists_matrix
  simp only [det_valueAt]
  refine hv.exists_eq_of_generators F.det fun x z z' hz => ?_
  have h1 := congrArg det (h.apply_smul x z z' hz)
  rwa [det_mul, det_mul, (mem_specialUnitaryGroup_iff.1 (ρ.1 _).2).2,
    (mem_specialUnitaryGroup_iff.1 (ρ₀.1 _).2).2, one_mul, mul_one, det_valueAt, det_valueAt] at h1

/-- The inverse of a homomorphism with determinant one. -/
theorem IsFlatHom.inv (h : IsFlatHom j ρ₀ ρ f) (hf : ∀ z, (f z).det = 1) :
    IsFlatHom j ρ ρ₀ fun z => (f z)⁻¹ := by
  have hu (z) : IsUnit (f z).det := hf z ▸ isUnit_one
  refine ⟨fun a b => ?_, fun x z z' hz => ?_⟩
  · obtain ⟨F, rfl⟩ := h.exists_matrix
    have hF (z) : (valueAt z F)⁻¹ = valueAt z F.adjugate := by
      rw [inv_def, hf, Ring.inverse_one, one_smul, valueAt_adjugate]
    simp only [hF]
    exact (F.adjugate a b).2
  · have h1 := congrArg ((f z')⁻¹ * · * (f z)⁻¹) (h.apply_smul x z z' hz)
    rw [nonsing_inv_mul_cancel_left _ _ (hu z'), mul_assoc (f z')⁻¹,
      mul_nonsing_inv_cancel_right _ _ (hu z)] at h1
    exact h1.symm

/-- Combinations of homomorphisms with functions on the chart as coefficients. -/
theorem IsFlatHom.sum {κ : Type*} [Fintype κ] {f : κ → {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ l, IsFlatHom j ρ₀ ρ (f l)) (hv : IsChart j D v) (a : κ → E) :
    IsFlatHom j ρ₀ ρ fun z => ∑ l, v z (a l) • f l z := by
  refine ⟨fun b c => ?_, fun x z z' hz => ?_⟩
  · have h1 := (polarFunctions D).sum_mem fun l (_ : l ∈ Finset.univ) => (polarFunctions D).mul_mem
      (hv.exists_hasPoles (a l)) ((h l).exists_hasPoles b c)
    refine (congrArg (∃ k, HasPoles k ·) (funext fun z => ?_)).mp h1
    rw [Finset.sum_apply, Matrix.sum_apply]
    rfl
  · simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      (h _).apply_smul x z z' hz, hv.apply_smul _ z z' hz]

/-- Conjugation by a matrix does not change if the matrix is multiplied by a number. -/
theorem conj_eq_of_eq_smul {a b : GL (Fin n) ℂ} {r : ℂ} (h : a.1 = r • b.1)
    (Y : Matrix (Fin n) (Fin n) ℂ) : a.1 * Y * a⁻¹.1 = b.1 * Y * b⁻¹.1 := by
  have h1 : r • a⁻¹.1 = b⁻¹.1 := Units.eq_inv_of_mul_eq_one_left (by
    rw [mul_smul_comm, ← smul_mul_assoc, ← h, Units.mul_inv])
  rw [h, ← h1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]

variable {e : {z // z ∉ D} → GL (Fin n) ℂ}

/-- The restriction of a frame. -/
theorem IsScalarFrame.restrict {D' : Set ℍ} (he : IsScalarFrame j ρ₀ e) (hD : D ⊆ D') :
    IsScalarFrame j ρ₀ fun z : {z // z ∉ D'} => e ⟨z, fun h => z.2 (hD h)⟩ :=
  ⟨fun a b c d => (he.exists_hasPoles a b c d).imp fun _ h => h.restrict hD,
    fun x _ _ hz => he.apply_smul x _ _ hz⟩

/-- Conjugation by a frame changes by the representation. -/
theorem IsScalarFrame.conj_mul (he : IsScalarFrame j ρ₀ e) {x} {z z' : {z // z ∉ D}}
    (hz : j (.of x) • z.1 = z') (Y : Matrix (Fin n) (Fin n) ℂ) :
    (e z').1 * Y * (e z')⁻¹.1 * (ρ₀.1 (some x)).1 =
      (ρ₀.1 (some x)).1 * ((e z).1 * Y * (e z)⁻¹.1) := by
  obtain ⟨R, hR⟩ : ∃ R : GL (Fin n) ℂ, R.1 = (ρ₀.1 (some x)).1 :=
    ⟨(specialUnitaryGroup (Fin n) ℂ).subtype.toHomUnits (ρ₀.1 (some x)), rfl⟩
  obtain ⟨r, hr⟩ := he.apply_smul x z z' hz
  rw [← hR] at hr ⊢
  rw [conj_eq_of_eq_smul (b := R * e z) hr]
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

/-- The endomorphisms with a matrix over the ring of the chart. -/
theorem IsScalarFrame.isFlatHom (he : IsScalarFrame j ρ₀ e) (hv : IsChart j D v)
    (X : Matrix (Fin n) (Fin n) E) :
    IsFlatHom j ρ₀ ρ₀ fun z => (e z).1 * X.map (v z) * (e z)⁻¹.1 := by
  refine ⟨fun a d => ?_, fun x z z' hz => ?_⟩
  · have h1 := (polarFunctions D).sum_mem fun c (_ : c ∈ Finset.univ) =>
      (polarFunctions D).sum_mem fun b (_ : b ∈ Finset.univ) => (polarFunctions D).mul_mem
        (hv.exists_hasPoles (X b c)) (he.exists_hasPoles a b c d)
    refine (congrArg (∃ k, HasPoles k ·) (funext fun z => ?_)).mp h1
    simp only [Finset.sum_apply, Pi.mul_apply, mul_apply, Finset.sum_mul, map_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · rw [hv.apply_smul _ z z' hz]
    exact he.conj_mul hz _

/-- **The endomorphisms** of a bundle over a chart, in a frame. -/
theorem IsScalarFrame.exists_eq_conj (he : IsScalarFrame j ρ₀ e) (hv : IsChart j D v)
    (h : IsFlatHom j ρ₀ ρ₀ f) :
    ∃ X : Matrix (Fin n) (Fin n) E, ∀ z, f z = (e z).1 * X.map (v z) * (e z)⁻¹.1 := by
  have h1 (a d : Fin n) : (fun z => ((e z)⁻¹.1 * f z * (e z).1) a d) ∈ polarFunctions D := by
    have h1 := (polarFunctions D).sum_mem fun c (_ : c ∈ Finset.univ) =>
      (polarFunctions D).sum_mem fun b (_ : b ∈ Finset.univ) => (polarFunctions D).mul_mem
        (h.exists_hasPoles b c) (he.exists_hasPoles c d a b)
    refine (congrArg (· ∈ polarFunctions D) (funext fun z => ?_)).mp h1
    simp only [Finset.sum_apply, Pi.mul_apply, mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  choose X hX using fun a d => hv.exists_eq_of_generators ⟨_, h1 a d⟩ fun x z z' hz => by
    have h2 := he.conj_mul hz ((e z)⁻¹.1 * f z * (e z).1)
    have h3 : (e z).1 * ((e z)⁻¹.1 * f z * (e z).1) * (e z)⁻¹.1 = f z := by
      simp only [mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one]
    rw [h3, ← h.apply_smul x z z' hz] at h2
    have h4 := ((specialUnitaryGroup (Fin n) ℂ).subtype.toHomUnits
      (ρ₀.1 (some x))).isUnit.mul_right_cancel h2
    dsimp only
    rw [← h4]
    simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]
  refine ⟨of X, fun z => ?_⟩
  have h2 : (of X).map (v z) = (e z)⁻¹.1 * f z * (e z).1 := Matrix.ext fun a d => hX a d z
  rw [h2]
  simp only [mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one]

end TwistedModuli
