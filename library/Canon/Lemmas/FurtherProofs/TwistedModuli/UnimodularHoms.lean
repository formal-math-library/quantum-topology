/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.GeneralPosition
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatHoms
import Canon.Lemmas.FurtherProofs.TwistedModuli.HomFrames
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits
import Canon.Lemmas.Unicity.Density

/-!
# Homomorphisms with determinant one between two flat bundles

Over an affine chart a bundle is determined by its rank and determinant, so between two bundles with
the same holonomy around a point there is a homomorphism with determinant one.

## Main results

* `TwistedModuli.IsScalarFrame.exists_isFlatHom_det_eq_one`
-/

noncomputable section

open Filter Topology Matrix UpperHalfPlane FlatConnection UnitaryBundles QuantumRep.SUn
open FurtherProofs.LaszloSection
open LowDimensionalTopology.TwistedHodge (RelatorGroup IsProperCocompact)
open scoped MatrixGroups

namespace TwistedModuli

variable {g n : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {j : RelatorGroup g →* SL(2, ℝ)} {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E]
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} {ρ₀ ρ : centralHolonomyVariety g _ ζ}
  {e : {z // z ∉ D} → GL (Fin n) ℂ} {κ : Type*} [Fintype κ]
  {f : κ → {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ}

/-- A homomorphism with given columns in a frame. -/
theorem IsScalarFrame.exists_mul_eq (he : IsScalarFrame j ρ₀ e) (hv : IsChart j D v)
    (hf : ∀ l, IsFlatHom j ρ₀ ρ (f l)) (y : Fin n → κ → Fin n → E) :
    ∃ F, IsFlatHom j ρ₀ ρ F ∧ ∀ z, F z * (e z).1 =
      of fun a b => ∑ l, ∑ c, v z (y b l c) * (f l z * (e z).1) a c := by
  refine ⟨_, IsFlatHom.sum (fun l => (hf l).mul (he.isFlatHom hv (of fun c b => y b l c))) hv
    fun _ => 1, fun z => ?_⟩
  ext a b
  simp only [map_one, one_smul, Finset.sum_mul, Matrix.sum_apply, of_apply, ← mul_assoc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, Units.inv_mul, mul_one, mul_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- Functions without a common zero generate the unit ideal. -/
theorem exists_sum_mul_eq_one [Algebra.FiniteType ℂ E] (hs : Function.Surjective v) (d : κ → E)
    (hd : ∀ z, ∃ i, v z (d i) ≠ 0) : ∃ q : κ → E, ∑ i, q i * d i = 1 := by
  have h1 : Ideal.span (Set.range d) = ⊤ := by
    by_contra h1
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h1
    obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
    obtain ⟨z, rfl⟩ := hs χ
    obtain ⟨i, hi⟩ := hd z
    exact hi (hχ.ge (hle (Ideal.subset_span ⟨i, rfl⟩)))
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)

/-- **General position**: over a chart a bundle of rank `n` has `n - 1` sections that are linearly
independent at every point. -/
theorem IsScalarFrame.exists_linearIndependent [NeZero n] (hj : IsProperCocompact j)
    (he : IsScalarFrame j ρ₀ e) (hv : IsChart j D v) (hf : ∀ l, IsFlatHom j ρ₀ ρ (f l))
    (hb : ∀ z, Submodule.span ℂ (Set.range fun l => f l z) = ⊤) :
    ∃ t : Fin (n - 1) → κ → Fin n → ℂ, ∀ z, LinearIndependent ℂ fun b a =>
      ∑ l, ∑ c, t b l c * (f l z * (e z).1) a c := by
  obtain ⟨S, hS, -, hD⟩ := hv.exists_finite
  have hF (l c) := (hf l).mul (he.isFlatHom hv (single c 0 1))
  choose k φ hφ hφa hφm using fun l c a d => (hF l c).exists_hasPoles a d
  choose k' ψ hψ hψa hψm using fun d => he.exists_hasPoles d 0 0 d
  beta_reduce at hφ hψ
  let U (d : Fin n) : Set ℂ :=
    {z | ∃ w : {z // z ∉ D}, (w : ℂ) = z ∧ (e w).1 d 0 * (e w)⁻¹.1 0 d ≠ 0}
  let i := Fintype.equivFin (κ × Fin n)
  have hU (d) : IsOpen (U d) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, rfl, hw⟩
    rw [hψ] at hw
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_notMem hj hS hD w),
      (hψa d w w.2).continuousAt.eventually_ne hw] with z hz hne
    rcases eq_or_ne z w with rfl | hzw
    · exact ⟨w, rfl, by rwa [hψ]⟩
    · obtain ⟨w', hw', rfl⟩ := hz hzw
      exact ⟨⟨w', hw'⟩, rfl, by rwa [hψ]⟩
  have hG (d a p) : DifferentiableOn ℂ (φ (i.symm p).1 (i.symm p).2 a d) (U d) := by
    rintro _ ⟨w, rfl, -⟩
    exact (hφa _ _ _ _ w w.2).differentiableAt.differentiableWithinAt
  have hmul (z : {z // z ∉ D}) (d : Fin n) (s : κ → Fin n → ℂ) (a : Fin n) :
      ∑ p, φ (i.symm p).1 (i.symm p).2 a d z * s (i.symm p).1 (i.symm p).2 =
        (e z)⁻¹.1 0 d * ∑ l, ∑ c, s l c * (f l z * (e z).1) a c := by
    rw [i.symm.sum_comp fun p => φ p.1 p.2 a d z * s p.1 p.2, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hφ, map_single _ _ _ (v z), map_one, single_eq_single_vecMulVec_single, ← mul_assoc,
      ← mul_assoc, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, mulVec_single_one,
      single_one_vecMul]
    simp only [col_apply, row_apply]
    ring
  have hs (d) (z) (hz : z ∈ U d) : Function.Surjective
      (of fun a p => φ (i.symm p).1 (i.symm p).2 a d z).mulVec := by
    obtain ⟨w, rfl, hw⟩ := hz
    intro y
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((hb w).ge
      (Submodule.mem_top (x := vecMulVec y (Pi.single d ((e w).1 d 0 * (e w)⁻¹.1 0 d)⁻¹))))
    refine ⟨fun p => (Pi.single 0 (s (i.symm p).1) : Fin n → ℂ) (i.symm p).2, funext fun a => ?_⟩
    have h1 : ∑ l, s l * (f l w * (e w).1) a 0 = ((∑ l, s l • f l w) * (e w).1) a 0 := by
      simp only [Finset.sum_mul, Matrix.sum_apply, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
    have h2 : ∑ l, ∑ c, (Pi.single 0 (s l) : Fin n → ℂ) c * (f l w * (e w).1) a c =
        ∑ l, s l * (f l w * (e w).1) a 0 :=
      Finset.sum_congr rfl fun l _ => by simp [Pi.single_apply]
    refine (hmul w d (fun l => Pi.single 0 (s l)) a).trans ?_
    rw [h2, h1, hs, vecMulVec_mul, vecMulVec_apply, single_vecMul]
    simp only [Pi.smul_apply, row_apply, smul_eq_mul]
    linear_combination y a * inv_mul_cancel₀ hw
  obtain ⟨t, ht⟩ := LaszloRoute.exists_linearIndependent_columns U hU _ hG hs
  refine ⟨fun b l c => t b (i (l, c)), fun z => ?_⟩
  have h1 := congrFun (congrFun (e z).inv_mul 0) 0
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((mul_apply.symm.trans h1).trans_ne (by simp))
  have h2 := ht d z ⟨z, rfl, by rwa [mul_comm]⟩
  refine LinearIndependent.of_comp ((e z)⁻¹.1 0 d • LinearMap.id) ?_
  convert h2 using 1
  ext b a
  have h3 := hmul z d (fun l c => t b (i (l, c))) a
  simp only [Prod.mk.eta, i.apply_symm_apply] at h3
  exact h3.symm

variable {m : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin (m + 1)) ℂ)}
  {ρ₀ : centralHolonomyVariety g _ ζ} {e : {z // z ∉ D} → GL (Fin (m + 1)) ℂ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **Homomorphisms with determinant one** over an affine chart. -/
theorem IsScalarFrame.exists_isFlatHom_det_eq_one [Algebra.FiniteType ℂ E] (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (he : IsScalarFrame (mirrorHom h) ρ₀ e)
    (hv : IsChart (mirrorHom h) D v) (hs : Function.Surjective v)
    (ρ : centralHolonomyVariety g _ ζ) :
    ∃ F : {z // z ∉ D} → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      IsFlatHom (mirrorHom h) ρ₀ ρ F ∧ ∀ z, (F z).det = 1 := by
  obtain ⟨S, -, ⟨s₀, hs₀⟩, hD⟩ := hv.exists_finite
  obtain ⟨f, hf, hb⟩ := exists_isFlatHom_span_eq_top hg hh
    ⟨s₀, (hD s₀).2 ⟨1, by simpa using hs₀⟩⟩ hv.smul_mem_iff ρ₀ ρ
  obtain ⟨t, ht⟩ := he.exists_linearIndependent (isProperCocompact_mirrorHom hg hh) hv hf hb
  let u (z) (b : Fin m) (a : Fin (m + 1)) : ℂ := ∑ l, ∑ c, t b l c * (f l z * (e z).1) a c
  let B (z) (x : Fin (m + 1) → ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (of (Fin.snoc (u z) x : Fin (m + 1) → Fin (m + 1) → ℂ))ᵀ
  choose F hF hFe using fun q : _ → E => he.exists_mul_eq hv hf
    (Fin.snoc (fun b l c => algebraMap ℂ E (t b l c)) fun l => Pi.single (Fin.last m) (q l))
  choose d hd using fun q => (hF q).exists_det_eq hv
  have hB (z x) : (B z x).det = (B z 0).cramer x (Fin.last m) := by
    rw [cramer_apply]
    congr 1
    ext a b
    refine Fin.lastCases ?_ (fun b => ?_) b
    · simp [B]
    · rw [updateCol_ne (Fin.castSucc_lt_last b).ne]
      simp [B]
  have hFB (q z) : F q z * (e z).1 = B z (∑ l, v z (q l) • (f l z * (e z).1).col (Fin.last m)) := by
    rw [hFe]
    ext a b
    refine Fin.lastCases ?_ (fun b => ?_) b
    · simp [B, Pi.single_apply, apply_ite (v z)]
    · simp [B, u]
  have hd' (q z) : v z (d q) * (e z).1.det = ∑ l, v z (q l) *
      (B z 0).cramer ((f l z * (e z).1).col (Fin.last m)) (Fin.last m) := by
    rw [hd, ← det_mul, hFB, hB, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have hu (z) : (e z).1.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (e z).isUnit).ne_zero
  obtain ⟨q, hq⟩ := exists_sum_mul_eq_one hs (fun l => d (Pi.single l 1)) fun z => by
    by_contra! h0
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank (ht z) (by simp)
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((hb z).ge
      (Submodule.mem_top (x := B z x * (e z)⁻¹.1)))
    have h1 : (B z x).det ≠ 0 := by
      rw [det_transpose]
      exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hx)).ne_zero
    have h2 : x = ∑ l, s l • (f l z * (e z).1).col (Fin.last m) := by
      have h2 : B z x = (∑ l, s l • f l z) * (e z).1 := by rw [hs, Units.inv_mul_cancel_right]
      ext a
      have h3 : B z x a (Fin.last m) = x a := by simp [B]
      rw [← h3, h2]
      simp [Finset.sum_mul, Matrix.sum_apply]
    refine h1 ?_
    rw [hB, h2, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h3 := hd' (Pi.single l 1) z
    rw [h0, zero_mul] at h3
    simp [Pi.single_apply] at h3
    simp [← h3]
  refine ⟨F q, hF q, fun z => ?_⟩
  refine mul_right_cancel₀ (hu z) ?_
  rw [← hd, hd', one_mul]
  have h4 := congrArg (v z · * (e z).1.det) hq
  simp only [map_sum, map_mul, map_one, one_mul, Finset.sum_mul, mul_assoc, hd'] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Pi.single_apply]

end TwistedModuli
