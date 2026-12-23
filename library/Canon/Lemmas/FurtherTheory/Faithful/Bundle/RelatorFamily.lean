/-
The family of loops and the idempotent matrices of the representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Idempotent
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LoopPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorSmooth
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Total

/-!
# The idempotents of the representations

The partial sums of the Fourier series of the loop of a representation with central holonomy give
Toeplitz idempotents.  The segments from the loop to the partial sum give a one-form.  Both are
carried to each other by the conjugations.

## Main definitions

* `FurtherTheory.Faithful.relatorFamily`: the segments from the loops to the partial sums.
* `FurtherTheory.Faithful.relatorIdem`: the idempotents.
* `FurtherTheory.Faithful.relatorForm`: the one-form.
* `FurtherTheory.Faithful.diagHom`: block matrices with equal blocks.
* `FurtherTheory.Faithful.conjAut`: the conjugation by a unitary element.

## Main results

* `FurtherTheory.Faithful.contDiffAt_relatorFamily`: the segments are smooth.
* `FurtherTheory.Faithful.exists_isUnit_relatorFamily`: they are invertible for partial sums of high
  degree.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

open Wiener

variable {g n : ℕ}

/-- The coefficients of the partial sum of degree `m` of the Fourier series of the loop. -/
def relatorPoly (d : ZMod n) (m : ℕ) (x : Fin g × Fin 2 → Fin n → Fin n → ℂ) :
    ℤ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  trunc m fun t => relatorLoop d (x, t)

/-- The segments from the loops to the partial sums of their Fourier series. -/
def relatorFamily (d : ZMod n) (m : ℕ) (z : ((Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ) × ℝ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  (1 - z.1.2) • relatorLoop d (z.1.1, z.2) +
    z.1.2 • laurent m (fun t => relatorLoop d (z.1.1, t)) z.2

/-- The Toeplitz idempotent of the partial sum. -/
def relatorIdem (d : ZMod n) (m : ℕ) (x : Fin g × Fin 2 → Fin n → Fin n → ℂ) :
    Matrix ((Fin n × Fin 2) × Fin (2 * m)) ((Fin n × Fin 2) × Fin (2 * m)) ℂ :=
  Matrix.of fun i j => toeplitz (2 * m) (relatorPoly d m x) i.2 j.2 i.1 j.1

/-- The matrices as block matrices with equal blocks. -/
def diagHom (μ ν : Type*) [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] :
    Matrix μ μ ℂ →⋆ₐ[ℂ] Matrix (μ × ν) (μ × ν) ℂ where
  toFun x := x ⊗ₖ 1
  map_one' := one_kronecker_one
  map_mul' x y := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := zero_kronecker _
  map_add' x y := add_kronecker _ _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one]
  map_star' x := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- The one-form. -/
def relatorForm (d : ZMod n) (m : ℕ) (x v : Fin g × Fin 2 → Fin n → Fin n → ℂ) : ℝ :=
  -(4 * π)⁻¹ * loopPrimitive (reTrace (Fin n × Fin 2)) pathRep (relatorFamily d m) x v

section Conj

variable (𝕜 : Type*) {𝔸 : Type*} [NormedRing 𝔸] [StarRing 𝔸] [NormedField 𝕜] [NormedAlgebra 𝕜 𝔸]

/-- The conjugation by a unitary element as an isomorphism of topological algebras. -/
def conjAut (u : unitary 𝔸) : 𝔸 ≃A[𝕜] 𝔸 where
  __ := (Unitary.conjStarAlgAut 𝕜 𝔸 u).toAlgEquiv
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

theorem conjAut_apply (u : unitary 𝔸) (x : 𝔸) : conjAut 𝕜 u x = u * x * star (u : 𝔸) := rfl

end Conj

/-- The block matrix of a unitary matrix. -/
def blockUnitary (k : specialUnitaryGroup (Fin n) ℂ) :
    unitary (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :=
  ⟨k.1 ⊗ₖ 1, kronecker_mem_unitary (mem_specialUnitaryGroup_iff.1 k.2).1 (one_mem _)⟩

variable (k : specialUnitaryGroup (Fin n) ℂ)

theorem blockEmbed_conj (p : Matrix (Fin 2) (Fin 2) ℂ) (x : Matrix (Fin n) (Fin n) ℂ) :
    blockEmbed p (k.1 * x * star k.1) = conjAut ℂ (blockUnitary k) (blockEmbed p x) := by
  have h : k.1 * star k.1 = 1 := Unitary.mul_star_self_of_mem (mem_specialUnitaryGroup_iff.1 k.2).1
  rw [conjAut_apply, blockUnitary, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, blockEmbed, blockEmbed, mul_add, add_mul]
  simp only [← mul_kronecker_mul, one_mul, mul_one]
  rw [star_eq_conjTranspose] at h
  rw [h]

/-- The path of homomorphisms of a conjugate. -/
theorem pathRep_conjEntries (x : Fin g × Fin 2 → Fin n → Fin n → ℂ) (t : ℝ)
    (w : FreeGroup (Fin g × Fin 2)) :
    pathRep (conjEntries k.1 x, t) w = conjAut ℂ (blockUnitary k) (pathRep (x, t) w) := by
  have h : (fun y => blockEmbed (lineProj (angle y t)) (Matrix.of (conjEntries k.1 x y))) =
      fun y => conjAut ℂ (blockUnitary k) (blockEmbed (lineProj (angle y t)) (Matrix.of (x y))) :=
    funext fun y => blockEmbed_conj k _ _
  exact (congrArg (fun a => liftUnits a w) h).trans
    (liftUnits_map (conjAut ℂ (blockUnitary k)).toAlgEquiv.toRingEquiv.toMulEquiv _ w)

/-- The loop of a conjugate. -/
theorem relatorLoop_conjEntries (d : ZMod n) (x : Fin g × Fin 2 → Fin n → Fin n → ℂ) (t : ℝ) :
    relatorLoop d (conjEntries k.1 x, t) = conjAut ℂ (blockUnitary k) (relatorLoop d (x, t)) := by
  have h : k.1 * star k.1 = 1 := Unitary.mul_star_self_of_mem (mem_specialUnitaryGroup_iff.1 k.2).1
  have h1 := blockEmbed_conj k (lineProj 0) (phase d t • 1)
  rw [mul_smul_comm, mul_one, smul_mul_assoc, h] at h1
  rw [relatorLoop, relatorLoop, pathRep_conjEntries, map_mul, ← h1]

/-- The coefficients of the partial sums of a conjugate. -/
theorem relatorPoly_conjEntries (d : ZMod n) (m : ℕ) (x : Fin g × Fin 2 → Fin n → Fin n → ℂ)
    (s : ℤ) : relatorPoly d m (conjEntries k.1 x) s =
      conjAut ℂ (blockUnitary k) (relatorPoly d m x s) := by
  simp only [relatorPoly, trunc, relatorLoop_conjEntries]
  split_ifs
  · exact coef_map_equiv (conjAut ℂ (blockUnitary k)).toContinuousLinearEquiv _ _
  · exact (map_zero _).symm

/-- The segments of a conjugate. -/
theorem relatorFamily_conjEntries (d : ZMod n) (m : ℕ) (x : Fin g × Fin 2 → Fin n → Fin n → ℂ)
    (s t : ℝ) : relatorFamily d m ((conjEntries k.1 x, s), t) =
      conjAut ℝ (blockUnitary k) (relatorFamily d m ((x, s), t)) := by
  have h1 := relatorLoop_conjEntries k d x t
  have h2 : laurent m (fun t => relatorLoop d (conjEntries k.1 x, t)) t =
      conjAut ℂ (blockUnitary k) (laurent m (fun t => relatorLoop d (x, t)) t) := by
    have h := poly_map (M := 2 * m) (q := relatorPoly d m x) (conjAut ℂ (blockUnitary k)) t
    rw [← funext fun s => relatorPoly_conjEntries k d m x s] at h
    rw [laurent, laurent, map_smul]
    exact congrArg (char (-m) t • ·) h
  rw [relatorFamily, relatorFamily, map_add, map_smul, map_smul]
  exact congrArg₂ (fun a b => (1 - s) • a + s • b) h1 h2

section Smooth

variable {d : ZMod n} (m : ℕ) (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))

/-- The coefficients of the partial sums are smooth. -/
theorem contDiffAt_relatorPoly (k : ℤ) :
    ContDiffAt ℝ ∞ (fun x => relatorPoly d m x k) (entries ρ) := by
  by_cases hk : 0 ≤ k ∧ k ≤ 2 * m
  · simp only [relatorPoly, trunc, if_pos hk]
    exact contDiffAt_integral (f := fun z : (Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ =>
      char (-(k - m)) z.2 • relatorLoop d z) fun t _ =>
        ((contDiff_char _).contDiffAt.comp (entries ρ, t) contDiffAt_snd).smul
          (contDiffAt_relatorLoop ρ t)
  · simp only [relatorPoly, trunc, if_neg hk]
    exact contDiffAt_const

/-- The segments from the loops to the partial sums are smooth. -/
theorem contDiffAt_relatorFamily (s t : ℝ) :
    ContDiffAt ℝ ∞ (relatorFamily d m) ((entries ρ, s), t) := by
  let f (z : ((Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ) × ℝ) :
    (Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ := (z.1.1, z.2)
  have h1 : ContDiffAt ℝ ∞ (fun z : ((Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ) × ℝ => z.1.2)
    ((entries ρ, s), t) := by fun_prop
  have h2 : ContDiffAt ℝ ∞ f ((entries ρ, s), t) := by fun_prop
  have h3 := (contDiffAt_relatorLoop ρ t).comp (f := f) ((entries ρ, s), t) h2
  have h4 := (contDiffAt_poly (M := 2 * m) (contDiffAt_relatorPoly m ρ) t).comp (f := f)
    ((entries ρ, s), t) h2
  exact ((contDiffAt_const.sub h1).smul h3).add
    (h1.smul (((contDiff_char _).contDiffAt.comp _ contDiffAt_snd).smul h4))

/-- The segments consist of loops. -/
theorem relatorFamily_one (s : ℝ) :
    relatorFamily d m ((entries ρ, s), 1) = relatorFamily d m ((entries ρ, s), 0) := by
  have h : ∀ k : ℤ, char k 1 = char k 0 := fun k => by simpa using char_add_one k 0
  simp only [relatorFamily, laurent, poly, h, relatorLoop_eq_one ρ (t := 1) (by norm_num),
    relatorLoop_eq_one ρ (t := 0) (by norm_num)]

end Smooth

/-- The segments from the loops to the partial sums of high degree are invertible. -/
theorem exists_isUnit_relatorFamily (g : ℕ) {n : ℕ} (d : ZMod n) : ∃ m : ℕ, 0 < m ∧
    ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (relatorFamily d m ((entries ρ, s), t)) := by
  have hd : ∀ (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (t : ℝ),
      (t < 1 / 5 ∨ 4 / 5 < t) → fderiv ℝ (relatorLoop d) (entries ρ, t) (0, 1) = 0 := by
    intro ρ t ht
    rw [← deriv_snd ((contDiffAt_relatorLoop ρ t).differentiableAt (by simp))]
    have h : (fun t => relatorLoop d (entries ρ, t)) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [(isOpen_Iio.union isOpen_Ioi).mem_nhds ht] with t ht
      exact relatorLoop_eq_one ρ (ht.imp le_of_lt le_of_lt)
    rw [h.deriv_eq, deriv_const]
  obtain ⟨m, hm, h⟩ := exists_truncation (R := Set.range (entries (g := g) (d := d)))
    (isCompact_range continuous_entries) (u := relatorLoop d)
    (by rintro _ ⟨ρ, rfl⟩ t; exact ⟨contDiffAt_relatorLoop ρ t, isUnit_relatorLoop _⟩)
    (by
      rintro _ ⟨ρ, rfl⟩
      rw [relatorLoop_eq_one ρ (t := 1) (by norm_num),
        relatorLoop_eq_one ρ (t := 0) (by norm_num)])
    (by
      rintro _ ⟨ρ, rfl⟩
      rw [hd ρ 1 (by norm_num), hd ρ 0 (by norm_num)])
  exact ⟨m, hm, fun ρ => h _ ⟨ρ, rfl⟩⟩

end FurtherTheory.Faithful
