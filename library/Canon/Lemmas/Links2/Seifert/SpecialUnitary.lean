/-
Conjugacy classes and irreducible representations in SU(2).
-/
import Canon.Lemmas.Gauge.SeifertRigid.Representation
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionSimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Conjugacy classes and irreducible representations in `SU(2)`

## Main results

* `Published2.Seifert.exists_conj_eq_diagonal_iff`: the conjugacy class of an element of `SU(2)` is
  given by the trace.
* `Published2.Seifert.forall_eigenvector_eq_zero_iff`: a representation in `SU(2)` is irreducible
  exactly if its image is not abelian.
-/

open Matrix Gauge
open scoped Quaternion

namespace Published2.Seifert

/-- The matrix of an element of `SU(2)` is a sign exactly if its quaternion is. -/
theorem coe_eq_neg_one_pow_iff (g : specialUnitaryGroup (Fin 2) ℂ) (m : ℕ) :
    g.1 = (-1) ^ m ↔ specialUnitaryToQuaternion g = (((-1) ^ m : ℝ) : ℍ[ℝ]) := by
  have h : Quaternion.toMatrix (specialUnitaryToQuaternion g) = g :=
    congrArg Subtype.val (sphereMulEquivSpecialUnitaryGroup.apply_symm_apply g)
  have h' : Quaternion.toMatrix (((-1) ^ m : ℝ) : ℍ[ℝ]) = (-1) ^ m := by simp
  exact ⟨fun hg => Quaternion.toMatrix_injective (by rw [h, hg, h']),
    fun hg => by rw [← h, hg, h']⟩

/-- An element of `SU(2)` is conjugate to the diagonal matrix with the entries `exp (± θi)` exactly
if the real part of its quaternion, half of its trace, is `cos θ`. -/
theorem exists_conj_eq_diagonal_iff (a : specialUnitaryGroup (Fin 2) ℂ) (θ : ℝ) :
    (∃ g : specialUnitaryGroup (Fin 2) ℂ, (g * a * g⁻¹).1 =
        diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))]) ↔
      (specialUnitaryToQuaternion a).re = Real.cos θ := by
  have hd : diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] ∈
      specialUnitaryGroup (Fin 2) ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [star_apply, ← Complex.exp_conj, ← Complex.exp_add]
    · simp [det_diagonal, ← Complex.exp_add]
  have ht : (specialUnitaryToQuaternion ⟨_, hd⟩).re = Real.cos θ := by
    have h := trace_eq_two_mul_re ⟨_, hd⟩
    rw [trace_fin_two] at h
    have h2 : ((2 * Real.cos θ : ℝ) : ℂ) =
        ((2 * (specialUnitaryToQuaternion ⟨_, hd⟩).re : ℝ) : ℂ) := by
      rw [← h]
      simp [Complex.cos, neg_mul]
      ring
    linarith [Complex.ofReal_inj.1 h2]
  constructor
  · rintro ⟨g, hg⟩
    rw [← ht, ← re_specialUnitaryToQuaternion_conj g a]
    exact congrArg (fun b => (specialUnitaryToQuaternion b).re) (Subtype.ext hg)
  · intro h
    let e := sphereMulEquivSpecialUnitaryGroup
    obtain ⟨g, hg⟩ := Quaternion.exists_conj_eq (p := e.symm a) (q := e.symm ⟨_, hd⟩)
      (h.trans ht.symm)
    exact ⟨e g, congrArg Subtype.val (e.symm.injective (by rw [← hg]; simp) :
      e g * a * (e g)⁻¹ = ⟨_, hd⟩)⟩

/-- The entries of an element of `SU(2)`. -/
theorem specialUnitary_apply_one (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 1 1 = star (A.1 0 0) ∧ A.1 1 0 = -star (A.1 0 1) := by
  have h := mem_specialUnitaryGroup_iff.1 A.2
  have h1 : A.1.adjugate = star A.1 := by
    have h3 := congrArg (· * A.1.adjugate) (mem_unitaryGroup_iff'.1 h.1)
    simpa [mul_assoc, mul_adjugate, h.2] using h3.symm
  have h0 := congrFun (congrFun h1 0) 0
  have h2 := congrFun (congrFun h1 0) 1
  simp only [adjugate_fin_two, star_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one] at h0 h2
  exact ⟨h0, star_injective (h2.symm.trans (by simp))⟩

/-- The matrix with the columns `v` and `(-star (v 1), star (v 0))`. -/
private def frame (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0, -star (v 1); v 1, star (v 0)]

private theorem det_frame_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : (frame v).det ≠ 0 := by
  intro h
  have h1 : ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, ← h,
      frame, det_fin_two_of]
    simp only [RCLike.star_def]
    ring
  have h2 := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).1
    (Complex.ofReal_eq_zero.1 h1)
  refine hv (funext fun i => ?_)
  fin_cases i
  · exact Complex.normSq_eq_zero.1 h2.1
  · exact Complex.normSq_eq_zero.1 h2.2

private theorem mul_frame (A : specialUnitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    A.1 * frame v = frame (A.1.mulVec v) := by
  obtain ⟨h1, h2⟩ := specialUnitary_apply_one A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, mul_apply, mulVec, dotProduct, h1, h2]; ring

private theorem frame_smul (a : ℂ) (v : Fin 2 → ℂ) :
    frame (a • v) = frame v * diagonal ![a, star a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, mul_comm]

/-- A homomorphism to `SU(2)` is irreducible, without common eigenvector, exactly if its image is
not abelian. -/
theorem forall_eigenvector_eq_zero_iff {G : Type*} [Group G]
    (α : G →* specialUnitaryGroup (Fin 2) ℂ) :
    (∀ v : Fin 2 → ℂ, (∀ g, ∃ a : ℂ, (α g).1.mulVec v = a • v) → v = 0) ↔
      ∃ g g', ¬Commute (α g) (α g') := by
  constructor
  · intro h
    by_contra! hc
    by_cases hs : ∀ g, ∃ a : ℂ, (α g).1 = a • 1
    · have h1 := congrFun (h ![1, 0] fun g => by
        obtain ⟨a, ha⟩ := hs g
        exact ⟨a, by rw [ha, smul_mulVec, one_mulVec]⟩) 0
      simp at h1
    · push Not at hs
      obtain ⟨g, hg⟩ := hs
      obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (toLin' (α g).1)
      obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
      have hav : (α g).1.mulVec v = a • v := hv.apply_eq_smul
      refine hv.2 (h v fun g' => ?_)
      have hw : (α g).1.mulVec ((α g').1.mulVec v) = a • (α g').1.mulVec v := by
        have h1 : (α g).1 * (α g').1 = (α g').1 * (α g).1 := congrArg Subtype.val (hc g g')
        rw [mulVec_mulVec, h1, ← mulVec_mulVec, hav, mulVec_smul]
      set w := (α g').1.mulVec v
      let m : Matrix (Fin 2) (Fin 2) ℂ := of fun i => ![v i, w i]
      by_cases hm : m.det = 0
      · have hm' : v 0 * w 1 = w 0 * v 1 := sub_eq_zero.1 ((det_fin_two m).symm.trans hm)
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := fun h1 => hv.2 (funext fun i => by fin_cases i <;> assumption)
          refine ⟨w 1 / v 1, funext fun i => ?_⟩
          fin_cases i
          · have : w 0 = 0 := by simpa [h0, h1] using hm'.symm
            simp [this, h0]
          · simp [h1]
        · refine ⟨w 0 / v 0, funext fun i => ?_⟩
          fin_cases i
          · simp [h0]
          · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
            field_simp
            linear_combination hm'
      · refine absurd ?_ (hg a)
        have h1 : (α g).1 * m = a • m := by
          have h2 (i) := congrFun hav i
          have h3 (i) := congrFun hw i
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply] at h2 h3
          ext i j
          fin_cases j
          · simpa [m, mul_apply] using h2 i
          · simpa [m, mul_apply] using h3 i
        have hu : IsUnit m := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hm)
        exact hu.mul_right_cancel (h1.trans (by rw [smul_mul_assoc, one_mul]))
  · rintro ⟨g, g', hc⟩ v hv
    by_contra h0
    obtain ⟨a, ha⟩ := hv g
    obtain ⟨b, hb⟩ := hv g'
    have hA : (α g).1 * frame v = frame v * diagonal ![a, star a] := by
      rw [mul_frame, ha, frame_smul]
    have hB : (α g').1 * frame v = frame v * diagonal ![b, star b] := by
      rw [mul_frame, hb, frame_smul]
    have hu : IsUnit (frame v) :=
      (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_frame_ne_zero h0))
    refine hc (Subtype.ext (hu.mul_right_cancel ?_))
    calc
      (α g).1 * (α g').1 * frame v = frame v * (diagonal ![a, star a] * diagonal ![b, star b]) := by
        rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
      _ = frame v * (diagonal ![b, star b] * diagonal ![a, star a]) := by
        simp only [diagonal_mul_diagonal, mul_comm]
      _ = (α g').1 * (α g).1 * frame v := by
        rw [mul_assoc (α g').1, hA, ← mul_assoc (α g').1, hB, mul_assoc]

end Published2.Seifert
