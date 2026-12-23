/-
Holomorphic one-forms with values in flat real line bundles, as twisted forms at representations
onto the quaternion group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Characteristic
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Independence
import Canon.Lemmas.FurtherNotions.HitchinOperator.QuaternionGroup

/-!
# One-forms with signs

The adjoint representation of a representation of the surface group of genus two onto the quaternion
group is the sum of three characters with the values `±1`.  For each of them there is a holomorphic
one-form with values in the flat line bundle of the character, and its multiple with a quaternion
unit is a twisted form.

## Main result

* `FurtherNotions.HitchinOperator.exists_signForm`
-/

open FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn UpperHalfPlane
open scoped MatrixGroups Matrix.Norms.L2Operator

namespace FurtherNotions.HitchinOperator

/-- The holomorphic one-forms that the group multiplies with the signs `ε ≠ 1` are not all zero. -/
theorem exists_form_of_sign {ι : RelatorGroup 2 →* SL(2, ℝ)} (h : IsProperCocompact ι)
    {ε : RelatorGroup 2 →* ℤˣ} (hε : ε ≠ 1) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ upperHalfPlaneSet ∧
      (∀ γ, ∀ z ∈ upperHalfPlaneSet,
        φ (moebius (ι γ) z) = (ε γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * φ z) ∧
      ∃ z ∈ upperHalfPlaneSet, φ z ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ →* Circle, ∀ u, (s u : ℂ) = (u : ℤ) :=
    ⟨{  toFun := fun u => if u = 1 then 1 else -1
        map_one' := if_pos rfl
        map_mul' := fun u v => by
          rcases Int.units_eq_one_or u with rfl | rfl <;>
            rcases Int.units_eq_one_or v with rfl | rfl <;> simp }, fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩
  have hfin : Module.finrank ℂ (differentials ι) = 2 := finrank_differentials h
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := differentials ι) (by omega)
  obtain ⟨ω₀, hω₀⟩ := exists_ne (0 : differentials ι)
  obtain ⟨ω₁, hω⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by omega) hω₀
  have : Countable (RelatorGroup 2) := (PresentedGroup.mk_surjective _).countable
  obtain ⟨φ, ⟨hφ, hφs, -⟩, hne⟩ := exists_mem_phaseForms_ne_zero h (fun γ z hz hγ =>
    eq_one_of_moebius_eq_self h (fun _ => isOfFinOrder_relatorGroup le_rfl) hz hγ)
      (countable_setOf_not_isGeneral hω 1) (F := s.comp ε) fun h1 => hε (MonoidHom.ext fun γ => by
        have h2 := (hs (ε γ)).symm.trans (congrArg Subtype.val (DFunLike.congr_fun h1 γ))
        exact Units.ext (Int.cast_injective (h2.trans Int.cast_one.symm)))
  refine ⟨φ, hφ, fun γ z hz => ?_, hne⟩
  have h1 := hφs γ z hz
  have h2 := pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hz)
  rw [deriv_moebius_eq _ hz, ← div_eq_mul_inv, div_eq_iff h2] at h1
  rw [h1, MonoidHom.comp_apply, hs, mul_right_comm]

/-- **One-forms with signs are twisted forms** at a representation onto the quaternion group. -/
theorem exists_signForm {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (J : Fin 2 → Fin 2) (a : Fin 3) :
    ∃ (ε : RelatorGroup 2 →* ℤˣ) (φ : ℂ → ℂ) (ρ : IrreducibleRep 2 2 0),
      (∀ x, ε (PresentedGroup.of x) = if x.2 = J x.1 ∧ a ≠ x.1.castSucc then -1 else 1) ∧
      DifferentiableOn ℂ φ upperHalfPlaneSet ∧
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, φ (moebius (markingHom h γ) z) =
        (ε γ : ℤ) * automorphyFactor (markingHom h γ) z ^ 2 * φ z) ∧
      (∃ z ∈ upperHalfPlaneSet, φ z ≠ 0) ∧
      IsAdjointDifferential h ρ fun z => φ z • quaternionUnit a := by
  obtain ⟨ρ, h0, h1⟩ := exists_quaternionRep J
  obtain ⟨c, hc⟩ : ∃ c : Fin 2 × Fin 2 → ℤˣ,
      ∀ x, c x = if x.2 = J x.1 ∧ a ≠ x.1.castSucc then -1 else 1 := ⟨_, fun x => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : RelatorGroup 2 →* ℤˣ, ∀ x, ε (PresentedGroup.of x) = c x :=
    ⟨PresentedGroup.toGroup (f := c) (by
      rintro r rfl
      exact lift_surfaceWord_comm mul_comm c), fun x => PresentedGroup.toGroup.of _⟩
  have hε1 : ε ≠ 1 := fun hn => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, a ≠ i.castSucc := by
      by_contra! hn
      exact absurd ((hn 0).symm.trans (hn 1)) (by decide)
    have h2 := hε (i, J i)
    rw [hn, hc, if_pos ⟨rfl, hi⟩] at h2
    exact absurd h2.symm (by decide : (-1 : ℤˣ) ≠ 1)
  obtain ⟨φ, hφ, hφε, hne⟩ := exists_form_of_sign (isProperCocompact_markingHom le_rfl hh) hε1
  refine ⟨ε, φ, ρ, fun x => (hε x).trans (hc x), hφ, hφε, hne, isAdjointDifferential_of_moebius
    (hφ.smul_const _) (fun z _ => by rw [Matrix.trace_smul, trace_quaternionUnit, smul_zero])
      fun x z hz => ?_⟩
  have h2 : ρ.holonomy (FreeGroup.of x) * quaternionUnit a * star (ρ.holonomy (FreeGroup.of x)) =
      ((c x : ℤ) : ℂ) • quaternionUnit a := by
    rw [hc]
    obtain ⟨i, j⟩ := x
    rcases eq_or_ne j (J i) with rfl | hj
    · rw [h0, conj_quaternionUnit, generatorSign]
      by_cases ha : a = i.castSucc <;> simp [ha]
    · rw [h1 _ hj, if_neg fun hn => hj hn.1]
      simp
  have h3 := hφε (PresentedGroup.of x) z hz
  rw [markingHom_of le_rfl hh, hε] at h3
  rw [deriv_moebius_eq _ hz, h3, Matrix.mul_smul, Matrix.smul_mul, h2, smul_smul, smul_smul,
    mul_comm (φ z), ← mul_assoc, mul_left_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), mul_one]

end FurtherNotions.HitchinOperator
