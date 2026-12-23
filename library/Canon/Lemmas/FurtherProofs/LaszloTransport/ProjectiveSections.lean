/-
The flat sections of the projectivised Verlinde bundle as the projective space of a fibre.
-/
import Canon.QuantumRep.SUn.MappingClassRep
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Flat sections and the fibres of the Verlinde bundle

Where a flat section of the projectivised Verlinde bundle passes through every non-zero vector, and
the values at one point of Teichmüller space are those at another up to scalars and a linear
isomorphism, the flat sections are the projective space of each fibre.

## Main results

* `LaszloTransport.exists_equiv_flatProjectiveSection`.
-/

open FlatConnection QuantumRep.SUn
open scoped LinearAlgebra.Projectivization MatrixGroups

noncomputable section

namespace LaszloTransport

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}

/-- A multiple of a covariantly constant section is one. -/
theorem isCovariantConstant_smul {hu : Q.IsHitchinOperator k u}
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) {a : ℂ} (ha : a ≠ 0) :
    Q.IsCovariantConstant k u hu (a • S) := by
  refine ⟨fun h hh => ⟨Submodule.smul_mem _ a (hS.1 h hh).1, smul_ne_zero ha (hS.1 h hh).2⟩,
    fun h h' hh hh' e => ?_, fun c hc t => ?_⟩
  · obtain ⟨b, hb⟩ := hS.2.1 h h' hh hh' e
    exact ⟨b, by rw [Pi.smul_apply, Pi.smul_apply, hb, smul_comm]⟩
  · obtain ⟨b, hb⟩ := hS.2.2 c hc t
    refine ⟨b, fun p => ((hb p).const_mul a).congr_deriv ?_⟩
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    ring

/-- **The flat sections are the projective space of a fibre**, and at every point of Teichmüller
space their values are given by a linear isomorphism. -/
theorem exists_equiv_flatProjectiveSection (hu : Q.IsProjectiveHitchinConnection k u)
    (hflat : Q.HasFlatSections k u hu.toIsHitchinOperator)
    {h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} (hh₀ : IsTeichmullerPoint h₀)
    (hpar : ∀ h hh, ∃ P : Q.verlindeFibre k h₀ hh₀ ≃ₗ[ℂ] Q.verlindeFibre k h hh,
      ∀ S (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S),
        ∃ a : ℂ, S h = a • (P ⟨S h₀, (hS.1 h₀ hh₀).1⟩).1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (L₀ : V ≃ₗ[ℂ] Q.verlindeFibre k h₀ hh₀) :
    ∃ e : ℙ ℂ V ≃ Q.FlatProjectiveSection k u hu,
      (∀ h hh, ∃ L : V ≃ₗ[ℂ] Q.verlindeFibre k h hh,
        ∀ (v : V) (hv : v ≠ 0) (w : Q.verlindeFibre k h hh),
          Q.IsValueAt k u hu h (e (Projectivization.mk ℂ v hv)) w ↔
            ∃ c : ℂ, c ≠ 0 ∧ w = c • L v) ∧
      ∀ (v : V) (hv : v ≠ 0) (S) (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S),
        (∃ a : ℂ, S h₀ = a • (L₀ v).1) →
          e (Projectivization.mk ℂ v hv) = Quotient.mk _ ⟨S, hS⟩ := by
  have hne : ∀ {v : V}, v ≠ 0 → (L₀ v).1 ≠ 0 := fun hv =>
    mt (fun h0 => L₀.map_eq_zero_iff.1 (ZeroMemClass.coe_eq_zero.1 h0)) hv
  choose! F hF hF0 using fun v : {v : V // v ≠ 0} => hflat h₀ hh₀ (L₀ v.1) (L₀ v.1).2 (hne v.2)
  -- sections that agree at the base point up to a number agree everywhere
  have key : ∀ {S S'} (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S)
      (hS' : Q.IsCovariantConstant k u hu.toIsHitchinOperator S') {a : ℂ}, S' h₀ = a • S h₀ →
      (Quotient.mk _ ⟨S, hS⟩ : Q.FlatProjectiveSection k u hu) = Quotient.mk _ ⟨S', hS'⟩ := by
    intro S S' hS hS' a ha
    refine Quotient.sound fun h hh => ?_
    obtain ⟨P, hP⟩ := hpar h hh
    obtain ⟨b, hb⟩ := hP S hS
    obtain ⟨b', hb'⟩ := hP S' hS'
    have hb0 : b ≠ 0 := fun h0 => (hS.1 h hh).2 (by rw [hb, h0, zero_smul])
    refine ⟨b' * a * b⁻¹, ?_⟩
    have h1 : (⟨S' h₀, (hS'.1 h₀ hh₀).1⟩ : Q.verlindeFibre k h₀ hh₀) =
        a • ⟨S h₀, (hS.1 h₀ hh₀).1⟩ := Subtype.ext ha
    change S' h = _ • S h
    rw [hb', h1, map_smul, hb, smul_smul, mul_assoc, mul_assoc, inv_mul_cancel₀ hb0, mul_one,
      Submodule.coe_smul, smul_smul]
  let f : {v : V // v ≠ 0} → Q.FlatProjectiveSection k u hu := fun v => Quotient.mk _ ⟨F v, hF v⟩
  let e₀ : ℙ ℂ V → Q.FlatProjectiveSection k u hu := Projectivization.lift f fun a b t hab =>
    (key (hF b) (hF a) (a := t) (by rw [hF0, hF0, hab, map_smul, Submodule.coe_smul])).symm
  have he₀ : ∀ (v : V) (hv : v ≠ 0) (S) (hS : Q.IsCovariantConstant k u hu.toIsHitchinOperator S),
      (∃ a : ℂ, S h₀ = a • (L₀ v).1) →
        e₀ (Projectivization.mk ℂ v hv) = Quotient.mk _ ⟨S, hS⟩ := fun v hv S hS ⟨a, ha⟩ =>
    key (hF ⟨v, hv⟩) hS (a := a) (by rw [ha, hF0])
  have hbij : Function.Bijective e₀ := by
    refine ⟨fun x y hxy => ?_, fun T => ?_⟩
    · induction x using Projectivization.ind with | h v hv => ?_
      induction y using Projectivization.ind with | h w hw => ?_
      obtain ⟨a, ha⟩ := Quotient.exact hxy h₀ hh₀
      change F ⟨w, hw⟩ h₀ = a • F ⟨v, hv⟩ h₀ at ha
      rw [hF0, hF0, ← Submodule.coe_smul, ← map_smul] at ha
      exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ hw hv).2
        ⟨a, (L₀.injective (Subtype.ext ha)).symm⟩).symm
    · induction T using Quotient.inductionOn with | h T => ?_
      refine ⟨Projectivization.mk ℂ (L₀.symm ⟨T.1 h₀, (T.2.1 h₀ hh₀).1⟩) fun h0 =>
        (T.2.1 h₀ hh₀).2 (congrArg Subtype.val (L₀.symm.map_eq_zero_iff.1 h0)),
        he₀ _ _ _ T.2 ⟨1, by rw [LinearEquiv.apply_symm_apply, one_smul]⟩⟩
  refine ⟨Equiv.ofBijective e₀ hbij, fun h hh => ?_, he₀⟩
  obtain ⟨P, hP⟩ := hpar h hh
  refine ⟨L₀ ≪≫ₗ P, fun v hv w => ?_⟩
  obtain ⟨b, hb⟩ := hP _ (hF ⟨v, hv⟩)
  have hb' : F ⟨v, hv⟩ h = b • (P (L₀ v)).1 :=
    hb.trans (congrArg (fun s => b • (P s).1) (Subtype.ext (hF0 ⟨v, hv⟩)))
  have hb0 : b ≠ 0 := fun h0 => ((hF ⟨v, hv⟩).1 h hh).2 (by rw [hb', h0, zero_smul])
  constructor
  · rintro ⟨T, hT, hTw⟩
    obtain ⟨a, ha⟩ := Quotient.exact hT.symm h hh
    change T.1 h = a • F ⟨v, hv⟩ h at ha
    have ha0 : a ≠ 0 := fun h0 => (T.2.1 h hh).2 (by rw [ha, h0, zero_smul])
    refine ⟨a * b, mul_ne_zero ha0 hb0, Subtype.ext ?_⟩
    rw [← hTw, ha, hb', smul_smul]
    rfl
  · rintro ⟨a, ha0, rfl⟩
    have hab : a * b⁻¹ ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0)
    refine ⟨⟨(a * b⁻¹) • F ⟨v, hv⟩, isCovariantConstant_smul (hF _) hab⟩,
      (key (hF ⟨v, hv⟩) _ (a := a * b⁻¹) rfl).symm, ?_⟩
    change (a * b⁻¹) • F ⟨v, hv⟩ h = _
    rw [hb', smul_smul, inv_mul_cancel_right₀ hb0]
    rfl

end LaszloTransport

end
