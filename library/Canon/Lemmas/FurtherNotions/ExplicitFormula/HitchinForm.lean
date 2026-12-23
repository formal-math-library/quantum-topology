/-
The symplectic form and the level in Hitchin's formula.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global
import Canon.Lemmas.FurtherNotions.TangentCurves
import Canon.QuantumRep.SUn.Representation

/-!
# The symplectic form and the level in Hitchin's formula

The symplectic form in Hitchin's formula is a multiple of the form of Atiyah and Bott, and so of the
curvature form of the prequantum line bundle.  The level of a power of the line bundle is the factor
between its curvature and this form.

## Main results

* `FurtherNotions.ExplicitFormula.hitchinForm_eq`: the form is a multiple of the curvature form.
* `FurtherNotions.ExplicitFormula.hasLevel_iff`: the level of the `k`-th power is `kn / gcd(n, d)`.
-/

open FurtherTheory.Faithful FlatConnection Supplements QuantumRep.SUn
open scoped Real

noncomputable section

namespace FurtherNotions.ExplicitFormula

set_option maxHeartbeats 1000000

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The chosen right inverse of a surjective linear map is a right inverse. -/
private theorem apply_rightInverse {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (f : V →ₗ[ℝ] W) (hf : LinearMap.range f = ⊤) (Z : W) :
    f ((f.exists_rightInverse_of_surjective hf).choose Z) = Z :=
  LinearMap.congr_fun (f.exists_rightInverse_of_surjective hf).choose_spec Z

/-- The values of the continuous bilinear map of a bilinear form that is pulled back. -/
private theorem toContinuousBilinearMap_compl {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V)
    (X Y : EuclideanSpace ℝ (Fin k)) :
    (B.compl₁₂ t t : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin k))).toContinuousBilinearMap X Y =
      B (t X) (t Y) :=
  rfl

/-- The form of Atiyah and Bott on the tangent vectors of two cocycles is their pairing. -/
private theorem moduliForm_ofCocycle [hg : Fact (2 ≤ g)] (ρ : IrreducibleRep g n d)
    (u v : ρ.tangentCocycles) {X Y : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : (ModuliTangent.ofCocycle ρ).1 u = X) (hY : (ModuliTangent.ofCocycle ρ).1 v = Y) :
    (moduliForm hg.out n d).1 ρ.toModuli X Y = atiyahBottPairing u v := by
  obtain ⟨γ, hγ, h, rfl⟩ := exists_velocityCocycle_eq ρ u
  obtain ⟨γ', hγ', h', rfl⟩ := exists_velocityCocycle_eq ρ v
  have hT := (ModuliTangent.ofCocycle ρ).2.mfderiv_eq
  subst hX
  subst hY
  subst h
  exact (congrArg₂ (fun A B => (moduliForm hg.out n d).1 (γ 0).toModuli A B)
    (hT γ hγ rfl).symm (hT γ' hγ' h').symm).trans
    ((moduliForm hg.out n d).2.2 γ γ' hγ hγ' h'.symm)

/-- The form of Atiyah and Bott is the form on the moduli space. -/
private theorem atiyahBottForm_eq [hg : Fact (2 ≤ g)] (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    atiyahBottForm n d m X Y = (moduliForm hg.out n d).1 m X Y := by
  have hρ := (isOpenQuotientMap_toModuli.surjective m).choose_spec
  unfold atiyahBottForm
  generalize (isOpenQuotientMap_toModuli.surjective m).choose = ρ at hρ ⊢
  subst hρ
  have hL : ∀ Z, (ModuliTangent.ofCocycle ρ).1 (ModuliTangent.toCocycle ρ Z) = Z := fun Z =>
    apply_rightInverse (ModuliTangent.ofCocycle ρ).1
      (LinearMap.range_eq_top.2 (ModuliTangent.ofCocycle ρ).2.surjective) Z
  have hp : ∀ u v : ρ.tangentCocycles, pairingForm ρ u v = atiyahBottPairing u v :=
    fun _ _ => rfl
  have h := moduliForm_ofCocycle ρ (ModuliTangent.toCocycle ρ X) (ModuliTangent.toCocycle ρ Y)
    (hL X) (hL Y)
  exact (toContinuousBilinearMap_compl (pairingForm ρ) (ModuliTangent.toCocycle ρ) X Y).trans
    ((hp (ModuliTangent.toCocycle ρ X) (ModuliTangent.toCocycle ρ Y)).trans h.symm)

/-- The symplectic form in Hitchin's formula is a multiple of the curvature form. -/
theorem hitchinForm_eq (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.hitchinForm m X Y = -((ampleMultiple n d : ℝ)⁻¹ * (2 * π * Q.form m X Y)) := by
  have ha : (ampleMultiple n d : ℝ) ≠ 0 := by linarith [ampleMultiple_pos Q]
  have hg : Fact (2 ≤ g) := ⟨Q.two_le_genus⟩
  have h0 : atiyahBottForm n d m X Y = (moduliForm Q.two_le_genus n d).1 m X Y :=
    atiyahBottForm_eq m X Y
  have h1 : Q.hitchinForm m X Y = atiyahBottForm n d m X Y * (-4 * π) := rfl
  have h2 : Q.form m X Y = 2 * ampleMultiple n d * (moduliForm Q.two_le_genus n d).1 m X Y :=
    Q.symplecticForm_apply m X Y
  rw [h1, h0, h2]
  field_simp
  ring

/-- **The level** of the `k`-th power of the line bundle is `kn / gcd(n, d)`. -/
theorem hasLevel_iff (hn : 2 ≤ n) (m : irreducibleModuli g n d) {k : ℕ+} {κ : ℕ} :
    Q.HasLevel k κ ↔ κ = k * ampleMultiple n d := by
  have ha : (ampleMultiple n d : ℝ) ≠ 0 := by linarith [ampleMultiple_pos Q]
  have h1 : Q.HasLevel k κ ↔
      ∀ m X Y, (κ - k * ampleMultiple n d : ℝ) * (2 * π * Q.form m X Y) = 0 := by
    refine forall₃_congr fun m X Y => ?_
    have h2 : Q.curvatureForm m X Y = 2 * π * Q.form m X Y := rfl
    rw [h2, hitchinForm_eq, ← sub_eq_zero]
    field_simp
    constructor <;> intro h <;> linarith
  rw [h1]
  refine ⟨fun h => by_contra fun hκ => ?_, fun h m X Y => by simp [h]⟩
  have h2 : (κ - k * ampleMultiple n d : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hκ)
  have h3 : 0 < moduliDim g n :=
    Nat.mul_pos two_pos (Nat.mul_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hn))
      (Nat.sub_pos_of_lt Q.two_le_genus))
  have h4 := eq_zero_of_curvatureMap Q m (EuclideanSpace.single ⟨0, h3⟩ 1) fun w =>
    (mul_eq_zero.1 (h m _ w)).resolve_left h2
  simp at h4

end FurtherNotions.ExplicitFormula

end
