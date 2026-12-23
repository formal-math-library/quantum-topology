/-
The modes of two-dimensional weight modules and the module `V_α`.
-/
import Canon.Lemmas.CGP.Sweep.Mode
import Canon.Lemmas.QuantumGroup.UnrolledUniversal

/-!
# Modes

At `r = 2` the proofs use pairs of weight vectors of a weight module, called modes.  Up to a scalar
that depends on `α` they are the images of the basis of the official module `V_α`.  This holds
exactly when `α` is not an odd integer; these are the `α` for which `V_α` is simple.

## Main results

* `Published2.Links.UnrolledSl2.isMode_iff`: modes are images of the basis of `V_α`.
* `Published2.Links.UnrolledSl2.forall_isMode_iff`: this fails when `α` is an odd integer.
-/

open QuantumGroup.UnrolledSl2 QuantumGroup.UnrolledSl2.WeightModuleB

namespace Published2.Links.UnrolledSl2

/-- A homomorphism of weight modules takes a mode to a mode. -/
theorem isMode_map {X Y : WeightModuleB 2} (f : X ⟶ Y) {vac eps : X.obj.V} {μ : ℂ}
    (h : IsMode X vac eps μ) : IsMode Y (f.hom.1 vac) (f.hom.1 eps) μ := by
  have hf (a) (x : X.obj.V) : Y.obj.ρ a (f.hom.1 x) = f.hom.1 (X.obj.ρ a x) :=
    (LinearMap.congr_fun (f.hom.2 a) x).symm
  constructor <;> simp only [hf, h.H_vac, h.H_eps, h.E_vac, h.E_eps, h.F_vac, h.F_eps, map_smul,
    map_zero]

/-- A homomorphism from `V_α` takes `v_0` to `vac` and `v_1` to `c` times `eps`, where `v_0`, `v_1`
is the basis of `V_α` at `r = 2` and `c = (q ^ α + q ^ (-α)) / 2`. -/
def IsImage (α : ℂ) (X : WeightModuleB 2) (vac eps : X.obj.V) : Prop :=
  ∃ f : typicalModule 2 α ⟶ X, f.hom.1 (Pi.single 0 1 : Fin 2 → ℂ) = vac ∧
    f.hom.1 (Pi.single 1 1 : Fin 2 → ℂ) = ((CGP.qPow 2 α + CGP.qPow 2 (-α)) / 2) • eps

/-- **Modes.**  If `α` is not an odd integer, two vectors of a weight module are a mode of weight
`α + 1` exactly when a homomorphism from `V_α` takes `v_0` to the first and `v_1` to `c` times the
second. -/
theorem isMode_iff {α : ℂ} (hα : ∀ n : ℤ, α ≠ 2 * n + 1) {X : WeightModuleB 2}
    {vac eps : X.obj.V} : IsMode X vac eps (α + 1) ↔ IsImage α X vac eps := by
  have hc := modeCoeff_ne_zero hα
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_hom_typicalModule α X h.E_vac (h.H_vac.trans (by push_cast; ring_nf))
    refine ⟨f, hf 0, (hf 1).trans ?_⟩
    rw [Fin.val_one, pow_one, h.F_vac, modeCoeff_eq_add_one]
    rfl
  · rintro ⟨f, rfl, h⟩
    have := isMode_map f (isMode_typicalModule α hc)
    rwa [map_smul, h, show (CGP.qPow 2 α + CGP.qPow 2 (-α)) / 2 = modeCoeff α from rfl, smul_smul,
      inv_mul_cancel₀ hc, one_smul] at this

/-- The condition on `α` is necessary: if `α` is an odd integer, a homomorphism from `V_α` can take
`v_0` to the first and `v_1` to `c` times the second of two vectors that are not a mode. -/
theorem forall_isMode_iff {α : ℂ} : (∀ (X : WeightModuleB 2) (vac eps : X.obj.V),
    IsMode X vac eps (α + 1) ↔ IsImage α X vac eps) ↔ ∀ n : ℤ, α ≠ 2 * n + 1 := by
  refine ⟨?_, fun hα _ _ _ => isMode_iff hα⟩
  rintro h n rfl
  have hc : modeCoeff (2 * n + 1) = 0 := by
    rw [← hwCoeff_two_one, ← hwCoeff_intCast_mul_one two_ne_zero (n + 1)]
    congr 1
    push_cast
    ring
  have h1 := ((h (typicalModule 2 (2 * n + 1)) 0 (Pi.single 0 1 : Fin 2 → ℂ)).2
    ⟨0, rfl, (zero_smul ℂ _).symm.trans (congrArg (· • _) hc.symm)⟩).H_eps
  have h2 := highestWeightRep_H_single (hwCoeff_cast_self 2 (2 * n + 1 + (2 : ℕ) - 1)) (0 : Fin 2)
  have h3 : 2 * (n : ℂ) + 1 + 2 - 1 = 2 * n + 1 + 1 - 2 := by
    simpa using congrFun (h2.symm.trans h1) 0
  exact two_ne_zero (by linear_combination h3 : (2 : ℂ) = 0)

end Published2.Links.UnrolledSl2
