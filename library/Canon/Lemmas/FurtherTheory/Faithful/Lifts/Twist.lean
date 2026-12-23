/-
The twists by characters with values in the centre preserve the form of Atiyah and Bott.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist

/-!
# The twists are symplectomorphisms

A curve of representations and its twist by a character have the same velocity, so the twists of the
moduli space preserve the form of Atiyah and Bott.

## Main results

* `FurtherTheory.Faithful.IsAtiyahBottForm.apply_mfderiv_twistModuli`
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (χ : Fin g × Fin 2 → ZMod n)

/-- The trivial character gives the trivial twist. -/
theorem twistModuli_zero (m : irreducibleModuli g n d) : twistModuli 0 m = m := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  have h : (specialUnitaryCentre n 0).1 = 1 := Subtype.ext (by
    show Complex.exp _ • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
    simp)
  refine Subtype.ext (eq_twistModuli (m := ρ.toModuli) 0 ⟨ρ.1, ρ.1, rfl, rfl, fun x => ?_⟩).symm
  rw [Pi.zero_apply, h, one_mul]

/-- The action of a character on the irreducible locus is a bijection. -/
def twistEquiv [NeZero n] : irreducibleModuli g n d ≃ irreducibleModuli g n d where
  toFun := twistModuli χ
  invFun := twistModuli (-χ)
  left_inv m := by rw [twistModuli_add, neg_add_cancel, twistModuli_zero]
  right_inv m := by rw [twistModuli_add, add_neg_cancel, twistModuli_zero]

/-- The value of `χ ⊗ ρ` at a word is a fixed multiple of that of `ρ`. -/
theorem exists_holonomy_twistRep_eq_smul (w : FreeGroup (Fin g × Fin 2)) :
    ∃ e : ℂ, e * star e = 1 ∧
      ∀ ρ : IrreducibleRep g n d, (twistRep χ ρ).holonomy w = e • ρ.holonomy w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp, fun ρ => by simp [IrreducibleRep.holonomy]⟩
  | of x => exact exists_holonomy_twistRep χ x
  | inv_of x h =>
    obtain ⟨e, he, h⟩ := h
    have hi : ∀ ρ : IrreducibleRep g n d, ρ.holonomy (FreeGroup.of x)⁻¹ =
        star (ρ.holonomy (FreeGroup.of x)) := fun ρ => by
      simp only [IrreducibleRep.holonomy, map_inv]
      rfl
    exact ⟨star e, by rwa [star_star, mul_comm], fun ρ => by rw [hi, hi, h, star_smul]⟩
  | mul v w hv hw =>
    obtain ⟨e, he, hv⟩ := hv
    obtain ⟨e', he', hw⟩ := hw
    exact ⟨e * e', by rw [star_mul', mul_mul_mul_comm, he, he', one_mul], fun ρ => by
      rw [IrreducibleRep.holonomy_mul, IrreducibleRep.holonomy_mul, hv, hw, smul_mul_smul_comm]⟩

/-- A curve of representations and its twist have the same velocity. -/
theorem velocity_twistRep_eq (γ : ℝ → IrreducibleRep g n d) :
    velocity (fun t => twistRep χ (γ t)) = velocity γ := funext fun w => by
  obtain ⟨e, he, h⟩ := exists_holonomy_twistRep_eq_smul (d := d) χ w
  have h1 : (Matrix.of fun i j => deriv (fun t => (e • (γ t).holonomy w) i j) 0) =
      e • Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0 :=
    Matrix.ext fun i j => deriv_const_mul_field e
  simp only [velocity, h]
  rw [h1, star_smul, smul_mul_smul_comm, he, one_smul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The twists preserve the form of Atiyah and Bott.** -/
theorem IsAtiyahBottForm.apply_mfderiv_twistModuli {C : ℝ} {Ω : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ}
    (hΩ : IsAtiyahBottForm C Ω) (hA : IsModuliAtlas g n d) (hg : 0 < g)
    (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Ω (twistModuli χ m)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m v)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) m w) = Ω m v w := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  have hχ := (hA.contMDiff_twistModuli χ hg ρ.toModuli).mdifferentiableAt (by simp)
  have hd : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 := fun γ hγ =>
    (hA.contMDiffAt_toModuli hg (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨c', rfl⟩ := hL.surjective w
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  obtain ⟨γ', hγ', h0, hv'⟩ := exists_curve _ c'
  have e := hL.mfderiv_eq γ hγ rfl
  have e' := hL.mfderiv_eq γ' hγ' h0
  rw [show hγ.velocityCocycle rfl = c from Subtype.ext hv] at e
  rw [show hγ'.velocityCocycle h0 = c' from Subtype.ext hv'] at e'
  have h := hΩ _ _ (isSmoothRepCurve_twistRep χ hγ) (isSmoothRepCurve_twistRep χ hγ')
    (congrArg (twistRep χ) h0.symm)
  refine (congrArg (fun p => Ω p _ _) (toModuli_twistRep χ (γ 0)).symm).trans
    ((form_apply_eq (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (F := mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (twistModuli χ) (γ 0).toModuli)
      (mfderiv_twistModuli χ rfl hχ (hd γ hγ)) (mfderiv_twistModuli χ h0 hχ (hd γ' hγ')) e
        e').trans (h.trans (Eq.trans ?_ (hΩ.apply_tangentMap hL c c').symm)))
  simp only [atiyahBottPairing, IsSmoothRepCurve.velocityCocycle, velocity_twistRep_eq, hv, hv']

end FurtherTheory.Faithful
