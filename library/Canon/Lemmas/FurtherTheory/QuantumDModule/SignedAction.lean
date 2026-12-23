/-
Signs twist Jordan's action of the elliptic braid group.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointTorusAction

/-!
# Signed actions

Any signs of the `X_i`, of the `Y_i` and of the `T_i` give a character of the elliptic braid group
(`FurtherTheory.SignedAction.exists_sign`).  Jordan's operators with these signs act too
(`FurtherTheory.SignedAction.exists_signedAction`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion EllipticBraid

namespace FurtherTheory.SignedAction

/-- Any three signs are the values of a character of the group. -/
theorem exists_sign (n : ℕ) (x y t : ℤˣ) : ∃ χ : TorusBraidGroup n →* ℤˣ,
    (∀ i, χ (TorusBraidGroup.X i) = x) ∧ (∀ i, χ (TorusBraidGroup.Y i) = y) ∧
      ∀ i, χ (TorusBraidGroup.T i) = t := by
  have h : ∀ r ∈ TorusBraidGroup.relators n,
      FreeGroup.lift (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) fun _ => t)) r = 1 := by
    have hc : ∀ a : ℤˣ, t * (a * t) = a := fun a => by
      rw [mul_comm a, ← mul_assoc, Int.units_mul_self, one_mul]
    rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩ |
      ⟨i, j, -, -, rfl | rfl⟩ | ⟨i, a, b, -, -, rfl | rfl⟩ | ⟨i, a, b, -, -, -, rfl⟩ | ⟨i, rfl⟩)
    all_goals rw [TorusBraidGroup.rel, map_mul, map_inv, mul_inv_eq_one]
    all_goals simp [hc, mul_comm]
  exact ⟨PresentedGroup.toGroup h, fun i => by simp, fun i => by simp, fun i => by simp⟩

variable {k U M : Type*} [Field k] [Ring U] [HopfAlgebra k U] [AddCommGroup M] [Module k M]
  {𝓡 : RibbonCompletion k U} [𝓡.LOperators] {V : Hopf.FDRep k U} (hV : 𝓡.category V)
  (α : 𝓡.DiffOp →ₐ[k] Module.End k M)

/-- Jordan's operators with signs act on the invariants. -/
theorem exists_signedAction (n : ℕ) (x y t : ℤˣ) :
    ∃ ρ : TorusBraidGroup (n + 1) →*
        (momentInvariants (α.comp (DiffOp.adjoint 𝓡)) (tensorPower V (n + 1)) ≃ₗ[k]
          momentInvariants (α.comp (DiffOp.adjoint 𝓡)) (tensorPower V (n + 1))),
      (∀ i z, (ρ (TorusBraidGroup.T i) z).1 =
        t • 𝓡.braidOperator M V hV (n + 1) (n - 1 - i) z.1) ∧
      (∀ z, (ρ (TorusBraidGroup.X 0) z).1 =
        x • lastFactorOperator α V n (DiffOp.matA 𝓡 V hV) z.1) ∧
      ∀ z, (ρ (TorusBraidGroup.Y 0) z).1 =
        y • lastFactorOperator α V n (DiffOp.matB 𝓡 V hV) z.1 := by
  obtain ⟨ρ, hρ⟩ := DiffOp.exists_torusAction hV α n
  obtain ⟨χ, hx, hy, ht⟩ := exists_sign (n + 1) x y t
  refine ⟨MonoidHom.mk' (fun g => DistribMulAction.toModuleAut k _ (χ g) * ρ g) fun g h => ?_,
    fun i z => ?_, fun z => ?_, fun z => ?_⟩
  · refine LinearEquiv.ext fun z => ?_
    simp [mul_smul, smul_comm (χ g)]
  · simp [ht, ← hρ.1]
  · simp [hx, ← hρ.2.1]
  · simp [hy, ← hρ.2.2]

variable {α}

/-- Two actions with opposite values at a vector other than `0` differ. -/
theorem ne_of_neg (h2 : (2 : k) ≠ 0) {Z : Hopf.FDRep k U} {G : Type*} [Group G]
    {ρ ρ' : G →* (momentInvariants (α.comp (DiffOp.adjoint 𝓡)) Z ≃ₗ[k]
      momentInvariants (α.comp (DiffOp.adjoint 𝓡)) Z)} {g : G} {L : Module.End k (Z.V ⊗[k] M)}
    {z : momentInvariants (α.comp (DiffOp.adjoint 𝓡)) Z} (hz : z.1 ≠ 0)
    (h : (ρ g z).1 = (1 : ℤˣ) • L z.1) (h' : (ρ' g z).1 = (-1 : ℤˣ) • L z.1) : ρ ≠ ρ' := by
  rintro rfl
  have e : (2 : k) • L z.1 = 0 := by
    rw [two_smul]
    simpa [add_eq_zero_iff_eq_neg] using h.symm.trans h'
  have e0 : L z.1 = 0 := (smul_eq_zero.1 e).resolve_left h2
  rw [e0, smul_zero] at h
  exact hz (congrArg Subtype.val ((ρ g).map_eq_zero_iff.1 (Subtype.ext h)))

end FurtherTheory.SignedAction
