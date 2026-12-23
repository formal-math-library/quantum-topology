import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.BlockTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.TwistValue

/-!
# Twists on the standard circles

The twist on the `i`-th circle of the standard system sends `b i` to `b i a i` and fixes the other
generators.  It fixes the surface word, acts as the transvection of sign `-1` along the class of
`a i`, has crossed vector minus that class, and twists on neighbouring circles are conjugate.

## Main definitions

* `FloerTheory.AbsoluteGrading.circleTwist i`: the twist.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isClassTwist_circleTwist`: its data.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isConj_circleTwist`: neighbours are
  conjugate. -/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB autOfImages
  mem_wordStabilizer)

open scoped commutatorElement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- The images `b i ↦ b i (a i)^e`. -/
def circleTwistImages (i : Fin g) (e : ℤ) (x : Fin g ⊕ Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  if x = .inr i then genB i * genA i ^ e else FreeGroup.of x

/-- The automorphism `b i ↦ b i a i`. -/
def circleTwistAut (i : Fin g) : Aut g :=
  autOfImages (circleTwistImages i 1) (circleTwistImages i (-1))
    (fun x => by by_cases hx : x = .inr i <;> simp [circleTwistImages, hx])
    (fun x => by by_cases hx : x = .inr i <;> simp [circleTwistImages, hx])

/-- The twist fixes the surface word. -/
theorem circleTwistAut_mem (i : Fin g) : circleTwistAut i ∈ wordStabilizer g := by
  refine mem_wordStabilizer ?_
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  by_cases hj : j = i <;>
    simp [circleTwistAut, circleTwistImages, hj, commutatorElement_def, mul_assoc]

/-- **The twist on the `i`-th standard circle.** -/
def circleTwist (i : Fin g) : wordStabilizer g := ⟨circleTwistAut i, circleTwistAut_mem i⟩

/-- The value on a generator. -/
@[simp] theorem circleTwist_of (i : Fin g) (x : Fin g ⊕ Fin g) :
    (circleTwist i : Aut g) (FreeGroup.of x) = circleTwistImages i 1 x := by
  simp [circleTwist, circleTwistAut]

/-- The inverse on a generator. -/
@[simp] theorem circleTwist_inv_of (i : Fin g) (x : Fin g ⊕ Fin g) :
    (circleTwist i : Aut g)⁻¹ (FreeGroup.of x) = circleTwistImages i (-1) x := by
  simp [circleTwist, circleTwistAut, Surface.Johnson.autOfImages, MulAut.inv_def]

/-- The twist is a twist of sign `-1` along `[a i]` with crossed vector `-[a i]`. -/
theorem isClassTwist_circleTwist (i : Fin g) :
    IsClassTwist (circleTwist i) (-1) (-1) (Pi.single (.inl i) 1) := by
  refine ⟨fun x => ?_, ?_⟩
  · suffices hl : Matrix.toLin' (classMatrix (circleTwist i : Aut g)) = LinearMap.id +
        ((-1 : ℤ) • omega.flip (Pi.single (.inl i) 1)).smulRight (Pi.single (.inl i) 1) from
      LinearMap.congr_fun hl x
    refine (Pi.basisFun ℤ _).ext fun b => ?_
    simp only [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, omega_single_inl]
    ext p
    by_cases hb : b = .inr i
    · subst hb
      simp [classMatrix, circleTwistImages, genA, genB]
    · simp [classMatrix, circleTwistImages, hb]
  · refine eq_of_omega_eq fun b => ?_
    rw [crossed, omega_dualVec, circleTwist_inv_of]
    by_cases hb : b = .inr i
    · subst hb
      simp [circleTwistImages, genA, genB, formFun, quadraticLift_mul, quadraticLift_inv]
    · rcases b with j | j
      · simp [circleTwistImages, omega_single_inl]
      · have hji : j ≠ i := fun e => hb (by rw [e])
        simp [circleTwistImages, omega_single_inr, hji]

/-- **Twists on neighbouring circles are conjugate.** -/
theorem isConj_circleTwist {m : ℕ} (hm : m + 1 < g) :
    ∃ γ : wordStabilizer g,
      γ * circleTwist ⟨m + 1, hm⟩ * γ⁻¹ = circleTwist ⟨m, by omega⟩ := by
  obtain ⟨β, h0, h1, h2⟩ := exists_neighbourExchange (g := g) (m := m) (by omega)
  refine ⟨β, mul_inv_eq_of_eq_mul (Subtype.ext ?_)⟩
  change (β : Aut g) * (circleTwist ⟨m + 1, hm⟩ : Aut g) =
    (circleTwist (g := g) ⟨m, by omega⟩ : Aut g) * (β : Aut g)
  refine MulEquiv.ext fun x => DFunLike.congr_fun (FreeGroup.ext_hom
    ((β : Aut g) * (circleTwist ⟨m + 1, hm⟩ : Aut g)).toMonoidHom
    ((circleTwist (g := g) ⟨m, by omega⟩ : Aut g) * (β : Aut g)).toMonoidHom fun a => ?_) x
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, circleTwist_of]
  have hW : (circleTwist (g := g) ⟨m, by omega⟩ : Aut g) (handleWord g m) = handleWord g m := by
    simp [handleWord, show m < g by omega, commutatorElement_def, circleTwistImages, mul_assoc]
  rcases (by omega : handle a = m ∨ handle a = m + 1 ∨ (handle a ≠ m ∧ handle a ≠ m + 1))
    with ha | ha | ⟨ha, ha'⟩
  · rw [h1 a ha, map_mul, map_mul, map_inv, hW, circleTwist_of]
    rcases a with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [handle, Sum.elim_inl, Sum.elim_inr] at ha <;>
      subst ha
    · simpa [circleTwistImages, atHandle] using h1 (.inl ⟨_, hj⟩) rfl
    · simpa [circleTwistImages, atHandle] using h1 (.inr ⟨_, hj⟩) rfl
  · rw [h2 a ha, circleTwist_of]
    rcases a with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [handle, Sum.elim_inl, Sum.elim_inr] at ha <;>
      subst ha
    · simpa [circleTwistImages, atHandle] using h2 (.inl ⟨m + 1, hm⟩) rfl
    · simp [circleTwistImages, atHandle, genA, genB, h2 (.inl ⟨m + 1, hm⟩) rfl,
        h2 (.inr ⟨m + 1, hm⟩) rfl]
  · rw [h0 a ha ha', circleTwist_of]
    have hne : ∀ k : Fin g, (k : ℕ) = m ∨ (k : ℕ) = m + 1 → a ≠ .inr k := by
      rintro k hk rfl
      simp [handle] at ha ha'
      omega
    simp [circleTwistImages, hne ⟨m, by omega⟩ (Or.inl rfl), hne ⟨m + 1, hm⟩ (Or.inr rfl),
      h0 a ha ha']

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
