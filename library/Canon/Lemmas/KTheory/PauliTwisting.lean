/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PauliAction
import Canon.Lemmas.KTheory.ProjectiveSections
import Canon.Lemmas.KTheory.TwistingClasses
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The unit section, and the twisting of the Pauli matrices

For a Hilbert space of finite dimension and a compact base, the twisting of a projective
representation has a unit section, whose class in the twisted equivariant `K`-group has trace
the dimension of the Hilbert space.

The Pauli matrices `X^a Z^b` form a projective unitary representation of the four-group
`{±1} × {±1}` on `ℂ²` which is not a representation up to scalars: the twisting that it gives
over a space with a fixed point does not come from a representation.
-/

noncomputable section

open Matrix

namespace KTheory

namespace ProjectiveRep

variable {G X H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (s : ProjectiveRep G H)
  (hs : Continuous fun q : G × Frame H => q.2.conj (s.1 q.1))

/-- If an element `g` of the group moves a frame `p` as the unitary operator `u` does, then
`u` is a conjugate of `s g` up to a scalar, by a unitary operator that depends on `p` alone. -/
theorem exists_star_mul_mul_eq_smul (p : s.Frames X) :
    ∃ w : unitary (H →L[ℂ] H), ∀ (g : G) (u : unitary (H →L[ℂ] H)),
      g • p = (s.twisting hs).act p u →
        ∃ z : ℂ, star (w : H →L[ℂ] H) * (s.1 g : H →L[ℂ] H) * w = z • (u : H →L[ℂ] H) := by
  obtain ⟨w, hw⟩ := p.2.exists_conj_eq_act
  refine ⟨w, fun g u h => ?_⟩
  have h3 : p.2.act (star w * s.1 g * w) = p.2.act u := by
    rw [← hw]
    exact congrArg Prod.snd h
  have h2 : (s.twisting hs).act p (star w * s.1 g * w) = (s.twisting hs).act p u :=
    Prod.ext rfl h3
  obtain ⟨z, hz⟩ := ((s.twisting hs).act_eq_act_iff p _ u).1 h2
  exact ⟨z, by simpa only [Submonoid.coe_mul, Unitary.coe_star] using hz⟩

/-- A projective representation of a commutative group in which the operators of two elements
anticommute is not a representation up to scalars, even after a change of basis: there is no
homomorphism `φ` to the unitary group with `w⁻¹ s(g) w` a multiple of `φ g` for all `g`. -/
theorem not_exists_monoidHom_of_anticommute {A : Type*} [CommGroup A]
    (r : ProjectiveRep A H) (a b : A)
    (hab : (r.1 a : H →L[ℂ] H) * r.1 b = -((r.1 b : H →L[ℂ] H) * r.1 a))
    (w : unitary (H →L[ℂ] H)) :
    ¬ ∃ φ : A →* unitary (H →L[ℂ] H), ∀ g, ∃ z : ℂ,
      star (w : H →L[ℂ] H) * (r.1 g : H →L[ℂ] H) * w = z • (φ g : H →L[ℂ] H) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨z₁, h₁⟩ := hφ a
  obtain ⟨z₂, h₂⟩ := hφ b
  have hw : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  have hcomm : (φ a : H →L[ℂ] H) * φ b = (φ b : H →L[ℂ] H) * φ a := by
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ S T : H →L[ℂ] H, star (w : H →L[ℂ] H) * (S * T) * w =
      star (w : H →L[ℂ] H) * S * w * (star (w : H →L[ℂ] H) * T * w) := fun S T => by
    calc star (w : H →L[ℂ] H) * (S * T) * w
        = star (w : H →L[ℂ] H) * S * 1 * T * w := by simp only [mul_one, mul_assoc]
      _ = _ := by
          rw [← hw]
          simp only [mul_assoc]
  have e₁ := key (r.1 a) (r.1 b)
  have e₂ := key (r.1 b) (r.1 a)
  have e₃ : star (w : H →L[ℂ] H) * ((r.1 a : H →L[ℂ] H) * r.1 b) * w =
      star (w : H →L[ℂ] H) * ((r.1 b : H →L[ℂ] H) * r.1 a) * w := by
    rw [e₁, e₂, h₁, h₂, smul_mul_smul_comm, smul_mul_smul_comm, hcomm, mul_comm z₁ z₂]
  rw [hab, mul_neg, neg_mul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at e₃
  have e₄ : ((star w * (r.1 b * r.1 a) * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 0 := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    simpa only [Submonoid.coe_mul, Unitary.coe_star] using (smul_eq_zero.1 e₃).resolve_left h2
  have e₅ := Unitary.star_mul_self_of_mem (star w * (r.1 b * r.1 a) * w).2
  rw [e₄, mul_zero] at e₅
  exact zero_ne_one e₅

section unit

variable [FiniteDimensional ℂ H] [CompactSpace X]

/-- The unit section of the twisting of a projective representation on a Hilbert space of
finite dimension, over a compact space. -/
def unitSection : (s.twisting hs (X := X)).sectionAlgebra :=
  ⟨fun p => p.2.1 1, function_mem_sectionAlgebra s hs (f₀ := fun _ => 1) continuous_const
    (fun _ => by
      have := FiniteDimensional.proper ℂ H
      exact isCompactOperator_of_locallyCompactSpace_dom _)
    (fun _ _ => ⟨Set.univ, isCompact_univ, fun x hx => absurd (Set.mem_univ x) hx⟩)⟩

/-- The value of the unit section at every frame is the identity operator. -/
theorem unitSection_apply (p : s.Frames X) : (s.unitSection hs (X := X)).1 p = 1 :=
  p.2.map_one

/-- The unit section is an idempotent. -/
theorem unitSection_mul_self : s.unitSection hs (X := X) * s.unitSection hs = s.unitSection hs :=
  Subtype.ext (funext fun p => by
    change (s.unitSection hs).1 p * (s.unitSection hs).1 p = (s.unitSection hs).1 p
    rw [unitSection_apply, mul_one])

/-- The unit section is invariant under the translations by the elements of the group. -/
theorem translate_unitSection (g : G) :
    (s.twisting hs).translate g (s.unitSection hs (X := X)) = s.unitSection hs :=
  Subtype.ext (funext fun p => by
    change (s.unitSection hs).1 (g⁻¹ • p) = (s.unitSection hs).1 p
    rw [unitSection_apply, unitSection_apply])

/-- The class of the unit section in the equivariant `K_0` of the sections with a unit
adjoined. -/
def unitClass : equivariantK0 (s.twisting hs (X := X)).action :=
  equivariantK0.of ((s.twisting hs).idempotentOfSection (s.unitSection hs)
    (s.unitSection_mul_self hs) (s.translate_unitSection hs))

/-- The class of the unit section lies in the twisted equivariant `K`-group. -/
theorem unitClass_mem_twistedK [IsTopologicalGroup G] [CompactSpace G] :
    s.unitClass hs (X := X) ∈ (s.twisting hs).twistedK :=
  (s.twisting hs).of_idempotentOfSection_mem_twistedK _ _ _

/-- The trace at a frame takes the class of the unit section to the dimension of the Hilbert
space. -/
theorem traceHom_unitClass (p : s.Frames X) :
    equivariantK0.traceHom ((s.twisting hs).traceAt p) ((s.twisting hs).traceAt_mul_comm p)
      (s.unitClass hs) = (Module.finrank ℂ H : ℂ) := by
  rw [unitClass, CompactOperatorBundle.traceHom_of_idempotentOfSection, unitSection_apply]
  exact LinearMap.trace_one ℂ H

/-- Over a space that is not empty and for a Hilbert space that is not zero, no multiple of
the class of the unit section is zero. -/
theorem nsmul_unitClass_ne_zero [Nonempty X] {k : ℕ} (hk : k ≠ 0) :
    k • s.unitClass hs (X := X) ≠ 0 := fun h => by
  have h2 := congrArg (equivariantK0.traceHom
    ((s.twisting hs).traceAt ((Classical.arbitrary X, Frame.one) : s.Frames X))
    ((s.twisting hs).traceAt_mul_comm ((Classical.arbitrary X, Frame.one) : s.Frames X))) h
  have h3 := s.traceHom_unitClass hs ((Classical.arbitrary X, Frame.one) : s.Frames X)
  rw [map_nsmul, map_zero] at h2
  rw [h3, nsmul_eq_mul] at h2
  have h4 : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hk) h4 h2

end unit

end ProjectiveRep

/-! ### The Pauli matrices -/

/-- The Pauli matrix `X` is self-adjoint. -/
theorem star_pauliX : star pauliX = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.star_apply]

/-- The Pauli matrix `Z` is self-adjoint. -/
theorem star_pauliZ : star pauliZ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.star_apply]

/-- For a self-adjoint matrix `A` the matrix `A^a` of a sign is self-adjoint. -/
theorem star_signPower {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : star A = A) (ε : ℤˣ) :
    star (signPower A ε) = signPower A ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signPower_one, star_one]
  · rw [signPower_neg_one, hA]

/-- The Pauli matrix `X^a Z^b` as a unitary operator of `ℂ²`. -/
def pauliUnitary (g : ℤˣ × ℤˣ) :
    unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (signPower pauliX g.1 * signPower pauliZ g.2), by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, star_mul,
      star_signPower star_pauliX, star_signPower star_pauliZ]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (signPower pauliX g.1),
        signPower_mul_self pauliX_mul_pauliX, Matrix.one_mul,
        signPower_mul_self pauliZ_mul_pauliZ, map_one]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (signPower pauliZ g.2),
        signPower_mul_self pauliZ_mul_pauliZ, Matrix.one_mul,
        signPower_mul_self pauliX_mul_pauliX, map_one]⟩

/-- The operator of `ℂ²` of the unitary Pauli matrix of `(ε₁, ε₂)` is that of the matrix
`X^a Z^b`. -/
theorem coe_pauliUnitary (g : ℤˣ × ℤˣ) :
    (pauliUnitary g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (signPower pauliX g.1 * signPower pauliZ g.2) :=
  rfl

/-- The projective unitary representation of the four-group `{±1} × {±1}` on `ℂ²` by the
Pauli matrices `X^a Z^b`. -/
def pauliProjectiveRep : ProjectiveRep (ℤˣ × ℤˣ) (EuclideanSpace ℂ (Fin 2)) :=
  ⟨pauliUnitary, ⟨1, by
    rw [coe_pauliUnitary, Prod.fst_one, Prod.snd_one, signPower_one, signPower_one,
      Matrix.one_mul, map_one, one_smul]⟩, fun g h => by
    obtain ⟨c, hc, hcomm⟩ := signPower_pauliZ_mul_signPower_pauliX g.2 h.1
    refine ⟨c, ?_, ?_⟩
    · have h2 : ‖c‖ * ‖c‖ = 1 := by rw [← norm_mul, hc, norm_one]
      nlinarith [norm_nonneg c]
    · rw [coe_pauliUnitary, coe_pauliUnitary, coe_pauliUnitary, ← map_mul, ← map_smul]
      congr 1
      rw [Prod.fst_mul, Prod.snd_mul, signPower_mul pauliX_mul_pauliX,
        signPower_mul pauliZ_mul_pauliZ]
      calc signPower pauliX g.1 * signPower pauliX h.1 *
            (signPower pauliZ g.2 * signPower pauliZ h.2)
          = (c * c) • (signPower pauliX g.1 * (signPower pauliX h.1 * signPower pauliZ g.2) *
            signPower pauliZ h.2) := by
            rw [hc, one_smul]
            simp only [Matrix.mul_assoc]
        _ = c • (signPower pauliX g.1 * (c • (signPower pauliX h.1 * signPower pauliZ g.2)) *
            signPower pauliZ h.2) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        _ = c • (signPower pauliX g.1 * signPower pauliZ g.2 *
            (signPower pauliX h.1 * signPower pauliZ h.2)) := by
            rw [← hcomm]
            simp only [Matrix.mul_assoc]⟩

/-- The Pauli matrices are not a representation up to scalars, even after a change of basis:
there is no homomorphism `φ` to the unitary group and unitary `w` with `w⁻¹ (X^a Z^b) w` a
multiple of `φ (a, b)`. -/
theorem not_exists_pauliProjectiveRep_eq_smul
    (w : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    ¬ ∃ φ : ℤˣ × ℤˣ →* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∀ g, ∃ z : ℂ, star (w : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) *
        (pauliProjectiveRep.1 g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * w =
          z • (φ g : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  refine ProjectiveRep.not_exists_monoidHom_of_anticommute pauliProjectiveRep (-1, 1) (1, -1) ?_ w
  change toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ * toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ =
    -(toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ * toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _)
  rw [← map_mul, ← map_mul, ← map_neg]
  congr 1
  simp only [signPower_one, signPower_neg_one, Matrix.one_mul, Matrix.mul_one,
    pauliZ_mul_pauliX, neg_neg]

/-- The twisting of the Pauli matrices over a space on which the four-group acts. -/
def pauliTwisting (X : Type*) [TopologicalSpace X] [MulAction (ℤˣ × ℤˣ) X]
    [ContinuousSMul (ℤˣ × ℤˣ) X] :
    CompactOperatorBundle (ℤˣ × ℤˣ) X (EuclideanSpace ℂ (Fin 2)) (pauliProjectiveRep.Frames X) :=
  pauliProjectiveRep.twisting pauliProjectiveRep.continuous_conj_of_discreteTopology

/-- The twisting of the Pauli matrices does not come from a representation: no frame is moved
by the group through a homomorphism to the unitary group. -/
theorem not_exists_smul_eq_pauliTwisting_act (X : Type*) [TopologicalSpace X]
    [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X] (p : pauliProjectiveRep.Frames X) :
    ¬ ∃ φ : ℤˣ × ℤˣ →* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∀ g, g • p = (pauliTwisting X).act p (φ g) := by
  obtain ⟨w, hw⟩ := pauliProjectiveRep.exists_star_mul_mul_eq_smul
    pauliProjectiveRep.continuous_conj_of_discreteTopology p
  rintro ⟨φ, hφ⟩
  exact not_exists_pauliProjectiveRep_eq_smul w ⟨φ, fun g => hw g (φ g) (hφ g)⟩

end KTheory

end
