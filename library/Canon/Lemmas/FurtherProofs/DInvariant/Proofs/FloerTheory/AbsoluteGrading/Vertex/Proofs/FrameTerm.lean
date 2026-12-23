import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Vertex.Proofs.VertexFun

/-!
# The term of a frame

The standard system, tethered in the planar surface from the sides `a i`, has winding vector `-v`
for the sum `v` of the second generators; the system of a frame `φ` with the moved tether has
`κ φ = -(φ v + k' φ)`.  With

`η φ = h φ + ω(k' φ, φ v) / 4`

the value `-3/4 μ(L, φ L, ψ L) + η ψ - η φ` of two frames changes under a mapping class by the
opposite of the change of the centred value, and a change of the frame of one system by `s`
changes `η` by `η s` less the pairing of the winding with the change of `κ`.  The change of the
centred value by a cycle of class `z` in the tether is `tetherTerm`, and it composes in the same
way.

## Main definitions

* `FloerTheory.AbsoluteGrading.frameWinding φ`: the winding vector `κ`.
* `FloerTheory.AbsoluteGrading.frameTerm d φ`: the term `η`.
* `FloerTheory.AbsoluteGrading.framePair d φ ψ`: the value of two frames.
* `FloerTheory.AbsoluteGrading.tetherTerm κ δ z γ`: the change by a tether.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.framePair_trans`,
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.framePair_mul_left`: the identities of the
  value of two frames.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.frameTerm_mul_of_mem`: the change of the
  frame of one system.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.tetherTerm_add`: two changes of tether. -/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- **The winding vector of the system of a frame**, tethered by the frame. -/
def frameWinding (φ : wordStabilizer g) : Vec g :=
  -(classMatrix (φ : Aut g) *ᵥ fieldShift g + windingCrossed φ)

/-- The winding vector of the standard system. -/
@[simp] theorem frameWinding_one : frameWinding (1 : wordStabilizer g) = -fieldShift g := by
  simp [frameWinding]

/-- The winding vector of a moved frame. -/
theorem frameWinding_mul (θ φ : wordStabilizer g) :
    frameWinding (θ * φ) = classMatrix (θ : Aut g) *ᵥ frameWinding φ - windingCrossed θ := by
  simp only [frameWinding, windingCrossed_mul, Subgroup.coe_mul, classMatrix_mul, mulVec_neg,
    mulVec_add, ← mulVec_mulVec]
  abel

variable (d : wordStabilizer g → ℚ)

/-- **The term of a frame.** -/
def frameTerm (φ : wordStabilizer g) : ℚ :=
  vertexFun d φ +
    (omega (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ fieldShift g) : ℤ) / 4

/-- **The value of two frames.** -/
def framePair (φ ψ : wordStabilizer g) : ℚ :=
  -3 / 4 * (frameMaslov 1 φ ψ : ℤ) + frameTerm d ψ - frameTerm d φ

variable {d}

/-- The value in terms of that of the vertex function. -/
theorem framePair_eq (φ ψ : wordStabilizer g) : framePair d φ ψ = pairShift d φ ψ +
    ((omega (windingCrossed ψ) (classMatrix (ψ : Aut g) *ᵥ fieldShift g) : ℤ) : ℚ) / 4 -
    ((omega (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ fieldShift g) : ℤ) : ℚ) / 4 := by
  simp only [framePair, pairShift, frameTerm]
  ring

/-- The value is antisymmetric. -/
theorem framePair_symm (φ ψ : wordStabilizer g) : framePair d ψ φ = -framePair d φ ψ := by
  rw [framePair_eq, framePair_eq, pairShift_symm]
  ring

/-- **The coboundary of the value of two frames.** -/
theorem framePair_trans (φ ψ χ : wordStabilizer g) :
    framePair d φ χ = framePair d φ ψ + framePair d ψ χ + 3 / 4 * (frameMaslov φ ψ χ : ℤ) := by
  simp only [framePair_eq]
  linear_combination pairShift_trans (d := d) φ ψ χ

/-- **The change of two frames by one mapping class** is opposite to that of the centred value. -/
theorem framePair_mul_left (hd : IsCoreFun 3 d) (θ φ ψ : wordStabilizer g) :
    framePair d (θ * φ) (θ * ψ) = framePair d φ ψ + (omega (windingCrossed θ)
      (classMatrix (θ : Aut g) *ᵥ (frameWinding φ - frameWinding ψ)) : ℤ) / 4 := by
  have hmove : ∀ χ : wordStabilizer g,
      omega (windingCrossed (θ * χ))
          (classMatrix ((θ * χ : wordStabilizer g) : Aut g) *ᵥ fieldShift g) =
        omega (windingCrossed χ) (classMatrix (χ : Aut g) *ᵥ fieldShift g) +
          omega (windingCrossed θ)
            (classMatrix (θ : Aut g) *ᵥ (classMatrix (χ : Aut g) *ᵥ fieldShift g)) := fun χ => by
    rw [windingCrossed_mul, Subgroup.coe_mul, classMatrix_mul, ← mulVec_mulVec, map_add,
      LinearMap.add_apply, omega_mulVec, add_comm]
  simp only [framePair_eq, pairShift_mul_left hd, hmove, frameWinding, mulVec_sub, mulVec_neg,
    mulVec_add, map_sub, map_neg, map_add]
  push_cast
  ring

/-- **The change of the frame of one system.** -/
theorem frameTerm_mul_of_mem (hd : IsCoreFun 3 d) (φ : wordStabilizer g) {s : wordStabilizer g}
    (hs : s ∈ vertexStabilizer g) : frameTerm d (φ * s) = frameTerm d φ + frameTerm d s -
      (omega (windingCrossed φ)
        (classMatrix (φ : Aut g) *ᵥ (frameWinding s + fieldShift g)) : ℤ) / 4 := by
  have h : omega (windingCrossed (φ * s))
      (classMatrix ((φ * s : wordStabilizer g) : Aut g) *ᵥ fieldShift g) =
      omega (windingCrossed s) (classMatrix (s : Aut g) *ᵥ fieldShift g) +
        omega (windingCrossed φ)
          (classMatrix (φ : Aut g) *ᵥ (classMatrix (s : Aut g) *ᵥ fieldShift g)) := by
    rw [windingCrossed_mul, Subgroup.coe_mul, classMatrix_mul, ← mulVec_mulVec, map_add,
      LinearMap.add_apply, omega_mulVec, add_comm]
  simp only [frameTerm, vertexFun_mul_of_mem hd φ hs, h, frameWinding, mulVec_add, mulVec_neg,
    map_add, map_neg]
  push_cast
  ring

/-! ### Changes of tether -/

/-- The change of the centred value when a cycle of class `z` with number `γ` is added to the
tether of a system with winding vector `κ`, which changes by `δ`. -/
def tetherTerm (κ δ z : Vec g) (γ : ℚ) : ℚ :=
  γ + (omega z κ : ℤ) - (omega δ κ : ℤ) / 4 - (omega δ z : ℤ) / 2

/-- **Two changes of tether** compose. -/
theorem tetherTerm_add {κ δ δ' z z' : Vec g} (γ γ' : ℚ)
    (h : omega (δ - (2 : ℤ) • z) (δ' - (2 : ℤ) • z') = 0) :
    tetherTerm κ (δ + δ') (z + z') (γ + γ' + (omega z' z : ℤ)) =
      tetherTerm κ δ z γ + tetherTerm (κ + δ) δ' z' γ' := by
  have h' : ((omega δ δ' : ℤ) : ℚ) - 2 * (omega δ z' : ℤ) - 2 * (omega z δ' : ℤ) +
      4 * (omega z z' : ℤ) = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact_mod_cast (show omega δ δ' - 2 * omega δ z' - 2 * omega z δ' + 4 * omega z z' = 0 by
      linarith)
  simp only [tetherTerm, map_add, LinearMap.add_apply, omega_swap z δ', omega_swap z' δ,
    omega_swap z z', omega_swap δ δ'] at h' ⊢
  push_cast at h' ⊢
  linear_combination (-(1 / 4) : ℚ) * h'

/-- The change of tether of a moved system. -/
theorem tetherTerm_mulVec (φ : wordStabilizer g) (κ δ z : Vec g) (γ : ℚ) :
    tetherTerm (classMatrix (φ : Aut g) *ᵥ κ - windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ δ)
        (classMatrix (φ : Aut g) *ᵥ z)
        (γ - (omega (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ z) : ℤ)) =
      tetherTerm κ δ z γ -
        (omega (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ δ) : ℤ) / 4 := by
  simp only [tetherTerm, map_sub, omega_mulVec,
    omega_swap (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ z),
    omega_swap (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ δ)]
  push_cast
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
