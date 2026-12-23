import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Signature
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.RealVector
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.LinearAlgebra.MeyerExamples

/-!
# The vertex function

In the absolute grading an attaching system is given by a frame, an element of the stabiliser of
the surface word that carries the standard system to it.  The field of the standard frame has
winding zero on the first generators, so its crossed homomorphism is the one of the surface word
shifted by the sum `v` of the second generators.  Let `d` have coboundary `ω(k α⁻¹, k β) + 3 τ`;
with `k'` the shifted homomorphism and `L` the span of the first generators,

`h α = (d α + q α) / 4 - 3 / 4 · graphDefect L α`

has coboundary `ω(k' α, α k' β) / 4 + 3 / 4 · μ(L, α L, α β L)`, where `q` is the correction of
the shift.  So the value `-3/4 · μ(L, φ L, ψ L) + h ψ - h φ` of two frames is natural up to the
winding and has the Maslov index as coboundary.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.windingCrossed`: the shifted crossed
  homomorphism.
* `FloerTheory.AbsoluteGrading.vertexFun d`: the function `h`.
* `FloerTheory.AbsoluteGrading.vertexStabilizer g`: the frames that fix `L` with winding vector in it.
* `FloerTheory.AbsoluteGrading.pairShift d φ ψ`: the value of two frames.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.vertexFun_mul`: the coboundary.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.vertexFun_mul_of_mem`: the change of a frame
  in the stabiliser.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.pairShift_trans`,
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.pairShift_mul_left`: the identities of the
  value of two frames. -/

open FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  LinearMap.BilinForm Matrix FurtherProofs.DInvariant.Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The class of the sum of the second generators. -/
def fieldShift (g : ℕ) : Vec g := Sum.elim (fun _ => 0) fun _ => 1

/-- The crossed homomorphism of the field with winding zero on the first generators. -/
def windingCrossed (α : wordStabilizer g) : Vec g :=
  crossed (α : Aut g) + (classMatrix (α : Aut g) *ᵥ fieldShift g - fieldShift g)

/-- `k'` is a crossed homomorphism. -/
theorem windingCrossed_mul (α β : wordStabilizer g) :
    windingCrossed (α * β) =
      windingCrossed α + classMatrix (α : Aut g) *ᵥ windingCrossed β := by
  simp only [windingCrossed]
  rw [crossed_mul, Subgroup.coe_mul, classMatrix_mul, mulVec_add, mulVec_sub, mulVec_mulVec]
  abel

/-- The value at the unit. -/
@[simp] theorem windingCrossed_one : windingCrossed (1 : wordStabilizer g) = 0 := by
  simp [windingCrossed]

/-- The action is undone by that of the inverse. -/
theorem classMatrix_mulVec_inv (α : wordStabilizer g) (u : Vec g) :
    classMatrix (α : Aut g) *ᵥ (classMatrix ((α⁻¹ : wordStabilizer g) : Aut g) *ᵥ u) = u := by
  rw [mulVec_mulVec, ← classMatrix_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
    classMatrix_one, one_mulVec]

/-- The value at an inverse, moved back. -/
theorem classMatrix_mulVec_windingCrossed_inv (α : wordStabilizer g) :
    classMatrix (α : Aut g) *ᵥ windingCrossed α⁻¹ = -windingCrossed α := by
  have h := windingCrossed_mul α α⁻¹
  rw [mul_inv_cancel, windingCrossed_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The correction of the cocycle by the shift. -/
def shiftCorrection (α : wordStabilizer g) : ℤ :=
  omega (crossed (α : Aut g)) (classMatrix (α : Aut g) *ᵥ fieldShift g) -
    omega (fieldShift g) (crossed (α : Aut g)) -
    omega (fieldShift g) (classMatrix (α : Aut g) *ᵥ fieldShift g)

/-- The coboundary of the correction. -/
theorem shiftCorrection_mul (α β : wordStabilizer g) :
    shiftCorrection (α * β) = shiftCorrection α + shiftCorrection β +
      omega (windingCrossed α) (classMatrix (α : Aut g) *ᵥ windingCrossed β) + pairCocycle α β := by
  rw [pairCocycle_eq, shiftCorrection, shiftCorrection, shiftCorrection, crossed_mul,
    Subgroup.coe_mul, classMatrix_mul, ← mulVec_mulVec]
  rw [← omega_mulVec α (crossed (β : Aut g)) (classMatrix (β : Aut g) *ᵥ fieldShift g),
    ← omega_mulVec α (fieldShift g) (crossed (β : Aut g)),
    ← omega_mulVec α (fieldShift g) (classMatrix (β : Aut g) *ᵥ fieldShift g)]
  simp only [windingCrossed, mulVec_add, mulVec_sub, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, omega_self]
  ring

/-- The span of the first generators. -/
def meridianSpace (g : ℕ) : Submodule ℝ (Fin g ⊕ Fin g → ℝ) where
  carrier := {x | ∀ i, x (.inr i) = 0}
  zero_mem' _ := rfl
  add_mem' hx hy i := by simp [hx i, hy i]
  smul_mem' c x hx i := by simp [hx i]

@[simp] theorem mem_meridianSpace {x : Fin g ⊕ Fin g → ℝ} :
    x ∈ meridianSpace g ↔ ∀ i, x (.inr i) = 0 :=
  Iff.rfl

/-- It is Lagrangian. -/
theorem isLagrangianB_meridianSpace :
    (meyerSymplecticForm (Fin g)).IsLagrangianB (meridianSpace g) := by
  refine ⟨fun a ha b hb => ?_, fun L' hle hiso x hx i => ?_⟩
  · rw [meyerSymplecticForm, toBilin'_neg_J_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [ha i, hb i]; ring
  · have he : (Pi.single (Sum.inl i) 1 : Fin g ⊕ Fin g → ℝ) ∈ meridianSpace g := fun j => by simp
    have h := hiso x hx _ (hle he)
    rw [meyerSymplecticForm, toBilin'_neg_J_apply] at h
    simpa [Pi.single_apply] using h

/-- The image of the span of the first generators under a frame. -/
def frameSpace (α : wordStabilizer g) : Submodule ℝ (Fin g ⊕ Fin g → ℝ) :=
  (meridianSpace g).map (realEquiv g α : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] Fin g ⊕ Fin g → ℝ)

/-- It is Lagrangian. -/
theorem isLagrangianB_frameSpace (α : wordStabilizer g) :
    (meyerSymplecticForm (Fin g)).IsLagrangianB (frameSpace α) :=
  isLagrangianB_map (realEquiv_isometry α) isLagrangianB_meridianSpace

/-- The space of the standard frame. -/
@[simp] theorem frameSpace_one : frameSpace (1 : wordStabilizer g) = meridianSpace g := by
  rw [frameSpace, map_one]
  exact Submodule.map_id _

/-- The space of a product. -/
theorem frameSpace_mul (α β : wordStabilizer g) :
    frameSpace (α * β) =
      (frameSpace β).map (realEquiv g α : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] Fin g ⊕ Fin g → ℝ) := by
  rw [frameSpace, frameSpace, ← Submodule.map_comp, map_mul]
  rfl

/-- The Maslov index of three frames. -/
def frameMaslov (α β γ : wordStabilizer g) : ℤ :=
  (meyerSymplecticForm (Fin g)).maslovIndexB (frameSpace α) (frameSpace β) (frameSpace γ)

/-- It is a cocycle. -/
theorem frameMaslov_cocycle (α β γ δ : wordStabilizer g) :
    frameMaslov α β γ - frameMaslov α β δ + frameMaslov α γ δ - frameMaslov β γ δ = 0 :=
  maslovIndexB_cocycle Matrix.meyerSymplecticForm_isAlt (isLagrangianB_frameSpace α)
    (isLagrangianB_frameSpace β) (isLagrangianB_frameSpace γ) (isLagrangianB_frameSpace δ)

/-- It is unchanged by moving the three frames. -/
theorem frameMaslov_mul_left (θ α β γ : wordStabilizer g) :
    frameMaslov (θ * α) (θ * β) (θ * γ) = frameMaslov α β γ := by
  have h : (meyerSymplecticForm (Fin g)).compl₁₂
      (realEquiv g θ : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] Fin g ⊕ Fin g → ℝ)
      (realEquiv g θ : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] Fin g ⊕ Fin g → ℝ) =
        meyerSymplecticForm (Fin g) :=
    LinearMap.ext₂ fun p q => realEquiv_isometry θ p q
  conv_rhs => rw [frameMaslov, ← h, maslovIndexB_compl₁₂ _ _ (realEquiv g θ).bijective]
  simp only [frameMaslov, frameSpace_mul]

variable (d : wordStabilizer g → ℚ)

/-- **The vertex function** of a frame. -/
def vertexFun (α : wordStabilizer g) : ℚ :=
  (d α + shiftCorrection α) / 4 -
    3 / 4 * graphDefect (meyerSymplecticForm (Fin g)) (meridianSpace g) (realEquiv g α)

variable {d}

/-- **The coboundary of the vertex function.** -/
theorem vertexFun_mul (hd : IsCoreFun 3 d) (α β : wordStabilizer g) :
    vertexFun d (α * β) = vertexFun d α + vertexFun d β +
      (omega (windingCrossed α) (classMatrix (α : Aut g) *ᵥ windingCrossed β) : ℤ) / 4 +
        3 / 4 * (frameMaslov 1 α (α * β) : ℤ) := by
  have h1 := hd α β
  have h2 := meyerFormSig_add_maslovIndexB Matrix.meyerSymplecticForm_isAlt
    Matrix.meyerSymplecticForm_nondegenerate isLagrangianB_meridianSpace (realEquiv_isometry α)
    (realEquiv_isometry β)
  rw [← map_mul] at h2
  change sigma α β + (meyerSymplecticForm (Fin g)).maslovIndexB (meridianSpace g) (frameSpace α)
    (frameSpace (α * β)) = _ at h2
  have h2' : ((sigma α β : ℤ) : ℚ) + (frameMaslov 1 α (α * β) : ℤ) =
      graphDefect (meyerSymplecticForm (Fin g)) (meridianSpace g) (realEquiv g α) +
        graphDefect (meyerSymplecticForm (Fin g)) (meridianSpace g) (realEquiv g β) -
        graphDefect (meyerSymplecticForm (Fin g)) (meridianSpace g) (realEquiv g (α * β)) := by
    rw [frameMaslov, frameSpace_one]
    exact_mod_cast h2
  simp only [vertexFun, shiftCorrection_mul]
  push_cast
  linear_combination -(1 : ℚ) / 4 * h1 - (3 : ℚ) / 4 * h2'

/-- The value at the standard frame. -/
@[simp] theorem vertexFun_one (hd : IsCoreFun 3 d) : vertexFun d 1 = 0 := by
  simp [vertexFun, hd.apply_one, shiftCorrection, graphDefect_one]

/-- The Maslov index with two equal frames at the ends. -/
theorem frameMaslov_first_last (α β : wordStabilizer g) : frameMaslov α β α = 0 := by
  rw [frameMaslov, maslovIndexB_rotate Matrix.meyerSymplecticForm_isAlt
    (isLagrangianB_frameSpace α) (isLagrangianB_frameSpace α) (isLagrangianB_frameSpace β),
    maslovIndexB_rotate Matrix.meyerSymplecticForm_isAlt (isLagrangianB_frameSpace β)
      (isLagrangianB_frameSpace α) (isLagrangianB_frameSpace α)]
  exact maslovIndexB_self_right_of_isotropic _ _ (isLagrangianB_frameSpace α).1

/-- The value at an inverse. -/
theorem vertexFun_inv (hd : IsCoreFun 3 d) (α : wordStabilizer g) :
    vertexFun d α⁻¹ = -vertexFun d α := by
  have h := vertexFun_mul hd α α⁻¹
  rw [mul_inv_cancel, vertexFun_one hd, classMatrix_mulVec_windingCrossed_inv, map_neg,
    omega_self, frameMaslov_first_last] at h
  push_cast at h
  linarith

/-! ### Frames of one system -/

variable (g) in
/-- The frames that fix the span of the first generators, with winding vector in it. -/
def vertexStabilizer : Subgroup (wordStabilizer g) where
  carrier := {s | frameSpace s = meridianSpace g ∧ realVec (windingCrossed s) ∈ meridianSpace g}
  one_mem' := ⟨frameSpace_one, fun i => by simp [realVec]⟩
  mul_mem' := fun {α β} hα hβ => by
    refine ⟨by rw [frameSpace_mul, hβ.1]; exact hα.1, ?_⟩
    have h : realVec (windingCrossed (α * β)) =
        realVec (windingCrossed α) + realEquiv g α (realVec (windingCrossed β)) := by
      rw [windingCrossed_mul]
      ext i
      simp [realVec, realEquiv, coe_realHom, Matrix.linearEquivHom_apply, mulVec, dotProduct]
    rw [h]
    exact Submodule.add_mem _ hα.2 (hα.1.le (Submodule.mem_map_of_mem hβ.2))
  inv_mem' := fun {α} hα => by
    have h1 : frameSpace α⁻¹ = meridianSpace g := by
      have h := frameSpace_mul α⁻¹ α
      rw [inv_mul_cancel, frameSpace_one, hα.1] at h
      exact h.symm
    refine ⟨h1, ?_⟩
    have h : realEquiv g α (realVec (windingCrossed α⁻¹)) = -realVec (windingCrossed α) := by
      have h := congrArg realVec (classMatrix_mulVec_windingCrossed_inv α)
      ext i
      simpa [realVec, realEquiv, coe_realHom, Matrix.linearEquivHom_apply, mulVec, dotProduct]
        using congrFun h i
    have hm : realEquiv g α (realVec (windingCrossed α⁻¹)) ∈ frameSpace α := by
      rw [h, hα.1]
      exact Submodule.neg_mem _ hα.2
    obtain ⟨y, hy, he⟩ := hm
    rwa [← (realEquiv g α).injective he]

/-- **The change of the frame of a system.** -/
theorem vertexFun_mul_of_mem (hd : IsCoreFun 3 d) (φ : wordStabilizer g) {s : wordStabilizer g}
    (hs : s ∈ vertexStabilizer g) : vertexFun d (φ * s) = vertexFun d φ + vertexFun d s +
      (omega (windingCrossed φ) (classMatrix (φ : Aut g) *ᵥ windingCrossed s) : ℤ) / 4 := by
  have h : frameMaslov 1 φ (φ * s) = 0 := by
    rw [frameMaslov, frameSpace_mul, hs.1]
    exact maslovIndexB_self_right_of_isotropic _ _ (isLagrangianB_frameSpace φ).1
  rw [vertexFun_mul hd, h]
  simp

/-- The pairing of the winding vectors vanishes in the stabiliser. -/
theorem omega_windingCrossed_of_mem {s t : wordStabilizer g} (hs : s ∈ vertexStabilizer g)
    (ht : t ∈ vertexStabilizer g) :
    omega (windingCrossed s) (classMatrix (s : Aut g) *ᵥ windingCrossed t) = 0 := by
  have h := isLagrangianB_meridianSpace.1 _ hs.2 _ ((vertexStabilizer g).mul_mem hs ht).2
  rw [← cast_omega, Int.cast_eq_zero, windingCrossed_mul, map_add, omega_self, zero_add] at h
  exact h

variable (d) in
/-! ### The value of two frames -/

variable (d) in
/-- The part of the degree that depends on the two frames alone. -/
def pairShift (φ ψ : wordStabilizer g) : ℚ :=
  -3 / 4 * (frameMaslov 1 φ ψ : ℤ) + vertexFun d ψ - vertexFun d φ

/-- The value of equal frames. -/
theorem pairShift_self (φ : wordStabilizer g) : pairShift d φ φ = 0 := by
  simp [pairShift, frameMaslov,
    maslovIndexB_self_right_of_isotropic _ _ (isLagrangianB_frameSpace φ).1]

/-- **The coboundary of the value of two frames.** -/
theorem pairShift_trans (φ ψ χ : wordStabilizer g) :
    pairShift d φ χ = pairShift d φ ψ + pairShift d ψ χ + 3 / 4 * (frameMaslov φ ψ χ : ℤ) := by
  have h : ((frameMaslov 1 φ ψ : ℤ) : ℚ) - (frameMaslov 1 φ χ : ℤ) + (frameMaslov 1 ψ χ : ℤ) -
      (frameMaslov φ ψ χ : ℤ) = 0 := by exact_mod_cast frameMaslov_cocycle 1 φ ψ χ
  simp only [pairShift]
  linear_combination (3 : ℚ) / 4 * h

/-- The value is antisymmetric. -/
theorem pairShift_symm (φ ψ : wordStabilizer g) : pairShift d ψ φ = -pairShift d φ ψ := by
  have h := pairShift_trans (d := d) φ ψ φ
  rw [pairShift_self, frameMaslov_first_last] at h
  push_cast at h
  linarith

/-- **The change of the two frames by one mapping class** is that of the winding. -/
theorem pairShift_mul_left (hd : IsCoreFun 3 d) (θ φ ψ : wordStabilizer g) :
    pairShift d (θ * φ) (θ * ψ) = pairShift d φ ψ +
      (omega (windingCrossed θ)
        (classMatrix (θ : Aut g) *ᵥ (windingCrossed ψ - windingCrossed φ)) : ℤ) / 4 := by
  have h1 := vertexFun_mul hd θ φ
  have h2 := vertexFun_mul hd θ ψ
  have hc := frameMaslov_cocycle 1 θ (θ * φ) (θ * ψ)
  have hm : frameMaslov θ (θ * φ) (θ * ψ) = frameMaslov 1 φ ψ := by
    simpa using frameMaslov_mul_left θ 1 φ ψ
  rw [hm] at hc
  have hc' : ((frameMaslov 1 θ (θ * φ) : ℤ) : ℚ) - (frameMaslov 1 θ (θ * ψ) : ℤ) +
      (frameMaslov 1 (θ * φ) (θ * ψ) : ℤ) - (frameMaslov 1 φ ψ : ℤ) = 0 := by exact_mod_cast hc
  simp only [pairShift, mulVec_sub, map_sub, Int.cast_sub]
  linear_combination h2 - h1 - (3 : ℚ) / 4 * hc'

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
