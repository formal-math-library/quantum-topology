/-
Corner blocks of the quantum and of the classical moment matrices over a point.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.ArrowMinors
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Corner
import Canon.Lemmas.ShortProofs.QuiverMoment.MomentIdeal

/-!
# The corner blocks over a point

Let a homomorphism `π` out of the localised algebra take the classical functions to their values at
a point `x`.  Then the images of a quantum moment matrix under `π` and of the classical one at `x`
have invertible corner blocks together.

* `FurtherTheory.QuiverAzumaya.hasCorners_momentMap_iff`: the moment matrix of all arrows.
* `FurtherTheory.QuiverAzumaya.hasCorners_arrowMoment_iff`: the moment matrix of one arrow.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
  ShortProofs.QuiverFinite ShortProofs.QuiverMoment

section Reflection

variable {k : Type*} [Field k] {q : kˣ} {N ℓ : ℕ} {B : Type*} [Ring B] [Algebra k B]
  [Nontrivial B]

/-- A scalar matrix with a left inverse over a non-zero algebra is invertible. -/
theorem isUnit_of_mul_map_eq_one {T : Matrix (Fin N) (Fin N) k} {F : Matrix (Fin N) (Fin N) B}
    (h : F * T.map (algebraMap k B) = 1) : IsUnit T := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h₀
  obtain ⟨v, hv, hTv⟩ := exists_mulVec_eq_zero_iff.2 h₀
  have e : T.map (algebraMap k B) *ᵥ (algebraMap k B ∘ v) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hTv, Pi.zero_apply, map_zero, Pi.zero_apply]
  have e' := congrArg (F *ᵥ ·) e
  rw [mulVec_mulVec, h, one_mulVec, mulVec_zero] at e'
  exact hv (funext fun i => (map_eq_zero (algebraMap k B)).1 (congrFun e' i))

variable [IsStablyFiniteRing B]

/-- **The corner blocks of a reflection matrix** are invertible if and only if those of its matrix
of `ℓ`-th powers are, when this is a scalar matrix. -/
theorem hasCorners_iff_of_modelRow_pow (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A) {T : Matrix (Fin N) (Fin N) k}
    (h : ∀ j, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] algebraMap k B (T i j)) :
    HasCorners A ↔ HasCorners T := by
  refine ⟨fun hc => ?_, fun hT => hasCorners_of_modelRow_pow hq hℓ hℓ1 hA hT h⟩
  induction N with
  | zero => trivial
  | succ N ih =>
    refine ⟨?_, ih (isReflection_submatrix hA)
      (modelRow_pow_submatrix A hℓ.pos.ne' (T := T.map (algebraMap k B)) h) hc.2⟩
    obtain ⟨⟨A, A', h₁, h₂⟩, rfl⟩ := hc.1
    let f := reflectionLift A A' hA h₁ h₂
    have hf : (reflGen q (N + 1)).map f = A := Matrix.ext fun i j => reflectionLift_gen _ _ _ i j
    have hC : (reflectionCoeff q (N + 1) ℓ).map f = T.map (algebraMap k B) := by
      ext i j
      refine sub_eq_zero.1 (eq_zero_of_sum_pow_tmul (q := q) hℓ.pos.ne' (c := fun i =>
        f (reflectionCoeff q (N + 1) ℓ i j) - algebraMap k B (T i j)) ?_ i)
      simp only [tmul_sub, Finset.sum_sub_distrib]
      rw [← modelRow_pow_one hq hℓ hℓ1 f j, hf, sub_eq_zero]
      exact h j
    refine isUnit_of_mul_map_eq_one (F := (reflectionCoeffInv q (N + 1) ℓ).map f) ?_
    rw [← hC, ← Matrix.map_mul, reflectionCoeffInv_mul hq hℓ hℓ1, map_one_matrix]

/-- The corner blocks of the image of the generating matrix of the reflection algebra. -/
theorem hasCorners_reflGen_iff (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {f : ReflectionAlgebra q N →ₐ[k] B} {T : Matrix (Fin N) (Fin N) k}
    (h : (reflectionCoeff q N ℓ).map f = T.map (algebraMap k B)) :
    HasCorners ((reflGen q N).map f) ↔ HasCorners T :=
  hasCorners_iff_of_modelRow_pow hq hℓ hℓ1 ((isReflection_reflGen q).1.map q f) fun j =>
    (modelRow_pow_one hq hℓ hℓ1 f j).trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (congrFun (congrFun h i) j))

end Reflection

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B] [IsStablyFiniteRing B]
  {π : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] B} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
  (hx : ∀ z, π (frobeniusEmbedding Q d hℓ hℓ1 hq z) = algebraMap ℂ B (x z))

include hx in
/-- A homomorphism that takes `C` to classical functions compares the corner blocks. -/
theorem hasCorners_comp_iff {N : ℕ}
    {f : ReflectionAlgebra q N →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {T : Matrix (Fin N) (Fin N) (FramedCoordinateRing ℂ Q d)}
    (h : (reflectionCoeff q N ℓ).map f = T.map (frobeniusEmbedding Q d hℓ hℓ1 hq)) :
    HasCorners (((reflGen q N).map f).map π) ↔ HasCorners (T.map x) :=
  hasCorners_reflGen_iff (f := π.comp f) hq hℓ hℓ1 (Matrix.ext fun i j =>
    (congrArg π (congrFun (congrFun h i) j)).trans (hx _))

include hx in
/-- **The corner blocks of the moment matrices over a point.** -/
theorem hasCorners_momentMap_iff (v : Q.I₀) :
    HasCorners ((DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map π) ↔
      HasCorners ((FramedCoordinateRing.momentMap ℂ Q d v).map x) := by
  obtain ⟨f, hf, hC⟩ := exists_momentHom_frobeniusEmbedding (Q := Q) (d := d) hℓ hℓ1 hq v
  exact hf ▸ hasCorners_comp_iff hℓ hℓ1 hq hx hC

include hx in
/-- **The corner blocks of the moment matrices of an arrow over a point.** -/
theorem hasCorners_arrowMoment_iff (v : Q.I₀) (e : Q.I₁) :
    HasCorners ((arrowMoment ((q : ℂ) - ↑q⁻¹) (DetLocalizedQuantumQuiverAlgebra.gen q Q d)
        (sourceInverse (q := q)) (targetInverse (q := q)) v e).map π) ↔
      HasCorners ((classicalMoment v e).map x) := by
  let F := frobeniusEmbedding Q d hℓ hℓ1 hq
  obtain ⟨f, hf, hC⟩ := exists_hom_arrowMoment hq hℓ hℓ1
    (Ms := fun e => (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map F)
    (Mt := fun e => (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map F)
    DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen
    (isPowerFamily_frobeniusEmbedding hℓ hℓ1 hq) e v
    (by rw [← map_sourceFactor, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_det_factor_gen e).1, map_one_matrix])
    (by rw [← map_targetFactor, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_det_factor_gen e).2, map_one_matrix])
  rw [← map_arrowMoment] at hC
  exact hf ▸ hasCorners_comp_iff hℓ hℓ1 hq hx hC

end FurtherTheory.QuiverAzumaya

end
