/-
Change of coefficients in the framed HOMFLYPT skein of an oriented threefold.
-/
import Canon.Homfly.FramedSkein
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Change of coefficients

The relations of the framed HOMFLYPT skein have their coefficients in the ring that the three
parameters generate.  So the skein over an algebra `S` with parameters from `R` is the skein over
`R` with its coefficients extended to `S`.

## Main result

* `Homfly.FramedSkein.exists_baseChange`: the isomorphism.
-/

open scoped Manifold ContDiff TensorProduct
open Skein

noncomputable section

namespace Homfly.FramedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] (a z δ : R)
  (S : Type*) [CommRing S] [Algebra R S]

/-- **Change of coefficients** in the framed HOMFLYPT skein: the class of a link goes to its
class. -/
theorem exists_baseChange : ∃ e : S ⊗[R] FramedSkein o a z δ ≃ₗ[S]
      FramedSkein o (algebraMap R S a) (algebraMap R S z) (algebraMap R S δ),
    ∀ {n : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      e (1 ⊗ₜ mk o a z δ b hb) = mk o _ _ _ b hb := by
  let N := FramedSkein o (algebraMap R S a) (algebraMap R S z) (algebraMap R S δ)
  let q (c : OrientedLinkClass I M) : N := Submodule.Quotient.mk (Finsupp.single c 1)
  let p (c : OrientedLinkClass I M) : FramedSkein o a z δ :=
    Submodule.Quotient.mk (Finsupp.single c 1)
  let _ : Module R N := Module.compHom N (algebraMap R S)
  have hR (r : R) (x : N) : r • x = algebraMap R S r • x := rfl
  have _ : IsScalarTower R S N := ⟨fun r s x => by
    rw [hR, Algebra.smul_def, mul_smul]⟩
  let f : FramedSkein o a z δ →ₗ[R] N := lift q
    (fun _ _ _ _ _ hp hm hz h => mk_triple hp hm hz h)
    (fun _ _ _ _ hb hc h => mk_twist hb hc h)
    fun _ _ _ hb hb' h h' => mk_circle hb hb' h h'
  let g : N →ₗ[S] S ⊗[R] FramedSkein o a z δ := lift (fun c => 1 ⊗ₜ p c)
    (fun _ _ _ _ _ hp hm hz h => by
      rw [← TensorProduct.tmul_sub, algebraMap_smul, ← TensorProduct.tmul_smul]
      exact congrArg _ (mk_triple hp hm hz h))
    (fun _ _ _ _ hb hc h => by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact congrArg _ (mk_twist hb hc h))
    fun _ _ _ hb hb' h h' => by
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact congrArg _ (mk_circle hb hb' h h')
  have hf {n : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) :
      f (mk o a z δ b hb) = mk o _ _ _ b hb := lift_mk q _ _ _ b hb
  have hg {n : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) :
      g (mk o _ _ _ b hb) = 1 ⊗ₜ mk o a z δ b hb := lift_mk _ _ _ _ b hb
  refine ⟨LinearEquiv.ofLinearMap (f.liftBaseChange S) g (hom_ext fun n b hb => ?_)
    (TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
      (hom_ext fun n b hb => ?_))), fun b hb => ?_⟩
  · rw [LinearMap.comp_apply, hg, LinearMap.liftBaseChange_tmul, one_smul, hf]
    rfl
  · show g (f.liftBaseChange S (1 ⊗ₜ mk o a z δ b hb)) = 1 ⊗ₜ mk o a z δ b hb
    rw [LinearMap.liftBaseChange_tmul, one_smul, hf, hg]
  · show f.liftBaseChange S (1 ⊗ₜ mk o a z δ b hb) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul, hf]

end Homfly.FramedSkein

end
