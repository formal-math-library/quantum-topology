/-
Perfect balanced forms on the lattices of representations.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Form
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Tensor
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Stage
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Forms on lattices

Let `S` be a set of linear forms with abelian centralisers and `V` a representation with a
nondegenerate form for which the centralisers of the points of `S` consist of self-adjoint
operators.  Its extension to the functions on `S` is balanced for the symmetric algebra of the
sections of the centralisers, and perfect over the functions on `S`.

## Main results

* `FurtherTheory.GinzburgKazhdan.Lattice.exists_balancedForm`: the extension.
* `FurtherTheory.GinzburgKazhdan.Lattice.exists_perfectForm`: the form on the lattice of an
  irreducible representation, for an involution that is `-1` on the centralisers.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)}

/-- The values of the extension of a bilinear form. -/
theorem sliceEval_bilinForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : LinearMap.BilinForm ℂ V) (s : S) (x y : SliceRing S ⊗[ℂ] V) :
    sliceEval s (c.baseChange (SliceRing S) x y) = c (valueAt s x) (valueAt s y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul r' v =>
      simp only [LinearMap.BilinForm.baseChange_tmul, map_smul, map_mul, valueAt_tmul,
        LinearMap.smul_apply, smul_eq_mul]
      ring

/-- The extension of a nondegenerate form with self-adjoint centralisers is balanced and perfect. -/
theorem Lattice.exists_balancedForm (hS : HasAbelianCentralisers S) (V : FDComod ℂ G.functions)
    (c : V ≃ₗ[ℂ] Module.Dual ℂ V) (hc : ∀ s ∈ S, ∀ y : G.LieAlg, (∀ z, s ⁅y, z⁆ = 0) → ∀ u v,
      c (V.lieAction y u) v = c u (V.lieAction y v)) :
    ∃ C : Lattice hS V ⊗[CentraliserAlgebra S] Lattice hS V →ₗ[SliceRing S] SliceRing S,
      (∀ s x y, sliceEval s (C (x ⊗ₜ y)) = c (valueAt s x) (valueAt s y)) ∧
        Function.Bijective fun x : Lattice hS V ↦ pullForm (TensorProduct.mk _ _ _ x) C := by
  let B : Lattice hS V →ₗ[SliceRing S] Lattice hS V →ₗ[SliceRing S] SliceRing S :=
    LinearMap.BilinForm.baseChange (SliceRing S) (c : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
  have hB : ∀ s (x y : Lattice hS V), sliceEval s (B x y) = c (valueAt s x) (valueAt s y) :=
    sliceEval_bilinForm (c : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
  have hbal (a : CentraliserAlgebra S) : ∀ x y, B (a • x) y = B x (a • y) := by
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => intro x y; simp
    | ι a =>
      refine fun x y ↦ ext_sliceEval fun s ↦ ?_
      rw [hB, hB, valueAt_ι_smul, valueAt_ι_smul, hc s s.2 _ (a.2 s)]
    | mul a b ha hb => intro x y; rw [mul_smul, ha, hb, ← mul_smul, mul_comm]
    | add a b ha hb =>
      intro x y
      rw [add_smul, map_add, LinearMap.add_apply, ha, hb, add_smul, map_add]
  let e (v : V) : Lattice hS V := (1 : SliceRing S) ⊗ₜ[ℂ] v
  have he (s : S) (v : V) : valueAt s (e v) = v := by simp [e]
  refine ⟨liftBalanced B hbal, hB, fun x x' h ↦ ext_valueAt fun s ↦ c.injective
    (LinearMap.ext fun v ↦ ?_), fun z ↦ ?_⟩
  · have h : sliceEval s (B x (e v)) = sliceEval s (B x' (e v)) :=
      congrArg (sliceEval s) (LinearMap.congr_fun h (e v))
    rwa [hB, hB, he] at h
  · let b := Module.finBasis ℂ V
    let b₁ : Module.Basis _ (SliceRing S) (Lattice hS V) := b.baseChange (SliceRing S)
    let x := ∑ j, z (b₁ j) • e (c.symm (b.coord j))
    refine ⟨x, b₁.ext (f₁ := B x) fun i ↦ ?_⟩
    have h (j) : B (e (c.symm (b.coord j))) (b₁ i) = if i = j then 1 else 0 := by
      refine ext_sliceEval fun s ↦ ?_
      rw [hB, he, c.apply_symm_apply, show b₁ i = e (b i) from b.baseChange_apply _ i, he,
        b.coord_apply, b.repr_self, Finsupp.single_apply, apply_ite (sliceEval s), map_one,
        map_zero]
    simp [x, h]

/-- **Perfect forms on lattices.**  Let an involution agree with `-1` on the values of the invariant
functions and on the centralisers of the points of `S`.  The lattice of an irreducible
representation has a balanced form that is perfect over the functions on `S`. -/
theorem Lattice.exists_perfectForm [ConnectedSpace (PrimeSpectrum G.functions)]
    {X : Type*} [AddCommGroup X] [Module.Free ℤ X] {ι Y : Type*} [AddCommGroup Y] [Fintype ι]
    {P : RootDatum ι X Y} [P.IsReduced] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {b : P.Base}
    (F : TriangularFrame φ b) {θ : GarsideBaxter.MooreTachikawa.GroupInvolution G}
    (hθ : ∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
      ∀ x, F (θ.lie x) = F (-x))
    (hθS : ∀ s ∈ S, ∀ y : G.LieAlg, (∀ z, s ⁅y, z⁆ = 0) → θ.lie y = -y)
    (hS : HasAbelianCentralisers S) (V : FDComod ℂ G.functions) [Simple V] :
    ∃ C : Lattice hS V ⊗[CentraliserAlgebra S] Lattice hS V →ₗ[SliceRing S] SliceRing S,
      Function.Bijective fun x : Lattice hS V ↦ pullForm (TensorProduct.mk _ _ _ x) C := by
  obtain ⟨c, hc⟩ := exists_contravariantForm F hθ V
  obtain ⟨C, -, hC⟩ := Lattice.exists_balancedForm hS V c fun s hs y hy u v ↦ by
    rw [hc, hθS s hs y hy, map_neg, LinearMap.neg_apply, map_neg, neg_neg]
  exact ⟨C, hC⟩

end FurtherTheory.GinzburgKazhdan
