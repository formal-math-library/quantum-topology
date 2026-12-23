import Canon.Lemmas.LieSuper.Ladder.RungCubic
import Canon.Lemmas.LieSuper.SupertraceForm
import Canon.Published2.SuperLinear.Coordinates
import Canon.Published2.SuperLinear.Hom
import Canon.Published2.SuperLinear.PartialSupertrace
import Canon.Published2.SuperLinear.SupertraceForm

/-!
# Homogeneous endomorphisms, partial supertraces and the supertrace form

The computations with Lie superalgebras use homogeneous endomorphisms, a partial supertrace of the
operators on the tensor square and the supertrace form of matrices. They are compared with the
official notions.

## Main results

* `Published2.Links.SuperLinear.isDeg_iff`: the endomorphisms of a degree are the official ones.
* `Published2.Links.SuperLinear.partialSupertrace_eq`: the partial supertrace of `F`, twisted by
  `X`, is the official partial supertrace of `(X ⊗ 1) F`.
* `Published2.Links.SuperLinear.supertraceFormOn_eq`: the supertrace form on a space of matrices is
  the official one of the linear maps that they give.
-/

open LieSuperalgebraB TensorProduct

namespace Published2.Links.SuperLinear

section LieSuper

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}

/-- The endomorphisms that the proofs call homogeneous of degree `q` are the official ones, for
every Lie superalgebra. -/
theorem isDeg_iff {X : Module.End K L} {q : ZMod 2} :
    RungCalc.IsDeg g X q ↔ X ∈ Published2.SuperLinear.homPart g.part g.part q :=
  Iff.rfl

variable {ι : Type*} [Fintype ι] (b : g.HomogeneousBasis ι)

/-- **The partial supertrace of the proofs**, of an operator `F` on the tensor square of a Lie
superalgebra and twisted by an endomorphism `X`, is the official partial supertrace of `(X ⊗ 1) F`,
whatever the homogeneous basis. -/
theorem partialSupertrace_eq [Module.Finite K L] (X : Module.End K L)
    (F : Module.End K (L ⊗[K] L)) :
    RungCalc.partialSupertrace b X F =
      Published2.SuperLinear.partialSupertrace g.part g.isCompl L (X.rTensor L * F) := by
  classical
  obtain ⟨F, rfl⟩ := (homTensorHomEquiv K L L L L).surjective F
  induction F using TensorProduct.induction_on with
  | zero => simp
  | add F G hF hG => simp only [map_add, mul_add, hF, hG]
  | tmul f h =>
    have h1 : X.rTensor L * homTensorHomEquiv K L L L L (f ⊗ₜ h) = TensorProduct.map (X * f) h :=
      TensorProduct.ext' fun v w => by simp
    have h2 : (TensorProduct.comm K L L).conj
        ((LieSuper.parityOperator g.part g.isCompl).rTensor L * TensorProduct.map (X * f) h) =
        homTensorHomEquiv K L L L L (h ⊗ₜ (LieSuper.parityOperator g.part g.isCompl * (X * f))) :=
      TensorProduct.ext' fun w v => by simp [LinearEquiv.conj_apply]
    have h3 : Published2.SuperLinear.partialSupertrace g.part g.isCompl L
        (TensorProduct.map (X * f) h) = g.supertrace (X * f) • h := by
      refine (congrArg (LinearMap.partialTrace K L L) h2).trans ?_
      rw [LinearMap.partialTrace, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
      rfl
    rw [h1, h3]
    refine LinearMap.ext fun y => ?_
    rw [RungCalc.partialSupertrace_apply, LieSuper.supertrace_eq_matrix_supertrace g.part g.isCompl
      b.basis b.degree b.mem_part]
    simp [Matrix.supertrace, LinearMap.toMatrix_apply, Finset.sum_smul, smul_smul]

end LieSuper

/-- **The supertrace form of the proofs** on a space `S` of matrices whose basis vectors have the
degrees `ε` is the official supertrace form of the linear maps of the matrices, over every
commutative ring. -/
theorem supertraceFormOn_eq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    (S : Submodule R (Matrix ι ι R)) (h : IsCompl (Published2.SuperLinear.coordinatePart R ε 0)
      (Published2.SuperLinear.coordinatePart R ε 1)) (X Y : S) :
    supertraceFormOn ε S X Y =
      Published2.SuperLinear.supertraceForm (Published2.SuperLinear.coordinatePart R ε) h
        (Matrix.toLin' X) (Matrix.toLin' Y) := by
  have hb : ∀ a, Pi.basisFun R ι a ∈ Published2.SuperLinear.coordinatePart R ε (ε a) :=
    fun a b hb => by
      rw [Pi.basisFun_apply]
      exact Pi.single_eq_of_ne (fun hba => hb (by rw [hba])) _
  rw [Published2.SuperLinear.supertraceForm, LinearMap.compr₂_apply, LinearMap.mul_apply',
    Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    LieSuper.supertrace_eq_matrix_supertrace _ h _ ε hb, LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', supertraceFormOn_apply]

end Published2.Links.SuperLinear
