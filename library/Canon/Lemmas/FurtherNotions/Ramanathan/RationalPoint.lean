/-
Points of a group over a field as points over a larger field.
-/
import Canon.Lemmas.FurtherProofs.CurveTorsor.ExtendLie
import Canon.Lemmas.FurtherProofs.CurveTorsor.Torsor

/-!
# Points over a subfield

Let `G = Spec H` be a group over `k` and `Ω` a field over `k`.  The points of `G` over `k` are also
points over `Ω`, and the adjoint actions agree.  If no function on `G` but `0` vanishes at all
points over `k`, the same holds for the functions over `Ω`.

## Main definition

* `CurveTorsor.rationalPoint`: points over `k` as points over `Ω`.

## Main results

* `CurveTorsor.adjoint_rationalPoint`: the adjoint action.
* `CurveTorsor.exists_rationalPoint_apply_ne_zero`: density.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module

namespace CurveTorsor

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] (Ω : Type*) [Field Ω] [Algebra k Ω]

/-- A linear form over `k` as one over `Ω`. -/
def extendForm (φ : WithConv (H →ₗ[k] k)) : WithConv (Ω ⊗[k] H →ₗ[Ω] Ω) :=
  toConv (LinearMap.liftBaseChange Ω (Algebra.linearMap k Ω ∘ₗ φ.ofConv))

@[simp]
theorem extendForm_apply (φ : WithConv (H →ₗ[k] k)) (a : H) :
    (extendForm Ω φ).ofConv (1 ⊗ₜ a) = algebraMap k Ω (φ.ofConv a) := by
  simp [extendForm]

/-- The extension of linear forms is multiplicative. -/
theorem extendForm_mul (φ ψ : WithConv (H →ₗ[k] k)) :
    extendForm Ω (φ * ψ) = extendForm Ω φ * extendForm Ω ψ := by
  refine form_ext fun a ↦ ?_
  rw [extendForm_apply, ← restrict_apply, restrict_mul, LinearMap.convMul_apply,
    LinearMap.convMul_apply]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

/-- **The points over `k`** as points over `Ω`. -/
def rationalPoint : WithConv (H →ₐ[k] k) →* WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
  MonoidHom.mk' (fun p ↦ extendPoint (toConv ((Algebra.ofId k Ω).comp p.ofConv))) fun p q ↦
    (congrArg extendPoint (ofConv_injective (AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, AlgHom.convMul_apply]
      induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp))).trans (map_mul extendPoint _ _)

@[simp]
theorem rationalPoint_apply (p : WithConv (H →ₐ[k] k)) (a : H) :
    (rationalPoint Ω p).ofConv (1 ⊗ₜ a) = algebraMap k Ω (p.ofConv a) := by
  simp [rationalPoint]

/-- The values of a point over `k`. -/
theorem rationalPoint_tmul (p : WithConv (H →ₐ[k] k)) (c : Ω) (a : H) :
    (rationalPoint Ω p).ofConv (c ⊗ₜ a) = p.ofConv a • c := by
  rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', map_smul, rationalPoint_apply, smul_eq_mul,
    Algebra.smul_def, smul_eq_mul, mul_one, mul_comm]

/-- The linear form of a point over `k`. -/
theorem toLinearMap_rationalPoint (p : WithConv (H →ₐ[k] k)) :
    toConv (rationalPoint Ω p).ofConv.toLinearMap = extendForm Ω (toConv p.ofConv.toLinearMap) :=
  form_ext fun a ↦ by simp

/-- The adjoint action of a point over `k`. -/
theorem adjoint_rationalPoint (p : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) :
    PointDerivation.adjoint (rationalPoint Ω p).ofConv (extend Ω ξ) =
      extend Ω (PointDerivation.adjoint p.ofConv ξ) := by
  have hext (η : PointDerivation k H) : toConv (PointDerivation.toForm Ω _ (extend Ω η)) =
      extendForm Ω (toConv (PointDerivation.toForm k H η)) :=
    form_ext fun a ↦ by simp
  have hinv : toConv (pointInv (rationalPoint Ω p).ofConv).toLinearMap =
      extendForm Ω (toConv (pointInv p.ofConv).toLinearMap) := by
    rw [← toLinearMap_rationalPoint Ω (toConv (pointInv p.ofConv))]
    exact congrArg (fun q ↦ toConv q.ofConv.toLinearMap) (map_inv (rationalPoint Ω) p).symm
  have h : toConv (PointDerivation.toForm Ω _
      (PointDerivation.adjoint (rationalPoint Ω p).ofConv (extend Ω ξ))) =
      toConv (PointDerivation.toForm Ω _ (extend Ω (PointDerivation.adjoint p.ofConv ξ))) := by
    rw [PointDerivation.toConv_toForm_adjoint, hext, hext, PointDerivation.toConv_toForm_adjoint,
      extendForm_mul, extendForm_mul, hinv, toLinearMap_rationalPoint]
  exact PointDerivation.ext fun a ↦ LinearMap.congr_fun (congrArg ofConv h) a

/-- **Density.** If no function but `0` vanishes at all points over `k`, the same holds for the
functions over `Ω`. -/
theorem exists_rationalPoint_apply_ne_zero
    (h : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0) {t : Ω ⊗[k] H} (ht : t ≠ 0) :
    ∃ p : WithConv (H →ₐ[k] k), (rationalPoint Ω p).ofConv t ≠ 0 := by
  classical
  let B := Basis.ofVectorSpace k Ω
  obtain ⟨i, hi⟩ : ∃ i, TensorProduct.lid k H ((B.coord i).rTensor H t) ≠ 0 := by
    by_contra! h0
    exact ht ((TensorProduct.equivFinsuppOfBasisLeft B).injective (Finsupp.ext fun i ↦ by
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply, h0, map_zero, Finsupp.zero_apply]))
  obtain ⟨p, hp⟩ := h _ hi
  refine ⟨toConv p, fun h0 ↦ hp ?_⟩
  have key : p (TensorProduct.lid k H ((B.coord i).rTensor H t)) =
      B.coord i ((rationalPoint Ω (toConv p)).ofConv t) := by
    clear ht hi hp h0
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c a => simp [rationalPoint_tmul, mul_comm]
  rw [key, h0, map_zero]

end CurveTorsor
