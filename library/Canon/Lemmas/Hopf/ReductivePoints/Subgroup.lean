/-
A parametrised group of matrices as a closed subgroup scheme of an affine algebraic group.
-/
import Mathlib.RingTheory.HopfAlgebra.Quotient
import Mathlib.RingTheory.Smooth.Basic
import Canon.Lemmas.Hopf.GeometricPoints
import Canon.Lemmas.Hopf.ReductivePoints.Matrices

/-!
# Subgroup schemes with polynomial coordinate rings

Let `c` be a point matrix of an affine complex algebraic group `Spec H` and `ψ` a surjection of
`H` onto a polynomial ring whose points are those with matrix in a subgroup `U`.  The kernel of
`ψ` is a Hopf ideal, and it is normal on the points in every algebra if the group normalises
`U`: as both `H` and the polynomial ring are smooth, identities may be checked at complex points.

## Main results

* `HopfPoint.IsPointMatrix.isHopfIdeal_ker`: the kernel is a Hopf ideal.
* `HopfPoint.IsPointMatrix.conj_apply_eq_zero`: it is normal if `U` is.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfPoint

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- Pushing points forward along a map of algebras is a homomorphism. -/
def pushPoint {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    (f : R →ₐ[ℂ] R') : WithConv (H →ₐ[ℂ] R) →* WithConv (H →ₐ[ℂ] R') where
  toFun g := toConv (f.comp g.ofConv)
  map_one' := WithConv.ofConv_injective (AlgHom.ext fun _ => f.commutes _)
  map_mul' g h := by rw [AlgHom.comp_convMul_distrib]

/-- The value of a point pushed forward. -/
@[simp]
theorem pushPoint_apply {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    (f : R →ₐ[ℂ] R') (g : WithConv (H →ₐ[ℂ] R)) (x : H) :
    (pushPoint f g).ofConv x = f (g.ofConv x) :=
  rfl

namespace IsPointMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : Matrix ι ι H} (hc : IsPointMatrix c)
  {d : ℕ} {ψ : H →ₐ[ℂ] MvPolynomial (Fin d) ℂ} {U : Subgroup (GL ι ℂ)}
  (hU : ∀ g : WithConv (H →ₐ[ℂ] ℂ), (∀ x, ψ x = 0 → g.ofConv x = 0) ↔ hc.pointHom g ∈ U)

include hU

/-- A value of the polynomials gives a point in the subgroup. -/
theorem pointHom_aeval_comp_mem (v : Fin d → ℂ) :
    hc.pointHom (toConv ((MvPolynomial.aeval v).comp ψ)) ∈ U :=
  (hU _).1 fun x hx => by
    change MvPolynomial.aeval v (ψ x) = 0
    rw [hx, map_zero]

/-- The points of the kernel of `ψ` are the points of a Hopf ideal. -/
theorem isHopfIdeal_ker : (RingHom.ker ψ).IsHopfIdeal ℂ where
  counit_eq_zero x hx := (hU 1).2 (by rw [map_one]; exact one_mem U) x hx
  map_mkQ_comul_eq_zero x hx := by
    have hψ : Function.Exact ((RingHom.ker ψ).restrictScalars ℂ).subtype ψ.toLinearMap :=
      fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩
    let q : (H ⧸ (RingHom.ker ψ).restrictScalars ℂ) →ₗ[ℂ] MvPolynomial (Fin d) ℂ :=
      ((RingHom.ker ψ).restrictScalars ℂ).liftQ ψ.toLinearMap fun y hy => hy
    have hq : Function.Injective q := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ fun y hy => hy
    have hmap : ∀ z : H ⊗[ℂ] H, TensorProduct.map q q (TensorProduct.map
        ((RingHom.ker ψ).restrictScalars ℂ).mkQ ((RingHom.ker ψ).restrictScalars ℂ).mkQ z) =
          Algebra.TensorProduct.map ψ ψ z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    apply TensorProduct.map_injective_of_flat_flat _ _ hq hq
    rw [hmap, map_zero]
    have : Algebra.Smooth ℂ (MvPolynomial (Fin d) ℂ) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth (MvPolynomial (Fin d) ℂ)
        (MvPolynomial (Fin d) ℂ ⊗[ℂ] MvPolynomial (Fin d) ℂ) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth ℂ (MvPolynomial (Fin d) ℂ ⊗[ℂ] MvPolynomial (Fin d) ℂ) :=
      Algebra.Smooth.comp ℂ (MvPolynomial (Fin d) ℂ) _
    refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_
    let f : WithConv (H →ₐ[ℂ] ℂ) :=
      toConv ((e.comp Algebra.TensorProduct.includeLeft).comp ψ)
    let g : WithConv (H →ₐ[ℂ] ℂ) :=
      toConv ((e.comp Algebra.TensorProduct.includeRight).comp ψ)
    have hf : hc.pointHom f ∈ U := (hU f).1 fun y hy => by simp [f, hy]
    have hg : hc.pointHom g ∈ U := (hU g).1 fun y hy => by simp [g, hy]
    have hfg : hc.pointHom (f * g) ∈ U := by rw [map_mul]; exact mul_mem hf hg
    rw [← (hU (f * g)).2 hfg x hx, AlgHom.convMul_apply]
    change e (Algebra.TensorProduct.map ψ ψ (comul (R := ℂ) x)) = _
    induction comul (R := ℂ) x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, f, g,
        AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  antipode_mem x hx := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero]
    have h := (hU (toConv ((MvPolynomial.aeval v).comp ψ))⁻¹).2
      (by rw [map_inv]; exact inv_mem (pointHom_aeval_comp_mem hc hU v)) x hx
    exact h

/-- If the group normalises the subgroup, the kernel of `ψ` is normal on the points in every
algebra. -/
theorem conj_apply_eq_zero [Algebra.Smooth ℂ H] (hsurj : Function.Surjective ψ)
    (hnorm : ∀ g, ∀ u ∈ U, hc.pointHom g * u * (hc.pointHom g)⁻¹ ∈ U)
    {R : Type*} [CommRing R] [Algebra ℂ R] (g h : (WithConv (H →ₐ[ℂ] R))ˣ)
    (hh : ∀ x ∈ RingHom.ker ψ, h.val.ofConv x = 0) {x : H} (hx : x ∈ RingHom.ker ψ) :
    (g * h * g⁻¹).val.ofConv x = 0 := by
  let g₀ : (WithConv (H →ₐ[ℂ] H ⊗[ℂ] MvPolynomial (Fin d) ℂ))ˣ :=
    ofAlgHom Algebra.TensorProduct.includeLeft
  let h₀ : (WithConv (H →ₐ[ℂ] H ⊗[ℂ] MvPolynomial (Fin d) ℂ))ˣ :=
    ofAlgHom (Algebra.TensorProduct.includeRight.comp ψ)
  have h0 : (g₀ * h₀ * g₀⁻¹).val.ofConv x = 0 := by
    have : Algebra.Smooth ℂ (MvPolynomial (Fin d) ℂ) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth H (H ⊗[ℂ] MvPolynomial (Fin d) ℂ) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth ℂ (H ⊗[ℂ] MvPolynomial (Fin d) ℂ) :=
      Algebra.Smooth.comp ℂ H _
    refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_
    have he : e ((g₀ * h₀ * g₀⁻¹).val.ofConv x) =
        (Units.map (pushPoint e) (g₀ * h₀ * g₀⁻¹)).val.ofConv x := rfl
    rw [he, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    refine (hU _).2 ?_ x hx
    rw [map_mul, map_mul, map_inv]
    exact hnorm _ _ ((hU _).1 fun y hy => by simp [h₀, hy])
  let F : H ⊗[ℂ] MvPolynomial (Fin d) ℂ →ₐ[ℂ] R :=
    Algebra.TensorProduct.lift g.val.ofConv (AlgHom.liftOfSurjective ψ hsurj h.val.ofConv hh)
      fun _ _ => Commute.all _ _
  have hg : Units.map (pushPoint F) g₀ = g :=
    HopfPoint.ext fun y => by
      change F (g₀.val.ofConv y) = _
      simp [F, g₀]
  have hh' : Units.map (pushPoint F) h₀ = h :=
    HopfPoint.ext fun y => by
      change F (h₀.val.ofConv y) = _
      simp only [h₀, ofAlgHom_apply, AlgHom.comp_apply, F,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one,
        one_mul]
      exact AlgHom.liftOfSurjective_apply ψ hsurj h.val.ofConv hh y
  rw [← hg, ← hh', ← map_inv, ← map_mul, ← map_mul]
  change F ((g₀ * h₀ * g₀⁻¹).val.ofConv x) = 0
  rw [h0, map_zero]

end IsPointMatrix

end HopfPoint

end
