/-
Connections that reduce to the trivial one.
-/
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderClasses

/-!
# Connections with trivial reduction

For a smooth group and a square-zero surjection of algebras, a torsor with connection on a chart
whose reduction has a horizontal trivialisation has a trivialisation lifting it, in which its
form reduces to zero.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_isConnectionForm_of_reduction`
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H A R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R' →ₐ[k] R}

/-- A connection whose reduction is the trivial one has a trivialisation lifting that of the
reduction, in which its form reduces to zero. -/
theorem exists_isConnectionForm_of_reduction [Algebra.Smooth k H] (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) {T : AffineTorsor k H (R' ⊗[k] A)}
    {T₀ : AffineTorsor k H (R ⊗[k] A)} (r : Hom (chartReduction A f) T T₀)
    {δ : Derivation k T.A T.A} (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)
    {δ₀ : Derivation k T₀.A T₀.A} (hr : ∀ a, r.toAlgHom (δ a) = δ₀ (r.toAlgHom a))
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] A)) (unit k H) T₀}
    (hφ₀ : IsConnectionForm δ₀.toLinearMap φ₀ 0) :
    ∃ (φ : Hom (Algebra.ofId k (R' ⊗[k] A)) (unit k H) T) (ξ : TangentVector k H (R' ⊗[k] A)),
      r.toAlgHom.comp φ.toAlgHom = φ₀.toAlgHom ∧ IsConnectionForm δ.toLinearMap φ ξ.form ∧
        AlgHom.convMap H (chartReduction A f) ξ.form = 0 := by
  have hq : Function.Surjective (chartReduction A f) :=
    TensorProduct.map_surjective hsurj Function.surjective_id
  have hker : IsNilpotent (RingHom.ker (chartReduction A f).toRingHom) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy ↦ (Ideal.mem_bot).2 (mul_eq_zero_of_chartReduction_eq_zero f hf
      (RingHom.mem_ker.1 hx) (RingHom.mem_ker.1 hy))
  obtain ⟨φ, hφ⟩ := exists_lift_trivialisation hq hker r φ₀
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_isConnectionForm δ hδ φ
  refine ⟨φ, ξ, hφ, hξ, WithConv.ofConv_injective (LinearMap.ext fun a ↦ T₀.injective_baseMap ?_)⟩
  -- push the equation of the form to the reduction
  have h := congrArg (AlgHom.convMap H r.toAlgHom) hξ
  rw [map_mul] at h
  have hl : AlgHom.convMap H r.toAlgHom (derivForm δ.toLinearMap
      (pointForm (homPoint φ : WithConv (H →ₐ[k] T.A)))) = 0 := by
    refine WithConv.ofConv_injective (LinearMap.ext fun b ↦ ?_)
    show r.toAlgHom (δ (φ.toAlgHom b)) = 0
    rw [hr, show r.toAlgHom (φ.toAlgHom b) = φ₀.toAlgHom b from DFunLike.congr_fun hφ b]
    show δ₀.toLinearMap (φ₀.toAlgHom b) = 0
    rw [hφ₀.apply, map_zero, zero_mul, ofConv_zero, LinearMap.zero_apply]
  have hb : AlgHom.convMap H r.toAlgHom (AlgHom.convMap H T.baseMap ξ.form) =
      AlgHom.convMap H T₀.baseMap (AlgHom.convMap H (chartReduction A f) ξ.form) :=
    WithConv.ofConv_injective (LinearMap.ext fun b ↦ r.map_algebraMap _)
  rw [hl, hb, convMap_pointForm, show r.toAlgHom.comp (homPoint φ : WithConv (H →ₐ[k] T.A)).ofConv =
    (homPoint φ₀ : WithConv (H →ₐ[k] T₀.A)).ofConv from hφ] at h
  have h0 := mul_pointForm_injective (homPoint φ₀) ((zero_mul _).trans h)
  rw [ofConv_zero, LinearMap.zero_apply, map_zero]
  exact (LinearMap.congr_fun (congrArg WithConv.ofConv h0) a).symm

end LanglandsStatement.ProjectiveLine

end
