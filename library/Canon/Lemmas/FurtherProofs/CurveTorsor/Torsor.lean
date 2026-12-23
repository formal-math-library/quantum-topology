/-
Torsors over the function field of a curve.
-/
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.FurtherProofs.CurveTorsor.Steinberg

/-!
# Torsors over the function field of a curve

A torsor under a group has a point over an algebraic closure of a field `K`. The conjugates of the
point differ from it by a cocycle of the Galois group. If the cocycles are trivial, the torsor has a
point over `K`. For a connected semisimple group this holds over the function field of a curve.

## Main definitions

* `CurveTorsor.extendPoint`: points of the group over an extension of the field.

## Main results

* `CurveTorsor.exists_algHom_of_forall_cocycle`: the case of trivial cocycles.
* `CurveTorsor.exists_algHom_of_isTorsor`: semisimple groups.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv Module RightComodule
open scoped Topology

universe u

namespace CurveTorsor

section Extension

variable {k Ω H : Type*} [Field k] [Field Ω] [Algebra k Ω] [CommRing H] [HopfAlgebra k H]

/-- The points over `Ω` as points of the extended group. -/
def extendPoint : WithConv (H →ₐ[k] Ω) ≃* WithConv (Ω ⊗[k] H →ₐ[Ω] Ω) :=
  MulEquiv.symm
    { toFun g := toConv ((g.ofConv.restrictScalars k).comp Algebra.TensorProduct.includeRight)
      invFun g := toConv (Algebra.TensorProduct.lift (AlgHom.id Ω Ω) g.ofConv fun _ _ => .all _ _)
      left_inv g := point_ext fun a => by simp
      right_inv g := ofConv_injective (AlgHom.ext fun a => by simp)
      map_mul' g h := ofConv_injective (AlgHom.ext fun a => LinearMap.congr_fun (congrArg ofConv
        (restrict_mul (toConv g.ofConv.toLinearMap) (toConv h.ofConv.toLinearMap))) a) }

/-- The values of an extended point at the functions over `k`. -/
@[simp]
theorem extendPoint_apply (g : WithConv (H →ₐ[k] Ω)) (a : H) :
    (extendPoint g).ofConv (1 ⊗ₜ a) = g.ofConv a := by
  simp [extendPoint]

/-- The actions of an automorphism of `Ω` on the two kinds of points agree. -/
theorem twistPoint_extendPoint (σ : Ω ≃ₐ[k] Ω) (g : WithConv (H →ₐ[k] Ω)) :
    twistPoint σ (extendPoint g) = extendPoint (toConv ((σ : Ω →ₐ[k] Ω).comp g.ofConv)) :=
  point_ext fun a => by simp

end Extension

section Descent

variable {k K H A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field K] [CharZero K] [Algebra k K] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] {P : RightComodule k H B} {hP : P.IsAlgebraCoaction}
  [Algebra A K] [IsScalarTower k A K]

/-- **Torsors have points** over a field of characteristic zero over which the cocycles of the
Galois group with values in the group are trivial. -/
theorem exists_algHom_of_forall_cocycle (hT : hP.IsTorsor A)
    (h : ∀ (c : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
        WithConv (H →ₐ[k] AlgebraicClosure K))
      (S : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →
        (AlgebraicClosure K →ₐ[k] AlgebraicClosure K)), (∀ σ a, S σ a = σ a) →
      (∀ σ τ, c (σ * τ) = c σ * toConv ((S σ).comp (c τ).ofConv)) →
        (∀ᶠ σ in 𝓝 1, c σ = 1) → ∃ g, ∀ σ, c σ * toConv ((S σ).comp g.ofConv) = g) :
    Nonempty (B →ₐ[A] K) := by
  let Ω := AlgebraicClosure K
  have : IsGalois K Ω := ⟨⟩
  have := hT.faithfullyFlat
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have := hT.finitePresentation
  -- a point over the algebraic closure
  obtain ⟨p, hp⟩ : ∃ p : B →ₐ[k] Ω, ∀ a, p (algebraMap A B a) = algebraMap A Ω a := by
    have : Nontrivial (Ω ⊗[A] B) := Module.FaithfullyFlat.rTensor_nontrivial A B Ω
    obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := Ω) (B := Ω ⊗[A] B)
    let p : B →ₐ[A] Ω := (z.restrictScalars A).comp Algebra.TensorProduct.includeRight
    exact ⟨p.restrictScalars k, p.commutes⟩
  let S (σ : Ω ≃ₐ[K] Ω) : Ω →ₐ[k] Ω := (σ.restrictScalars k : Ω ≃ₐ[k] Ω)
  have hSp (σ a) : p (algebraMap A B a) = (S σ).comp p (algebraMap A B a) := by
    rw [AlgHom.comp_apply, hp, IsScalarTower.algebraMap_apply A K Ω]
    exact (σ.commutes _).symm
  let c (σ : Ω ≃ₐ[K] Ω) := hT.translation p ((S σ).comp p) (hSp σ)
  have hc (σ) : hP.act p (c σ) = (S σ).comp p := hT.act_translation _ _ (hSp σ)
  obtain ⟨g, hg⟩ := h c S (fun _ _ => rfl)
    (fun σ τ => by
      refine (hT.eq_translation (hSp _) ?_).symm
      rw [← hP.act_act, hc]
      exact (hP.comp_act (S σ) p (c τ)).symm.trans (congrArg (S σ).comp (hc τ)))
    (by
      obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A B).out
      have h : ∀ᶠ σ : Ω ≃ₐ[K] Ω in 𝓝 1, ∀ b ∈ s, σ (p b) = p b :=
        (Filter.eventually_all_finset s).2 fun b _ => eventually_apply_eq _
      refine h.mono fun σ hσ => (hT.eq_translation (hSp σ) ?_).symm
      rw [hP.act_one]
      refine AlgHom.ext fun b => ?_
      have hb : b ∈ Algebra.adjoin A (s : Set B) := hs ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem b hb => exact (hσ b hb).symm
      | algebraMap a => exact hSp σ a
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb])
  let t := hP.act p g
  have ht (σ : Ω ≃ₐ[K] Ω) : (S σ).comp t = t :=
    (hP.comp_act (S σ) p _).trans (by rw [← hc, hP.act_act, hg])
  choose r hr using fun b => (InfiniteGalois.mem_range_algebraMap_iff_fixed (t b)).2
    fun σ : Ω ≃ₐ[K] Ω => AlgHom.congr_fun (ht σ) b
  have hinj := (algebraMap K Ω).injective
  exact ⟨{
    toFun := r
    map_one' := hinj (by rw [hr, map_one, map_one])
    map_mul' := fun a b => hinj (by rw [hr, map_mul, map_mul, hr, hr])
    map_zero' := hinj (by rw [hr, map_zero, map_zero])
    map_add' := fun a b => hinj (by rw [hr, map_add, map_add, hr, hr])
    commutes' := fun a => hinj (by
      rw [hr, ← IsScalarTower.algebraMap_apply]
      exact (hP.act_algebraMap hT.isInvariantOver p _ a).trans (hp a)) }⟩

/-- **Torsors over the function field of a curve have points.** -/
theorem exists_algHom_of_isTorsor [CharZero k] [IsAlgClosed k] [CurveField.IsCurveField k K]
    [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hT : hP.IsTorsor A) : Nonempty (B →ₐ[A] K) := by
  refine exists_algHom_of_forall_cocycle hT fun c S hS hc h1 => ?_
  have hcS (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (g : WithConv (H →ₐ[k] AlgebraicClosure K)) : twistPoint (σ.restrictScalars k)
        (extendPoint g) = extendPoint (toConv ((S σ).comp g.ofConv)) :=
    point_ext fun a => by simp [hS]
  obtain ⟨g, hg⟩ := exists_eq_mul_inv_twistPoint (k := k) (K := K) (H := H)
    (c := fun σ => extendPoint (c σ)) (fun σ τ => by rw [hc, hcS, map_mul])
    (h1.mono fun σ h => by rw [h, map_one])
  obtain ⟨g, rfl⟩ := extendPoint.surjective g
  exact ⟨g, fun σ => extendPoint.injective (by rw [map_mul, hg, ← hcS, inv_mul_cancel_right])⟩

end Descent

end CurveTorsor

end
