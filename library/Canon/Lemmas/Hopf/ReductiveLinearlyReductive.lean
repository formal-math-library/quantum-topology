/-
Reductive affine algebraic groups over the complex numbers are linearly reductive.
-/
import Canon.Lemmas.Hopf.ReductivePoints.Reductive
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.LinearAlgebraicGroup.CompleteReducibility

/-!
# Reductive groups are linearly reductive

The points of a reductive affine complex algebraic group form a reductive group of matrices, and a
finite-dimensional stable submodule of the regular comodule is a rational representation of it.
So stable submodules have stable complements, as this may be checked at the points.

## Main results

* `HopfAlgebra.IsReductive.hasStableComplements`: complete reducibility of the regular comodule.
-/

noncomputable section

open TensorProduct WithConv

namespace HopfAlgebra

/-- **A reductive complex group is linearly reductive**: in a finite-dimensional stable submodule
of its regular comodule every stable submodule has a stable complement. -/
theorem IsReductive.hasStableComplements {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    (h : HopfAlgebra.IsReductive ℂ H) : RightComodule.HasStableComplements ℂ H := by
  have : Algebra.Smooth ℂ H := h.1
  intro W N hfin hW hN hNW
  obtain ⟨m, c, hc⟩ := HopfPoint.exists_isPointMatrix (H := H)
  -- a stable submodule is invariant under the points
  have hinv : ∀ {U : Submodule ℂ H}, (RightComodule.self ℂ H).IsStable U →
      ∀ (g : WithConv (H →ₐ[ℂ] ℂ)), ∀ x ∈ U,
        (RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap x ∈ U := by
    intro U hU g x hx
    obtain ⟨z, hz⟩ := hU x hx
    rw [RightComodule.reynolds_apply, ← hz, RightComodule.rid_lTensor_rTensor]
    exact Submodule.coe_mem _
  let T : WithConv (H →ₐ[ℂ] ℂ) → Module.End ℂ W := fun g =>
    ((RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap).restrict (hinv hW g)
  have hT : ∀ g (w : W),
      (T g w : H) = (RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap (w : H) :=
    fun g w => rfl
  let ρ : WithConv (H →ₐ[ℂ] ℂ) →* Module.End ℂ W :=
    { toFun := T
      map_one' := LinearMap.ext fun w => Subtype.ext (sub_eq_zero.1 (by
        refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_
        rw [map_sub, hT, show e = (toConv e).ofConv from rfl, HopfPoint.apply_reynolds_self,
          mul_one]
        exact sub_self _))
      map_mul' := fun f g => LinearMap.ext fun w => Subtype.ext (sub_eq_zero.1 (by
        refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_
        rw [map_sub, Module.End.mul_apply, hT, hT, hT, show e = (toConv e).ofConv from rfl,
          HopfPoint.apply_reynolds_self, HopfPoint.apply_reynolds_self,
          HopfPoint.apply_reynolds_self, mul_assoc, sub_self])) }
  let e : WithConv (H →ₐ[ℂ] ℂ) ≃* hc.pointGroup :=
    MonoidHom.ofInjective hc.pointHom_injective
  let R : Representation ℂ hc.pointGroup W := ρ.comp e.symm.toMonoidHom
  have hR : LinearAlgebraicGroup.IsRational hc.pointGroup R := by
    intro v φ
    obtain ⟨z, hz⟩ := hW _ v.2
    obtain ⟨f, hf, hfa⟩ := hc.exists_regular (TensorProduct.lid ℂ H (φ.rTensor H z))
    refine ⟨f, hf, fun g => ?_⟩
    have hg : hc.pointHom (e.symm g) = g := congrArg Subtype.val (e.apply_symm_apply g)
    rw [← hg, ← hfa]
    have hv : T (e.symm g) v =
        TensorProduct.rid ℂ W ((e.symm g).ofConv.toLinearMap.lTensor W z) := Subtype.ext (by
      rw [hT, RightComodule.reynolds_apply, ← hz, RightComodule.rid_lTensor_rTensor]
      rfl)
    change φ (T (e.symm g) v) = _
    rw [hv]
    clear hz hv hfa
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨S', hS', hcompl⟩ := (hc.isReductive_pointGroup h).exists_isCompl hR
    (S := N.comap W.subtype) fun g v hv => hinv hN _ v hv
  have hmap : Submodule.map W.subtype (N.comap W.subtype) = N := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hNW]
  refine ⟨Submodule.map W.subtype S', RightComodule.isStable_of_forall_point ?_, ?_, ?_⟩
  · rintro g _ ⟨v, hv, rfl⟩
    refine ⟨R (e (toConv g)) v, hS' _ v hv, ?_⟩
    change (T (e.symm (e (toConv g))) v : H) = _
    rw [MulEquiv.symm_apply_apply, hT]
    rfl
  · rw [← hmap, ← Submodule.map_inf _ W.injective_subtype, hcompl.inf_eq_bot, Submodule.map_bot]
  · rw [← hmap, ← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_subtype_top]

end HopfAlgebra

end
