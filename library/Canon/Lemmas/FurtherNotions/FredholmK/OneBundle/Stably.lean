import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Double
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Subspace

/-!
# Stable homotopy on bundles with separable fibre

Two Fredholm families with separable fibres that have one class are homotopic, up to isomorphism,
when infinitely many exchanges are added to both.

## Main results

* `FurtherNotions.TwistedFredholm.isIso_of_subbundle`: a family and a separable subbundle of its sum
  with involutions become isomorphic.
* `FurtherNotions.TwistedFredholm.isHomotopic_of_mk_eq`: the statement above.
-/

noncomputable section

open KTheory TopologicalSpace
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

open HilbertSum TwistedHilbertBundle

namespace TwistedFredholm

variable {τ : EquivariantTwist} [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)]
  {P P' R : TwistedFredholm τ}

/-- A separable subbundle of the sum of a family and a family of involutions that contains the first
summand is isomorphic to this summand when infinitely many exchanges are added to both. -/
lemma isIso_of_subbundle (hR : R.IsInvolution) {K : TwistedHilbertBundle τ} {F : K.OddFredholm}
    {f : K.Iso (P.bundle.prod R.bundle)}
    (hf : ∀ x v, f.toFun x (F.toFun x v) = (P.operator.prod R.operator).toFun x (f.toFun x v))
    {E : K.Subspace} [SeparableSpace E.carrier]
    (hF : ∀ x, ∀ v ∈ E.carrier, F.toFun x v ∈ E.carrier)
    (hE : ∀ x v, f.inv x (inl P.bundle.fiber R.bundle.fiber v) ∈ E.carrier) :
    (prod ⟨E.bundle, E.family F hF⟩ (involutions τ)).IsIso (P.prod (involutions τ)) := by
  have hsep : SeparableSpace E.bundle.fiber := inferInstanceAs (SeparableSpace E.carrier)
  let η : C(τ.space, P.bundle.fiber →L[ℂ] E.bundle.fiber) :=
    ⟨fun x => E.carrier.orthogonalProjectionOnto ∘L f.inv x ∘L inl P.bundle.fiber R.bundle.fiber,
      continuous_const.clm_comp (f.symm.toFun.continuous.clm_comp continuous_const)⟩
  have hη (x v) : (show E.carrier from η x v).1 = f.inv x (inl P.bundle.fiber R.bundle.fiber v) :=
    congrArg Subtype.val (E.carrier.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hE x v⟩)
  have hη₁ : P.bundle.IsEven E.bundle η := by
    refine ⟨fun e x v => Subtype.ext ((hη _ _).trans ?_), fun x v =>
      Subtype.ext ((hη _ _).trans ?_)⟩
    · rw [← map_inl (P.bundle.op e x) (R.bundle.op e x)]
      exact (f.symm.map_op e x _).trans ((congrArg _ (hη x v).symm).trans
        (E.coe_cut (E.op_mem e x) _).symm)
    · rw [← mapC_inl (P.bundle.grading x) (R.bundle.grading x)]
      exact (f.symm.map_grading x _).trans ((congrArg _ (hη x v).symm).trans
        (E.coe_cutC (E.grading_mem x) _).symm)
  have hηF (x v) : (E.family F hF).toFun x (η x v) = η x (P.operator.toFun x v) := by
    refine Subtype.ext ((E.coe_cutC (hF x) _).trans ((congrArg _ (hη x v)).trans (Eq.trans ?_
      (hη x _).symm)))
    rw [← mapC_inl (P.operator.toFun x) (R.operator.toFun x)]
    refine f.injective x ((hf x _).trans ?_)
    rw [f.apply_inv, f.apply_inv]
    rfl
  have hη₂ (x v) : ‖η x v‖ = ‖v‖ := by
    show ‖(show E.carrier from η x v).1‖ = ‖v‖
    rw [hη]
    exact (f.symm.norm_map x _).trans (norm_inl v)
  have hF₂ (x v) (hv : ∀ w, ⟪η x w, v⟫_ℂ = 0) :
      (E.family F hF).toFun x ((E.family F hF).toFun x v) = v := by
    refine Subtype.ext ((E.coe_cutC (hF x) _).trans ((congrArg _ (E.coe_cutC (hF x) v)).trans ?_))
    refine f.injective x ?_
    rw [hf, hf]
    have h₀ : WithLp.fst (f.toFun x (show E.carrier from v).1) = 0 := by
      refine ext_inner_left ℂ fun w => ?_
      have e₁ := hv w
      have e₂ : ⟪η x w, v⟫_ℂ = ⟪inl P.bundle.fiber R.bundle.fiber w,
          f.toFun x (show E.carrier from v).1⟫_ℂ :=
        (congrArg (inner ℂ · (show E.carrier from v).1) (hη x w)).trans
          (ContinuousLinearMap.adjoint_inner_left _ _ _)
      rw [e₁, WithLp.prod_inner_apply] at e₂
      rw [inner_zero_right]
      exact (e₂.trans ((congrArg _ (inner_zero_left _)).trans (add_zero _))).symm
    refine sum_ext ((fst_mapC _ _ _).trans ((congrArg _ ((fst_mapC _ _ _).trans
      ((congrArg _ h₀).trans (map_zero _)))).trans ((map_zero _).trans h₀.symm))) ?_
    exact (snd_mapC _ _ _).trans ((congrArg _ (snd_mapC _ _ _)).trans (DFunLike.congr_fun (hR x) _))
  obtain ⟨κ, hκ, hκ₁⟩ := exists_complement hη₁ hη₂ hηF hF₂
  exact hκ.isIso swap_mul_self hηF hκ₁

/-- **Families with separable fibres that have one class are homotopic, up to isomorphism, when
infinitely many exchanges are added.** -/
theorem isHomotopic_of_mk_eq [CompactSpace τ.space] [SeparableSpace P.bundle.fiber]
    [SeparableSpace P'.bundle.fiber] (h : FredholmK.mk P = FredholmK.mk P') :
    (P.prod (involutions τ)).IsHomotopic (P'.prod (involutions τ)) := by
  have : τ.kernel.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨R, R', Q, Q', hR, hR', h₁, h₂, K, F, hF, rfl, rfl⟩ := FredholmK.mk_eq_mk_iff.1 h
  obtain ⟨f, hf⟩ := isDirectSum_iff.1 h₁
  obtain ⟨f', hf'⟩ := isDirectSum_iff.1 h₂
  have hC := isSeparable_range_of_separableSpace (f.symm.toFun.continuous.clm_comp
    (continuous_const (y := inl P.bundle.fiber R.bundle.fiber)))
  have hC' := isSeparable_range_of_separableSpace (f'.symm.toFun.continuous.clm_comp
    (continuous_const (y := inl P'.bundle.fiber R'.bundle.fiber)))
  obtain ⟨E, hs, hE, hE'⟩ := K.exists_subspace (isCompact_range hF).isSeparable (hC.union hC')
  have hG (t x) := hE' _ ⟨(t, x), rfl⟩
  have h₃ : Homotopic ⟨E.bundle, E.family (F 0) (hG 0)⟩ ⟨E.bundle, E.family (F 1) (hG 1)⟩ :=
    ⟨E.bundle, fun t => E.family (F t) (hG t), E.continuous_cutC.comp hF, rfl, rfl⟩
  exact (isIso_of_subbundle hR hf (hG 0)
    fun x v => hE (Or.inl ⟨(x, v), rfl⟩)).symm.isHomotopic.trans ((h₃.isHomotopic.prod_left _).trans
      (isIso_of_subbundle hR' hf' (hG 1) fun x v => hE (Or.inr ⟨(x, v), rfl⟩)).isHomotopic)

end TwistedFredholm

end FurtherNotions
