/-
Families of framed curves near a point.
-/
import Canon.FurtherTheorems.NormalTangle.Curves
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Families of framed curves near a point

A set in space and time that is near a point a smooth family of curves, with independent normal
vectors that depend continuously on the point.

## Main definitions

* `FurtherTheorems.IsFramedAt`

## Main statements

* `FurtherTheorems.IsFramedAt.preimage`: such a family may be pulled back.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems

section FramedAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
  {T T' : Set (E × ℝ)} {f f' : E × ℝ → ι → E} {y : E × ℝ}

/-- Near the point `y`, the set `T` is a family of curves, one at each time, with normal vectors. -/
structure IsFramedAt (T : Set (E × ℝ)) (f : E × ℝ → ι → E) (y : E × ℝ) : Prop where
  submersive : IsSubmersiveOnAt 2 T (LinearMap.snd ℝ E ℝ) ⊤ y
  continuousWithinAt : ContinuousWithinAt f T y
  linearIndependent : LinearIndependent ℝ (f y)
  inner_eq_zero (j : ι) {e : E} (he : IsTangent T y (e, 0)) : ⟪f y j, e⟫ = 0

namespace IsFramedAt

theorem mem (h : IsFramedAt T f y) : y ∈ T := h.submersive.1

/-- The property is local. -/
theorem congr (h : IsFramedAt T f y) {W : Set (E × ℝ)} (hW : IsOpen W) (hy : y ∈ W)
    (hT : T ∩ W = T' ∩ W) (hf : ∀ z ∈ T ∩ W, f' z = f z) : IsFramedAt T' f' y where
  submersive := h.submersive.congr_inter hW hy hT
  continuousWithinAt := by
    have h1 : ContinuousWithinAt f (T' ∩ W) y := hT ▸ h.continuousWithinAt.mono inter_subset_left
    refine (continuousWithinAt_inter (hW.mem_nhds hy)).1 (h1.congr (fun z hz => hf z (hT ▸ hz)) ?_)
    exact hf y ⟨h.mem, hy⟩
  linearIndependent := by rw [hf y ⟨h.mem, hy⟩]; exact h.linearIndependent
  inner_eq_zero j e he := by
    rw [hf y ⟨h.mem, hy⟩]
    exact h.inner_eq_zero j fun c F hF => he c F (hF.congr_inter hW hy hT)

variable [FiniteDimensional ℝ E]

/-- **Preimages.**  A family of framed curves may be pulled back along a family of maps that are
transverse to the curves, with the adjoints of their derivatives. -/
theorem preimage {Ψ : E × ℝ → E} {σ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hσ : ContDiff ℝ ∞ σ)
    (h : IsFramedAt T f (Ψ y, σ y.2))
    (ht : ∀ w : E, ∃ w' e : E, IsTangent T (Ψ y, σ y.2) (e, 0) ∧ w = fderiv ℝ Ψ y (w', 0) + e) :
    IsFramedAt {z | (Ψ z, σ z.2) ∈ T} (fun z j => ContinuousLinearMap.adjoint
      ((fderiv ℝ Ψ z).comp (ContinuousLinearMap.inl ℝ E ℝ)) (f (Ψ z, σ z.2) j)) y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set Φ : E × ℝ → E × ℝ := fun z => (Ψ z, σ z.2) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := hΨ.prodMk (hσ.comp contDiff_snd)
  have hdΦ : ∀ w : E, fderiv ℝ Φ y (w, 0) = (fderiv ℝ Ψ y (w, 0), 0) := fun w => by
    have h1 := ((hΨ.differentiable (by simp) y).hasFDerivAt.prodMk
      ((hσ.differentiable (by simp) y.2).hasFDerivAt.comp y
        (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ) (p := y)))).fderiv
    have h2 : fderiv ℝ Φ y = _ := h1
    rw [h2]
    simp
  obtain ⟨hy, c, F, hc, hF, -, honto⟩ := id h.submersive
  have hd : ∀ z, fderiv ℝ (F ∘ Φ) y z = fderiv ℝ F (Φ y) (fderiv ℝ Φ y z) := fun z => by
    rw [fderiv_comp y (hF.1.differentiable (by simp) _) (hΦ.differentiable (by simp) _)]
    rfl
  have hsurj : ∀ α, ∃ w : E, fderiv ℝ (F ∘ Φ) y (w, 0) = α := fun α => by
    obtain ⟨⟨e, s⟩, he⟩ := hF.2.1 α
    obtain ⟨⟨t, s'⟩, ht', hs'⟩ := honto s trivial
    obtain rfl : s' = s := hs'
    obtain ⟨w', e', he', hw⟩ := ht (e - t)
    refine ⟨w', ?_⟩
    have h1 : ((fderiv ℝ Ψ y (w', 0), 0) : E × ℝ) = (e, s') - (t, s') - (e', 0) := by
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, hw]
      simp
    rw [hd, hdΦ, h1, map_sub, map_sub, he, ht', he' c F hF, sub_zero, sub_zero]
  have hF' : IsLocalEquation {z | (Ψ z, σ z.2) ∈ T} y (F ∘ Φ) := by
    obtain ⟨hFs, -, U, hU, hyU, hTU⟩ := hF
    refine ⟨hFs.comp hΦ, fun α => (hsurj α).imp' (fun w => (w, 0)) fun _ h => h, Φ ⁻¹' U,
      hU.preimage hΦ.continuous, hyU, ?_⟩
    ext z
    have := Set.ext_iff.1 hTU (Φ z)
    simpa using this
  refine ⟨⟨hy, c, F ∘ Φ, hc, hF', fun _ _ => trivial, fun r _ => ?_⟩, ?_, ?_, fun j e he => ?_⟩
  · obtain ⟨w, hw⟩ := hsurj (-fderiv ℝ (F ∘ Φ) y (0, r))
    refine ⟨(w, r), ?_, rfl⟩
    rw [show ((w, r) : E × ℝ) = (w, 0) + (0, r) by simp, map_add, hw, neg_add_cancel]
  · refine continuousWithinAt_pi.2 fun j => ?_
    have h1 : ContinuousWithinAt (fun z => f (Φ z) j) {z | (Ψ z, σ z.2) ∈ T} y :=
      (continuousWithinAt_pi.1 h.continuousWithinAt j).comp
        (f := Φ) hΦ.continuous.continuousWithinAt fun _ hz => hz
    have h2 : Continuous fun z => ContinuousLinearMap.adjoint
        ((fderiv ℝ Ψ z).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      (LinearIsometryEquiv.continuous _).comp
        ((hΨ.continuous_fderiv (by simp)).clm_comp continuous_const)
    exact h2.continuousWithinAt.clm_apply h1
  · refine h.linearIndependent.map (f := (ContinuousLinearMap.adjoint
      ((fderiv ℝ Ψ y).comp (ContinuousLinearMap.inl ℝ E ℝ))).toLinearMap) ?_
    rw [Submodule.disjoint_def]
    intro v hv hv0
    refine ext_inner_right ℝ fun w => ?_
    obtain ⟨w', e, he, rfl⟩ := ht w
    have h1 : ⟪v, e⟫ = 0 := by
      refine Submodule.span_induction (p := fun v _ => ⟪v, e⟫ = 0) ?_ (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hv
      rintro _ ⟨j, rfl⟩
      exact h.inner_eq_zero j he
    have h2 : ⟪v, fderiv ℝ Ψ y (w', 0)⟫ = 0 := by
      have h3 := ContinuousLinearMap.adjoint_inner_left
        ((fderiv ℝ Ψ y).comp (ContinuousLinearMap.inl ℝ E ℝ)) w' v
      have h4 : ContinuousLinearMap.adjoint
        ((fderiv ℝ Ψ y).comp (ContinuousLinearMap.inl ℝ E ℝ)) v = 0 := hv0
      rw [h4, inner_zero_left] at h3
      exact h3.symm
    rw [inner_add_right, h1, h2, add_zero, inner_zero_left]
  · rw [ContinuousLinearMap.adjoint_inner_left]
    refine h.inner_eq_zero j ?_
    refine hF.isTangent h.mem ?_
    have := he c _ hF'
    rwa [hd, hdΦ] at this

end IsFramedAt

end FramedAt

end FurtherTheorems
