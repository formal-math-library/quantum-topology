/-
The Kauffman–Radford criterion for a ribbon element of the Drinfeld double of a
finite-dimensional Hopf algebra.
-/
import Canon.Lemmas.Hopf.DoubleBalancing
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleIntegral
import Canon.Lemmas.Hopf.DrinfeldGroupLikeIntegral
import Canon.Lemmas.Hopf.RadfordFourth

/-!
# Ribbon elements of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field, with distinguished character `α` and
distinguished group-like element `g` from a right integral on `H`. In the Drinfeld double `D(H)`
the element `u S(u)⁻¹` is `α g`, and a group-like element `β b` conjugates `h` in `H` to
`b (β ⇀ h ↼ β⁻¹) b⁻¹`. An element that does so to `S²` also does it on the linear forms, since
both automorphisms fix the R-matrix. Hence `D(H)` has a ribbon element exactly when there are
square roots `l` of `g` and `β` of `α` with `S² h = l (β ⇀ h ↼ β⁻¹) l⁻¹`.

## Main results

* `Hopf.DrinfeldDouble.drinfeldElement_mul_inverse_antipode_eq`: `u S(u)⁻¹ = α g`.
* `Hopf.DrinfeldDouble.isPivotalElem_iff_antipode_antipode_inr`: pivotality is decided on `H`.
* `Hopf.DrinfeldDouble.exists_isRibbonElement_iff_exists_sqrt`: the criterion of Kauffman and Radford.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

noncomputable section

namespace Hopf

namespace Dual

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- An algebra homomorphism to the ground field is a group-like linear form. -/
theorem isGroupLikeElem_of_algHom (β : H →ₐ[k] k) :
    IsGroupLikeElem k ((linearEquiv k H).symm β.toLinearMap) := by
  refine ⟨?_, ?_⟩
  · exact (counit_apply k H _).trans ((linearEquiv_symm_apply _ 1).trans (map_one β))
  · refine (comul_eq_iff k H _ _).2 fun x y => ?_
    rw [dualDistrib_tmul, linearEquiv_symm_apply, linearEquiv_symm_apply, linearEquiv_symm_apply]
    exact (map_mul β x y).symm

/-- A group-like linear form is an algebra homomorphism to the ground field. -/
theorem exists_algHom_of_isGroupLikeElem {β : Dual k H} (hβ : IsGroupLikeElem k β) :
    ∃ f : H →ₐ[k] k, (linearEquiv k H).symm f.toLinearMap = β :=
  ⟨AlgHom.ofLinearMap (linearEquiv k H β) (apply_one_of_isGroupLikeElem hβ)
    (apply_mul_of_isGroupLikeElem hβ), Dual.ext fun _ => rfl⟩

omit [FiniteDimensional k H] in
/-- Two characters have the convolution product given by the dual algebra. -/
theorem linearEquiv_symm_mul (f g : H →ₗ[k] k) :
    (linearEquiv k H).symm f * (linearEquiv k H).symm g =
      (linearEquiv k H).symm (toConv f * toConv g : WithConv (H →ₗ[k] k)).ofConv :=
  rfl

end Dual

namespace DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- `∑ x₁ Φ(x₂) = Φ(x) α g` on the double, for `Φ (f h) = f(Λ) μ(h)` with `Λ a = α(a) Λ` and
`∑ h₁ μ(h₂) = μ(h) g`. -/
theorem hitLeft_pairingForm {μ : H →ₗ[k] k} {Λ g : H} {α : H →ₐ[k] k}
    (hα : ∀ a : H, Λ * a = α a • Λ) (hg : ∀ h : H, hitLeft k μ h = μ h • g)
    (x : DrinfeldDouble k H) :
    hitLeft k (pairingForm k H μ Λ) x = pairingForm k H μ Λ x •
      (inl k H ((Dual.linearEquiv k H).symm α.toLinearMap) * inr k H g) := by
  let p : Dual k H →ₗ[k] k := Module.Dual.eval k H Λ ∘ₗ (Dual.linearEquiv k H).toLinearMap
  have key : ∀ (t : Dual k H ⊗[k] Dual k H) (u : H ⊗[k] H),
      TensorProduct.rid k (DrinfeldDouble k H) ((pairingForm k H μ Λ).lTensor (DrinfeldDouble k H)
          (TensorProduct.map (inl k H) (inl k H) (TensorProduct.comm k _ _ t) *
            TensorProduct.map (inr k H) (inr k H) u)) =
        inl k H (TensorProduct.lid k (Dual k H) (p.rTensor (Dual k H) t)) *
          inr k H (TensorProduct.rid k H (μ.lTensor H u)) := by
    intro t u
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, add_mul, ha, hc]
    | tmul a c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [map_add, mul_add, hy, hz]
      | tmul y z =>
        have hp : p a = a Λ := rfl
        simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          TensorProduct.rid_tmul, TensorProduct.lid_tmul, map_smul, smul_mul_smul_comm, hp]
        rw [pairingForm_inl_mul_inr]
  have hp : ∀ f : Dual k H, TensorProduct.lid k (Dual k H) (p.rTensor (Dual k H)
      (Dual.comul k H f)) = f Λ • (Dual.linearEquiv k H).symm α.toLinearMap := by
    intro f
    refine Dual.ext fun y => ?_
    have h1 : ∀ t : Dual k H ⊗[k] Dual k H,
        (TensorProduct.lid k (Dual k H) (p.rTensor (Dual k H) t)) y =
          Dual.dualDistrib k H t (Λ ⊗ₜ[k] y) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, LinearMap.add_apply, Dual.add_apply, ha, hc]
      | tmul a c => rfl
    rw [h1, Dual.dualDistrib_comul_tmul, hα, Dual.smul_apply, Dual.linearEquiv_symm_apply,
      ← Dual.linearEquiv_apply, map_smul, smul_eq_mul, Dual.linearEquiv_apply, mul_comm]
    rfl
  refine induction_inl_mul_inr k H (p := fun x => hitLeft k (pairingForm k H μ Λ) x =
      pairingForm k H μ Λ x •
        (inl k H ((Dual.linearEquiv k H).symm α.toLinearMap) * inr k H g)) ?_ ?_ ?_ x
  · simp only [map_zero, zero_smul]
  · intro x y hx hy
    simp only [map_add, add_smul, hx, hy]
  · intro f h
    have hh : TensorProduct.rid k H (μ.lTensor H (Coalgebra.comul h)) = μ h • g := hg h
    rw [hitLeft, LinearMap.comp_apply, LinearMap.comp_apply, Bialgebra.comul_mul, comul_def,
      comul_inl, comul_inr, LinearEquiv.coe_coe, key, hp, hh, map_smul, map_smul,
      smul_mul_smul_comm, pairingForm_inl_mul_inr]

/-- **`u S(u)⁻¹ = α g` in the double**, for the distinguished character `α` and the distinguished
group-like element `g` of a right integral. -/
theorem drinfeldElement_mul_inverse_antipode_eq {α : H →ₐ[k] k} {g : H}
    (hα : IsDistinguishedCharacter k α) (hg : IsRightDistinguishedGroupLike k g) :
    drinfeldElement k (rMatrix k H) *
        Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H))) =
      inl k H ((Dual.linearEquiv k H).symm α.toLinearMap) * inr k H g := by
  obtain ⟨Λ, hΛ0, hΛ, hΛα⟩ := hα
  obtain ⟨-, μ, hμ0, hμ, hμg⟩ := hg
  exact (isFactorizable_rMatrix k H).drinfeldElement_mul_inverse_antipode_eq
    (pairingForm_ne_zero hμ0 hΛ0) (isRightIntegralOn_pairingForm hμ hΛ)
    (hitLeft_pairingForm hΛα hμg)

/-- The group-like element `β b` conjugates `h` in `H` to `b (β ⇀ h ↼ β⁻¹) b⁻¹`. -/
theorem inl_mul_inr_mul_inr (β : H →ₐ[k] k) {b : H} (hb : IsGroupLikeElem k b) (h : H) :
    inl k H ((Dual.linearEquiv k H).symm β.toLinearMap) * inr k H b * inr k H h =
      inr k H (b * hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
          (hitLeft k β.toLinearMap h) * HopfAlgebra.antipode k b) *
        (inl k H ((Dual.linearEquiv k H).symm β.toLinearMap) * inr k H b) := by
  have hβ := Dual.isGroupLikeElem_of_algHom β
  set h' := hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) h with hh'
  have h1 : hitRight k β.toLinearMap h' = h := by
    simp only [hh', hitRight, LinearMap.comp_apply, LinearEquiv.coe_coe,
      lid_rTensor_comul_lid_rTensor_comul, toConv_comp_antipode_mul]
    exact (congrArg (TensorProduct.lid k H) (rTensor_counit_comul h)).trans
      (by rw [TensorProduct.lid_tmul, one_smul])
  have h2 : hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) (hitLeft k β.toLinearMap h) =
      hitLeft k β.toLinearMap h' :=
    lid_rTensor_comul_rid_lTensor_comul _ _ h
  have h3 : inl k H ((Dual.linearEquiv k H).symm β.toLinearMap) * inr k H h =
      inr k H (hitLeft k β.toLinearMap h') *
        inl k H ((Dual.linearEquiv k H).symm β.toLinearMap) := by
    have := inr_mul_inl_of_isGroupLikeElem_dual hβ h'
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← show TensorProduct.rid k H (β.toLinearMap.lTensor H (Coalgebra.comul h')) =
      hitLeft k β.toLinearMap h' from rfl, this,
      show TensorProduct.lid k H (β.toLinearMap.rTensor H (Coalgebra.comul h')) = h from h1]
  rw [h2, ← inr_mul_inl_comm_of_isGroupLikeElem hb hβ, mul_assoc (inr k H b), h3]
  simp only [← mul_assoc, inr_mul_inr]
  rw [mul_assoc _ (HopfAlgebra.antipode k b) b, hb.antipode_mul_cancel, mul_one]

/-- A group-like element of the double is pivotal as soon as its conjugation is the square of
the antipode on `H`: both automorphisms fix the R-matrix. -/
theorem isPivotalElem_iff_antipode_antipode_inr {G : DrinfeldDouble k H}
    (hG : IsGroupLikeElem k G) :
    IsPivotalElem k G ↔ ∀ h : H, inr k H (HopfAlgebra.antipode k (HopfAlgebra.antipode k h)) =
      G * inr k H h * HopfAlgebra.antipode k G := by
  refine ⟨fun hp h => ?_, fun hH => ⟨hG, ?_⟩⟩
  · rw [← hp.antipode_antipode (inr k H h), antipode_def, antipode_inr, antipode_inr]
  have hR := isUniversalRMatrix_rMatrix k H
  let W : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H :=
    LinearMap.mulLeft k (HopfAlgebra.antipode k G) ∘ₗ LinearMap.mulRight k G ∘ₗ
      HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k
  have hW : ∀ x, W x = HopfAlgebra.antipode k G *
      (HopfAlgebra.antipode k (HopfAlgebra.antipode k x) * G) := fun x => rfl
  have hWr : ∀ h : H, W (inr k H h) = inr k H h := by
    intro h
    rw [hW, antipode_def, antipode_inr, antipode_inr, ← antipode_def, hH, mul_assoc,
      hG.antipode_mul_cancel, mul_one, ← mul_assoc, hG.antipode_mul_cancel, one_mul]
  have hWR : TensorProduct.map W W (rMatrix k H) = rMatrix k H := by
    have h1 : ∀ X, TensorProduct.map W W X =
        (HopfAlgebra.antipode k G ⊗ₜ[k] HopfAlgebra.antipode k G) *
          (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
            (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) X) *
              (G ⊗ₜ[k] G)) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hW]
      | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
    have h2 := hR.mul_comul G
    rw [hG.comul_eq_tmul_self, TensorProduct.comm_tmul] at h2
    rw [h1, hR.map_antipode, hR.map_antipode, h2, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, hG.antipode_mul_cancel,
      ← Algebra.TensorProduct.one_def, one_mul]
  have hWl : ∀ f : Dual k H, W (inl k H f) = inl k H f := by
    intro f
    let b := Module.finBasis k H
    rw [rMatrix_eq_sum k H b] at hWR
    simp only [map_sum, TensorProduct.map_tmul, hWr] at hWR
    have hpr : ∀ i, projRight k H (inr k H (b i)) = b i := fun i => projRight_inr k H _
    have h := congrArg (fun X => TensorProduct.lid k (DrinfeldDouble k H)
      ((Dual.linearEquiv k H f ∘ₗ projRight k H).rTensor (DrinfeldDouble k H) X)) hWR
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
      hpr] at h
    have hf : ∑ i, Dual.linearEquiv k H f (b i) • (Dual.linearEquiv k H).symm (b.coord i) = f := by
      apply (Dual.linearEquiv k H).injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      exact b.sum_dual_apply_smul_coord _
    rw [← hf]
    simpa only [map_sum, map_smul] using h
  have hWmul : ∀ x y, W (x * y) = W x * W y := by
    intro x y
    simp only [hW, antipode_mul_antidistrib, mul_assoc]
    rw [← mul_assoc G (HopfAlgebra.antipode k G), hG.mul_antipode_cancel, one_mul]
  intro x
  have hx : W x = x := by
    refine induction_inl_mul_inr k H (p := fun x => W x = x) (map_zero W)
      (fun x y hx hy => by rw [map_add, hx, hy]) (fun f h => ?_) x
    rw [hWmul, hWl, hWr]
  conv_rhs => rw [← hx, hW]
  rw [← mul_assoc G, hG.mul_antipode_cancel, one_mul, mul_assoc, hG.mul_antipode_cancel, mul_one]

/-- **Kauffman–Radford**: the Drinfeld double of `H` has a ribbon element if and only if there
are a group-like `l` with `l² = g` and a character `β` with `β² = α` such that
`S² h = l (β ⇀ h ↼ β⁻¹) l⁻¹` for all `h`, for the distinguished character `α` and the
distinguished group-like element `g` of a right integral. -/
theorem exists_isRibbonElement_iff_exists_sqrt {α : H →ₐ[k] k} {g : H}
    (hα : IsDistinguishedCharacter k α) (hg : IsRightDistinguishedGroupLike k g) :
    (∃ v, IsRibbonElement k (rMatrix k H) v) ↔
      ∃ (l : H) (β : H →ₐ[k] k), IsGroupLikeElem k l ∧ l * l = g ∧
        (toConv β.toLinearMap * toConv β.toLinearMap : WithConv (H →ₗ[k] k)) =
          toConv α.toLinearMap ∧
        ∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) =
          l * hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k) (hitLeft k β.toLinearMap h) *
            HopfAlgebra.antipode k l := by
  have hR := isUniversalRMatrix_rMatrix k H
  have hu := hR.isUnit_antipode_drinfeldElement
  have hαg := drinfeldElement_mul_inverse_antipode_eq hα hg
  have hsq : ∀ (β : Dual k H) (b : H), IsGroupLikeElem k β → IsGroupLikeElem k b →
      inl k H β * inr k H b * (inl k H β * inr k H b) = inl k H (β * β) * inr k H (b * b) := by
    intro β b hβ hb
    rw [← inl_mul_inl, ← inr_mul_inr, mul_assoc, ← mul_assoc (inr k H b),
      inr_mul_inl_comm_of_isGroupLikeElem hb hβ]
    simp only [mul_assoc]
  have hconj : ∀ (β : H →ₐ[k] k) (b : H), IsGroupLikeElem k b → ∀ h : H,
      inl k H ((Dual.linearEquiv k H).symm β.toLinearMap) * inr k H b * inr k H h *
          HopfAlgebra.antipode k
            (inl k H ((Dual.linearEquiv k H).symm β.toLinearMap) * inr k H b) =
        inr k H (b * hitRight k (β.toLinearMap ∘ₗ HopfAlgebra.antipode k)
          (hitLeft k β.toLinearMap h) * HopfAlgebra.antipode k b) := by
    intro β b hb h
    rw [inl_mul_inr_mul_inr β hb h, mul_assoc,
      ((isGroupLikeElem_inl_iff.2 (Dual.isGroupLikeElem_of_algHom β)).mul
        (isGroupLikeElem_inr_iff.2 hb)).mul_antipode_cancel, mul_one]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨β', b, hβ, hb, hG⟩ := exists_balancingElement_eq_inl_mul_inr hv
    obtain ⟨β, rfl⟩ := Dual.exists_algHom_of_isGroupLikeElem hβ
    have h2 : inl k H ((Dual.linearEquiv k H).symm α.toLinearMap) * inr k H g =
        balancingElement k (rMatrix k H) v * balancingElement k (rMatrix k H) v := by
      rw [← hαg]
      calc drinfeldElement k (rMatrix k H) *
            Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)))
          = balancingElement k (rMatrix k H) v * balancingElement k (rMatrix k H) v *
              HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)) *
              Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H))) := by
            rw [hv.balancingElement_mul_self_mul_antipode]
        _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rw [hG, hsq _ _ hβ hb] at h2
    obtain ⟨h3, h4⟩ := inl_mul_inr_inj_of_isGroupLikeElem (Dual.isGroupLikeElem_of_algHom α) hg.1
      (hβ.mul hβ) (hb.mul hb) h2
    refine ⟨b, β, hb, h4.symm, ?_, fun h => ?_⟩
    · rw [Dual.linearEquiv_symm_mul] at h3
      exact ((Dual.linearEquiv k H).symm.injective h3).symm ▸ rfl
    · have h5 := (isPivotalElem_iff_antipode_antipode_inr
        hv.isPivotalElem_balancingElement.isGroupLikeElem).1 hv.isPivotalElem_balancingElement h
      rw [hG, hconj β b hb h] at h5
      have h6 := congrArg (projRight k H) h5
      rwa [projRight_inr, projRight_inr] at h6
  · rintro ⟨l, β, hl, hlg, hβα, hS⟩
    have hβ := Dual.isGroupLikeElem_of_algHom β
    have hG := (isGroupLikeElem_inl_iff.2 hβ).mul (isGroupLikeElem_inr_iff.2 hl)
    have hp := (isPivotalElem_iff_antipode_antipode_inr hG).2 fun h => by rw [hconj β l hl h, hS h]
    refine ⟨_, hR.isRibbonElement_of_isPivotalElem hp ?_⟩
    rw [hsq _ _ hβ hl, hlg, Dual.linearEquiv_symm_mul, hβα, ← hαg, mul_assoc,
      Ring.inverse_mul_cancel _ hu, mul_one]

end DrinfeldDouble

end Hopf

end
