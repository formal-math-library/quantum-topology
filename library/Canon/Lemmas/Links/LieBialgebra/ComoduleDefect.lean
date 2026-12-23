import Canon.Lemmas.Algebra.Lie.Bialgebra.CanonicalDerivation
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# The defect of the comodule law is equivariant

Let `V` be a module of a Lie bialgebra `L` with cobracket `δ`, and let `ρ : V → L ⊗ V` be a linear
map that is compatible with the action `π` in the sense of Drinfeld–Yetter modules:
`ρ (x · v) = x · ρ v - (1 ⊗ π)(δ x ⊗ v)`. The comodule law asks that `(δ ⊗ 1) ρ` be equal to
`(τ - 1)(1 ⊗ ρ) ρ`, where `τ` exchanges the two factors `L`. The difference of the two sides is a
map `D : V → L ⊗ (L ⊗ V)` that commutes with the action of `L`. So the comodule law needs to be
checked only on vectors that generate the module `V`.

In the formula for `D (x · v)` the terms with two cobrackets cancel by the co-Jacobi identity, and
those with one cobracket cancel because `δ x` is skew-symmetric.

## Main results

* `Published.LieBialgebra.comodule_defect_lie`: the difference of the two sides of the comodule law
  commutes with the action.
-/

open TensorProduct

namespace Published.LieBialgebra

section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V]

variable (V) in
/-- The linear map `v ↦ (1 ⊗ π)(t ⊗ v)` for a tensor `t` in `L ⊗ L`, where `π` is the action of `L`
on `V`. -/
noncomputable def actSecond : L ⊗[R] L →ₗ[R] V →ₗ[R] L ⊗[R] V :=
  TensorProduct.curry ((actionMap R L V).lTensor L ∘ₗ (TensorProduct.assoc R L L V).toLinearMap)

/-- The map `actSecond` at a pure tensor. -/
theorem actSecond_tmul (a b : L) (v : V) : actSecond V (a ⊗ₜ[R] b) v = a ⊗ₜ ⁅b, v⁆ := by
  simp [actSecond, actionMap]

/-- For a skew-symmetric tensor `t = ∑ p ⊗ q` in `L ⊗ L` and `m = ∑ a ⊗ v` in `L ⊗ V`, the sum of
`a · t ⊗ v`, `a ⊗ p ⊗ q v` and `p ⊗ q · (a ⊗ v)` is what one gets from the last two terms by
exchanging the two factors `L`. -/
theorem assoc_rTensor_add_eq_leftComm {t : L ⊗[R] L}
    (ht : t ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) (m : L ⊗[R] V) :
    TensorProduct.assoc R L L V
        (((LieModule.toEnd R L (L ⊗[R] L)).toLinearMap.flip t).rTensor V m) +
      ((actSecond V t).lTensor L m +
        ((LieModule.toEnd R L (L ⊗[R] V)).toLinearMap.flip m).lTensor L t) =
      TensorProduct.leftComm R L L V ((actSecond V t).lTensor L m +
        ((LieModule.toEnd R L (L ⊗[R] V)).toLinearMap.flip m).lTensor L t) := by
  induction m with
  | zero => simp
  | add m n hm hn =>
    simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply] at hm hn ⊢
    rw [add_add_add_comm (LinearMap.lTensor L (actSecond V t) m), add_add_add_comm, hm, hn]
    abel
  | tmul a v =>
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, q, rfl⟩ := ht
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.flip_apply,
        LieHom.coe_toLinearMap, map_sub, map_add, map_neg, LinearMap.sub_apply, actSecond_tmul,
        LieModule.toEnd_apply_apply, TensorProduct.LieModule.lie_tmul_right,
        tmul_sub, tmul_add, sub_tmul, add_tmul, TensorProduct.assoc_tmul,
        TensorProduct.leftComm_tmul, ← lie_skew a p, ← lie_skew a q, neg_tmul, tmul_neg]
      abel
    | zero => simp
    | add s t _ _ hs ht =>
      simp only [map_add, LinearMap.lTensor_add, LinearMap.rTensor_add, LinearMap.add_apply]
        at hs ht ⊢
      rw [add_add_add_comm (LinearMap.lTensor L (actSecond V s) _), add_add_add_comm, hs, ht]
      abel
    | smul c t _ ht =>
      simp only [map_smul, LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.smul_apply,
        ← smul_add, ht]

/-- The action of `L` on `(1 ⊗ π)(t ⊗ v)` is the sum of the actions on `t` and on `v`. -/
theorem lie_actSecond (x : L) (t : L ⊗[R] L) (v : V) :
    ⁅x, actSecond V t v⁆ = actSecond V ⁅x, t⁆ v + actSecond V t ⁅x, v⁆ := by
  induction t with
  | zero => simp
  | tmul a b =>
    simp only [actSecond_tmul, TensorProduct.LieModule.lie_tmul_right, map_add,
      LinearMap.add_apply, lie_lie, tmul_sub]
    abel
  | add s t hs ht =>
    simp only [map_add, lie_add, LinearMap.add_apply, hs, ht]
    abel

/-- If a linear map `ρ : V → L ⊗ V` is compatible with the action, then the difference of the two
sides of the comodule law commutes with the action. -/
theorem comodule_defect_lie (B : LieBialgebra R L) (ρ : V →ₗ[R] L ⊗[R] V)
    (hρ : ∀ (x : L) (v : V), ρ ⁅x, v⁆ = ⁅x, ρ v⁆ -
      (actionMap R L V).lTensor L (TensorProduct.assoc R L L V (B.cobracket x ⊗ₜ[R] v)))
    (x : L) (v : V) :
    TensorProduct.assoc R L L V (B.cobracket.rTensor V (ρ ⁅x, v⁆)) -
        (TensorProduct.leftComm R L L V (ρ.lTensor L (ρ ⁅x, v⁆)) - ρ.lTensor L (ρ ⁅x, v⁆)) =
      ⁅x, TensorProduct.assoc R L L V (B.cobracket.rTensor V (ρ v)) -
        (TensorProduct.leftComm R L L V (ρ.lTensor L (ρ v)) - ρ.lTensor L (ρ v))⁆ := by
  have hρ' : ∀ (x : L) (v : V), ρ ⁅x, v⁆ = ⁅x, ρ v⁆ - actSecond V (B.cobracket x) v := hρ
  have h1 : ∀ m, TensorProduct.assoc R L L V (B.cobracket.rTensor V ⁅x, m⁆) =
      ⁅x, TensorProduct.assoc R L L V (B.cobracket.rTensor V m)⁆ - TensorProduct.assoc R L L V
        (((LieModule.toEnd R L (L ⊗[R] L)).toLinearMap.flip (B.cobracket x)).rTensor V m) := by
    intro m
    induction m with
    | zero => simp
    | add m n hm hn =>
      simp only [map_add, lie_add, hm, hn]
      abel
    | tmul a v =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.LieModule.lie_tmul_right,
        map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LieBialgebra.cobracket_lie_eq_sub,
        sub_tmul, LinearMap.flip_apply]
      change _ = _ - TensorProduct.assoc R L L V (⁅a, B.cobracket x⁆ ⊗ₜ v)
      rw [map_add, map_sub, sub_add_eq_add_sub]
      congr 1
      induction B.cobracket a with
      | zero => simp
      | add s t hs ht =>
        simp only [lie_add, add_tmul, map_add, ← hs, ← ht]
        abel
      | tmul p q => simp [TensorProduct.LieModule.lie_tmul_right, add_tmul, tmul_add, add_assoc]
  have h2 : ∀ t, TensorProduct.assoc R L L V (B.cobracket.rTensor V (actSecond V t v)) =
      ((actSecond V).flip v).lTensor L (TensorProduct.assoc R L L L (B.cobracket.rTensor L t)) := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul a b =>
      rw [actSecond_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      induction B.cobracket a with
      | zero => simp
      | add s t hs ht => simp only [add_tmul, map_add, hs, ht]
      | tmul p q => simp [actSecond_tmul]
  have h3 : ∀ m, ρ.lTensor L ⁅x, m⁆ =
      ⁅x, ρ.lTensor L m⁆ - (actSecond V (B.cobracket x)).lTensor L m := by
    intro m
    induction m with
    | zero => simp
    | add m n hm hn =>
      simp only [map_add, lie_add, hm, hn]
      abel
    | tmul a v =>
      simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.lTensor_tmul, hρ',
        tmul_sub]
      abel
  have h4 : ∀ t, ρ.lTensor L (actSecond V t v) =
      ((LieModule.toEnd R L (L ⊗[R] V)).toLinearMap.flip (ρ v)).lTensor L t -
        ((actSecond V).flip v).lTensor L (B.cobracket.lTensor L t) := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add, LinearMap.add_apply, hs, ht]
      abel
    | tmul a b =>
      simp only [actSecond_tmul, LinearMap.lTensor_tmul, hρ', tmul_sub]
      rfl
  have h5 : ∀ n, TensorProduct.leftComm R L L V ⁅x, n⁆ =
      ⁅x, TensorProduct.leftComm R L L V n⁆ := by
    intro n
    induction n with
    | zero => simp
    | add m n hm hn => simp only [map_add, lie_add, hm, hn]
    | tmul a m =>
      induction m with
      | zero => simp
      | add m n hm hn => simp only [tmul_add, map_add, lie_add, hm, hn]
      | tmul b v =>
        simp [TensorProduct.LieModule.lie_tmul_right, tmul_add]
        abel
  have h6 : TensorProduct.assoc R L L L (B.cobracket.rTensor L (B.cobracket x)) =
      B.cobracket.lTensor L (B.cobracket x) -
        TensorProduct.leftComm R L L L (B.cobracket.lTensor L (B.cobracket x)) := by
    have h := LinearMap.congr_fun B.coJacobi x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [eq_sub_iff_add_eq]
    convert h.symm using 2
    rw [TensorProduct.leftComm_def]
    rfl
  have h7 : ∀ n, TensorProduct.leftComm R L L V (((actSecond V).flip v).lTensor L n) =
      ((actSecond V).flip v).lTensor L (TensorProduct.leftComm R L L L n) := by
    intro n
    induction n with
    | zero => simp
    | add m n hm hn => simp only [map_add, hm, hn]
    | tmul a m =>
      induction m with
      | zero => simp
      | add m n hm hn => simp only [tmul_add, map_add, hm, hn]
      | tmul b v => simp [actSecond_tmul]
  have h8 := assoc_rTensor_add_eq_leftComm (B.cobracket_mem_span x) (ρ v)
  simp only [hρ', map_sub, map_add, h1, h2, h3, h4, h5, h6, h7, lie_sub] at h8 ⊢
  rw [← sub_eq_zero] at h8 ⊢
  rw [← neg_eq_zero, ← h8]
  abel

end

end Published.LieBialgebra
