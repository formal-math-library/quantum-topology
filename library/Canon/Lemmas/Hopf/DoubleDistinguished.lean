/-
Group-like elements of the Drinfeld double: they split as a product of a group-like element of
the Hopf algebra and a group-like linear form.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.DoubleInduction
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Taft

/-!
# Group-like elements of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field `k`. As a coalgebra, its Drinfeld double
is the tensor product of the dual of `H`, with the opposite coproduct, and of `H`. So the two
projections `f ⊗ h ↦ f 1 • h` and `f ⊗ h ↦ ε h • f` are compatible with the coproducts, and a
group-like element of the double is the product of its two projections, which are group-like.

## Main results

* `Hopf.DrinfeldDouble.projRight`, `Hopf.DrinfeldDouble.projLeft`: the projections of the double
  onto `H` and onto the linear forms.
* `Hopf.DrinfeldDouble.mul_map_projLeft_projRight_comul`: an element of the double is recovered
  from its coproduct and the two projections.
* `Hopf.DrinfeldDouble.isGroupLikeElem_inl_iff`, `Hopf.DrinfeldDouble.isGroupLikeElem_inr_iff`:
  a linear form, or an element of `H`, is group-like in the double exactly when it is so in the
  dual, or in `H`.
* `Hopf.DrinfeldDouble.inr_mul_inl_comm_of_isGroupLikeElem`: a group-like element of `H` and a
  group-like linear form commute in the double.
* `Hopf.DrinfeldDouble.inr_mul_inl_of_isGroupLikeElem_dual`: the commutation relation of the
  double for a group-like linear form `β`: `(∑ β(h₂) h₁) β = β (∑ β(h₁) h₂)`.
* `Hopf.DrinfeldDouble.isGroupLikeElem_and_inr_mul_inl_inverse_eq_iff`: a group-like element of
  the double is `a α⁻¹` for exactly one pair of a group-like `a` in `H` and a group-like form `α`.
* `Hopf.DrinfeldDouble.antipode_iterate_eight_eq_of_mul_eq_one`: if an inverse of `g = u⁻¹ S(u)`
  also conjugates `x` to `S⁴(x)`, then `S⁸` is the identity of `H`.
* `Hopf.IsUniversalRMatrix.isGroupLikeElem_drinfeldElement_mul_inverse_antipode`: the inverse
  `u S(u)⁻¹` of `g` is group-like.
* `Hopf.Taft.antipode_iterate_four_x_ne`, `Hopf.Taft.antipode_iterate_eight_x_ne`: the fourth and
  the eighth power of the antipode of the Taft algebra of dimension nine are not the identity.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

section GroupLike

variable {k : Type*} [Field k]

/-- The inverse of a group-like element of a Hopf algebra is its image under the antipode. -/
theorem inverse_eq_antipode_of_isGroupLikeElem {A : Type*} [Ring A] [HopfAlgebra k A]
    {a : A} (ha : IsGroupLikeElem k a) : Ring.inverse a = HopfAlgebra.antipode k a := by
  have h := (Ring.inverse_mul_eq_iff_eq_mul a 1 (HopfAlgebra.antipode k a) ha.isUnit).2
    ha.mul_antipode_cancel.symm
  rwa [mul_one] at h

/-- The inverse of a group-like element of a Hopf algebra is group-like. -/
theorem isGroupLikeElem_inverse {A : Type*} [Ring A] [HopfAlgebra k A]
    {a : A} (ha : IsGroupLikeElem k a) : IsGroupLikeElem k (Ring.inverse a) := by
  rw [inverse_eq_antipode_of_isGroupLikeElem ha]
  exact ha.antipode

variable {H : Type*} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A group-like linear form is multiplicative. -/
theorem Dual.apply_mul_of_isGroupLikeElem {β : Dual k H} (hβ : IsGroupLikeElem k β) (x y : H) :
    β (x * y) = β x * β y := by
  rw [← Dual.dualDistrib_comul_tmul]
  change Dual.dualDistrib k H (Coalgebra.comul (R := k) β) (x ⊗ₜ[k] y) = _
  rw [hβ.comul_eq_tmul_self, Dual.dualDistrib_tmul]

/-- A group-like linear form takes the value `1` at `1`. -/
theorem Dual.apply_one_of_isGroupLikeElem {β : Dual k H} (hβ : IsGroupLikeElem k β) : β 1 = 1 :=
  hβ.counit_eq_one

end GroupLike

namespace DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The projection `f ⊗ h ↦ f 1 • h` of the Drinfeld double `H⋆ ⊗ H` onto `H`: the counit of the
linear forms on the first factor. -/
def projRight : DrinfeldDouble k H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ (Dual.counit k H).rTensor H

/-- The projection `f ⊗ h ↦ ε h • f` of the Drinfeld double `H⋆ ⊗ H` onto the linear forms: the
counit of `H` on the second factor. -/
def projLeft : DrinfeldDouble k H →ₗ[k] Dual k H :=
  (TensorProduct.rid k (Dual k H)).toLinearMap ∘ₗ
    (Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H)

/-- The projection `projRight k H` sends `f ⊗ₜ h` to `f 1 • h`. -/
private theorem projRight_tmul (f : Dual k H) (h : H) :
    projRight k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H) = f 1 • h := by
  change TensorProduct.lid k H ((Dual.counit k H).rTensor H (f ⊗ₜ[k] h)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Dual.counit_apply]

/-- The projection `projLeft k H` sends `f ⊗ₜ h` to `ε h • f`, where `ε` is the counit of `H`. -/
private theorem projLeft_tmul (f : Dual k H) (h : H) :
    projLeft k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H) = Coalgebra.counit (R := k) h • f := by
  change TensorProduct.rid k (Dual k H)
    ((Coalgebra.counit (R := k) (A := H)).lTensor (Dual k H) (f ⊗ₜ[k] h)) = _
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The projection of the double onto `H` on a product `f h`. -/
theorem projRight_inl_mul_inr (f : Dual k H) (h : H) :
    projRight k H (inl k H f * inr k H h) = f 1 • h := by
  rw [inl_mul_inr, projRight_tmul]

/-- The projection of the double onto the linear forms on a product `f h`. -/
theorem projLeft_inl_mul_inr (f : Dual k H) (h : H) :
    projLeft k H (inl k H f * inr k H h) = Coalgebra.counit (R := k) h • f := by
  rw [inl_mul_inr, projLeft_tmul]

/-- The projection of the double onto `H` restricts to the identity of `H`. -/
theorem projRight_inr (h : H) : projRight k H (inr k H h) = h := by
  have := projRight_inl_mul_inr k H 1 h
  rwa [inl_one, one_mul, Dual.one_apply, Bialgebra.counit_one, one_smul] at this

/-- The projection of the double onto the linear forms restricts to the identity of the forms. -/
theorem projLeft_inl (f : Dual k H) : projLeft k H (inl k H f) = f := by
  have := projLeft_inl_mul_inr k H f 1
  rwa [inr_one, mul_one, Bialgebra.counit_one, one_smul] at this

/-- The coproduct of the double as a function of the coproducts of the two factors: the middle
exchange `(f₂ ⊗ f₁) ⊗ (h₁ ⊗ h₂) ↦ (f₂ ⊗ h₁) ⊗ (f₁ ⊗ h₂)`. -/
private def comulOfTensor :
    (Dual k H ⊗[k] Dual k H) ⊗[k] (H ⊗[k] H) →ₗ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H :=
  (TensorProduct.tensorTensorTensorComm k (Dual k H) (Dual k H) H H).toLinearMap

/-- The middle exchange `comulOfTensor k H` sends `(f₂ ⊗ₜ f₁) ⊗ₜ (h₁ ⊗ₜ h₂)` to the tensor of the
products `inl f₂ * inr h₁` and `inl f₁ * inr h₂` of the double. -/
private theorem comulOfTensor_tmul_tmul (f₂ f₁ : Dual k H) (h₁ h₂ : H) :
    comulOfTensor k H ((f₂ ⊗ₜ[k] f₁) ⊗ₜ[k] (h₁ ⊗ₜ[k] h₂)) =
      (inl k H f₂ * inr k H h₁) ⊗ₜ[k] (inl k H f₁ * inr k H h₂) := by
  rw [inl_mul_inr, inl_mul_inr]
  rfl

/-- The coproduct of the double on a product `f h`, through the coproducts of `f` and of `h`. -/
private theorem comul_inl_mul_inr (f : Dual k H) (h : H) :
    Coalgebra.comul (R := k) (inl k H f * inr k H h) =
      comulOfTensor k H ((TensorProduct.comm k _ _ (Dual.comul k H f)) ⊗ₜ[k] Coalgebra.comul h) := by
  rw [inl_mul_inr]
  rfl

/-- Applying `inl ∘ projLeft` to the first factor and `inr ∘ projRight` to the second factor of
`comulOfTensor k H (t ⊗ₜ s)` gives the tensor of the image under `inl` of `t` with the counit of the
linear forms applied to its second factor, and of the image under `inr` of `s` with the counit of
`H` applied to its first factor. -/
private theorem map_projLeft_projRight_comulOfTensor (t : Dual k H ⊗[k] Dual k H)
    (s : H ⊗[k] H) :
    TensorProduct.map (inl k H ∘ₗ projLeft k H) (inr k H ∘ₗ projRight k H)
        (comulOfTensor k H (t ⊗ₜ[k] s)) =
      inl k H (TensorProduct.rid k (Dual k H) ((Dual.counit k H).lTensor (Dual k H) t)) ⊗ₜ[k]
        inr k H (TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H s)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | tmul f₂ f₁ =>
    induction s using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | tmul h₁ h₂ =>
      rw [comulOfTensor_tmul_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.comp_apply, projLeft_inl_mul_inr, projRight_inl_mul_inr, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Dual.counit_apply,
        map_smul, map_smul, map_smul, map_smul]
      rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]
    | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂]

/-- Applying `projRight` to both factors of `comulOfTensor k H (t ⊗ₜ s)` gives `s` times the product
of the counits of the two factors of `t`. -/
private theorem map_projRight_projRight_comulOfTensor (t : Dual k H ⊗[k] Dual k H)
    (s : H ⊗[k] H) :
    TensorProduct.map (projRight k H) (projRight k H) (comulOfTensor k H (t ⊗ₜ[k] s)) =
      (LinearMap.mul' k k (TensorProduct.map (Dual.counit k H) (Dual.counit k H) t)) • s := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero, zero_smul]
  | tmul f₂ f₁ =>
    induction s using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, smul_zero]
    | tmul h₁ h₂ =>
      rw [comulOfTensor_tmul_tmul, TensorProduct.map_tmul, projRight_inl_mul_inr,
        projRight_inl_mul_inr, TensorProduct.map_tmul, LinearMap.mul'_apply, Dual.counit_apply,
        Dual.counit_apply, TensorProduct.smul_tmul_smul]
    | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂, smul_add]
  | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂, add_smul]

/-- Applying `projLeft` to both factors of `comulOfTensor k H (t ⊗ₜ s)` gives `t` times the product
of the counits of the two factors of `s`. -/
private theorem map_projLeft_projLeft_comulOfTensor (t : Dual k H ⊗[k] Dual k H)
    (s : H ⊗[k] H) :
    TensorProduct.map (projLeft k H) (projLeft k H) (comulOfTensor k H (t ⊗ₜ[k] s)) =
      (LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k) (A := H))
        (Coalgebra.counit (R := k) (A := H)) s)) • t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero, smul_zero]
  | tmul f₂ f₁ =>
    induction s using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, zero_smul]
    | tmul h₁ h₂ =>
      rw [comulOfTensor_tmul_tmul, TensorProduct.map_tmul, projLeft_inl_mul_inr,
        projLeft_inl_mul_inr, TensorProduct.map_tmul, LinearMap.mul'_apply,
        TensorProduct.smul_tmul_smul]
    | add s₁ s₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂, add_smul]
  | add t₁ t₂ h₁ h₂ => simp only [add_tmul, map_add, h₁, h₂, smul_add]

omit [FiniteDimensional k H] in
/-- Applying a linear form `φ` to the second factor of the flip of a two-tensor `t` of linear forms
is applying `φ` to the first factor of `t`. -/
private theorem rid_lTensor_comm (φ : Dual k H →ₗ[k] k) (t : Dual k H ⊗[k] Dual k H) :
    TensorProduct.rid k (Dual k H) (φ.lTensor (Dual k H) (TensorProduct.comm k _ _ t)) =
      TensorProduct.lid k (Dual k H) (φ.rTensor (Dual k H) t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | tmul f g =>
    rw [TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

omit [FiniteDimensional k H] in
/-- The product of the counits of the two factors of the flip of a two-tensor `t` of linear forms is
the value of `t` at `1 ⊗ₜ 1`. -/
private theorem mul_map_counit_comm (t : Dual k H ⊗[k] Dual k H) :
    LinearMap.mul' k k (TensorProduct.map (Dual.counit k H) (Dual.counit k H)
      (TensorProduct.comm k _ _ t)) = Dual.dualDistrib k H t (1 ⊗ₜ[k] 1) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply]
  | tmul f g =>
    rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      Dual.dualDistrib_tmul, Dual.counit_apply, Dual.counit_apply, mul_comm]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.add_apply]

omit [FiniteDimensional k H] in
/-- The product of the counits of the two factors of the coproduct of `h` is the counit of `h`. -/
private theorem mul_map_counit_comul (h : H) :
    LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k) (A := H))
      (Coalgebra.counit (R := k) (A := H)) (Coalgebra.comul h)) = Coalgebra.counit (R := k) h := by
  have h1 : ∀ s : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k))
      (Coalgebra.counit (R := k)) s) = Coalgebra.counit (R := k) (TensorProduct.lid k H
        ((Coalgebra.counit (R := k) (A := H)).rTensor H s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s₁ s₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [h1, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- The two projections recover an element of the double from its coproduct:
`x = ∑ (id ⊗ ε) x₁ * (ε ⊗ id) x₂`, a sum of products of a form and an element of `H`. -/
theorem mul_map_projLeft_projRight_comul (x : DrinfeldDouble k H) :
    LinearMap.mul' k (DrinfeldDouble k H)
      (TensorProduct.map (inl k H ∘ₗ projLeft k H) (inr k H ∘ₗ projRight k H)
        (Coalgebra.comul (R := k) x)) = x := by
  refine induction_inl_mul_inr k H (p := fun x => LinearMap.mul' k (DrinfeldDouble k H)
      (TensorProduct.map (inl k H ∘ₗ projLeft k H) (inr k H ∘ₗ projRight k H)
        (Coalgebra.comul (R := k) x)) = x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [comul_inl_mul_inr, map_projLeft_projRight_comulOfTensor, rid_lTensor_comm,
      Dual.lid_rTensor_counit_comul, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul,
      one_smul, LinearMap.mul'_apply]

/-- The projection of the double onto `H` is compatible with the coproducts. -/
theorem comul_projRight (x : DrinfeldDouble k H) :
    Coalgebra.comul (R := k) (projRight k H x) =
      TensorProduct.map (projRight k H) (projRight k H) (Coalgebra.comul (R := k) x) := by
  refine induction_inl_mul_inr k H (p := fun x => Coalgebra.comul (R := k) (projRight k H x) =
      TensorProduct.map (projRight k H) (projRight k H) (Coalgebra.comul (R := k) x)) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [comul_inl_mul_inr, map_projRight_projRight_comulOfTensor, mul_map_counit_comm,
      Dual.dualDistrib_comul_tmul, mul_one, projRight_inl_mul_inr, map_smul]

/-- The projection of the double onto the linear forms turns the coproduct of the double into the
opposite of the coproduct of the forms. -/
theorem comm_comul_projLeft (x : DrinfeldDouble k H) :
    TensorProduct.comm k _ _ (Dual.comul k H (projLeft k H x)) =
      TensorProduct.map (projLeft k H) (projLeft k H) (Coalgebra.comul (R := k) x) := by
  refine induction_inl_mul_inr k H (p := fun x =>
    TensorProduct.comm k _ _ (Dual.comul k H (projLeft k H x)) =
      TensorProduct.map (projLeft k H) (projLeft k H) (Coalgebra.comul (R := k) x)) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [comul_inl_mul_inr, map_projLeft_projLeft_comulOfTensor, mul_map_counit_comul,
      projLeft_inl_mul_inr, map_smul, map_smul]

/-- The counit of the double is the counit of `H` after the projection onto `H`. -/
theorem counit_projRight (x : DrinfeldDouble k H) :
    Coalgebra.counit (R := k) (projRight k H x) = Coalgebra.counit (R := k) x := by
  refine induction_inl_mul_inr k H (p := fun x =>
    Coalgebra.counit (R := k) (projRight k H x) = Coalgebra.counit (R := k) x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [projRight_inl_mul_inr, map_smul, inl_mul_inr]
    rfl

/-- The counit of the double is the counit of the dual after the projection onto the forms. -/
theorem counit_projLeft (x : DrinfeldDouble k H) :
    Dual.counit k H (projLeft k H x) = Coalgebra.counit (R := k) x := by
  refine induction_inl_mul_inr k H (p := fun x =>
    Dual.counit k H (projLeft k H x) = Coalgebra.counit (R := k) x) ?_ ?_ ?_ x
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]
  · intro f h
    rw [projLeft_inl_mul_inr, map_smul, inl_mul_inr, smul_eq_mul, mul_comm]
    rfl

variable {k H}

/-- The projection onto `H` of a group-like element of the double is group-like. -/
theorem isGroupLikeElem_projRight {x : DrinfeldDouble k H} (hx : IsGroupLikeElem k x) :
    IsGroupLikeElem k (projRight k H x) where
  counit_eq_one := by rw [counit_projRight, hx.counit_eq_one]
  comul_eq_tmul_self := by rw [comul_projRight, hx.comul_eq_tmul_self, TensorProduct.map_tmul]

/-- The projection onto the linear forms of a group-like element of the double is group-like. -/
theorem isGroupLikeElem_projLeft {x : DrinfeldDouble k H} (hx : IsGroupLikeElem k x) :
    IsGroupLikeElem k (projLeft k H x) where
  counit_eq_one := (counit_projLeft k H x).trans hx.counit_eq_one
  comul_eq_tmul_self := by
    have h := congrArg (TensorProduct.comm k (Dual k H) (Dual k H)) (comm_comul_projLeft k H x)
    rw [hx.comul_eq_tmul_self, TensorProduct.map_tmul, TensorProduct.comm_tmul] at h
    rw [← h]
    exact ((TensorProduct.comm k (Dual k H) (Dual k H)).symm_apply_apply _).symm

/-- A group-like element of the double is the product of its two projections. -/
theorem inl_projLeft_mul_inr_projRight {x : DrinfeldDouble k H} (hx : IsGroupLikeElem k x) :
    inl k H (projLeft k H x) * inr k H (projRight k H x) = x := by
  have h := mul_map_projLeft_projRight_comul k H x
  rwa [hx.comul_eq_tmul_self, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    LinearMap.comp_apply] at h

/-- A linear form is group-like in the double exactly when it is group-like in the dual. -/
theorem isGroupLikeElem_inl_iff {β : Dual k H} :
    IsGroupLikeElem k (inl k H β) ↔ IsGroupLikeElem k β := by
  constructor
  · intro h
    have h1 := isGroupLikeElem_projLeft h
    rwa [projLeft_inl] at h1
  · intro hβ
    refine ⟨?_, ?_⟩
    · rw [← counit_projLeft, projLeft_inl]
      exact hβ.counit_eq_one
    · have h1 : Dual.comul k H β = β ⊗ₜ[k] β := hβ.comul_eq_tmul_self
      rw [comul_def, comul_inl, h1, TensorProduct.comm_tmul, TensorProduct.map_tmul]

/-- An element of `H` is group-like in the double exactly when it is group-like in `H`. -/
theorem isGroupLikeElem_inr_iff {a : H} :
    IsGroupLikeElem k (inr k H a) ↔ IsGroupLikeElem k a := by
  constructor
  · intro h
    have h1 := isGroupLikeElem_projRight h
    rwa [projRight_inr] at h1
  · intro ha
    refine ⟨?_, ?_⟩
    · rw [← counit_projRight, projRight_inr]
      exact ha.counit_eq_one
    · rw [comul_def, comul_inr, ha.comul_eq_tmul_self, TensorProduct.map_tmul]

/-- If the product `a α⁻¹` is group-like in the double and the linear form `α` is group-like,
then `a` is group-like. -/
theorem isGroupLikeElem_left_of_inr_mul_inl_inverse {a : H} {α : Dual k H}
    (hα : IsGroupLikeElem k α)
    (h : IsGroupLikeElem k (inr k H a * inl k H (Ring.inverse α))) : IsGroupLikeElem k a := by
  have h1 : inr k H a = inr k H a * inl k H (Ring.inverse α) * inl k H α := by
    rw [mul_assoc, inl_mul_inl, Ring.inverse_mul_cancel _ hα.isUnit, inl_one, mul_one]
  rw [← isGroupLikeElem_inr_iff, h1]
  exact h.mul (isGroupLikeElem_inl_iff.2 hα)

/-- If the product `a α⁻¹` is group-like in the double and `a` is group-like, then the linear
form `α` is group-like. -/
theorem isGroupLikeElem_right_of_inr_mul_inl_inverse {a : H} {α : Dual k H}
    (ha : IsGroupLikeElem k a)
    (h : IsGroupLikeElem k (inr k H a * inl k H (Ring.inverse α))) : IsGroupLikeElem k α := by
  have h1 : inl k H (Ring.inverse α) =
      inr k H (Ring.inverse a) * (inr k H a * inl k H (Ring.inverse α)) := by
    rw [← mul_assoc, inr_mul_inr, Ring.inverse_mul_cancel _ ha.isUnit, inr_one, one_mul]
  have h2 : IsGroupLikeElem k (Ring.inverse α) := by
    rw [← isGroupLikeElem_inl_iff, h1]
    exact (isGroupLikeElem_inr_iff.2 (isGroupLikeElem_inverse ha)).mul h
  have h3 : IsUnit α := by
    by_contra hu
    exact h2.ne_zero (Ring.inverse_non_unit α hu)
  rw [← Ring.inverse_inverse h3]
  exact isGroupLikeElem_inverse h2

/-- In the double, a group-like element of `H` commutes with a group-like linear form. -/
theorem inr_mul_inl_comm_of_isGroupLikeElem {a : H} (ha : IsGroupLikeElem k a) {β : Dual k H}
    (hβ : IsGroupLikeElem k β) : inr k H a * inl k H β = inl k H β * inr k H a := by
  rw [inr_mul_inl_of_isGroupLikeElem k H ha]
  congr 2
  refine Dual.ext fun y => ?_
  rw [Hopf.translate_apply, Dual.apply_mul_of_isGroupLikeElem hβ, Dual.apply_mul_of_isGroupLikeElem hβ,
    mul_comm (β _) (β y), mul_assoc, ← Dual.apply_mul_of_isGroupLikeElem hβ, ha.antipode_mul_cancel,
    Dual.apply_one_of_isGroupLikeElem hβ, mul_one]

/-- The commutation relation of the double for a group-like linear form `β`:
`(∑ β(h₂) h₁) β = β (∑ β(h₁) h₂)`. -/
theorem inr_mul_inl_of_isGroupLikeElem_dual {β : Dual k H} (hβ : IsGroupLikeElem k β) (h : H) :
    inr k H (TensorProduct.rid k H
        ((Dual.linearEquiv k H β).lTensor H (Coalgebra.comul (R := k) h))) * inl k H β =
      inl k H β * inr k H (TensorProduct.lid k H
        ((Dual.linearEquiv k H β).rTensor H (Coalgebra.comul (R := k) h))) := by
  have h1 := sum_inr_mul_inl_translate k H β (ℛ k h).index (ℛ k h).left (ℛ k h).right (ℛ k h).eq
  have h2 : ∀ c : H, Hopf.translate k c 1 β = β c • β := fun c => Dual.ext fun y => by
    rw [Hopf.translate_apply, mul_one, Dual.apply_mul_of_isGroupLikeElem hβ, Dual.smul_apply]
  have h3 : ∀ a : H, Hopf.translate k 1 a β = β a • β := fun a => Dual.ext fun y => by
    rw [Hopf.translate_apply, one_mul, Dual.apply_mul_of_isGroupLikeElem hβ, Dual.smul_apply,
      mul_comm]
  simp only [h2, h3, map_smul, mul_smul_comm, smul_mul_assoc] at h1
  rw [← (ℛ k h).eq]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
    TensorProduct.lid_tmul, Finset.sum_mul, Finset.mul_sum, Dual.linearEquiv_apply, map_smul,
    smul_mul_assoc, mul_smul_comm]
  exact h1

/-- **Group-like elements of the double split.** A group-like element `x` of the double is a
product `a α⁻¹` of a group-like element `a` of `H` and the inverse of a group-like linear form
`α`, in exactly one way: `a` is the projection of `x` onto `H` and `α` is the inverse of its
projection onto the forms. -/
theorem isGroupLikeElem_and_inr_mul_inl_inverse_eq_iff {x : DrinfeldDouble k H}
    (hx : IsGroupLikeElem k x) (a : H) (α : Dual k H) :
    IsGroupLikeElem k a ∧ IsGroupLikeElem k α ∧ inr k H a * inl k H (Ring.inverse α) = x ↔
      a = projRight k H x ∧ α = Ring.inverse (projLeft k H x) := by
  constructor
  · rintro ⟨ha, hα, rfl⟩
    have hβ := isGroupLikeElem_inverse hα
    rw [inr_mul_inl_comm_of_isGroupLikeElem ha hβ, projRight_inl_mul_inr, projLeft_inl_mul_inr,
      Dual.apply_one_of_isGroupLikeElem hβ, one_smul, ha.counit_eq_one, one_smul,
      Ring.inverse_inverse hα.isUnit]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have hp := isGroupLikeElem_projLeft hx
    refine ⟨isGroupLikeElem_projRight hx, isGroupLikeElem_inverse hp, ?_⟩
    rw [Ring.inverse_inverse hp.isUnit,
      inr_mul_inl_comm_of_isGroupLikeElem (isGroupLikeElem_projRight hx) hp,
      inl_projLeft_mul_inr_projRight hx]

/-- The products `a⁻¹ α` and `a α⁻¹` in the double are inverse to each other, for group-like `a`
in `H` and a group-like linear form `α`. -/
theorem inr_inverse_mul_inl_mul_inr_mul_inl_inverse {a : H} (ha : IsGroupLikeElem k a)
    {α : Dual k H} (hα : IsGroupLikeElem k α) :
    inr k H (Ring.inverse a) * inl k H α * (inr k H a * inl k H (Ring.inverse α)) = 1 := by
  rw [mul_assoc, ← mul_assoc (inl k H α), ← inr_mul_inl_comm_of_isGroupLikeElem ha hα,
    mul_assoc (inr k H a), inl_mul_inl, Ring.mul_inverse_cancel _ hα.isUnit, inl_one, mul_one,
    inr_mul_inr, Ring.inverse_mul_cancel _ ha.isUnit, inr_one]

variable (k H) in
/-- `g (1 ⊗ S⁴ x) = (1 ⊗ x) g` in the double, for `g = u⁻¹ S(u)` and `u` the Drinfeld element of
the canonical R-matrix. -/
theorem inverse_drinfeldElement_mul_antipode_mul_inr (x : H) :
    Ring.inverse (drinfeldElement k (rMatrix k H)) *
        HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)) *
          inr k H ((HopfAlgebra.antipode k)^[4] x) =
      inr k H x * (Ring.inverse (drinfeldElement k (rMatrix k H)) *
        HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H))) := by
  have h2 := (isUniversalRMatrix_rMatrix k H).inverse_drinfeldElement_mul_antipode_conj
    (inr k H x)
  rw [antipode_def, antipode_inr, antipode_inr, antipode_inr, antipode_inr] at h2
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  exact h2

/-- If an element `g'` of the double with `g' g = 1`, for `g = u⁻¹ S(u)` and `u` the Drinfeld
element of the canonical R-matrix, also satisfies `g' (1 ⊗ S⁴ x) = (1 ⊗ x) g'` for all `x` in
`H`, then the eighth power of the antipode of `H` is the identity. -/
theorem antipode_iterate_eight_eq_of_mul_eq_one {g' : DrinfeldDouble k H}
    (h1 : g' * (Ring.inverse (drinfeldElement k (rMatrix k H)) *
      HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H))) = 1)
    (h : ∀ x : H, g' * inr k H ((HopfAlgebra.antipode k)^[4] x) = inr k H x * g') (x : H) :
    (HopfAlgebra.antipode k)^[8] x = x := by
  have h3 : inr k H ((HopfAlgebra.antipode k)^[8] x) = inr k H x := by
    have h4 : (HopfAlgebra.antipode k)^[8] x =
        (HopfAlgebra.antipode k)^[4] ((HopfAlgebra.antipode k)^[4] x) :=
      Function.iterate_add_apply (HopfAlgebra.antipode k) 4 4 x
    calc inr k H ((HopfAlgebra.antipode k)^[8] x)
        = g' * (Ring.inverse (drinfeldElement k (rMatrix k H)) *
            HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)) *
              inr k H ((HopfAlgebra.antipode k)^[8] x)) := by
          rw [← mul_assoc, ← mul_assoc, mul_assoc g', h1, one_mul]
      _ = inr k H x := by
          rw [h4, inverse_drinfeldElement_mul_antipode_mul_inr, ← mul_assoc, h, mul_assoc, h1,
            mul_one]
  have h5 := congrArg (projRight k H) h3
  rwa [projRight_inr, projRight_inr] at h5

end DrinfeldDouble

section Quasitriangular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The Drinfeld element `u` of a universal R-matrix commutes with its image `S(u)` under the
antipode. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_comm (hR : IsUniversalRMatrix k R) :
    drinfeldElement k R * HopfAlgebra.antipode k (drinfeldElement k R) =
      HopfAlgebra.antipode k (drinfeldElement k R) * drinfeldElement k R := by
  have h := hR.drinfeldElement_mul_antipode_central (drinfeldElement k R)
  rw [mul_assoc] at h
  exact (hR.isUnit_drinfeldElement.mul_right_inj.1 h).symm

/-- The image `S(u)` of the Drinfeld element of a universal R-matrix under the antipode is
invertible. -/
theorem IsUniversalRMatrix.isUnit_antipode_drinfeldElement (hR : IsUniversalRMatrix k R) :
    IsUnit (HopfAlgebra.antipode k (drinfeldElement k R)) := by
  have hu := hR.isUnit_drinfeldElement
  refine isUnit_iff_exists.mpr ⟨HopfAlgebra.antipode k (Ring.inverse (drinfeldElement k R)), ?_, ?_⟩
  · rw [← HopfAlgebra.antipode_mul_antidistrib, Ring.inverse_mul_cancel _ hu,
      HopfAlgebra.antipode_one]
  · rw [← HopfAlgebra.antipode_mul_antidistrib, Ring.mul_inverse_cancel _ hu,
      HopfAlgebra.antipode_one]

/-- `u S(u)⁻¹` is a left inverse of `g = u⁻¹ S(u)`, for the Drinfeld element `u` of a universal
R-matrix. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_inverse_antipode_mul (hR : IsUniversalRMatrix k R) :
    drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) *
      (Ring.inverse (drinfeldElement k R) * HopfAlgebra.antipode k (drinfeldElement k R)) = 1 := by
  have hu := hR.isUnit_drinfeldElement
  have hs := hR.isUnit_antipode_drinfeldElement
  have hc : Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) *
      Ring.inverse (drinfeldElement k R) = Ring.inverse (drinfeldElement k R) *
        Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R)) := by
    rw [← Ring.inverse_mul (Or.inl hu), ← Ring.inverse_mul (Or.inl hs),
      hR.drinfeldElement_mul_antipode_comm]
  rw [mul_assoc, ← mul_assoc (Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R))), hc,
    mul_assoc, Ring.inverse_mul_cancel _ hs, mul_one, Ring.mul_inverse_cancel _ hu]

/-- `u S(u)⁻¹` is a right inverse of `g = u⁻¹ S(u)`, for the Drinfeld element `u` of a universal
R-matrix. -/
theorem IsUniversalRMatrix.inverse_drinfeldElement_mul_antipode_mul (hR : IsUniversalRMatrix k R) :
    Ring.inverse (drinfeldElement k R) * HopfAlgebra.antipode k (drinfeldElement k R) *
      (drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R))) = 1 := by
  have hu := hR.isUnit_drinfeldElement
  have hs := hR.isUnit_antipode_drinfeldElement
  rw [mul_assoc, ← mul_assoc (HopfAlgebra.antipode k (drinfeldElement k R)),
    ← hR.drinfeldElement_mul_antipode_comm, mul_assoc (drinfeldElement k R),
    Ring.mul_inverse_cancel _ hs, mul_one, Ring.inverse_mul_cancel _ hu]

/-- `u S(u)⁻¹`, the inverse of `g = u⁻¹ S(u)`, is group-like, for the Drinfeld element `u` of a
universal R-matrix. -/
theorem IsUniversalRMatrix.isGroupLikeElem_drinfeldElement_mul_inverse_antipode
    (hR : IsUniversalRMatrix k R) :
    IsGroupLikeElem k
      (drinfeldElement k R * Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k R))) :=
  IsGroupLikeElem.of_mul_eq_one hR.inverse_drinfeldElement_mul_antipode_mul
    hR.drinfeldElement_mul_inverse_antipode_mul
    hR.isGroupLikeElem_inverse_drinfeldElement_mul_antipode

end Quasitriangular

namespace Taft

variable {R : Type*} [CommRing R] (ζ : {ζ : R // ζ ^ 2 + ζ + 1 = 0})

/-- The fourth power of the antipode of the Taft algebra multiplies `x` by `ζ²`. -/
theorem antipode_iterate_four_x :
    (HopfAlgebra.antipode R)^[4] (x ζ) = ((ζ : R) ^ 2) • x ζ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [antipode_antipode_eq, antipode_antipode_eq, scaleHom_x, map_smul, scaleHom_x, smul_smul,
    pow_two]

/-- The eighth power of the antipode of the Taft algebra multiplies `x` by `ζ⁴`. -/
theorem antipode_iterate_eight_x :
    (HopfAlgebra.antipode R)^[8] (x ζ) = ((ζ : R) ^ 4) • x ζ := by
  have h' : ∀ (c : R) (a : Taft ζ), (HopfAlgebra.antipode R)^[4] (c • a) =
      c • (HopfAlgebra.antipode R)^[4] a := fun c a => by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, map_smul]
  rw [Function.iterate_add_apply (HopfAlgebra.antipode R) 4 4, antipode_iterate_four_x, h',
    antipode_iterate_four_x, smul_smul]
  congr 1
  ring

/-- When `ζ ≠ 1`, the fourth power of the antipode of the Taft algebra moves `x`. -/
theorem antipode_iterate_four_x_ne (hζ : (ζ : R) ≠ 1) :
    (HopfAlgebra.antipode R)^[4] (x ζ) ≠ x ζ := by
  rw [antipode_iterate_four_x]
  intro h
  have h1 : (ζ : R) ^ 2 = 1 := eq_one_of_smul_x_eq ζ (h.trans (one_smul R (x ζ)).symm)
  exact hζ (by linear_combination ((ζ : R) - 1) * ζ.2 - (ζ : R) * h1)

/-- When `ζ ≠ 1`, the eighth power of the antipode of the Taft algebra moves `x`. -/
theorem antipode_iterate_eight_x_ne (hζ : (ζ : R) ≠ 1) :
    (HopfAlgebra.antipode R)^[8] (x ζ) ≠ x ζ := by
  rw [antipode_iterate_eight_x]
  intro h
  have h1 : (ζ : R) ^ 4 = 1 := eq_one_of_smul_x_eq ζ (h.trans (one_smul R (x ζ)).symm)
  exact hζ (by linear_combination (-(ζ : R) * ((ζ : R) - 1)) * ζ.2 + h1)

end Taft

end Hopf
