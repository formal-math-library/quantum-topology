import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.Hadic.TensorPowerSucc
import Canon.Lemmas.Hopf.AdicTensor
import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtend

/-!
# Completed tensor powers of an algebra of formal series

Let `A` be an algebra over a commutative ring `k` and `H = A⟦X⟧` the algebra of formal series, an
algebra over `k⟦X⟧`. The completed tensor powers of `H` are the `(X)`-adic completions of the
algebras `H`, `H ⊗ H`, `(H ⊗ H) ⊗ H`, … over `k⟦X⟧`. This file identifies them with the algebras
`A^{⊗n}⟦X⟧` of formal series over the tensor powers of `A`.

## Main results

* `Published3.Links.AdicSeries.completionLift_next_bijective`: the identification for one more
  factor.
-/

open PowerSeries TensorProduct Hadic

noncomputable section

namespace Published3.Links.AdicSeries

variable {k : Type*} [CommRing k]

section Completion

variable (S : Type*) [Ring S] [Algebra k⟦X⟧ S]

/-- The two notations for the ideal `Xⁿ S`. -/
theorem powIdeal_eq (n : ℕ) :
    AdicAlgebra.powIdeal (Ideal.span {(X : k⟦X⟧)}) S n = Hadic.powIdeal k S n := by
  rw [AdicAlgebra.powIdeal, Hadic.powIdeal, Ideal.span_singleton_pow, Ideal.map_span,
    Set.image_singleton]

/-- The map from the completion of an algebra at the ideal `(X)` of `k⟦X⟧` to its `X`-adic
completion. -/
def toHadicHom :
    AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S →ₐ[k⟦X⟧] Hadic.completion k S :=
  AlgHom.codRestrict ((AlgHom.pi fun n =>
    (Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n)).toAlgHom.comp
      (Pi.evalAlgHom k⟦X⟧ (fun n => S ⧸ AdicAlgebra.powIdeal (Ideal.span {(X : k⟦X⟧)}) S n)
        n)).comp (AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S).val) _ fun x m n h => by
    obtain ⟨s, hs⟩ := AdicAlgebra.exists_apply_eq_mk _ S x n
    have hm := AdicAlgebra.completion_factor _ S x h
    rw [hs] at hm
    change Ideal.Quotient.factor (Hadic.powIdeal_le k S h)
      (Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n) (x.1 n)) =
        Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S m) (x.1 m)
    rw [hs, ← hm]
    rfl

/-- The components of an element of the completion. -/
theorem toHadicHom_apply (x : AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S) (n : ℕ) :
    (toHadicHom S x).1 n = Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n) (x.1 n) :=
  rfl

/-- The map to the `X`-adic completion is bijective. -/
theorem toHadicHom_bijective : Function.Bijective (toHadicHom (k := k) S) := by
  refine ⟨fun x y h => AdicAlgebra.completion_ext _ S fun n =>
    (Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n)).injective (congrArg (fun z => z.1 n) h),
    fun y => ?_⟩
  refine ⟨⟨fun n => (Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n)).symm (y.1 n),
    fun m n h => ?_⟩, Hadic.completion_ext k S fun n =>
      (Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n)).apply_symm_apply (y.1 n)⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y.1 n)
  have hm := Hadic.completion_factor k S y h
  rw [← hs] at hm
  change Ideal.Quotient.factor (AdicAlgebra.powIdeal_le _ S h)
    ((Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S n)).symm (y.1 n)) =
      (Ideal.quotientEquivAlgOfEq k⟦X⟧ (powIdeal_eq S m)).symm (y.1 m)
  rw [← hs, ← hm]
  rfl

/-- The completion of an algebra at the ideal `(X)` of `k⟦X⟧` is its `X`-adic completion. -/
def toHadic : AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S ≃ₐ[k⟦X⟧] Hadic.completion k S :=
  AlgEquiv.ofBijective (toHadicHom S) (toHadicHom_bijective S)

/-- The identification of the two completions carries the image of `s` to the image of `s`. -/
theorem toHadic_of (s : S) :
    toHadic S (AdicAlgebra.of (Ideal.span {(X : k⟦X⟧)}) S s) = Hadic.toCompletion k S s :=
  rfl

variable {S} {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- Two linear maps from the completion to a separated module are equal when they agree on the
image of `S`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M]
    {F G : AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S →ₗ[k⟦X⟧] M}
    (h : ∀ s, F (AdicAlgebra.of _ S s) = G (AdicAlgebra.of _ S s)) : F = G := by
  have e : F ∘ₗ (toHadic S).symm.toLinearMap = G ∘ₗ (toHadic S).symm.toLinearMap :=
    Hadic.completion_linearMap_ext k fun s => by
      have hs : (toHadic S).symm (Hadic.toCompletion k S s) = AdicAlgebra.of _ S s := by
        rw [AlgEquiv.symm_apply_eq, toHadic_of]
      change F ((toHadic S).symm _) = G ((toHadic S).symm _)
      rw [hs, h]
  refine LinearMap.ext fun x => ?_
  simpa using LinearMap.congr_fun e (toHadic S x)

/-- Two algebra maps from the completion to a separated algebra are equal when they agree on the
image of `S`. -/
theorem algHom_ext [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]
    {F G : AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S →ₐ[k⟦X⟧] B}
    (h : F.comp (AdicAlgebra.of _ S) = G.comp (AdicAlgebra.of _ S)) : F = G :=
  AlgHom.toLinearMap_injective (linearMap_ext fun s => AlgHom.congr_fun h s)

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The extension of an algebra map to the completion, for a separated and complete target. -/
def lift (Ψ : S →ₐ[k⟦X⟧] B) :
    AdicAlgebra.completion (Ideal.span {(X : k⟦X⟧)}) S →ₐ[k⟦X⟧] B :=
  (Hadic.completionLift k Ψ).comp (toHadic S).toAlgHom

/-- The extension of `Ψ` restricts to `Ψ`. -/
theorem lift_of (Ψ : S →ₐ[k⟦X⟧] B) (s : S) : lift Ψ (AdicAlgebra.of _ S s) = Ψ s :=
  Hadic.completionLift_toCompletion k Ψ s

/-- The extension of `Ψ` restricts to `Ψ`. -/
theorem lift_comp_of (Ψ : S →ₐ[k⟦X⟧] B) : (lift Ψ).comp (AdicAlgebra.of _ S) = Ψ :=
  AlgHom.ext (lift_of Ψ)

/-- The extension of `Ψ` is bijective when that to the `X`-adic completion is. -/
theorem lift_bijective {Ψ : S →ₐ[k⟦X⟧] B} (h : Function.Bijective (Hadic.completionLift k Ψ)) :
    Function.Bijective (lift Ψ) :=
  h.comp (toHadic S).bijective

/-- An extension after a map of completions. -/
theorem lift_comp_map {T : Type*} [Ring T] [Algebra k⟦X⟧ T] (Ψ : T →ₐ[k⟦X⟧] B)
    (f : S →ₐ[k⟦X⟧] T) : (lift Ψ).comp (AdicAlgebra.map _ f) = lift (Ψ.comp f) :=
  algHom_ext <| AlgHom.ext fun s => by
    simp only [AlgHom.comp_apply, AdicAlgebra.map_of, lift_of]

end Completion

/-- Let `Ψ` identify the completion of `S` with `B`, and let `G` identify the completed tensor
product of `B` and `C` with `D`. Then the map `s ⊗ c ↦ G (Ψ s ⊗ c)` identifies the completion of
`S ⊗ C` with `D`. -/
theorem completionLift_tensor_bijective {S B C D : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring B]
    [Algebra k⟦X⟧ B] [Ring C] [Algebra k⟦X⟧ C] [Ring D] [Algebra k⟦X⟧ D]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) D]
    {Ψ : S →ₐ[k⟦X⟧] B} (hΨ : Function.Bijective (completionLift k Ψ))
    {G : completedTensor k B C →ₐ[k⟦X⟧] D} (hG : Function.Bijective G)
    {χ : S ⊗[k⟦X⟧] C →ₐ[k⟦X⟧] D} (h : ∀ s c, χ (s ⊗ₜ c) = G (tmul k (Ψ s) c)) :
    Function.Bijective (completionLift k χ) := by
  let e : Hadic.completion k S ≃ₐ[k⟦X⟧] B := AlgEquiv.ofBijective _ hΨ
  let f : Hadic.completion k S ⊗[k⟦X⟧] C ≃ₐ[k⟦X⟧] B ⊗[k⟦X⟧] C :=
    Algebra.TensorProduct.congr e AlgEquiv.refl
  let e' := completionAlgEquiv k (S := Hadic.completion k S ⊗[k⟦X⟧] C) (T := B ⊗[k⟦X⟧] C) f
  let e'' := (completedTensorCompletionEquiv k S C).symm
  have hk : G.toLinearMap ∘ₗ e'.toLinearMap ∘ₗ e''.toLinearMap = (completionLift k χ).toLinearMap :=
    completedTensor_linearMap_ext k fun s c => by
      have hs : e'' (tmul k s c) = tmul k (toCompletion k S s) c := by
        rw [AlgEquiv.symm_apply_eq, completedTensorCompletionEquiv_tmul]
      have he : e (toCompletion k S s) = Ψ s := completionLift_toCompletion k Ψ s
      change G (e' (e'' (tmul k s c))) = completionLift k χ (tmul k s c)
      rw [hs, Hadic.tmul, completionAlgEquiv_toCompletion, Hadic.tmul,
        completionLift_toCompletion, h, ← he]
      rfl
  have hb : Function.Bijective (G.toLinearMap ∘ₗ e'.toLinearMap ∘ₗ e''.toLinearMap) :=
    hG.comp (e'.bijective.comp e''.bijective)
  rw [hk] at hb
  exact hb

section Power

variable {A : Type*} [Ring A] [Algebra k A]

/-- A series placed in the `i`-th factor of the tensor power. -/
def leg (n : ℕ) (i : Fin n) :
    FormalSeries A →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A) :=
  FormalSeries.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => A) i)

/-- The constant series `a` placed in the `i`-th factor. -/
theorem leg_const (n : ℕ) (i : Fin n) (a : A) :
    leg (k := k) n i (FormalSeries.const a) = FormalSeries.const
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => A) i a) :=
  FormalSeries.map_const _ a

/-- The first factors of a tensor power commute with the last one. -/
theorem commute_castSucc_last (n : ℕ) (t : ⨂[k] _ : Fin n, A) (a : A) :
    Commute (Canon.placeLegs (k := k) (A := A) Fin.castSuccEmb t)
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) => A) (Fin.last n) a) :=
  Canon.commute_placeLegs_single (fun i => (Fin.castSucc_lt_last i).ne) t a

/-- Let `Ψ` be an algebra map from `S` to the series over the `n`-th tensor power of `A`. This is
the map from `S ⊗ A⟦X⟧` to the series over the next tensor power that sends `s ⊗ a` to the product
of `Ψ s` in the first factors and `a` in the last one. -/
def next {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {n : ℕ}
    (Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)) :
    S ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin (n + 1), A) :=
  Algebra.TensorProduct.lift
    ((FormalSeries.map (Canon.placeLegs (k := k) (A := A) Fin.castSuccEmb)).comp Ψ)
    (leg (n + 1) (Fin.last n)) fun _ _ =>
      FormalSeries.commute_map_map _ _ (commute_castSucc_last n) _ _

/-- The value of `next Ψ` on a pure tensor. -/
theorem next_tmul {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {n : ℕ}
    (Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)) (s : S) (a : FormalSeries A) :
    next Ψ (s ⊗ₜ a) = FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) (Ψ s) *
      leg (n + 1) (Fin.last n) a :=
  Algebra.TensorProduct.lift_tmul _ _ _ s a

/-- The first factors and the last one identify the tensor power of order `n + 1` with the tensor
product of the tensor power of order `n` with `A`. -/
theorem lift_placeLegs_single_bijective (n : ℕ) :
    Function.Bijective (Algebra.TensorProduct.lift
      (Canon.placeLegs (k := k) (A := A) (Fin.castSuccEmb (n := n)))
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) => A) (Fin.last n))
      (commute_castSucc_last n)) := by
  let e : (⨂[k] _ : Fin n, A) ⊗[k] A ≃ₗ[k] ⨂[k] _ : Fin (n + 1), A :=
    (TensorProduct.congr (LinearEquiv.refl k (⨂[k] _ : Fin n, A))
      (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm).trans
        TensorPower.mulEquiv
  have he : ∀ (x : Fin n → A) (a : A), e (PiTensorProduct.tprod k x ⊗ₜ a) =
      PiTensorProduct.tprod k (Fin.snoc x a : Fin (n + 1) → A) := fun x a => by
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      PiTensorProduct.subsingletonEquiv_symm_apply']
    exact (TensorPower.tprod_mul_tprod k x (fun _ : Fin 1 => a)).trans
      (congrArg _ (Fin.append_right_eq_snoc x fun _ : Fin 1 => a))
  have h : (Algebra.TensorProduct.lift
      (Canon.placeLegs (k := k) (A := A) (Fin.castSuccEmb (n := n)))
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin (n + 1) => A) (Fin.last n))
      (commute_castSucc_last n)).toLinearMap =
        e.toLinearMap := by
    refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun x =>
      LinearMap.ext fun a => ?_))
    refine (Algebra.TensorProduct.lift_tmul _ _ (commute_castSucc_last n)
      (PiTensorProduct.tprod k x) a).trans
      (Eq.trans ?_ (he x a).symm)
    rw [Canon.tprod_eq_prod_single x, Canon.tprod_eq_prod_single (Fin.snoc x a), List.ofFn_succ',
      List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.snoc_last, map_list_prod,
      List.map_ofFn]
    refine congrArg (fun l => List.prod (List.ofFn l) * _) (funext fun i => ?_)
    rw [Fin.snoc_castSucc]
    exact Canon.tensorPowerLift_single _ _ i (x i)
  exact (congrArg (fun f : _ →ₗ[k] _ => Function.Bijective f) h).mpr e.bijective

/-- If the extension of `Ψ` to the completion is bijective, then so is that of `next Ψ`. -/
theorem completionLift_next_bijective {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {n : ℕ}
    {Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)}
    (h : Function.Bijective (Hadic.completionLift k Ψ)) :
    Function.Bijective (Hadic.completionLift k (next Ψ)) :=
  completionLift_tensor_bijective h
    (FormalSeries.tensorLift_bijective _ _ _ (lift_placeLegs_single_bijective n)) fun s a =>
      (next_tmul Ψ s a).trans (FormalSeries.tensorLift_tmul _ _ _ _ _).symm

/-- Maps between tensor powers that put the factors in given places, on one leg. -/
theorem map_placeLegs_leg {m n : ℕ} (σ : Fin m ↪ Fin n) (i : Fin m) (a : FormalSeries A) :
    FormalSeries.map (Canon.placeLegs (k := k) σ) (leg m i a) = leg n (σ i) a := by
  have h : (FormalSeries.map (Canon.placeLegs (k := k) (A := A) σ)).comp (leg m i) =
      leg n (σ i) := FormalSeries.algHom_ext fun a => by
    rw [AlgHom.comp_apply, leg_const, leg_const, FormalSeries.map_const]
    exact congrArg _ (Canon.tensorPowerLift_single _ _ i a)
  exact AlgHom.congr_fun h a

variable (k A)

/-- The tensor power of order one. -/
def one : FormalSeries A →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin 1, A) :=
  leg 1 0

/-- The map `a ⊗ b ↦ a₀ b₁` to the series over the tensor square. -/
def two : FormalSeries A ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin 2, A) :=
  next (one k A)

/-- The map `(a ⊗ b) ⊗ c ↦ a₀ b₁ c₂` to the series over the tensor cube. -/
def three : (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧]
    FormalSeries (⨂[k] _ : Fin 3, A) :=
  next (two k A)

/-- The map `((a ⊗ b) ⊗ c) ⊗ d ↦ a₀ b₁ c₂ d₃` to the series over the fourth tensor power. -/
def four : ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧]
    FormalSeries A →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin 4, A) :=
  next (three k A)

variable {A}

/-- The map to series over the tensor square, on a pure tensor. -/
theorem two_tmul (a b : FormalSeries A) : two k A (a ⊗ₜ b) = leg 2 0 a * leg 2 1 b := by
  rw [two, next_tmul, one, map_placeLegs_leg]
  rfl

/-- The map to series over the tensor cube, on a pure tensor. -/
theorem three_tmul (a b c : FormalSeries A) :
    three k A ((a ⊗ₜ b) ⊗ₜ c) = leg 3 0 a * leg 3 1 b * leg 3 2 c := by
  rw [three, next_tmul, two_tmul, map_mul, map_placeLegs_leg, map_placeLegs_leg]
  rfl

/-- The map to series over the fourth tensor power, on a pure tensor. -/
theorem four_tmul (a b c d : FormalSeries A) : four k A (((a ⊗ₜ b) ⊗ₜ c) ⊗ₜ d) =
    leg 4 0 a * leg 4 1 b * leg 4 2 c * leg 4 3 d := by
  rw [four, next_tmul, three_tmul, map_mul, map_mul, map_placeLegs_leg, map_placeLegs_leg,
    map_placeLegs_leg]
  rfl

variable (A)

/-- The completion of `A⟦X⟧`. -/
theorem completionLift_one_bijective : Function.Bijective (Hadic.completionLift k (one k A)) := by
  have hs : Function.Bijective
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 => A) 0) := by
    convert (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm.bijective
      using 1
    funext a
    rw [PiTensorProduct.subsingletonEquiv_symm_apply', PiTensorProduct.singleAlgHom_apply]
    refine congrArg _ (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact (Pi.mulSingle_eq_same (M := fun _ : Fin 1 => A) 0 a).symm
  let e : A ≃ₐ[k] ⨂[k] _ : Fin 1, A := AlgEquiv.ofBijective _ hs
  have h₁ : (one k A).comp (FormalSeries.map e.symm.toAlgHom) = AlgHom.id k⟦X⟧ _ :=
    FormalSeries.algHom_ext fun a => by
      rw [AlgHom.comp_apply, FormalSeries.map_const, one, leg_const]
      exact congrArg _ (e.apply_symm_apply a)
  have h₂ : (FormalSeries.map e.symm.toAlgHom).comp (one k A) = AlgHom.id k⟦X⟧ _ :=
    FormalSeries.algHom_ext fun a => by
      rw [AlgHom.comp_apply, one, leg_const, FormalSeries.map_const]
      exact congrArg _ (e.symm_apply_apply a)
  have h₃ : Function.Bijective (one k A) :=
    Function.bijective_iff_has_inverse.2 ⟨FormalSeries.map e.symm.toAlgHom,
      fun x => AlgHom.congr_fun h₂ x, fun x => AlgHom.congr_fun h₁ x⟩
  have h₄ : Hadic.completionLift k (one k A) =
      (one k A).comp (toCompletionEquiv k (FormalSeries A)).symm.toAlgHom :=
    completion_algHom_ext k fun a => by
      rw [completionLift_toCompletion]
      exact congrArg _ ((toCompletionEquiv k (FormalSeries A)).symm_apply_apply a).symm
  rw [h₄]
  exact h₃.comp (toCompletionEquiv k (FormalSeries A)).symm.bijective

/-- The completion of the tensor square of `A⟦X⟧`. -/
theorem completionLift_two_bijective : Function.Bijective (Hadic.completionLift k (two k A)) :=
  completionLift_next_bijective (completionLift_one_bijective k A)

/-- The completion of the tensor cube of `A⟦X⟧`. -/
theorem completionLift_three_bijective :
    Function.Bijective (Hadic.completionLift k (three k A)) :=
  completionLift_next_bijective (completionLift_two_bijective k A)

/-- The completion of the fourth tensor power of `A⟦X⟧`. -/
theorem completionLift_four_bijective : Function.Bijective (Hadic.completionLift k
    (S := ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)
    (four k A)) :=
  completionLift_next_bijective (completionLift_three_bijective k A)

end Power

section Extend

variable {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- The continuous extension of an algebra map `B → C⟦X⟧` to `B⟦X⟧`, as a map of algebras over
`k⟦X⟧`. -/
def extend (φ : B →ₐ[k] PowerSeries C) : FormalSeries B →ₐ[k⟦X⟧] FormalSeries C where
  toRingHom := (Canon.HAdic.extend φ).toRingHom
  commutes' r := by
    have h : ∀ i j, coeff j (φ (coeff i (PowerSeries.map (algebraMap k B) r))) =
        if j = 0 then algebraMap k C (coeff i r) else 0 := fun i j => by
      rw [coeff_map, AlgHom.commutes, PowerSeries.algebraMap_apply, coeff_C]
    refine PowerSeries.ext fun N => ?_
    refine (Canon.HAdic.coeff_extend φ _ N).trans ?_
    change _ = coeff N (PowerSeries.map (algebraMap k C) r)
    rw [Finset.sum_eq_single (N, 0) (fun p hp hne => ?_) (fun hN => absurd ?_ hN), coeff_map]
    · exact (h N 0).trans (if_pos rfl)
    · refine (h p.1 p.2).trans (if_neg fun h0 => hne (Prod.ext ?_ h0))
      have := Finset.mem_antidiagonal.1 hp
      omega
    · rw [Finset.mem_antidiagonal, add_zero]

/-- The extension of `φ` has the value `φ b` at the constant series `b`. -/
theorem extend_const (φ : B →ₐ[k] PowerSeries C) (b : B) :
    extend φ (FormalSeries.const b) = FormalSeries.toPowerSeries.symm (φ b) :=
  Canon.HAdic.extend_apply_C φ b

/-- Two algebra maps from the series over a tensor power to a separated algebra are equal when they
agree on constant series in one factor. -/
theorem series_algHom_ext {n : ℕ} {D : Type*} [Ring D] [Algebra k⟦X⟧ D]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) D]
    {F G : FormalSeries (⨂[k] _ : Fin n, A) →ₐ[k⟦X⟧] D}
    (h : ∀ i a, F (leg n i (FormalSeries.const a)) = G (leg n i (FormalSeries.const a))) :
    F = G := by
  have hc : ∀ r : k, FormalSeries.const (algebraMap k (⨂[k] _ : Fin n, A) r) =
      algebraMap k⟦X⟧ (FormalSeries (⨂[k] _ : Fin n, A)) (PowerSeries.C r) := fun r =>
    (PowerSeries.map_C (algebraMap k (⨂[k] _ : Fin n, A)) r).symm
  refine FormalSeries.algHom_ext fun t => RingHom.congr_fun (Canon.tensorPower_ringHom_ext
    (F := (F : _ →+* D).comp FormalSeries.const) (G := (G : _ →+* D).comp FormalSeries.const)
    (f := PowerSeries.C) (fun r => ?_) (fun r => ?_) fun i a => ?_) t
  · exact (congrArg F (hc r)).trans (F.commutes _)
  · exact (congrArg G (hc r)).trans (G.commutes _)
  · have := h i a
    rwa [leg_const] at this

end Extend

end Published3.Links.AdicSeries
