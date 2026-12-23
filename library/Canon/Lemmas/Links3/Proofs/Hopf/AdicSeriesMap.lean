import Canon.Hopf.QuasitriangularQuasiHopf
import Canon.Lemmas.Links3.Proofs.Hopf.AdicSeries
import Canon.Other.Proofs.Lemmas.Algebra.CompletedExtendLinear

/-!
# Maps between completed tensor powers of an algebra of formal series

Let `H = A⟦X⟧` for an algebra `A` over a commutative ring `k`. Under the identification of the
completed tensor powers of `H` with the series over the tensor powers of `A`, the maps `Δ ⊗ id` and
`id ⊗ Δ` of a comultiplication, the exchanges of factors, the maps applying a counit to a factor and
the products of the factors become the maps of series with the same names.

## Main results

* `Published3.Links.AdicSeries.lift_comulRight`, `Published3.Links.AdicSeries.lift_tensorMap`:
  comultiplications applied to a factor.
* `Published3.Links.AdicSeries.lift_map_placeLegs`: maps that move the factors.
* `Published3.Links.AdicSeries.contract_two`, `Published3.Links.AdicSeries.contract_three`: products
  of the factors.
-/

open PowerSeries Hadic
open scoped TensorProduct

noncomputable section

namespace Published3.Links.AdicSeries

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The ideal `(X)` of `k⟦X⟧`. -/
abbrev 𝔪 (k : Type*) [CommRing k] : Ideal k⟦X⟧ := Ideal.span {X}

section Series

variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] {n : ℕ}

/-- The extension of a map out of a tensor power, on one factor. -/
theorem extend_tensorPowerLift (α : Fin n → A →ₐ[k] PowerSeries B)
    (h : ∀ i j, i ≠ j → ∀ x y, Commute (α i x) (α j y)) (i : Fin n) (a : FormalSeries A) :
    extend (Canon.tensorPowerLift α h) (leg n i a) = extend (α i) a := by
  have e : (extend (Canon.tensorPowerLift α h)).comp (leg n i) = extend (α i) :=
    FormalSeries.algHom_ext fun a => by
      rw [AlgHom.comp_apply, leg_const, extend_const, extend_const, Canon.tensorPowerLift_single]
  exact AlgHom.congr_fun e a

/-- The extension of a map followed by a coefficientwise one. -/
theorem extend_map (g : B →ₐ[k] C) (φ : A →ₐ[k] PowerSeries B) (a : FormalSeries A) :
    extend ((PowerSeries.mapAlgHom g).comp φ) a = FormalSeries.map g (extend φ a) :=
  Canon.HAdic.extend_map_left g φ a

/-- The extension of the inclusion of a factor. -/
theorem extend_leg (i : Fin n) (a : FormalSeries A) :
    extend ((Canon.legSeries i).comp (Canon.constSeries k A)) a = leg n i a := by
  have e : extend ((Canon.legSeries i).comp (Canon.constSeries k A)) = leg n i :=
    FormalSeries.algHom_ext fun a => by
      rw [extend_const]
      rfl
  exact AlgHom.congr_fun e a

end Series

section Lift

variable {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k⟦X⟧ T] {n : ℕ}

/-- The extension to the completion of a map followed by a map of complete algebras. -/
theorem lift_comp {B C : Type*} [Ring B] [Algebra k⟦X⟧ B] [Ring C] [Algebra k⟦X⟧ C]
    [IsAdicComplete (𝔪 k) B] [IsAdicComplete (𝔪 k) C] (F : B →ₐ[k⟦X⟧] C) (Ψ : S →ₐ[k⟦X⟧] B)
    (x : AdicAlgebra.completion (𝔪 k) S) : lift (F.comp Ψ) x = F (lift Ψ x) := by
  have e : lift (F.comp Ψ) = F.comp (lift Ψ) := algHom_ext <| AlgHom.ext fun s => by
    simp only [AlgHom.comp_apply, lift_of]
  exact AlgHom.congr_fun e x

/-- The extension of a map, on an induced map of completions. -/
theorem lift_map {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (𝔪 k) B] (Ψ : T →ₐ[k⟦X⟧] B)
    (f : S →ₐ[k⟦X⟧] T) (x : AdicAlgebra.completion (𝔪 k) S) :
    lift Ψ (AdicAlgebra.map (𝔪 k) f x) = lift (Ψ.comp f) x :=
  AlgHom.congr_fun (lift_comp_map Ψ f) x

/-- The map `next Ψ` on the first factors. -/
theorem next_includeLeft (Ψ : T →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)) :
    (next Ψ).comp Algebra.TensorProduct.includeLeft =
      (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)).comp Ψ :=
  AlgHom.ext fun t => by
    rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, next_tmul, map_one, mul_one,
      AlgHom.comp_apply]

/-- The map `next Ψ` on the last factor. -/
theorem next_one_tmul (Ψ : T →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)) (a : FormalSeries A) :
    next Ψ (1 ⊗ₜ a) = leg (n + 1) (Fin.last n) a := by
  rw [next_tmul, map_one, map_one, one_mul]

/-- The value of `f ⊗ id` on a pure tensor. -/
theorem lift_next_tensorMap (Ψ : T →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A))
    (f : S →ₐ[k⟦X⟧] AdicAlgebra.completion (𝔪 k) T) (s : S) (a : FormalSeries A) :
    lift (next Ψ) (AdicAlgebra.tensorMap (𝔪 k) f (AdicAlgebra.of (𝔪 k) (FormalSeries A))
      (AdicAlgebra.of (𝔪 k) _ (s ⊗ₜ a))) =
      FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) (lift Ψ (f s)) *
        leg (n + 1) (Fin.last n) a := by
  rw [AdicAlgebra.tensorMap_of_tmul, map_mul, AdicAlgebra.map_of, lift_of, lift_map,
    next_includeLeft, lift_comp, Algebra.TensorProduct.includeRight_apply, next_one_tmul]

/-- The value of `id ⊗ Δ` on a pure tensor. -/
theorem lift_next_comulRight (Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A))
    (Δ : FormalSeries A →ₐ[k⟦X⟧]
      AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A))
    (s : S) (a : FormalSeries A) (σ : Fin 2 ↪ Fin (n + 2)) (h₀ : σ 0 = (Fin.last n).castSucc)
    (h₁ : σ 1 = Fin.last (n + 1)) :
    lift (next (next Ψ)) (AdicAlgebra.comulRight (𝔪 k) S Δ (AdicAlgebra.of (𝔪 k) _ (s ⊗ₜ a))) =
      FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)
        (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) (Ψ s)) *
        FormalSeries.map (Canon.placeLegs σ) (lift (two k A) (Δ a)) := by
  have e : ((next (next Ψ)).comp (Algebra.TensorProduct.assoc k⟦X⟧ k⟦X⟧ k⟦X⟧ S (FormalSeries A)
      (FormalSeries A)).symm.toAlgHom).comp Algebra.TensorProduct.includeRight =
        (FormalSeries.map (Canon.placeLegs σ)).comp (two k A) := by
    refine Algebra.TensorProduct.ext' fun b c => ?_
    change next (next Ψ) ((1 ⊗ₜ b) ⊗ₜ c) = FormalSeries.map (Canon.placeLegs σ) (two k A (b ⊗ₜ c))
    rw [next_tmul, next_one_tmul, two_tmul, map_mul, map_placeLegs_leg, map_placeLegs_leg,
      map_placeLegs_leg, h₀, h₁]
    rfl
  rw [AdicAlgebra.comulRight, AlgHom.comp_apply, lift_map, AdicAlgebra.tensorMap_of_tmul, map_mul,
    AdicAlgebra.map_of, lift_of, lift_map, e, lift_comp]
  congr 1
  change next (next Ψ) ((s ⊗ₜ 1) ⊗ₜ 1) = _
  rw [next_tmul, next_tmul, map_one, map_one, mul_one, mul_one]

end Lift

/-- Two algebra maps out of a triple tensor product are equal when they agree on pure tensors. -/
theorem algHom_ext_three {R S T U D : Type*} [CommRing R] [Ring S] [Algebra R S] [Ring T]
    [Algebra R T] [Ring U] [Algebra R U] [Ring D] [Algebra R D] {F G : (S ⊗[R] T) ⊗[R] U →ₐ[R] D}
    (h : ∀ a b c, F ((a ⊗ₜ b) ⊗ₜ c) = G ((a ⊗ₜ b) ⊗ₜ c)) : F = G :=
  AlgHom.toLinearMap_injective (TensorProduct.ext_threefold h)

section Comul

/-- Placing the factors twice. -/
theorem map_placeLegs_map_placeLegs {l m n : ℕ} (σ : Fin l ↪ Fin m) (τ : Fin m ↪ Fin n)
    (x : FormalSeries (⨂[k] _ : Fin l, A)) :
    FormalSeries.map (Canon.placeLegs τ) (FormalSeries.map (Canon.placeLegs σ) x) =
      FormalSeries.map (Canon.placeLegs (σ.trans τ)) x := by
  have e : (FormalSeries.map (Canon.placeLegs (k := k) (A := A) τ)).comp
      (FormalSeries.map (Canon.placeLegs σ)) = FormalSeries.map (Canon.placeLegs (σ.trans τ)) :=
    series_algHom_ext fun i a => by
      rw [AlgHom.comp_apply, map_placeLegs_leg, map_placeLegs_leg, map_placeLegs_leg]
      rfl
  exact AlgHom.congr_fun e x

variable (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A))

/-- The map applying `Δ` to the factor `j`, on the factor `j`. -/
theorem extend_comulLeg_self {n : ℕ} (j : Fin n) (σ : Fin 2 ↪ Fin (n + 1)) (h₀ : σ 0 = j.castSucc)
    (h₁ : σ 1 = j.succ) (a : FormalSeries A) : extend (Canon.HAdic.comulLeg Δ j) (leg n j a) =
      FormalSeries.map (Canon.placeLegs σ) (extend Δ a) := by
  rw [Canon.HAdic.comulLeg, extend_tensorPowerLift, if_pos rfl, extend_map]
  congr 3
  exact Function.Embedding.ext (Fin.forall_fin_two.2 ⟨h₀.symm, h₁.symm⟩)

/-- The map applying `Δ` to the factor `j`, on another factor. -/
theorem extend_comulLeg_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) (a : FormalSeries A) :
    extend (Canon.HAdic.comulLeg Δ j) (leg n i a) = leg (n + 1) (j.castSucc.succAbove i) a := by
  rw [Canon.HAdic.comulLeg, extend_tensorPowerLift, if_neg h, extend_leg]

/-- The map applying `Δ` to the factor `j`, on the first factors. -/
theorem extend_comulLeg_castSucc {n : ℕ} (j : Fin n) (x : FormalSeries (⨂[k] _ : Fin n, A)) :
    extend (Canon.HAdic.comulLeg Δ j.castSucc)
        (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) x) =
      FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) (extend (Canon.HAdic.comulLeg Δ j) x) := by
  have e : (extend (Canon.HAdic.comulLeg Δ j.castSucc)).comp
      (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)) =
      (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)).comp
        (extend (Canon.HAdic.comulLeg Δ j)) :=
    series_algHom_ext fun i a => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, map_placeLegs_leg]
      rcases eq_or_ne i j with rfl | h
      · let σ : Fin 2 ↪ Fin (n + 1) := ⟨![i.castSucc, i.succ], by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at h ⊢⟩
        rw [extend_comulLeg_self Δ i σ rfl rfl, map_placeLegs_map_placeLegs]
        exact extend_comulLeg_self Δ i.castSucc (σ.trans Fin.castSuccEmb) rfl rfl _
      · rw [extend_comulLeg_of_ne Δ h, map_placeLegs_leg]
        refine (extend_comulLeg_of_ne Δ (Fin.castSucc_injective n |>.ne h) _).trans ?_
        congr 2
        exact (Fin.castSucc_succAbove_castSucc (i := j.castSucc) (j := i))
  exact AlgHom.congr_fun e x

/-- The last factors of a tensor power. -/
theorem extend_comulLeg_last_leg {n : ℕ} (σ : Fin 2 ↪ Fin (n + 2))
    (h₀ : σ 0 = (Fin.last n).castSucc) (h₁ : σ 1 = Fin.last (n + 1))
    (x : FormalSeries (⨂[k] _ : Fin n, A)) (a : FormalSeries A) :
    extend (Canon.HAdic.comulLeg Δ (Fin.last n))
        (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) x * leg (n + 1) (Fin.last n) a) =
      FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)
        (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb) x) *
        FormalSeries.map (Canon.placeLegs σ) (extend Δ a) := by
  have e : (extend (Canon.HAdic.comulLeg Δ (Fin.last n))).comp
      (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)) =
      (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)).comp
        (FormalSeries.map (Canon.placeLegs Fin.castSuccEmb)) :=
    series_algHom_ext fun i a => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, map_placeLegs_leg, map_placeLegs_leg]
      refine (extend_comulLeg_of_ne Δ (Fin.castSucc_lt_last i).ne _).trans ?_
      congr 2
      exact Fin.succAbove_of_castSucc_lt _ _
        (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last i))
  rw [map_mul, extend_comulLeg_self Δ _ σ h₀ h₁]
  exact congrArg (· * _) (AlgHom.congr_fun e x)

variable {Δ}

/-- The map `id ⊗ Δ`. -/
theorem lift_comulRight {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {n : ℕ}
    (Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)) {Δ' : FormalSeries A →ₐ[k⟦X⟧]
      AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)}
    (hΔ : ∀ a, lift (two k A) (Δ' a) = extend Δ a)
    (x : AdicAlgebra.completion (𝔪 k) (S ⊗[k⟦X⟧] FormalSeries A)) :
    lift (next (next Ψ)) (AdicAlgebra.comulRight (𝔪 k) S Δ' x) =
      extend (Canon.HAdic.comulLeg Δ (Fin.last n)) (lift (next Ψ) x) := by
  have e : (lift (next (next Ψ))).comp (AdicAlgebra.comulRight (𝔪 k) S Δ') =
      (extend (Canon.HAdic.comulLeg Δ (Fin.last n))).comp (lift (next Ψ)) :=
    algHom_ext <| Algebra.TensorProduct.ext' fun s a => by
      let σ : Fin 2 ↪ Fin (n + 2) := ⟨![(Fin.last n).castSucc, Fin.last (n + 1)], by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at h ⊢⟩
      simp only [AlgHom.comp_apply, lift_of]
      rw [lift_next_comulRight Ψ Δ' s a σ rfl rfl, hΔ, next_tmul,
        extend_comulLeg_last_leg Δ σ rfl rfl]
  exact AlgHom.congr_fun e x

/-- A map applying `Δ` to the factor `j`, followed by the identity of a further factor. -/
theorem lift_tensorMap {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k⟦X⟧ T] {n : ℕ}
    {Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)}
    {Ψ' : T →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin (n + 1), A)}
    {F : S →ₐ[k⟦X⟧] AdicAlgebra.completion (𝔪 k) T} {j : Fin n}
    (h : ∀ s, lift Ψ' (F s) = extend (Canon.HAdic.comulLeg Δ j) (Ψ s))
    (x : AdicAlgebra.completion (𝔪 k) (S ⊗[k⟦X⟧] FormalSeries A)) :
    lift (next Ψ') (AdicAlgebra.tensorMap (𝔪 k) F (AdicAlgebra.of (𝔪 k) (FormalSeries A)) x) =
      extend (Canon.HAdic.comulLeg Δ j.castSucc) (lift (next Ψ) x) := by
  have e : (lift (next Ψ')).comp
      (AdicAlgebra.tensorMap (𝔪 k) F (AdicAlgebra.of (𝔪 k) (FormalSeries A))) =
      (extend (Canon.HAdic.comulLeg Δ j.castSucc)).comp (lift (next Ψ)) :=
    algHom_ext <| Algebra.TensorProduct.ext' fun s a => by
      simp only [AlgHom.comp_apply, lift_of]
      rw [lift_next_tensorMap, h, next_tmul, map_mul, extend_comulLeg_castSucc,
        extend_comulLeg_of_ne Δ (Fin.castSucc_lt_last j).ne']
      congr 3
      exact (Fin.succAbove_of_le_castSucc _ _
        (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_lt_last j).le)).symm
  exact AlgHom.congr_fun e x

variable (Δ)

/-- The two notations for the map applying `Δ` to the first of two factors. -/
theorem comulFirst_eq : Canon.comulFirst Δ = Canon.HAdic.comulLeg Δ 0 :=
  PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Canon.comulFirst, Canon.HAdic.comulLeg,
      Canon.tensorPowerLift_single, Canon.tensorPowerLift_single]
    fin_cases i <;> rfl

/-- The two notations for the map applying `Δ` to the second of two factors. -/
theorem comulSecond_eq : Canon.comulSecond Δ = Canon.HAdic.comulLeg Δ 1 :=
  PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Canon.comulSecond, Canon.HAdic.comulLeg,
      Canon.tensorPowerLift_single, Canon.tensorPowerLift_single]
    fin_cases i <;> rfl

end Comul

section Legs

/-- A map of tensor powers of `A⟦X⟧` that moves the factors, in terms of series. -/
theorem lift_map_placeLegs {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k⟦X⟧ T]
    {m n : ℕ} {Ψ : S →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin m, A)}
    {Ψ' : T →ₐ[k⟦X⟧] FormalSeries (⨂[k] _ : Fin n, A)} {f : S →ₐ[k⟦X⟧] T} {σ : Fin m ↪ Fin n}
    (h : Ψ'.comp f = (FormalSeries.map (Canon.placeLegs σ)).comp Ψ)
    (x : AdicAlgebra.completion (𝔪 k) S) :
    lift Ψ' (AdicAlgebra.map (𝔪 k) f x) = FormalSeries.map (Canon.placeLegs σ) (lift Ψ x) := by
  rw [lift_map, h, lift_comp]

/-- Different factors commute. -/
theorem commute_leg {n : ℕ} {i j : Fin n} (h : i ≠ j) (a b : FormalSeries A) :
    Commute (leg (k := k) n i a) (leg n j b) :=
  FormalSeries.commute_map_map _ _ (fun _ _ => Canon.commute_singleAlgHom h _ _) a b

/-- A map of the tensor square to the tensor cube. -/
theorem three_comp {f : FormalSeries A ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧]
      (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A} {σ : Fin 2 ↪ Fin 3}
    (h : ∀ a b, three k A (f (a ⊗ₜ b)) = leg 3 (σ 0) a * leg 3 (σ 1) b) :
    (three k A).comp f = (FormalSeries.map (Canon.placeLegs σ)).comp (two k A) :=
  Algebra.TensorProduct.ext' fun a b => by
    rw [AlgHom.comp_apply, h, AlgHom.comp_apply, two_tmul, map_mul, map_placeLegs_leg,
      map_placeLegs_leg]

/-- A map of the tensor cube to itself. -/
theorem three_comp_three {f : (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A
      →ₐ[k⟦X⟧] (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A} {σ : Fin 3 ↪ Fin 3}
    (h : ∀ a b c, three k A (f ((a ⊗ₜ b) ⊗ₜ c)) =
      leg 3 (σ 0) a * leg 3 (σ 1) b * leg 3 (σ 2) c) :
    (three k A).comp f = (FormalSeries.map (Canon.placeLegs σ)).comp (three k A) :=
  algHom_ext_three fun a b c => by
    rw [AlgHom.comp_apply, h, AlgHom.comp_apply, three_tmul, map_mul, map_mul, map_placeLegs_leg,
      map_placeLegs_leg, map_placeLegs_leg]

/-- The exchange of the first two factors. -/
theorem three_swapFirst : (three k A).comp (Hopf.swapFirst k⟦X⟧ (FormalSeries A)) =
    (FormalSeries.map (Canon.placeLegs ⟨![1, 0, 2], by decide⟩)).comp (three k A) :=
  three_comp_three fun a b c => by
    rw [Hopf.swapFirst_tmul, three_tmul, (commute_leg (by decide) b a).eq]
    rfl

/-- The exchange of the last two factors. -/
theorem three_swapLast : (three k A).comp (Hopf.swapLast k⟦X⟧ (FormalSeries A)) =
    (FormalSeries.map (Canon.placeLegs ⟨![0, 2, 1], by decide⟩)).comp (three k A) :=
  three_comp_three fun a b c => by
    rw [Hopf.swapLast_tmul, three_tmul, mul_assoc, (commute_leg (by decide) c b).eq, ← mul_assoc]
    rfl

/-- The series `Φ₃₁₂`. -/
theorem lift_swapLast_swapFirst (x : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    lift (three k A) (AdicAlgebra.map (𝔪 k) ((Hopf.swapLast k⟦X⟧ (FormalSeries A)).comp
      (Hopf.swapFirst k⟦X⟧ (FormalSeries A))) x) =
      FormalSeries.map (Canon.placeLegs ⟨![2, 0, 1], by decide⟩) (lift (three k A) x) :=
  lift_map_placeLegs (three_comp_three fun a b c => by
    rw [AlgHom.comp_apply, Hopf.swapFirst_tmul, Hopf.swapLast_tmul, three_tmul,
      ((commute_leg (by decide) b a).mul_left (commute_leg (by decide) c a)).eq, mul_assoc]
    rfl) x

/-- The series `Φ₂₃₁`. -/
theorem lift_swapFirst_swapLast (x : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    lift (three k A) (AdicAlgebra.map (𝔪 k) ((Hopf.swapFirst k⟦X⟧ (FormalSeries A)).comp
      (Hopf.swapLast k⟦X⟧ (FormalSeries A))) x) =
      FormalSeries.map (Canon.placeLegs ⟨![1, 2, 0], by decide⟩) (lift (three k A) x) :=
  lift_map_placeLegs (three_comp_three fun a b c => by
    rw [AlgHom.comp_apply, Hopf.swapLast_tmul, Hopf.swapFirst_tmul, three_tmul, mul_assoc,
      ((commute_leg (by decide) a c).mul_left (commute_leg (by decide) b c)).symm.eq]
    rfl) x

/-- The series `u₁₂`. -/
theorem three_includeLeft : (three k A).comp
      (Algebra.TensorProduct.includeLeft : FormalSeries A ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧] _) =
      (FormalSeries.map (Canon.placeLegs ⟨![0, 1], by decide⟩)).comp (two k A) :=
  three_comp fun a b => by
    rw [Algebra.TensorProduct.includeLeft_apply, three_tmul, map_one, mul_one]
    rfl

/-- The series `u₂₃`. -/
theorem three_includeRight_map : (three k A).comp (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight :
        FormalSeries A →ₐ[k⟦X⟧] FormalSeries A ⊗[k⟦X⟧] FormalSeries A) (AlgHom.id k⟦X⟧ _)) =
      (FormalSeries.map (Canon.placeLegs ⟨![1, 2], by decide⟩)).comp (two k A) :=
  three_comp fun a b => by
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply, three_tmul,
      map_one, one_mul]
    rfl

/-- The series `u₁₃`. -/
theorem three_includeLeft_map : (three k A).comp (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft :
        FormalSeries A →ₐ[k⟦X⟧] FormalSeries A ⊗[k⟦X⟧] FormalSeries A) (AlgHom.id k⟦X⟧ _)) =
      (FormalSeries.map (Canon.placeLegs ⟨![0, 2], by decide⟩)).comp (two k A) :=
  three_comp fun a b => by
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply, three_tmul,
      map_one, mul_one]
    rfl

/-- The exchange of the two factors. -/
theorem two_comm : (two k A).comp
      (Algebra.TensorProduct.comm k⟦X⟧ (FormalSeries A) (FormalSeries A)).toAlgHom =
      (FormalSeries.map (Canon.placeLegs ⟨![1, 0], by decide⟩)).comp (two k A) :=
  Algebra.TensorProduct.ext' fun a b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, two_tmul, map_mul, map_placeLegs_leg,
      map_placeLegs_leg]
    exact (two_tmul k b a).trans (commute_leg (by decide) b a).eq

/-- The series `Φ ⊗ 1`. -/
theorem four_includeLeft : (four k A).comp (Algebra.TensorProduct.includeLeft :
      (FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A →ₐ[k⟦X⟧] _) =
      (FormalSeries.map (Canon.placeLegs ⟨![0, 1, 2], by decide⟩)).comp (three k A) :=
  algHom_ext_three fun a b c => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, four_tmul,
      map_one, mul_one, three_tmul, map_mul, map_mul, map_placeLegs_leg, map_placeLegs_leg,
      map_placeLegs_leg]
    rfl

/-- The series `1 ⊗ Φ`. -/
theorem four_includeRight_map : (four k A).comp (Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
        FormalSeries A →ₐ[k⟦X⟧] FormalSeries A ⊗[k⟦X⟧] FormalSeries A) (AlgHom.id k⟦X⟧ _))
      (AlgHom.id k⟦X⟧ _)) =
      (FormalSeries.map (Canon.placeLegs ⟨![1, 2, 3], by decide⟩)).comp (three k A) :=
  algHom_ext_three fun a b c => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply]
    refine (four_tmul k 1 a b c).trans ?_
    rw [map_one, one_mul, three_tmul, map_mul, map_mul, map_placeLegs_leg, map_placeLegs_leg,
      map_placeLegs_leg]
    rfl

end Legs

section Counit

variable {ε : A →ₐ[k] k} {ε' : FormalSeries A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The counit applied to the factor `j`, on the factor `j`. -/
theorem map_counitLeg_self (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) {n : ℕ}
    (j : Fin (n + 1)) (a : FormalSeries A) :
    FormalSeries.map (Canon.HAdic.counitLeg ε j) (leg (n + 1) j a) =
      algebraMap k⟦X⟧ (FormalSeries (⨂[k] _ : Fin n, A)) (ε' a) := by
  have e : (FormalSeries.map (Canon.HAdic.counitLeg ε j)).comp (leg (n + 1) j) =
      (Algebra.ofId k⟦X⟧ (FormalSeries (⨂[k] _ : Fin n, A))).comp ε' :=
    FormalSeries.algHom_ext fun a => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, leg_const, FormalSeries.map_const, hε,
        Canon.HAdic.counitLeg, Canon.tensorPowerLift_single, Fin.insertNth_apply_same]
      exact (PowerSeries.map_C (algebraMap k (⨂[k] _ : Fin n, A)) (ε a)).symm
  exact AlgHom.congr_fun e a

/-- The counit applied to the factor `j`, on another factor. -/
theorem map_counitLeg_succAbove (ε : A →ₐ[k] k) {n : ℕ} (j : Fin (n + 1)) (i : Fin n)
    (a : FormalSeries A) :
    FormalSeries.map (Canon.HAdic.counitLeg ε j) (leg (n + 1) (j.succAbove i) a) = leg n i a := by
  have e : (FormalSeries.map (Canon.HAdic.counitLeg ε j)).comp (leg (n + 1) (j.succAbove i)) =
      leg n i :=
    FormalSeries.algHom_ext fun a => by
      rw [AlgHom.comp_apply, leg_const, leg_const, FormalSeries.map_const,
        Canon.HAdic.counitLeg, Canon.tensorPowerLift_single, Fin.insertNth_apply_succAbove]
  exact AlgHom.congr_fun e a

/-- The map `ε ⊗ id`. -/
theorem one_counit_left (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) :
    (one k A).comp ((Algebra.TensorProduct.lid k⟦X⟧ (FormalSeries A)).toAlgHom.comp
      (Algebra.TensorProduct.map ε' (AlgHom.id k⟦X⟧ _))) =
      (FormalSeries.map (Canon.HAdic.counitLeg ε 0)).comp (two k A) :=
  Algebra.TensorProduct.ext' fun a b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, two_tmul, map_mul,
      map_counitLeg_self hε, Algebra.TensorProduct.map_tmul, ← Algebra.smul_def]
    refine (map_smul (one k A) (ε' a) b).trans (congrArg _ ?_)
    exact (map_counitLeg_succAbove ε 0 0 b).symm

/-- The map `id ⊗ ε`. -/
theorem one_counit_right (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) :
    (one k A).comp ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (FormalSeries A)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ _) ε')) =
      (FormalSeries.map (Canon.HAdic.counitLeg ε 1)).comp (two k A) :=
  Algebra.TensorProduct.ext' fun a b => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, two_tmul, map_mul,
      map_counitLeg_self hε, Algebra.TensorProduct.map_tmul, ← Algebra.commutes, ← Algebra.smul_def]
    refine (map_smul (one k A) (ε' b) a).trans (congrArg _ ?_)
    exact (map_counitLeg_succAbove ε 1 0 a).symm

/-- The map `id ⊗ ε ⊗ id`. -/
theorem two_counit_middle (hε : ∀ a, ε' (FormalSeries.const a) = C (ε a)) :
    (two k A).comp (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (FormalSeries A)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ _) ε')) (AlgHom.id k⟦X⟧ _)) =
      (FormalSeries.map (Canon.HAdic.counitLeg ε 1)).comp (three k A) :=
  algHom_ext_three fun a b c => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, three_tmul, map_mul, map_mul,
      map_counitLeg_self hε, Algebra.TensorProduct.map_tmul, ← Algebra.commutes, ← Algebra.smul_def]
    refine (congrArg (two k A) (TensorProduct.smul_tmul' (ε' b) a c).symm).trans ?_
    rw [map_smul, two_tmul, smul_mul_assoc]
    exact congrArg _ (congrArg₂ _ (map_counitLeg_succAbove ε 1 0 a).symm
      (map_counitLeg_succAbove ε 1 1 c).symm)

end Counit

section Contract

/-- Scalars of `k` act on series as constant series. -/
theorem toPowerSeries_C_smul {B : Type*} [Ring B] [Algebra k B] (r : k) (x : FormalSeries B) :
    FormalSeries.toPowerSeries (C r • x) = r • FormalSeries.toPowerSeries x := by
  rw [FormalSeries.toPowerSeries_smul, PowerSeries.map_C, Algebra.smul_def,
    PowerSeries.algebraMap_apply]

/-- A linear map of series over `k⟦X⟧`, as a linear map over `k`. -/
def overBase {B D : Type*} [Ring B] [Algebra k B] [Ring D] [Algebra k D]
    (F : FormalSeries B →ₗ[k⟦X⟧] FormalSeries D) : PowerSeries B →ₗ[k] PowerSeries D where
  toFun u := FormalSeries.toPowerSeries (F (FormalSeries.toPowerSeries.symm u))
  map_add' u v := by rw [map_add, map_add, map_add]
  map_smul' r u := by
    have h : FormalSeries.toPowerSeries.symm (r • u) =
        (C r : k⟦X⟧) • FormalSeries.toPowerSeries.symm u :=
      FormalSeries.toPowerSeries.injective (toPowerSeries_C_smul r _).symm
    rw [h, map_smul, toPowerSeries_C_smul, RingHom.id_apply]

/-- A linear map over `k⟦X⟧` with the right values on pure tensors is the contraction. -/
theorem contract_eq {n : ℕ} (φ : Fin n → A →ₗ[k] PowerSeries A)
    (F : FormalSeries (⨂[k] _ : Fin n, A) →ₗ[k⟦X⟧] FormalSeries A)
    (h : ∀ a, FormalSeries.toPowerSeries (F (FormalSeries.const (PiTensorProduct.tprod k a))) =
      (List.ofFn fun i => φ i (a i)).prod) (u : FormalSeries (⨂[k] _ : Fin n, A)) :
    Canon.HAdic.contract φ (FormalSeries.toPowerSeries u) = FormalSeries.toPowerSeries (F u) := by
  refine Canon.HAdic.contract_eq φ (overBase F) (fun v => ?_) h u
  have hX : FormalSeries.toPowerSeries.symm (X * v) =
      (X : k⟦X⟧) • FormalSeries.toPowerSeries.symm v := by
    apply FormalSeries.toPowerSeries.injective
    rw [FormalSeries.toPowerSeries_smul, map_X]
    rfl
  change FormalSeries.toPowerSeries (F _) = X * FormalSeries.toPowerSeries (F _)
  rw [hX, map_smul, FormalSeries.toPowerSeries_smul, map_X]

variable (k A) in
/-- The identification of the completion of `A⟦X⟧` with it. -/
def zero : AdicAlgebra.completion (𝔪 k) (FormalSeries A) →ₐ[k⟦X⟧] FormalSeries A :=
  lift (AlgHom.id k⟦X⟧ (FormalSeries A))

/-- The constant series of a pure tensor of two factors. -/
theorem const_tprod_two (a : Fin 2 → A) : two k A (FormalSeries.const (a 0) ⊗ₜ
    FormalSeries.const (a 1)) = FormalSeries.const (PiTensorProduct.tprod k a) := by
  rw [two_tmul, leg_const, leg_const, Canon.tprod_eq_prod_single, ← map_mul]
  simp [List.ofFn_succ]

/-- The constant series of a pure tensor of three factors. -/
theorem const_tprod_three (a : Fin 3 → A) : three k A ((FormalSeries.const (a 0) ⊗ₜ
    FormalSeries.const (a 1)) ⊗ₜ FormalSeries.const (a 2)) =
      FormalSeries.const (PiTensorProduct.tprod k a) := by
  rw [three_tmul, leg_const, leg_const, leg_const, Canon.tprod_eq_prod_single, ← map_mul, ← map_mul]
  simp [List.ofFn_succ, mul_assoc]

/-- The contraction of a series in the completed tensor square. -/
theorem contract_two {f g : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A} {x : FormalSeries A}
    {φ : Fin 2 → A →ₗ[k] PowerSeries A}
    (h₀ : ∀ a, φ 0 a = FormalSeries.toPowerSeries (f (FormalSeries.const a) * x))
    (h₁ : ∀ a, φ 1 a = FormalSeries.toPowerSeries (g (FormalSeries.const a)))
    (y : AdicAlgebra.completion (𝔪 k) (FormalSeries A ⊗[k⟦X⟧] FormalSeries A)) :
    Canon.HAdic.contract φ (FormalSeries.toPowerSeries (lift (two k A) y)) =
      FormalSeries.toPowerSeries
        (zero k A (AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo f x g) y)) := by
  let e := AlgEquiv.ofBijective (lift (two k A)) (lift_bijective (completionLift_two_bijective k A))
  refine (contract_eq φ ((zero k A).toLinearMap ∘ₗ
    AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertTwo f x g) ∘ₗ e.symm.toLinearMap)
    (fun a => ?_) (e y)).trans ?_
  · have ha : e.symm (FormalSeries.const (PiTensorProduct.tprod k a)) = AdicAlgebra.of (𝔪 k) _
        (FormalSeries.const (a 0) ⊗ₜ FormalSeries.const (a 1)) := by
      rw [AlgEquiv.symm_apply_eq, ← const_tprod_two]
      exact (lift_of _ _).symm
    change FormalSeries.toPowerSeries (zero k A (AdicAlgebra.mapLinear (𝔪 k)
      (Hopf.mulInsertTwo f x g) (e.symm _))) = _
    rw [ha, AdicAlgebra.mapLinear_of, zero, lift_of, Hopf.mulInsertTwo_tmul, AlgHom.id_apply,
      map_mul, ← h₀, ← h₁, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_singleton]
    rfl
  · exact congrArg (fun z => FormalSeries.toPowerSeries (zero k A (AdicAlgebra.mapLinear (𝔪 k)
      (Hopf.mulInsertTwo f x g) z))) (e.symm_apply_apply y)

/-- The contraction of a series in the completed tensor cube. -/
theorem contract_three {f g h : FormalSeries A →ₗ[k⟦X⟧] FormalSeries A} {x y : FormalSeries A}
    {φ : Fin 3 → A →ₗ[k] PowerSeries A}
    (h₀ : ∀ a, φ 0 a = FormalSeries.toPowerSeries (f (FormalSeries.const a) * x))
    (h₁ : ∀ a, φ 1 a = FormalSeries.toPowerSeries (g (FormalSeries.const a) * y))
    (h₂ : ∀ a, φ 2 a = FormalSeries.toPowerSeries (h (FormalSeries.const a)))
    (z : AdicAlgebra.completion (𝔪 k)
      ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)) :
    Canon.HAdic.contract φ (FormalSeries.toPowerSeries (lift (three k A) z)) =
      FormalSeries.toPowerSeries
        (zero k A (AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree f x g y h) z)) := by
  let e := AlgEquiv.ofBijective (lift (three k A))
    (lift_bijective (completionLift_three_bijective k A))
  refine (contract_eq φ ((zero k A).toLinearMap ∘ₗ
    AdicAlgebra.mapLinear (𝔪 k) (Hopf.mulInsertThree f x g y h) ∘ₗ e.symm.toLinearMap)
    (fun a => ?_) (e z)).trans ?_
  · have ha : e.symm (FormalSeries.const (PiTensorProduct.tprod k a)) = AdicAlgebra.of (𝔪 k)
        ((FormalSeries A ⊗[k⟦X⟧] FormalSeries A) ⊗[k⟦X⟧] FormalSeries A)
        ((FormalSeries.const (a 0) ⊗ₜ FormalSeries.const (a 1)) ⊗ₜ FormalSeries.const (a 2)) := by
      rw [AlgEquiv.symm_apply_eq, ← const_tprod_three]
      exact (lift_of _ _).symm
    change FormalSeries.toPowerSeries (zero k A (AdicAlgebra.mapLinear (𝔪 k)
      (Hopf.mulInsertThree f x g y h) (e.symm _))) = _
    rw [ha, AdicAlgebra.mapLinear_of, zero, lift_of, Hopf.mulInsertThree_tmul, AlgHom.id_apply,
      map_mul, mul_assoc, map_mul, ← h₀, ← h₁, ← h₂, mul_assoc, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_singleton]
    rfl
  · exact congrArg (fun z => FormalSeries.toPowerSeries (zero k A (AdicAlgebra.mapLinear (𝔪 k)
      (Hopf.mulInsertThree f x g y h) z))) (e.symm_apply_apply z)

end Contract

end Published3.Links.AdicSeries
