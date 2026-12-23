import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootHom

/-!
# Quotients of roots of invertible modules

An element of a tensor product with an invertible module is determined by its products with the
module, so a semilinear map of tensor products determines the first factor once the second is
given.  A root of a product of two invertible modules and a root of the second give one of the
first.

## Main results

* `LanglandsSpectral.eq_of_tmul_eq_tmul`
* `LanglandsSpectral.exists_left_factor`
* `LanglandsSpectral.exists_root_quotient`
-/

universe u

open TensorProduct LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section Module

variable {R : Type u} [CommRing R] {N M : Type u} [AddCommGroup N] [Module R N] [AddCommGroup M]
  [Module R M] [Module.Invertible R M]

/-- Contraction and a product agree up to the value of the form. -/
theorem rid_lTensor_tmul (Ψ : Module.Dual R M) (w : N ⊗[R] M) (y : M) :
    TensorProduct.rid R N (Ψ.lTensor N w) ⊗ₜ[R] y = Ψ y • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, rid_tmul, smul_tmul, Module.Invertible.apply_smul_eq_swap Ψ b y,
      tmul_smul]
  | add u v hu hv => simp only [map_add, add_tmul, smul_add, hu, hv]

/-- Elements with equal products with a spanning set of an invertible module agree. -/
theorem eq_of_tmul_eq_tmul {s : Set M} (hs : Submodule.span R s = ⊤) {x x' : N}
    (h : ∀ y ∈ s, x ⊗ₜ[R] y = x' ⊗ₜ[R] y) : x = x' := by
  have h' : ∀ y : M, x ⊗ₜ[R] y = x' ⊗ₜ[R] y := fun y => by
    have hy : y ∈ Submodule.span R s := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add a b _ _ ha hb => rw [tmul_add, tmul_add, ha, hb]
    | smul r a _ ha => rw [tmul_smul, tmul_smul, ha]
  obtain ⟨n, e, ψ, hψ⟩ := exists_invertible_coordinates (R := R) (M := M)
  rw [← one_smul R x, ← one_smul R x', ← hψ, Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using congrArg (fun w => TensorProduct.rid R N ((ψ i).lTensor N w)) (h' (e i))

end Module

section Semilinear

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {N M N' M' : Type u}
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [Module.Invertible R M]
  [AddCommGroup N'] [Module S N'] [AddCommGroup M'] [Module S M'] [Module.Invertible S M']

/-- A semilinear map of tensor products is the product of a map of first factors with a given
spanning map of invertible second factors. -/
theorem exists_left_factor (g : M →+ M') (hg : ∀ r y, g (r • y) = σ r • g y)
    (hspan : Submodule.span S (Set.range g) = ⊤) (Φ : N ⊗[R] M →+ N' ⊗[S] M')
    (hΦ : ∀ r z, Φ (r • z) = σ r • Φ z) :
    ∃ f : N →+ N', (∀ r x, f (r • x) = σ r • f x) ∧ ∀ x y, f x ⊗ₜ[S] g y = Φ (x ⊗ₜ[R] y) := by
  obtain ⟨n, e, ψ, hψ⟩ := exists_invertible_coordinates (R := R) (M := M)
  obtain ⟨Ψ, hΨ, -, -⟩ := exists_coordinates_extension (ι := Fin n) g hg hspan (e := e) (ψ := ψ) hψ
  let f : N →+ N' :=
    { toFun := fun x => ∑ i, TensorProduct.rid S N' ((Ψ i).lTensor N' (Φ (x ⊗ₜ e i)))
      map_zero' := by simp
      map_add' := fun x y => by simp [add_tmul, Finset.sum_add_distrib] }
  refine ⟨f, fun r x => ?_, fun x y => ?_⟩
  · change ∑ i : Fin n, _ = σ r • ∑ i : Fin n, _
    simp only [Finset.smul_sum, ← smul_tmul', hΦ, map_smul]
  · change (∑ i, TensorProduct.rid S N' ((Ψ i).lTensor N' (Φ (x ⊗ₜ e i)))) ⊗ₜ[S] g y = _
    simp_rw [sum_tmul, rid_lTensor_tmul, hΨ, ← hΦ, ← tmul_smul, ← map_sum, ← tmul_sum]
    rw [sum_apply_smul_eq hψ]

end Semilinear

section Quotient

variable {R : Type u} [CommRing R] {L M N₂ : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M]
  [Module R M] [Module.Invertible R M] [AddCommGroup N₂] [Module R N₂] [Module.Invertible R N₂]

/-- Contraction of the second factor with forms is surjective. -/
theorem exists_contraction :
    ∃ ev : (L ⊗[R] M) ⊗[R] Module.Dual R M →ₗ[R] L, Function.Surjective ev ∧
      ∀ (w : L ⊗[R] M) (Ψ : Module.Dual R M),
        ev (w ⊗ₜ Ψ) = TensorProduct.rid R L (Ψ.lTensor L w) := by
  let b : (L ⊗[R] M) →ₗ[R] Module.Dual R M →ₗ[R] L := TensorProduct.lift
    (LinearMap.mk₂ R (fun l m => (Module.Dual.eval R M m).smulRight l)
      (fun _ _ _ => by ext; simp) (fun r l m => by
        ext Ψ
        simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
        rw [smul_comm])
      (fun _ _ _ => by ext; simp [add_smul]) (fun r l m => by
        ext Ψ
        simp only [map_smul, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [mul_smul]))
  have hb : ∀ (w : L ⊗[R] M) (Ψ : Module.Dual R M),
      b w Ψ = TensorProduct.rid R L (Ψ.lTensor L w) := fun w Ψ => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul l m => simp [b]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  refine ⟨TensorProduct.lift b, fun l => ?_, fun w Ψ => (lift.tmul w Ψ).trans (hb w Ψ)⟩
  obtain ⟨n, f, φ, hφ⟩ := exists_invertible_coordinates (R := R) (M := M)
  refine ⟨∑ i, (l ⊗ₜ f i) ⊗ₜ φ i, ?_⟩
  simp [hb, ← Finset.sum_smul, hφ]

/-- Pairs of forms on a root give all forms on the line. -/
theorem exists_forms_of_pairs (sq₂ : N₂ →ₗ[R] N₂ →ₗ[R] M)
    (hs₂ : Function.Surjective (TensorProduct.lift sq₂)) :
    ∃ δ : Module.Dual R N₂ ⊗[R] Module.Dual R N₂ →ₗ[R] Module.Dual R M, Function.Surjective δ ∧
      ∀ (α β : Module.Dual R N₂) (a b : N₂), δ (α ⊗ₜ β) (sq₂ a b) = α a * β b := by
  let σ₂ := LinearEquiv.ofBijective (TensorProduct.lift sq₂)
    (Module.Invertible.bijective_of_surjective hs₂)
  let δ : Module.Dual R N₂ ⊗[R] Module.Dual R N₂ →ₗ[R] Module.Dual R M :=
    σ₂.symm.dualMap.toLinearMap ∘ₗ TensorProduct.dualDistrib R N₂ N₂
  have hδ : ∀ (α β : Module.Dual R N₂) (a b : N₂), δ (α ⊗ₜ β) (sq₂ a b) = α a * β b := by
    intro α β a b
    change TensorProduct.dualDistrib R N₂ N₂ (α ⊗ₜ β) (σ₂.symm (sq₂ a b)) = _
    rw [show σ₂.symm (sq₂ a b) = a ⊗ₜ b from σ₂.injective (by simp [σ₂]), dualDistrib_apply]
  refine ⟨δ, fun Ψ => ?_, hδ⟩
  obtain ⟨n, e, ψ, hψ⟩ := exists_invertible_coordinates (R := R) (M := N₂)
  refine ⟨∑ i, ∑ l, Ψ (sq₂ (e i) (e l)) • (ψ i ⊗ₜ ψ l), LinearMap.ext fun m => ?_⟩
  obtain ⟨w, rfl⟩ := hs₂ m
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b =>
    conv_rhs => rw [lift.tmul, ← sum_apply_smul_eq hψ a, ← sum_apply_smul_eq hψ b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, lift.tmul, hδ,
      smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

end Quotient

/-- **The quotient of roots**: a root of a product of invertible modules and a root of the second
give a root of the first, with a map from the root of the product to the product of roots. -/
theorem exists_root_quotient {R : Type u} [CommRing R] {L M N₂ P : ModuleCat.{u} R}
    [Module.Invertible R L] [Module.Invertible R M] [Module.Invertible R N₂]
    [Module.Invertible R P] (sq₂ : N₂ →ₗ[R] N₂ →ₗ[R] M)
    (hs₂ : Function.Surjective (TensorProduct.lift sq₂)) (sqP : P →ₗ[R] P →ₗ[R] L ⊗[R] M)
    (hsP : Function.Surjective (TensorProduct.lift sqP)) :
    ∃ (N : ModuleCat.{u} R) (_ : Module.Invertible R N) (sq : N →ₗ[R] N →ₗ[R] L)
      (_ : Function.Surjective (TensorProduct.lift sq)) (j : P →ₗ[R] N ⊗[R] N₂),
      ∀ p p', TensorProduct.map (TensorProduct.lift sq) (TensorProduct.lift sq₂)
        (TensorProduct.tensorTensorTensorComm R N N₂ N N₂ (j p ⊗ₜ j p')) = sqP p p' := by
  obtain ⟨n, e, ψ, hψ⟩ := exists_invertible_coordinates (R := R) (M := N₂)
  obtain ⟨δ, hδs, hδ⟩ := exists_forms_of_pairs sq₂ hs₂
  obtain ⟨ev, hevs, hev⟩ := exists_contraction (R := R) (L := L) (M := M)
  let N := ModuleCat.of R (P ⊗[R] Module.Dual R N₂)
  have hN : Module.Invertible R N :=
    inferInstanceAs (Module.Invertible R (P ⊗[R] Module.Dual R N₂))
  let T := TensorProduct.tensorTensorTensorComm R P (Module.Dual R N₂) P (Module.Dual R N₂)
  let s : N ⊗[R] N →ₗ[R] L := ev ∘ₗ TensorProduct.map (TensorProduct.lift sqP) δ ∘ₗ T.toLinearMap
  have hs : Function.Surjective s :=
    hevs.comp ((TensorProduct.map_surjective hsP hδs).comp T.surjective)
  let j : P →ₗ[R] N ⊗[R] N₂ := ∑ i,
    (TensorProduct.mk R N N₂).flip (e i) ∘ₗ (TensorProduct.mk R P (Module.Dual R N₂)).flip (ψ i)
  have hsN : Function.Surjective (TensorProduct.lift (TensorProduct.curry s)) := by
    rw [show TensorProduct.lift (TensorProduct.curry s) = s from TensorProduct.ext' fun _ _ => rfl]
    exact hs
  refine ⟨N, hN, TensorProduct.curry s, hsN, j, fun p p' => ?_⟩
  have hj : ∀ q, j q = ∑ i, ((q ⊗ₜ[R] ψ i : P ⊗[R] Module.Dual R N₂) : N) ⊗ₜ[R] e i := fun q => by
    simp [j, N]
  simp only [hj, sum_tmul, tmul_sum, map_sum, tensorTensorTensorComm_tmul, map_tmul, lift.tmul]
  have hterm : ∀ i l, s ((p ⊗ₜ[R] ψ i) ⊗ₜ[R] (p' ⊗ₜ[R] ψ l)) ⊗ₜ[R] sq₂ (e i) (e l) =
      (ψ i (e i) * ψ l (e l)) • sqP p p' := fun i l => by
    change ev (TensorProduct.map (TensorProduct.lift sqP) δ
      ((p ⊗ₜ[R] p') ⊗ₜ[R] (ψ i ⊗ₜ[R] ψ l))) ⊗ₜ[R] _ = _
    rw [map_tmul, lift.tmul, hev, rid_lTensor_tmul, hδ]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hterm i l).trans ?_
  simp only [← Finset.sum_smul]
  rw [← Finset.sum_mul_sum, hψ, mul_one, one_smul]

end LanglandsSpectral
