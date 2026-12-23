/-
Maps out of a free algebra with dual bases, as copies of a quotient of a polynomial ring.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Maps out of a split algebra

An algebra with dual bases for a trace has as maps into a module the tensor product with that
module.  When the module is an algebra whose tensor product with the first one is presented as a
quotient of a free algebra with dual bases over a smaller ring, the maps are copies of the
quotient of that ring, and multiplications in the source by elements of the smaller ring become
multiplications.

## Main results

* `FoamCat.exists_homEquiv_tensor`: maps are tensors.
* `FoamCat.exists_tensorEquiv`: a presentation of a tensor product.
* `FoamCat.exists_quotientEquiv_pi`: a quotient by scalars is copies of a quotient.
* `FoamCat.exists_homEquiv_pi`: **maps as copies of a quotient**.
-/

open scoped TensorProduct

noncomputable section

namespace FoamCat

section Hom
variable {R Q M ι : Type*} [CommRing R] [CommRing Q] [Algebra R Q] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι]

/-- Maps out of an algebra with dual bases for a trace are tensors with the algebra, and
multiplication in the source is multiplication. -/
theorem exists_homEquiv_tensor (ε : Q →ₗ[R] R) (u v : ι → Q)
    (hrec : ∀ f, ∑ T, ε (f * u T) • v T = f)
    (hdual : ∀ T T', ε (u T * v T') = if T = T' then 1 else 0) :
    ∃ e : (Q →ₗ[R] M) ≃+ Q ⊗[R] M, ∀ x ψ,
      e (ψ ∘ₗ LinearMap.mulLeft R x) = LinearMap.rTensor M (LinearMap.mulLeft R x) (e ψ) := by
  have hsep : ∀ f, (∀ T, ε (f * v T) = 0) → f = 0 := fun f hf => by
    rw [← hrec f]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [← hrec (u T)]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hf, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, zero_smul]
  have hrec' : ∀ f, ∑ T, ε (f * v T) • u T = f := fun f =>
    sub_eq_zero.1 <| hsep _ fun T => by simp [sub_mul, Finset.sum_mul, hdual]
  let F : Q ⊗[R] M →ₗ[R] (Q →ₗ[R] M) := TensorProduct.lift
    (LinearMap.mk₂ R (fun q m => ((ε ∘ₗ LinearMap.mulLeft R q).smulRight m))
      (fun a b m => LinearMap.ext fun z => by simp [add_mul, add_smul])
      (fun c a m => LinearMap.ext fun z => by simp [smul_smul])
      (fun a m m' => LinearMap.ext fun z => by simp [smul_add])
      (fun c a m => LinearMap.ext fun z => by exact smul_comm (ε (a * z)) c m))
  have hF : ∀ q m z, F (q ⊗ₜ m) z = ε (q * z) • m := fun q m z => by simp [F]
  let G : (Q →ₗ[R] M) →+ Q ⊗[R] M :=
    AddMonoidHom.mk' (fun ψ => ∑ T, v T ⊗ₜ[R] ψ (u T))
      fun ψ ψ' => by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  have hFG : ∀ ψ, F (G ψ) = ψ := fun ψ => LinearMap.ext fun z => by
    conv_rhs => rw [← hrec' z]
    simp [G, hF, map_sum, fun T => mul_comm (v T) z]
  have hGF : ∀ t, G (F t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q m =>
      conv_rhs => rw [← hrec q]
      simp [G, hF, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨{ G with invFun := F, left_inv := hFG, right_inv := hGF }, fun x ψ => ?_⟩
  refine (Function.LeftInverse.injective hGF) (LinearMap.ext fun z => ?_)
  change F (G (ψ ∘ₗ LinearMap.mulLeft R x)) z = F (LinearMap.rTensor M _ (G ψ)) z
  rw [hFG]
  conv_lhs => rw [LinearMap.comp_apply, ← hrec' (LinearMap.mulLeft R x z)]
  simp [G, hF, map_sum, mul_comm, mul_left_comm]

end Hom

section Presentation

variable {R Q W T : Type*} [CommRing R] [CommRing Q] [CommRing W] [CommRing T]
  [Algebra R Q] [Algebra R W]

/-- A tensor product is presented by compatible maps of the factors with an inverse that they
determine. -/
theorem exists_tensorEquiv (α : Q →+* T) (β : W →+* T)
    (h : ∀ r, α (algebraMap R Q r) = β (algebraMap R W r)) (γ : T →+* Q ⊗[R] W)
    (hα : ∀ q, γ (α q) = q ⊗ₜ 1) (hβ : ∀ w, γ (β w) = 1 ⊗ₜ w)
    (hgen : ∀ δ : T →+* T, (∀ q, δ (α q) = α q) → (∀ w, δ (β w) = β w) → δ = RingHom.id T) :
    ∃ e : Q ⊗[R] W ≃+* T, ∀ q w, e (q ⊗ₜ w) = α q * β w := by
  let _ : Algebra R T := (α.comp (algebraMap R Q)).toAlgebra
  let a : Q →ₐ[R] T := { α with commutes' := fun _ => rfl }
  let b : W →ₐ[R] T := { β with commutes' := fun r => (h r).symm }
  let f := Algebra.TensorProduct.productMap a b
  have hf : ∀ q w, f (q ⊗ₜ w) = α q * β w := fun q w =>
    Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  have h₁ : ∀ t, γ (f t) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul q w => rw [hf, map_mul, hα, hβ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h₂ : f.toRingHom.comp γ = RingHom.id T :=
    hgen _ (fun q => by simp [hα, hf]) fun w => by simp [hβ, hf]
  exact ⟨{ f.toRingHom with
    invFun := γ
    left_inv := h₁
    right_inv := fun t => RingHom.congr_fun h₂ t }, hf⟩

end Presentation

section Pi

variable {S T ι κ : Type*} [CommRing S] [CommRing T] [Fintype ι] [DecidableEq ι]

/-- A quotient of an algebra with dual bases by scalars is copies of the quotient of the
scalars. -/
theorem exists_quotientEquiv_pi (φ : S →+* T) (ε : T →+ S) (u v : ι → T)
    (hlin : ∀ r f, ε (φ r * f) = r * ε f) (hrec : ∀ f, ∑ i, φ (ε (f * u i)) * v i = f)
    (hdual : ∀ i j, ε (u i * v j) = if i = j then 1 else 0) (ρ : κ → S) :
    ∃ e : T ⧸ Ideal.span (Set.range (φ ∘ ρ)) ≃+ (ι → S ⧸ Ideal.span (Set.range ρ)),
      ∀ s z, e (Ideal.Quotient.mk _ (φ s) * z) = fun i => Ideal.Quotient.mk _ s * e z i := by
  let G : T →+ (ι → S ⧸ Ideal.span (Set.range ρ)) :=
    AddMonoidHom.mk' (fun f i => Ideal.Quotient.mk _ (ε (f * u i))) fun f g =>
      funext fun i => by simp [add_mul]
  have hI : ∀ f ∈ Ideal.span (Set.range (φ ∘ ρ)), ∀ g, ε (f * g) ∈ Ideal.span (Set.range ρ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨l, rfl⟩ := hf
      exact fun g => by
        rw [Function.comp_apply, hlin]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add f g _ _ hf hg => exact fun x => by rw [add_mul, map_add]; exact add_mem (hf x) (hg x)
    | smul c f _ hf => exact fun g => by rw [smul_eq_mul, mul_right_comm, mul_comm]; exact hf _
  have hker : ∀ f, f ∈ Ideal.span (Set.range (φ ∘ ρ)) ↔ G f = 0 := fun f => by
    refine ⟨fun hf => funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hI f hf _), fun hf => ?_⟩
    rw [← hrec f, Set.range_comp, ← Ideal.map_span]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _
      (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hf i)))
  let G' : T ⧸ Ideal.span (Set.range (φ ∘ ρ)) →+ (ι → S ⧸ Ideal.span (Set.range ρ)) :=
    QuotientAddGroup.lift (Ideal.span (Set.range (φ ∘ ρ))).toAddSubgroup G fun f hf => (hker f).1 hf
  have hG : ∀ f, G' (Ideal.Quotient.mk _ f) = G f := fun f => rfl
  have hbij : Function.Bijective G' := by
    refine ⟨(injective_iff_map_eq_zero G').2 fun z hz => ?_, fun c => ?_⟩
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker f).2 ((hG f).symm.trans hz))
    · refine ⟨Ideal.Quotient.mk _ (∑ i, φ (c i).out * v i), funext fun i => ?_⟩
      rw [hG]
      simp only [G, AddMonoidHom.mk'_apply, mul_assoc, hlin, mul_comm (v _), hdual,
        map_sum]
      simp [apply_ite, Ideal.Quotient.mk_out]
  refine ⟨AddEquiv.ofBijective G' hbij, fun s z => funext fun i => ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul]
  change G (φ s * f) i = _ * G f i
  simp [G, mul_assoc, hlin]

end Pi

variable {R Q W S T ι ι' κ : Type*} [CommRing R] [CommRing Q] [CommRing W] [CommRing S]
  [CommRing T] [Algebra R Q] [Algebra R W] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι']

/-- **Maps as copies of a quotient.** -/
theorem exists_homEquiv_pi (ε : Q →ₗ[R] R) (u v : ι → Q)
    (hrec : ∀ f, ∑ i, ε (f * u i) • v i = f)
    (hdual : ∀ i j, ε (u i * v j) = if i = j then 1 else 0)
    (φ : S →+* T) (ε' : T →+ S) (u' v' : ι' → T)
    (hlin' : ∀ r f, ε' (φ r * f) = r * ε' f) (hrec' : ∀ f, ∑ i, φ (ε' (f * u' i)) * v' i = f)
    (hdual' : ∀ i j, ε' (u' i * v' j) = if i = j then 1 else 0) (ρ : κ → S)
    (α : Q →+* T ⧸ Ideal.span (Set.range (φ ∘ ρ)))
    (β : W →+* T ⧸ Ideal.span (Set.range (φ ∘ ρ)))
    (h : ∀ r, α (algebraMap R Q r) = β (algebraMap R W r))
    (γ : T ⧸ Ideal.span (Set.range (φ ∘ ρ)) →+* Q ⊗[R] W)
    (hα : ∀ q, γ (α q) = q ⊗ₜ 1) (hβ : ∀ w, γ (β w) = 1 ⊗ₜ w)
    (hgen : ∀ δ : T ⧸ Ideal.span (Set.range (φ ∘ ρ)) →+* T ⧸ Ideal.span (Set.range (φ ∘ ρ)),
      (∀ q, δ (α q) = α q) → (∀ w, δ (β w) = β w) → δ = RingHom.id _) :
    ∃ e : (Q →ₗ[R] W) ≃+ (ι' → S ⧸ Ideal.span (Set.range ρ)),
      ∀ x s, α x = Ideal.Quotient.mk _ (φ s) → ∀ ψ,
        e (ψ ∘ₗ LinearMap.mulLeft R x) = fun i => Ideal.Quotient.mk _ s * e ψ i := by
  obtain ⟨e₁, he₁⟩ := exists_homEquiv_tensor (M := W) ε u v hrec hdual
  obtain ⟨e₂, he₂⟩ := exists_tensorEquiv α β h γ hα hβ hgen
  obtain ⟨e₃, he₃⟩ := exists_quotientEquiv_pi φ ε' u' v' hlin' hrec' hdual' ρ
  refine ⟨(e₁.trans e₂.toAddEquiv).trans e₃, fun x s hx ψ => ?_⟩
  have hmul : ∀ z, e₂ (LinearMap.rTensor W (LinearMap.mulLeft R x) z) = α x * e₂ z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q w => simp [he₂, mul_assoc]
    | add z z' hz hz' => simp [map_add, hz, hz', mul_add]
  change e₃ (e₂ (e₁ _)) = fun i => _ * e₃ (e₂ (e₁ ψ)) i
  rw [he₁, hmul, hx, he₃]

end FoamCat
