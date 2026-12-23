/-
Simple objects and semisimplicity of the category of finite-dimensional representations of an
algebra; the case of a Hopf algebra with a normalised integral, and of an involutory Hopf
algebra.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simple objects and semisimplicity in `Hopf.FDRep`

## Simple objects

Let `A` be an algebra over a field `k`. The first part of this file relates the categorical
notions in `Hopf.FDRep k A` to linear algebra.

* `Hopf.FDRep.sub`: a subspace stable under the action, as an object, with its inclusion
  `Hopf.FDRep.subInclusion`.
* `Hopf.FDRep.mono_of_injective`, `Hopf.FDRep.injective_of_mono`, `Hopf.FDRep.bijective_of_isIso`,
  `Hopf.FDRep.isIso_of_bijective`: monomorphisms are the injective morphisms and isomorphisms the
  bijective ones.
* `Hopf.FDRep.simple_iff`: an object is simple in Mathlib's sense (`CategoryTheory.Simple`)
  exactly when its space is not zero and has no stable subspaces other than zero and itself.
* `Hopf.FDRep.isIso_of_simple`: Schur's lemma.
* `Hopf.FDRep.exists_simple_sub`: a non-zero representation has a simple subrepresentation.
* `Hopf.FDRep.regular`: the regular representation of a finite-dimensional algebra, with
  `Hopf.FDRep.homRegularEquiv`: morphisms from it to `M` correspond to the vectors of `M`.

## Semisimplicity

Let `A` be a Hopf algebra over `k` with a left integral `Λ` of counit `1`. By Maschke's theorem
every stable subspace of a representation is a direct summand, so that:

* `Hopf.FDRep.exists_sum_comp_eq_id`: the identity of every representation is a finite sum of
  composites through simple representations;
* `Hopf.FDRep.simple_of_isSimpleObject`: a representation whose endomorphisms are the scalars is
  a simple object;
* `Hopf.FDRep.isSplittingFamily`: if the endomorphisms of the simple representations are the
  scalars, a system of representatives of the simple representations is a splitting family in
  the sense of Barrett and Westbury.

If moreover the antipode is an involution, averaging against `∑ Λ₁ ⊗ S Λ₂` shows that the trace
pairing between the morphisms from `X` to `Y` and those from `Y` to `X` is non-degenerate
(`Hopf.FDRep.exists_trace_comp_ne_zero`, `Hopf.FDRep.isNonDegenerate`). For a finite-dimensional
`A`, comparing with the regular representation gives
`Hopf.FDRep.finite_of_isSplittingFamily` (finitely many simple representations) and
`Hopf.FDRep.categoryDim_eq_finrank` (the squares of their dimensions add up to the dimension of
`A`). A finite-dimensional involutory Hopf algebra whose dimension is not zero in `k` has such an
integral, which gives `Hopf.FDRep.isFiniteSemisimpleSpherical_of_isInvolutory` and
`Hopf.FDRep.categoryDim_eq_finrank_of_isInvolutory`.
-/

namespace Hopf

universe u v

section Simple

open CategoryTheory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A subspace of a representation is stable when the action of every element of the algebra
maps it into itself. -/
def IsStable (M : FDRep k A) (W : Submodule k M.V) : Prop :=
  ∀ a : A, ∀ w ∈ W, M.ρ a w ∈ W

/-- The action of the algebra on a stable subspace of a representation. -/
def subRep (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) :
    A →ₐ[k] Module.End k W where
  toFun a := (M.ρ a).restrict (hW a)
  map_one' := by ext w; simp
  map_mul' a b := by ext w; simp
  map_zero' := by ext w; simp
  map_add' a b := by ext w; simp
  commutes' c := by ext w; simp

/-- A stable subspace of a representation, as a representation. -/
def sub (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) : FDRep k A where
  V := W
  ρ := subRep M W hW

/-- The inclusion of a stable subspace, as a morphism of representations. -/
def subInclusion (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) : sub M W hW ⟶ M :=
  ⟨W.subtype, mem_intertwiners fun _ => rfl⟩

/-- A morphism of representations with values in a stable subspace, as a morphism to that
subspace. -/
def subLift {N M : FDRep k A} (f : N ⟶ M) (W : Submodule k M.V) (hW : M.IsStable W)
    (hf : ∀ n, f.1 n ∈ W) : N ⟶ sub M W hW :=
  ⟨f.1.codRestrict W hf, mem_intertwiners fun a =>
    LinearMap.ext fun n => Subtype.ext (f.2.apply a n)⟩

/-- A morphism with values in a stable subspace factors through the inclusion of that
subspace. -/
theorem subLift_comp_subInclusion {N M : FDRep k A} (f : N ⟶ M) (W : Submodule k M.V)
    (hW : M.IsStable W) (hf : ∀ n, f.1 n ∈ W) : subLift f W hW hf ≫ subInclusion M W hW = f :=
  hom_ext (LinearMap.ext fun _ => rfl)

/-- The kernel of a morphism of representations is stable. -/
theorem isStable_ker {M N : FDRep k A} (f : M ⟶ N) : M.IsStable (LinearMap.ker f.1) :=
  fun a w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [f.2.apply a w, hw, map_zero]

/-- The range of a morphism of representations is stable. -/
theorem isStable_range {M N : FDRep k A} (f : M ⟶ N) : N.IsStable (LinearMap.range f.1) := by
  rintro a _ ⟨m, rfl⟩
  exact ⟨M.ρ a m, f.2.apply a m⟩

/-- A morphism of representations that is injective is a monomorphism. -/
theorem mono_of_injective {M N : FDRep k A} (f : M ⟶ N) (h : Function.Injective f.1) : Mono f :=
  ⟨fun _ _ hgg' => hom_ext (LinearMap.ext fun x =>
    h (LinearMap.congr_fun (congrArg Subtype.val hgg') x))⟩

/-- A monomorphism of representations is injective. -/
theorem injective_of_mono {M N : FDRep k A} (f : M ⟶ N) [Mono f] : Function.Injective f.1 := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have h : subInclusion M _ (isStable_ker f) ≫ f = 0 ≫ f :=
    hom_ext (LinearMap.ext fun w => by
      rw [comp_val, Limits.zero_comp, zero_val]
      exact w.2)
  have h0 := (cancel_mono f).1 h
  exact LinearMap.congr_fun (congrArg Subtype.val h0) ⟨x, hx⟩

/-- An isomorphism of representations is bijective. -/
theorem bijective_of_isIso {M N : FDRep k A} (f : M ⟶ N) [IsIso f] : Function.Bijective f.1 := by
  refine Function.bijective_iff_has_inverse.2 ⟨(inv f).1, fun x => ?_, fun y => ?_⟩
  · exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.hom_inv_id f)) x
  · exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id f)) y

/-- A bijective morphism of representations is an isomorphism. -/
theorem isIso_of_bijective {M N : FDRep k A} (f : M ⟶ N) (h : Function.Bijective f.1) :
    IsIso f :=
  (isoOfLinearEquiv (LinearEquiv.ofBijective f.1 h) f.2).isIso_hom

/-- The identity of a representation on a non-zero space is not zero. -/
theorem id_ne_zero (M : FDRep k A) [Nontrivial M.V] : 𝟙 M ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : M.V)
  exact hx (LinearMap.congr_fun (congrArg Subtype.val h) x)

/-- A representation whose identity is not zero has a non-zero space. -/
theorem nontrivial_of_id_ne_zero {M : FDRep k A} (h : 𝟙 M ≠ 0) : Nontrivial M.V := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  exact h (hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _))

/-- A representation is a simple object of the category of representations exactly when its
space is not zero and has no stable subspaces other than zero and the whole space. -/
theorem simple_iff (M : FDRep k A) :
    Simple M ↔ Nontrivial M.V ∧ ∀ W : Submodule k M.V, M.IsStable W → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro hM
    refine ⟨nontrivial_of_id_ne_zero (id_nonzero M), fun W hW => ?_⟩
    have := mono_of_injective (subInclusion M W hW) W.injective_subtype
    by_cases h0 : subInclusion M W hW = 0
    · left
      rw [eq_bot_iff]
      intro w hw
      exact LinearMap.congr_fun (congrArg Subtype.val h0) ⟨w, hw⟩
    · right
      have := (Simple.mono_isIso_iff_nonzero (subInclusion M W hW)).2 h0
      have hs := (bijective_of_isIso (subInclusion M W hW)).2
      rw [eq_top_iff]
      intro x _
      obtain ⟨w, rfl⟩ := hs x
      exact w.2
  · rintro ⟨hnt, h⟩
    refine ⟨fun {Y} f _ => ⟨fun hiso h0 => ?_, fun h0 => ?_⟩⟩
    · exact id_ne_zero M ((IsIso.inv_hom_id f).symm.trans
        ((congrArg (inv f ≫ ·) h0).trans Limits.comp_zero))
    · refine isIso_of_bijective f ⟨injective_of_mono f, ?_⟩
      rcases h _ (isStable_range f) with hr | hr
      · exact absurd (hom_ext (LinearMap.range_eq_bot.1 hr)) h0
      · exact LinearMap.range_eq_top.1 hr

/-- Schur's lemma: a non-zero morphism between simple representations is an isomorphism. -/
theorem isIso_of_simple {M N : FDRep k A} [Simple M] [Simple N] (f : M ⟶ N) (hf : f ≠ 0) :
    IsIso f := by
  have hinj : Function.Injective f.1 := by
    rw [← LinearMap.ker_eq_bot]
    rcases ((simple_iff M).1 inferInstance).2 _ (isStable_ker f) with h | h
    · exact h
    · exact absurd (hom_ext (LinearMap.ker_eq_top.1 h)) hf
  have := mono_of_injective f hinj
  exact (Simple.mono_isIso_iff_nonzero f).2 hf

/-- A stable subspace of a stable subspace `W`, as a stable subspace of the whole space. -/
theorem isStable_map_subtype (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W)
    (U : Submodule k W) (hU : (sub M W hW).IsStable U) : M.IsStable (U.map W.subtype) := by
  rintro a _ ⟨w, hw, rfl⟩
  exact ⟨_, hU a w hw, rfl⟩

/-- Every representation on a non-zero space has a non-zero stable subspace that is a simple
object. -/
theorem exists_simple_sub (M : FDRep k A) [Nontrivial M.V] :
    ∃ (W : Submodule k M.V) (hW : M.IsStable W), W ≠ ⊥ ∧ Simple (sub M W hW) := by
  obtain ⟨W, ⟨hW, hW0⟩, hmin⟩ := (measure fun W : Submodule k M.V => Module.finrank k W).wf.has_min
    {W : Submodule k M.V | M.IsStable W ∧ W ≠ ⊥} ⟨⊤, fun _ _ _ => Submodule.mem_top, top_ne_bot⟩
  refine ⟨W, hW, hW0, (simple_iff _).2 ⟨Submodule.nontrivial_iff_ne_bot.2 hW0, fun U hU => ?_⟩⟩
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  · right
    have hne : U.map W.subtype ≠ ⊥ := fun h =>
      hU0 (Submodule.map_injective_of_injective W.injective_subtype
        (h.trans (Submodule.map_bot _).symm))
    have hle : U.map W.subtype ≤ W := Submodule.map_subtype_le W U
    have hfin : ¬ Module.finrank k (U.map W.subtype) < Module.finrank k W :=
      hmin _ ⟨isStable_map_subtype M W hW U hU, hne⟩
    have heq : U.map W.subtype = W :=
      Submodule.eq_of_le_of_finrank_le hle (not_lt.1 hfin)
    rw [eq_top_iff]
    intro w _
    have hw : W.subtype w ∈ U.map W.subtype := heq.symm ▸ w.2
    obtain ⟨w', hw', hww'⟩ := hw
    rwa [← W.injective_subtype hww']

section Regular

variable {X : Type*} [AddCommGroup X] [Module k X] [Module.Finite k X]

/-- A representation of `A` on a finite-dimensional space `X` in any universe, as an object of
the category of representations: the action is transported to the space of coordinate vectors
for a basis of `X`. -/
noncomputable def ofRep (σ : A →ₐ[k] Module.End k X) : FDRep k A where
  V := Fin (Module.finrank k X) → k
  ρ := ((Module.finBasis k X).equivFun.conjAlgEquiv k).toAlgHom.comp σ

/-- The coordinates that identify a finite-dimensional space carrying a representation with the
space of the object `Hopf.FDRep.ofRep`. -/
noncomputable def ofRepEquiv (σ : A →ₐ[k] Module.End k X) : X ≃ₗ[k] (ofRep σ).V :=
  (Module.finBasis k X).equivFun

/-- The coordinates commute with the actions. -/
theorem ofRep_ρ_apply (σ : A →ₐ[k] Module.End k X) (a : A) (x : X) :
    (ofRep σ).ρ a (ofRepEquiv σ x) = ofRepEquiv σ (σ a x) := by
  change ofRepEquiv σ (σ a ((ofRepEquiv σ).symm (ofRepEquiv σ x))) = _
  rw [LinearEquiv.symm_apply_apply]

variable (k A) in
/-- The regular representation of a finite-dimensional algebra: the algebra acting on itself by
left multiplication, in coordinates for a basis. -/
noncomputable def regular [Module.Finite k A] : FDRep k A :=
  ofRep (Algebra.lmul k A)

variable (k A) in
/-- The coordinates that identify a finite-dimensional algebra with the space of its regular
representation. -/
noncomputable def regularEquiv [Module.Finite k A] : A ≃ₗ[k] (regular k A).V :=
  ofRepEquiv (Algebra.lmul k A)

/-- In the regular representation `a` acts as left multiplication by `a`. -/
theorem regular_ρ_apply [Module.Finite k A] (a b : A) :
    (regular k A).ρ a (regularEquiv k A b) = regularEquiv k A (a * b) :=
  ofRep_ρ_apply (Algebra.lmul k A) a b

/-- The dimension of the regular representation is the dimension of the algebra. -/
theorem finrank_regular [Module.Finite k A] :
    Module.finrank k (regular k A).V = Module.finrank k A :=
  (regularEquiv k A).finrank_eq.symm

/-- A morphism from the regular representation to `M` is determined by the image of the unit of
the algebra, which can be any vector of `M`. -/
noncomputable def homRegularEquiv [Module.Finite k A] (M : FDRep k A) :
    (regular k A ⟶ M) ≃ₗ[k] M.V where
  toFun f := f.1 (regularEquiv k A 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨(LinearMap.applyₗ m ∘ₗ M.ρ.toLinearMap) ∘ₗ (regularEquiv k A).symm.toLinearMap,
    mem_intertwiners fun a => LinearMap.ext fun x => by
      obtain ⟨b, rfl⟩ := (regularEquiv k A).surjective x
      simp [regular_ρ_apply]⟩
  left_inv f := hom_ext (LinearMap.ext fun x => by
    obtain ⟨b, rfl⟩ := (regularEquiv k A).surjective x
    have h := f.2.apply b (regularEquiv k A 1)
    rw [regular_ρ_apply, mul_one] at h
    simp [h])
  right_inv m := by simp

/-- The space of morphisms from the regular representation to `M` has the dimension of `M`. -/
theorem finrank_hom_regular [Module.Finite k A] (M : FDRep k A) :
    Module.finrank k (regular k A ⟶ M) = Module.finrank k M.V :=
  (homRegularEquiv M).finrank_eq

/-- There is a non-zero morphism from the regular representation to every representation on a
non-zero space. -/
theorem exists_hom_regular_ne_zero [Module.Finite k A] (M : FDRep k A) [Nontrivial M.V] :
    ∃ f : regular k A ⟶ M, f ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M.V)
  exact ⟨(homRegularEquiv M).symm m, fun h => hm (by
    rw [← (homRegularEquiv M).apply_symm_apply m, h, map_zero])⟩

end Regular

end FDRep

end Simple

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra
open scoped Coalgebra

section Average

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The average of a linear map `g : W → V` between two representations against a tensor
`u = ∑ xᵢ ⊗ yᵢ` of `A ⊗ A`: the linear map `∑ ρ xᵢ ∘ g ∘ σ yᵢ`. -/
noncomputable def repAverage (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : W →ₗ[k] V) : A ⊗[k] A →ₗ[k] W →ₗ[k] V :=
  TensorProduct.lift (LinearMap.mk₂ k (fun x y => ρ x ∘ₗ g ∘ₗ σ y)
    (fun x x' y => by rw [map_add, LinearMap.add_comp])
    (fun c x y => by rw [map_smul, LinearMap.smul_comp])
    (fun x y y' => by rw [map_add, LinearMap.comp_add, LinearMap.comp_add])
    (fun c x y => by rw [map_smul, LinearMap.comp_smul, LinearMap.comp_smul]))

/-- On a pure tensor, the average of `g` is `ρ x ∘ g ∘ σ y`. -/
theorem repAverage_tmul (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : W →ₗ[k] V) (x y : A) : repAverage ρ σ g (x ⊗ₜ[k] y) = ρ x ∘ₗ g ∘ₗ σ y := by
  simp [repAverage]

/-- Averaging against `(a ⊗ 1) * u` composes the average against `u` with the action of `a` on
the left. -/
theorem repAverage_tmul_one_mul (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : W →ₗ[k] V) (a : A) (u : A ⊗[k] A) :
    repAverage ρ σ g ((a ⊗ₜ[k] (1 : A)) * u) = ρ a ∘ₗ repAverage ρ σ g u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, repAverage_tmul, repAverage_tmul, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  | add u₁ u₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, LinearMap.comp_add]

/-- Averaging against `u * (1 ⊗ a)` composes the average against `u` with the action of `a` on
the right. -/
theorem repAverage_mul_one_tmul (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : W →ₗ[k] V) (a : A) (u : A ⊗[k] A) :
    repAverage ρ σ g (u * ((1 : A) ⊗ₜ[k] a)) = repAverage ρ σ g u ∘ₗ σ a := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, repAverage_tmul, repAverage_tmul, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, LinearMap.add_comp]

/-- The average of a linear map against a tensor `u` with `(a ⊗ 1) * u = u * (1 ⊗ a)` for all
`a` is a homomorphism of representations. -/
theorem isRepHom_repAverage (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : W →ₗ[k] V) {u : A ⊗[k] A}
    (hu : ∀ a : A, (a ⊗ₜ[k] (1 : A)) * u = u * ((1 : A) ⊗ₜ[k] a)) :
    IsRepHom σ ρ (repAverage ρ σ g u) := fun a => by
  rw [← repAverage_mul_one_tmul, ← hu a, repAverage_tmul_one_mul]

/-- The trace of the composite of a homomorphism of representations `f` with the average of
`g` against `u = ∑ xᵢ ⊗ yᵢ` is the trace of `g ∘ f ∘ ρ (∑ yᵢ xᵢ)`. -/
theorem trace_repAverage_comp (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : W →ₗ[k] V) {f : V →ₗ[k] W} (hf : IsRepHom ρ σ f) (u : A ⊗[k] A) :
    LinearMap.trace k V (repAverage ρ σ g u ∘ₗ f) =
      LinearMap.trace k V
        (g ∘ₗ f ∘ₗ ρ (LinearMap.mul' k A (TensorProduct.comm k A A u))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [repAverage_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply, map_mul,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, ← hf y,
      ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, LinearMap.comp_assoc]
  | add u₁ u₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_comp, map_add, h₁, h₂, map_add, map_add, map_add,
      LinearMap.comp_add, LinearMap.comp_add, map_add]

end Average

section Antipode

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- In a Hopf algebra whose antipode `S` is an involution, `∑ S Λ₂ * Λ₁ = ε Λ` for every
`Λ`. -/
theorem mul'_comm_lTensor_antipode_comul (hS : ∀ x : A, antipode k (antipode k x) = x) (Λ : A) :
    LinearMap.mul' k A (TensorProduct.comm k A A ((antipode k).lTensor A (Coalgebra.comul Λ))) =
      Coalgebra.counit (R := k) Λ • (1 : A) := by
  have h := sum_antipode_mul_eq_algebraMap_counit (ℛ k Λ)
  have h1 : LinearMap.mul' k A
      (TensorProduct.comm k A A ((antipode k).lTensor A (Coalgebra.comul Λ))) =
      antipode k (∑ i ∈ (ℛ k Λ).index,
        antipode k ((ℛ k Λ).left i) *
          (ℛ k Λ).right i) := by
    conv_lhs => rw [← (ℛ k Λ).eq]
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply,
      antipode_mul_antidistrib, hS]
  rw [h1, h, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]

end Antipode

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

section Integral

variable {Λ : A} (hΛ : IsLeftIntegral k Λ) (hε : Coalgebra.counit (R := k) Λ = 1)

include hΛ hε

/-- Maschke's theorem in the category of representations of a Hopf algebra with a left integral
of counit `1`: every stable subspace `W` of a representation `M` is the image of an idempotent
endomorphism of `M`. -/
theorem exists_projection (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) :
    ∃ p : M ⟶ M, (∀ v, p.1 v ∈ W) ∧ ∀ w ∈ W, p.1 w = w := by
  obtain ⟨p, hp, hpW, hpw⟩ := exists_rep_projection_of_integral_of_field hΛ hε M.ρ W hW
  exact ⟨⟨p, mem_intertwiners hp⟩, hpW, hpw⟩

/-- Complete reducibility: if the family `S` contains an isomorphic copy of every simple
representation, the identity of every representation lies in the span of the endomorphisms that
factor through a member of `S`. -/
theorem id_mem_span_comp {J : Type*} (S : J → FDRep k A)
    (hS : ∀ X : FDRep k A, Simple X → ∃ j, Nonempty (X ≅ S j)) (X : FDRep k A) :
    𝟙 X ∈ Submodule.span k {f : X ⟶ X | ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), a ≫ b = f} := by
  obtain ⟨n, h⟩ : ∃ n, Module.finrank k X.V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases hX : Nontrivial X.V
  · obtain ⟨W, hW, hW0, hWs⟩ := exists_simple_sub X
    obtain ⟨p, hpW, hpw⟩ := exists_projection hΛ hε X W hW
    obtain ⟨j, ⟨e⟩⟩ := hS _ hWs
    have hK := isStable_ker p
    have hdisj : Disjoint W (LinearMap.ker p.1) := by
      rw [Submodule.disjoint_def]
      intro w hw hw'
      rw [← hpw w hw]
      exact hw'
    have hlt : Module.finrank k (LinearMap.ker p.1) < n := by
      have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdisj
      have h2 : 0 < Module.finrank k W := by
        have := Submodule.nontrivial_iff_ne_bot.2 hW0
        exact Module.finrank_pos
      omega
    have ihK := ih _ hlt (sub X (LinearMap.ker p.1) hK) rfl
    have hq : ∀ v, (𝟙 X - p).1 v ∈ LinearMap.ker p.1 := fun v => by
      rw [LinearMap.mem_ker]
      change p.1 (v - p.1 v) = 0
      rw [map_sub, hpw _ (hpW v), sub_self]
    have h1 : 𝟙 X = (subLift p W hW hpW ≫ e.hom) ≫ (e.inv ≫ subInclusion X W hW) +
        subLift (𝟙 X - p) _ hK hq ≫ 𝟙 _ ≫ subInclusion X _ hK := by
      rw [Category.assoc, e.hom_inv_id_assoc, Category.id_comp, subLift_comp_subInclusion,
        subLift_comp_subInclusion, add_sub_cancel]
    rw [h1]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨j, _, _, rfl⟩) ?_
    have hmap : ∀ g ∈ Submodule.span k {f : sub X _ hK ⟶ sub X _ hK |
        ∃ (j : J) (a : sub X _ hK ⟶ S j) (b : S j ⟶ sub X _ hK), a ≫ b = f},
        subLift (𝟙 X - p) _ hK hq ≫ g ≫ subInclusion X _ hK ∈
          Submodule.span k {f : X ⟶ X | ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ X), a ≫ b = f} := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨j, a, b, rfl⟩ := hg
        exact Submodule.subset_span ⟨j, subLift (𝟙 X - p) _ hK hq ≫ a,
          b ≫ subInclusion X _ hK, by simp only [Category.assoc]⟩
      | zero => rw [Limits.zero_comp, Limits.comp_zero]; exact Submodule.zero_mem _
      | add g g' _ _ h h' =>
        rw [Preadditive.add_comp, Preadditive.comp_add]
        exact Submodule.add_mem _ h h'
      | smul c g _ h =>
        rw [Linear.smul_comp, Linear.comp_smul]
        exact Submodule.smul_mem _ c h
    exact hmap _ ihK
  · rw [not_nontrivial_iff_subsingleton] at hX
    have h0 : 𝟙 X = 0 := hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)
    rw [h0]
    exact Submodule.zero_mem _

/-- Complete reducibility: if the family `S` contains an isomorphic copy of every simple
representation, the identity of every representation is a finite sum of composites through
members of `S`. -/
theorem exists_sum_comp_eq_id {J : Type*} (S : J → FDRep k A)
    (hS : ∀ X : FDRep k A, Simple X → ∃ j, Nonempty (X ≅ S j)) (X : FDRep k A) :
    ∃ (n : ℕ) (a : Fin n → Σ j, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X := by
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 (id_mem_span_comp hΛ hε S hS X)
  choose j a b hab using fun m => (g m).2
  refine ⟨n, fun m => ⟨j m, c m • a m, b m⟩, ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun m _ => by rw [Linear.smul_comp, hab]

/-- A representation whose endomorphisms are the scalars is a simple object. -/
theorem simple_of_isSimpleObject {M : FDRep k A} (hM : IsSimpleObject k M) : Simple M := by
  refine (simple_iff M).2 ⟨nontrivial_of_id_ne_zero hM.id_ne_zero, fun W hW => ?_⟩
  obtain ⟨p, hpW, hpw⟩ := exists_projection hΛ hε M W hW
  obtain ⟨c, hc⟩ := hM.exists_smul_id_eq p
  have hp : ∀ v, p.1 v = c • v := fun v => by rw [← hc]; rfl
  by_cases hc0 : c = 0
  · left
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot, ← hpw w hw, hp, hc0, zero_smul]
  · right
    rw [eq_top_iff]
    intro v _
    have h := hpW v
    rw [hp] at h
    exact (W.smul_mem_iff hc0).1 h

/-- If the endomorphisms of every simple representation are the scalars, a system of pairwise
non-isomorphic simple representations that contains an isomorphic copy of every simple
representation is a splitting family. -/
theorem isSplittingFamily {J : Type*} {S : J → FDRep k A}
    (hsplit : ∀ M : FDRep k A, Simple M → IsSimpleObject k M) (hS : ∀ j, Simple (S j))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ X : FDRep k A, Simple X → ∃ j, Nonempty (X ≅ S j)) : IsSplittingFamily k S := by
  refine isSplittingFamily_iff.2 ⟨fun j => hsplit _ (hS j), fun i j hij g => ?_,
    exists_sum_comp_eq_id hΛ hε S hall⟩
  by_contra hg
  have := hS i
  have := hS j
  have := isIso_of_simple g hg
  exact hij (hinj i j ⟨asIso g⟩)

/-- If the endomorphisms of every simple representation are the scalars, the category of
representations has a splitting family: one representative of each isomorphism class of simple
representations. -/
theorem exists_isSplittingFamily (hsplit : ∀ M : FDRep k A, Simple M → IsSimpleObject k M) :
    ∃ J : Set (FDRep k A), IsSplittingFamily k fun a : J => (a : FDRep k A) := by
  let J : Set (FDRep k A) :=
    {X | Simple X ∧ (Quotient.mk (isIsomorphicSetoid (FDRep k A)) X).out = X}
  refine ⟨J, isSplittingFamily hΛ hε hsplit (fun a => a.2.1) (fun a b ⟨e⟩ => ?_)
    (fun X hX => ?_)⟩
  · apply Subtype.ext
    rw [← a.2.2, ← b.2.2]
    exact congrArg Quotient.out (Quotient.sound ⟨e⟩)
  · have e : (Quotient.mk (isIsomorphicSetoid (FDRep k A)) X).out ≅ X :=
      (Quotient.mk_out (s := isIsomorphicSetoid (FDRep k A)) X).some
    exact ⟨⟨_, Simple.of_iso e, by rw [Quotient.out_eq]⟩, ⟨e.symm⟩⟩

end Integral

/-- A splitting family of the category of representations of a finite-dimensional algebra is
finite: every member receives a non-zero morphism from the regular representation. -/
theorem finite_of_isSplittingFamily [Module.Finite k A] {J : Type*} {S : J → FDRep k A}
    (h : IsSplittingFamily k S) : Finite J := by
  obtain ⟨n, a, ha⟩ := h.exists_sum_comp_eq_id (regular k A)
  refine Finite.of_surjective (fun m => (a m).1) fun j => ?_
  by_contra hj
  have hj' : ∀ m, (a m).1 ≠ j := fun m hm => hj ⟨m, hm⟩
  have := nontrivial_of_id_ne_zero (h.id_ne_zero j)
  obtain ⟨f, hf⟩ := exists_hom_regular_ne_zero (S j)
  apply hf
  rw [← Category.id_comp f, ← ha, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Category.assoc, h.eq_zero_of_ne (hj' m) ((a m).2.2 ≫ f), Limits.comp_zero]

section Involutory

variable {Λ : A} (hΛ : IsLeftIntegral k Λ) (hε : Coalgebra.counit (R := k) Λ = 1)
  (hS : ∀ x : A, antipode k (antipode k x) = x)

include hΛ hε hS in
/-- In the category of representations of an involutory Hopf algebra with a left integral of
counit `1`, the trace pairing is non-degenerate: a non-zero morphism `f : X ⟶ Y` has a morphism
`g : Y ⟶ X` with `Tr (g ∘ f) ≠ 0`. -/
theorem exists_trace_comp_ne_zero {X Y : FDRep k A} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, LinearMap.trace k X.V (g.1 ∘ₗ f.1) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, f.1 x ≠ 0 := by
    by_contra h
    exact hf (hom_ext (LinearMap.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩))
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k Y.V, φ (f.1 x) ≠ 0 := by
    by_contra h
    exact hx ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ =>
      not_not.1 fun hφ => h ⟨φ, hφ⟩)
  refine ⟨⟨repAverage X.ρ Y.ρ (φ.smulRight x) ((antipode k).lTensor A (Coalgebra.comul Λ)),
    mem_intertwiners (isRepHom_repAverage _ _ _ (tmul_one_mul_lTensor_antipode_comul hΛ))⟩, ?_⟩
  have h1 : φ.smulRight x ∘ₗ f.1 = (φ ∘ₗ f.1).smulRight x := LinearMap.ext fun _ => rfl
  rw [trace_repAverage_comp _ _ _ f.2, mul'_comm_lTensor_antipode_comul hS, hε, one_smul, map_one,
    Module.End.one_eq_id, LinearMap.comp_id, h1, LinearMap.trace_smulRight]
  exact hφ

include hΛ hε hS in
/-- For an involutory Hopf algebra with a left integral of counit `1`, the spaces of morphisms
from `X` to `Y` and from `Y` to `X` have the same dimension. -/
theorem finrank_hom_comm (X Y : FDRep k A) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  have key : ∀ X Y : FDRep k A, Module.finrank k (X ⟶ Y) ≤ Module.finrank k (Y ⟶ X) := by
    intro X Y
    let B : (X ⟶ Y) →ₗ[k] Module.Dual k (Y ⟶ X) :=
      LinearMap.mk₂ k (fun f g => LinearMap.trace k X.V (g.1 ∘ₗ f.1))
        (fun f f' g => by rw [add_val, LinearMap.comp_add, map_add])
        (fun c f g => by rw [smul_val, LinearMap.comp_smul, map_smul])
        (fun f g g' => by rw [add_val, LinearMap.add_comp, map_add])
        (fun c f g => by rw [smul_val, LinearMap.smul_comp, map_smul])
    have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun f hf => by
      by_contra h0
      obtain ⟨g, hg⟩ := exists_trace_comp_ne_zero hΛ hε hS f h0
      exact hg (LinearMap.congr_fun hf g)
    exact (LinearMap.finrank_le_finrank_of_injective hB).trans_eq Subspace.dual_finrank_eq
  exact le_antisymm (key X Y) (key Y X)

/-- For the pivotal structure of `1` on the representations of an involutory Hopf algebra, the
left trace of an endomorphism is the trace of its linear map. -/
theorem leftTrace_one {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory (isPivotalElem_one_iff.2 hS)) M f =
      LinearMap.trace k M.V f.1 • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [leftTrace_eq, antipode_one, Hopf.quantumTrace_one_left]

include hΛ hε in
/-- For an involutory Hopf algebra with a left integral of counit `1`, the category of
representations with the pivotal structure of `1` is non-degenerate. -/
theorem isNonDegenerate :
    @IsNonDegenerate (FDRep k A) _ _ _ (pivotalCategory (isPivotalElem_one_iff.2 hS)) _ _ := by
  intro X Y
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · by_contra h0
    obtain ⟨g, hg⟩ := exists_trace_comp_ne_zero hΛ hε hS f h0
    have h1 := hf g
    rw [leftTrace_one hS, comp_val, ← zero_smul k (𝟙 (𝟙_ (FDRep k A)))] at h1
    exact hg (TensorCat.smul_id_injective k id_unit_ne_zero h1)
  · by_contra h0
    obtain ⟨f, hf⟩ := exists_trace_comp_ne_zero hΛ hε hS g h0
    have h1 := hg f
    rw [leftTrace_one hS, comp_val, LinearMap.trace_comp_comm',
      ← zero_smul k (𝟙 (𝟙_ (FDRep k A)))] at h1
    exact hf (TensorCat.smul_id_injective k id_unit_ne_zero h1)

/-- The category of representations of an involutory Hopf algebra, with the pivotal structure
of `1`, is an additive spherical category over the ground field. -/
theorem isAdditiveSpherical :
    @IsAdditiveSpherical k _ (FDRep k A) _ _ _ (pivotalCategory (isPivotalElem_one_iff.2 hS))
      _ _ _ _ :=
  letI := pivotalCategory (isPivotalElem_one_iff.2 hS)
  { toIsSpherical := isSpherical_of_isInvolutory hS
    algebraMap_bijective := bijective_algebraMap_end_of_forall_exists_smul id_unit_ne_zero
      fun f => ⟨_, (unit_end_val f).symm⟩
    finite_hom := fun _ _ => inferInstance }

include hΛ hε in
/-- For a finite-dimensional involutory Hopf algebra `A` with a left integral of counit `1`, the
sum of the squares of the dimensions of the members of a splitting family of the category of
representations is the dimension of `A`, as an element of the ground field. -/
theorem categoryDim_eq_finrank [Module.Finite k A] {J : Type*} {S : J → FDRep k A}
    (h : IsSplittingFamily k S) :
    @PivotalCategoryB.categoryDim k _ (FDRep k A) _ _ _
      (pivotalCategory (isPivotalElem_one_iff.2 hS)) _ _ J S = (Module.finrank k A : k) := by
  have key := Splitting.apply_id_eq_finsum (k := k) (S := S) h.isSimpleObject
    (fun i j hij g => h.eq_zero_of_ne hij g) (fun X f => LinearMap.trace k X.V f.1)
    (fun X f g => map_add _ _ _) (fun X b f => map_smul _ _ _)
    (fun X Y f g => LinearMap.trace_comp_comm' _ _) (h.exists_sum_comp_eq_id (regular k A))
  simp only [id_val, LinearMap.trace_id, finrank_regular] at key
  rw [key]
  unfold PivotalCategoryB.categoryDim
  refine finsum_congr fun j => ?_
  rw [scalarDim_one hS, finrank_hom_comm hΛ hε hS, finrank_hom_regular, sq]

end Involutory

/-- The trivial representation of a bialgebra is a simple object. -/
theorem simple_unit : Simple (𝟙_ (FDRep k A)) :=
  (simple_iff _).2 ⟨inferInstanceAs (Nontrivial k), fun W _ => eq_bot_or_eq_top W⟩

section Main

variable [Module.Finite k A] (hS : ∀ x : A, antipode k (antipode k x) = x)
  (hdim : (Module.finrank k A : k) ≠ 0)
  (hsplit : ∀ M : FDRep k A, Simple M → IsSimpleObject k M)

include hS hdim hsplit

/-- For a finite-dimensional involutory Hopf algebra whose dimension is not zero in the ground
field, a representation is a simple object exactly when its endomorphisms are the scalars,
provided that the endomorphisms of every simple representation are the scalars. -/
theorem simple_iff_isSimpleObject_of_isInvolutory (M : FDRep k A) :
    Simple M ↔ IsSimpleObject k M := by
  obtain ⟨Λ, hΛ, -, hε⟩ := exists_integral_of_involutive hS hdim
  exact ⟨hsplit M, simple_of_isSimpleObject hΛ hε⟩

/-- The category of representations of a finite-dimensional involutory Hopf algebra whose
dimension is not zero in the ground field, with the pivotal structure of `1`, is a finite
semisimple spherical category, provided that the endomorphisms of every simple representation
are the scalars. -/
theorem isFiniteSemisimpleSpherical_of_isInvolutory :
    @IsFiniteSemisimpleSpherical k _ (FDRep k A) _ _ _
      (pivotalCategory (isPivotalElem_one_iff.2 hS)) _ _ _ _ := by
  obtain ⟨Λ, hΛ, -, hε⟩ := exists_integral_of_involutive hS hdim
  obtain ⟨J, hJ⟩ := exists_isSplittingFamily hΛ hε hsplit
  have := finite_of_isSplittingFamily hJ
  exact ⟨⟨isAdditiveSpherical hS, isNonDegenerate hΛ hε hS, J, hJ⟩,
    (finite_image_quotient_iff (P := IsSimpleObject k) hJ.isSimpleObject hJ.2.1
      fun X hX => hJ.exists_iso hX).2 this⟩

/-- For a finite-dimensional involutory Hopf algebra `A` whose dimension is not zero in the
ground field, the sum of the squares of the dimensions of the members of a system of pairwise
non-isomorphic simple representations that contains a copy of every simple representation is
the dimension of `A`, provided that the endomorphisms of every simple representation are the
scalars. -/
theorem categoryDim_eq_finrank_of_isInvolutory {J : Type*} {S : J → FDRep k A}
    (hs : ∀ j, Simple (S j)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ X : FDRep k A, Simple X → ∃ j, Nonempty (X ≅ S j)) :
    @PivotalCategoryB.categoryDim k _ (FDRep k A) _ _ _
      (pivotalCategory (isPivotalElem_one_iff.2 hS)) _ _ J S = (Module.finrank k A : k) := by
  obtain ⟨Λ, hΛ, -, hε⟩ := exists_integral_of_involutive hS hdim
  exact categoryDim_eq_finrank hΛ hε hS (isSplittingFamily hΛ hε hsplit hs hinj hall)

end Main

end FDRep

end Hopf
