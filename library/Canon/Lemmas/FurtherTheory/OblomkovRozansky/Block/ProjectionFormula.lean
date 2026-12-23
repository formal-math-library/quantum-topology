/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.KoszulUniversal

/-!
# The projection formula

The product of a factorization and a Koszul complex of functions is the push-forward of the
restriction of the factorization to the zeros of the functions.

## Main definitions

* `FurtherTheory.IsKoszulLine`: the Koszul complexes of functions.

## Main results

* `FurtherTheory.IsKoszulLine.isUniversalInclusion_tensor`: the projection formula.
* `FurtherTheory.IsUniversalInclusion.comp_iso`: isomorphic push-forwards.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting
open EquivariantFactorization (IsConstantMap tensorObj ofPotentialEqObj)
open scoped TensorProduct

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S U : BorelSpace G R₀ n ℓ}

section Tensor

variable {i : Morphism Z S} {F₁ F₂ F : S.Point → ℂ} {L : MixedFactorization S F₁} {ι : Type}
  [Fintype ι] {χ : ι → EquivGroup G n ℓ →* ℂˣ} {g : ι → S.Point → ℂ}
  {gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] ℂ ≃ₗ[ℂ] L.carrier}

/-- By `gens` the factorization `L` is a Koszul complex of functions, on generators with the weights
`χ`, which has no differential in degree zero where the functions vanish. -/
structure IsKoszulLine (χ : ι → EquivGroup G n ℓ →* ℂˣ) (g : ι → S.Point → ℂ)
    (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] ℂ ≃ₗ[ℂ] L.carrier) : Prop where
  rep_gens : ∀ h ω v, L.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
    (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ v)
  sign_gens : ∀ ω v, L.sign (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ v)
  diff_gens_one : ∀ T z, (∀ k, g k z = 0) → ∀ v, L.diff T z (gens (1 ⊗ₜ v)) = 0
  diff_sub_mem : ∀ T z k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v, L.diff T z (gens (ω ⊗ₜ v)) -
    (if T = ∅ then gens ((ExteriorAlgebra.ι ℂ (fun k => g k z) * ω) ⊗ₜ v) else 0) ∈
      exteriorLT gens (k + 1)

/-- The generators of the product with a Koszul complex of functions. -/
def lineGens (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] ℂ ≃ₗ[ℂ] L.carrier)
    (X : MixedFactorization S F₂) :
    ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] X.carrier ≃ₗ[ℂ] L.carrier ⊗[ℂ] X.carrier :=
  TensorProduct.congr ((TensorProduct.rid ℂ _).symm.trans gens) (LinearEquiv.refl ℂ X.carrier)

omit [Fintype ι] in
theorem lineGens_tmul (X : MixedFactorization S F₂) (ω v) :
    lineGens gens X (ω ⊗ₜ v) = gens (ω ⊗ₜ 1) ⊗ₜ v :=
  rfl

omit [Fintype ι] in
theorem involute_mem {k : ℕ} {ω : ExteriorAlgebra ℂ (ι → ℂ)} (hω : ω ∈ ⋀[ℂ]^k (ι → ℂ)) :
    CliffordAlgebra.involute ω ∈ ⋀[ℂ]^k (ι → ℂ) := by
  have h := Submodule.mem_map_of_mem (f := (CliffordAlgebra.involute (Q := 0)).toLinearMap) hω
  rwa [ExteriorAlgebra.exteriorPower, Submodule.map_pow, CliffordAlgebra.ι_range_map_involute] at h

omit [Fintype ι] in
theorem tmul_mem_exteriorLT {X : MixedFactorization S F₂} {k : ℕ} {x : L.carrier}
    (hx : x ∈ exteriorLT gens k) (v : X.carrier) : x ⊗ₜ v ∈ exteriorLT (lineGens gens X) k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, ω, hω, c, rfl⟩ := hx
    refine Submodule.subset_span ⟨j, hj, ω, hω, c • v, ?_⟩
    rw [lineGens_tmul, ← TensorProduct.smul_tmul, ← map_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
  | smul c x _ hx => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ c hx

omit [Fintype ι] in
theorem IsKoszulLine.pow_sign_gens (h : IsKoszulLine χ g gens) {k : ℕ}
    {ω : ExteriorAlgebra ℂ (ι → ℂ)} (hω : ω ∈ ⋀[ℂ]^k (ι → ℂ)) (j : ℕ) :
    ∃ ω' ∈ ⋀[ℂ]^k (ι → ℂ), (L.sign ^ j) (gens (ω ⊗ₜ 1)) = gens (ω' ⊗ₜ 1) := by
  induction j with
  | zero => exact ⟨ω, hω, rfl⟩
  | succ j ih =>
    obtain ⟨ω', hω', e⟩ := ih
    exact ⟨_, involute_mem hω', by rw [pow_succ', Module.End.mul_apply, e, h.sign_gens]⟩

omit [Fintype ι] in
theorem IsKoszulLine.pow_sign_gens_one (h : IsKoszulLine χ g gens) (j : ℕ) :
    (L.sign ^ j) (gens (1 ⊗ₜ 1)) = gens (1 ⊗ₜ 1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, h.sign_gens, map_one]

/-- **The projection formula.**  The product of a factorization and a Koszul complex of functions is
the push-forward of the restriction to their zeros, with the inclusion `v ↦ 1 ⊗ v`. -/
theorem IsKoszulLine.isUniversalInclusion_tensor (h : IsKoszulLine χ g gens)
    (hi : ExtendsOperators i) (hg : ∀ k, g k ∈ S.ring)
    (hQ : IsKoszulExact i.toFun (fun k => ⟨g k, hg k⟩) fun k s => χ k (strongIncl G n ℓ s))
    (hi₀ : ∀ z k, g k (i.toFun z) = 0) (X : MixedFactorization S F₂) (hF : F ∈ S.ring)
    (e : ∀ z, (F₁ + F₂) z = F z) (e' : ∀ z, F₂ (i.toFun z) = F (i.toFun z)) :
    IsUniversalInclusion (F := F) i (ofPotentialEqObj e' (i.pullbackObj X))
      (ofPotentialEqObj e (tensorObj L X)) (TensorProduct.mk ℂ L.carrier X.carrier
        (gens (1 ⊗ₜ 1))) := by
  have h₁ (s) (ω) (v : X.carrier) : L.rep.tprod X.rep s (lineGens gens X (ω ⊗ₜ v)) =
      lineGens gens X (ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun k => (χ k s : ℂ)) ω ⊗ₜ
        X.rep (restrictHom _ n i.copies s) v) := by
    rw [restrictHom_copies, lineGens_tmul, lineGens_tmul, Representation.tprod_apply,
      TensorProduct.map_tmul, h.rep_gens]
  have h₂ (ω) (v : X.carrier) : TensorProduct.map L.sign X.sign (lineGens gens X (ω ⊗ₜ v)) =
      lineGens gens X (CliffordAlgebra.involute ω ⊗ₜ X.sign v) := by
    rw [lineGens_tmul, lineGens_tmul, TensorProduct.map_tmul, h.sign_gens]
  have hd (T z) (x : L.carrier) (v : X.carrier) :
      EquivariantFactorization.tensorDiff L X T z (x ⊗ₜ v) = L.diff T z x ⊗ₜ v +
        (L.sign ^ (1 + (T.card : ℤ)).natAbs) x ⊗ₜ X.diff T z v := rfl
  have h₃ (T z k) (ω) (hω : ω ∈ ⋀[ℂ]^k (ι → ℂ)) (v : X.carrier) :
      EquivariantFactorization.tensorDiff L X T z (lineGens gens X (ω ⊗ₜ v)) - (if T = ∅ then
        lineGens gens X ((ExteriorAlgebra.ι ℂ (fun k => g k z) * ω) ⊗ₜ v) else 0) ∈
          exteriorLT (lineGens gens X) (k + 1) := by
    have h₁ := tmul_mem_exteriorLT (X := X) (h.diff_sub_mem T z k ω hω 1) v
    obtain ⟨ω', hω', e⟩ := h.pow_sign_gens hω (1 + (T.card : ℤ)).natAbs
    have h₂ : gens (ω' ⊗ₜ 1) ⊗ₜ X.diff T z v ∈ exteriorLT (lineGens gens X) (k + 1) :=
      Submodule.subset_span ⟨k, k.lt_succ_self, ω', hω', _, rfl⟩
    rw [lineGens_tmul, lineGens_tmul, hd, e]
    convert add_mem h₁ h₂ using 1
    split_ifs
    · rw [TensorProduct.sub_tmul]
      abel
    · rw [sub_zero, sub_zero]
  have h₄ (T z) (v : X.carrier) : EquivariantFactorization.tensorDiff L X T (i.toFun z)
      (lineGens gens X (1 ⊗ₜ v)) = lineGens gens X (1 ⊗ₜ i.comap X.diff T z v) := by
    rw [lineGens_tmul, lineGens_tmul, hd, h.diff_gens_one _ _ (hi₀ z), TensorProduct.zero_tmul,
      zero_add, h.pow_sign_gens_one, comap_apply]
  exact isUniversalInclusion_of_gens
    (M := ofPotentialEqObj (F' := fun z => F (i.toFun z)) e' (i.pullbackObj X))
    (K := ofPotentialEqObj e (tensorObj L X)) (gens := lineGens gens X) hi hF hg hQ h₁ h₂ h₃ h₄

end Tensor

/-- A factorization that is isomorphic to a push-forward is one. -/
theorem IsUniversalInclusion.comp_iso {i : Morphism Z S} {F : S.Point → ℂ}
    {M : MixedFactorization Z fun z => F (i.toFun z)} {K K' : MixedFactorization S F}
    {j : M.carrier →ₗ[ℂ] K.carrier} (h : IsUniversalInclusion i M K j) (e : ConstantIso K K') :
    IsUniversalInclusion i M K' (e.toEquiv.toLinearMap ∘ₗ j) := by
  obtain ⟨hj, hb⟩ := h
  have hc : IsConstantMap M (i.pullbackObj K') (e.toEquiv.toLinearMap ∘ₗ j) :=
    hj.comp (e.pullback i).isConstant
  have he : hj.hom ≫ i.pullbackMap e.iso.hom = hc.hom :=
    (congrArg (hj.hom ≫ ·) (e.isConstant.pullbackMap_eq i)).trans
      (IsConstantMap.hom_comp hj (e.pullback i).isConstant)
  refine ⟨hc, fun N => (congrArg Function.Bijective (funext fun f => ?_)).mpr ((hb N).comp
    (((CategoryTheory.Quotient.functor _).mapIso e.iso).homFromEquiv (Z := N)).symm.bijective)⟩
  refine (congrArg (fun u => (CategoryTheory.Quotient.functor _).map u ≫
    i.pullbackHomotopy.map f) he.symm).trans ?_
  exact (congrArg (· ≫ i.pullbackHomotopy.map f)
    ((CategoryTheory.Quotient.functor _).map_comp hj.hom (i.pullbackMap e.iso.hom))).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (i.pullbackHomotopy.map_comp ((CategoryTheory.Quotient.functor _).map e.iso.hom) f).symm))

/-- A factorization that is isomorphic to one with a universal inclusion has one. -/
theorem IsUniversalInclusion.iso_comp {i : Morphism Z S} {F : S.Point → ℂ}
    {M M' : MixedFactorization Z fun z => F (i.toFun z)} {K : MixedFactorization S F}
    {j : M.carrier →ₗ[ℂ] K.carrier} (h : IsUniversalInclusion i M K j) (e : ConstantIso M' M) :
    IsUniversalInclusion i M' K (j ∘ₗ e.toEquiv.toLinearMap) := by
  obtain ⟨hj, hb⟩ := h
  refine ⟨e.isConstant.comp hj, fun N => (congrArg Function.Bijective (funext fun f => ?_)).mpr
    ((((CategoryTheory.Quotient.functor _).mapIso e.iso).homFromEquiv
      (Z := i.pullbackHomotopy.obj N)).symm.bijective.comp (hb N))⟩
  refine (congrArg (fun u => (CategoryTheory.Quotient.functor _).map u ≫
    i.pullbackHomotopy.map f) (IsConstantMap.hom_comp e.isConstant hj).symm).trans ?_
  exact (congrArg (· ≫ i.pullbackHomotopy.map f)
    ((CategoryTheory.Quotient.functor _).map_comp e.iso.hom hj.hom)).trans (Category.assoc _ _ _)

end FurtherTheory
