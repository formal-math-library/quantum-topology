/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulUniqueness
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PresentationIso

/-!
# Uniqueness of the push-forward from a parabolic subgroup

A factorization `M` over the points with `g` in a parabolic subgroup determines the Koszul complex
with values in `M`, for the entries of `g` below the diagonal blocks, up to isomorphism.  So every
map from `M` to a restriction comes from exactly one map from this complex, up to homotopy.

## Main definitions

* `FurtherTheory.IsKoszulComplex`: the Koszul complexes with values in `M`.

## Main results

* `FurtherTheory.IsKoszulComplex.exists_iso`: the uniqueness.
* `FurtherTheory.IsKoszulComplex.isUniversalInclusion`: the universal property.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting
open EquivariantFactorization (IsConstantMap)
open scoped TensorProduct

namespace FurtherTheory

variable {n : ℕ} {F : (reducedSpace n).Point → ℂ} {b : Fin n → ℕ} {hb : Monotone b}
  {F₀ : (parabolicSpace b hb).Point → ℂ} {M : MixedFactorization (parabolicSpace b hb) F₀}
  {K K' : MixedFactorization (reducedSpace n) F}

/-- By `gens` the factorization `K` is a Koszul complex with values in `M`, for the entries of `g`
below the diagonal blocks. -/
structure IsKoszulComplex
    (gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier) : Prop where
  rep_gens : ∀ h ω v, K.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
    (LinearMap.mulLeft ℂ fun k => (lowerTwist k.1 h : ℂ)) ω ⊗ₜ M.rep h v)
  sign_gens : ∀ ω v, K.sign (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ M.sign v)
  diff_gens_one : ∀ T (z : (parabolicSpace b hb).Point) v,
    K.diff T z.1 (gens (1 ⊗ₜ v)) = gens (1 ⊗ₜ M.diff T z v)
  diff_sub_mem : ∀ T z k, ∀ ω ∈ ⋀[ℂ]^k (outerRoots b → ℂ), ∀ v, K.diff T z (gens (ω ⊗ₜ v)) -
    (if T = ∅ then gens ((ExteriorAlgebra.ι ℂ (fun k => lowerG k.1 z) * ω) ⊗ₜ v) else 0) ∈
      exteriorLT gens (k + 1)

variable {gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier}
  {gens' : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K'.carrier}

/-- The exterior powers with values in a factorization, as on the push-forward, are a Koszul complex
with values in it. -/
theorem IsPushForward.isKoszulComplex (h : IsPushForward (parabolicInclusion b hb).toFun
    (fun k => lowerG k.1) (fun k => lowerTwist k.1) gens) : IsKoszulComplex gens := by
  obtain ⟨hr, hs, ⟨D, -, hD⟩, hd, hd'⟩ := h
  refine ⟨hr, hs, hd, fun T z k ω hω v => ?_⟩
  split_ifs with hT
  · subst hT
    have hω' := Submodule.mem_map_of_mem (f := (CliffordAlgebra.involute (Q := 0)).toLinearMap) hω
    rw [ExteriorAlgebra.exteriorPower, Submodule.map_pow,
      CliffordAlgebra.ι_range_map_involute] at hω'
    have hk : gens (CliffordAlgebra.involute ω ⊗ₜ[ℂ] D z v) ∈ exteriorLT gens (k + 1) :=
      Submodule.subset_span ⟨k, k.lt_succ_self, _, hω', _, rfl⟩
    have hk' : exteriorLT gens k ≤ exteriorLT gens (k + 1) :=
      Submodule.span_mono fun _ ⟨j, hj, hx⟩ => ⟨j, hj.trans k.lt_succ_self, hx⟩
    have h := hD z k ω hω v
    rw [map_add, ← sub_sub, sub_right_comm] at h
    exact (Submodule.sub_mem_iff_left _ hk).1 (hk' h)
  · rw [sub_zero]
    exact hd' T hT z k ω hω v

namespace IsKoszulComplex

variable
  {M M' : MixedFactorization (parabolicSpace b hb) fun z => F ((parabolicInclusion b hb).toFun z)}
  {gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier}
  {gens' : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M'.carrier ≃ₗ[ℂ] K'.carrier}

/-- The inclusion `v ↦ 1 ⊗ v` is a map of factorizations. -/
theorem isConstantMap (h : IsKoszulComplex gens) :
    IsConstantMap M ((parabolicInclusion b hb).pullbackObj K)
      (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) :=
  isConstantMap_of_diff
    (fun g v => by
      show gens (1 ⊗ₜ M.rep g v) =
        K.rep (restrictHom _ n (parabolicInclusion b hb).copies g) (gens (1 ⊗ₜ v))
      rw [restrictHom_copies, h.rep_gens, map_one])
    (fun v => by
      show gens (1 ⊗ₜ M.sign v) = K.sign (gens (1 ⊗ₜ v))
      rw [h.sign_gens, map_one])
    fun T z v => (h.diff_gens_one T z v).symm.trans
      (LinearMap.congr_fun (comap_apply (parabolicInclusion b hb) K.diff T z).symm _)

section Constants

variable {S S' : BorelSpace Unit unitFunctions n 2}

private theorem cochainMap_constC {F : S.Point → ℂ} {X Y : MixedFactorization S F} (f : X ⟶ Y)
    (v T z) : (cochainMap f (constC v)).1 T z = f.field T z v :=
  congrFun (congrFun (coe_actC_constC f.field f.homogeneous.regular v) T) z

private theorem map_constC {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : V →ₗ[ℂ] W) (v T) (z : S.Point) (z' : S'.Point) :
    L ((constC v : S.cochains V).1 T z) = (constC (L v) : S'.cochains W).1 T z' := by
  rcases eq_or_ne T ∅ with rfl | hT
  · rfl
  · simp only [coe_constC, Forms.single_apply_ne hT, Pi.zero_apply, map_zero]

end Constants

/-- A map `f` of Koszul complexes lifts a map `φ` if `f(1 ⊗ v) = 1 ⊗ φ(v)`. -/
theorem hom_comp_pullbackMap (h : IsKoszulComplex gens) (h' : IsKoszulComplex gens') {φ : M ⟶ M'}
    {f : K ⟶ K'} (hf : ∀ T (z : (parabolicSpace b hb).Point) v,
      f.field T z.1 (gens (1 ⊗ₜ v)) = gens' (1 ⊗ₜ φ.field T z v)) :
    h.isConstantMap.hom ≫ (parabolicInclusion b hb).pullbackMap f = φ ≫ h'.isConstantMap.hom := by
  refine EquivariantFactorization.Hom.ext (funext fun T => funext fun z =>
    LinearMap.ext fun v => ?_)
  have hv : cochainMap h.isConstantMap.hom (constC v) = constC (gens (1 ⊗ₜ v)) :=
    Subtype.ext (funext fun T => funext fun z =>
      (congrFun (congrFun (h.isConstantMap.act_eq (constC v).1) T) z).trans (map_constC _ v T z z))
  rw [← cochainMap_constC, ← cochainMap_constC, cochainMap_comp, cochainMap_comp, hv]
  refine (cochainMap_constC _ _ T z).trans (Eq.trans (LinearMap.congr_fun
    (comap_apply (parabolicInclusion b hb) f.field T z) _) ((hf T z v).trans ?_))
  rw [← cochainMap_constC]
  exact (congrFun (congrFun (h'.isConstantMap.act_eq _) T) z).symm

/-- The Koszul complexes with values in a factorization are isomorphic, by a map that is the
identity on the part without generators. -/
theorem exists_iso {gens' : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K'.carrier}
    (h : IsKoszulComplex gens) (h' : IsKoszulComplex gens') (hF : F ∈ (reducedSpace n).ring) :
    ∃ e : ((CategoryTheory.Quotient.functor _).obj K : LargeHomotopyCategory (reducedSpace n) F
        (split := false)) ≅ (CategoryTheory.Quotient.functor _).obj K',
      (CategoryTheory.Quotient.functor _).map h.isConstantMap.hom ≫
        (parabolicInclusion b hb).pullbackHomotopy.map e.hom =
          (CategoryTheory.Quotient.functor _).map h'.isConstantMap.hom := by
  obtain ⟨f, e, he, hf⟩ := exists_iso_of_gens (fun _ => g_mem_reducedRing _ _) h.rep_gens
    h.sign_gens h.diff_sub_mem h'.rep_gens h'.sign_gens h'.diff_sub_mem (isKoszulExact_lowerG hb) hF
    h.diff_gens_one h'.diff_gens_one
  refine ⟨e, ?_⟩
  rw [← he]
  refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans (congrArg _
    ((hom_comp_pullbackMap h h' (φ := 𝟙 M) fun T z v => ?_).trans (Category.id_comp _)))
  have hid : cochainMap (𝟙 M) (constC v) = constC v := Subtype.ext (act_idField M.sign_sign _)
  rw [← cochainMap_constC, ← cochainMap_constC, hf, hid]
  exact (map_constC (gens'.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) v T z z.1).symm

/-- Every map from a factorization to a restriction comes from exactly one map from a Koszul complex
with values in it, up to homotopy. -/
theorem isUniversalInclusion (h : IsKoszulComplex gens) (hF : F ∈ (reducedSpace n).ring)
    (hF' : ∀ (h : EquivGroup Unit n 2) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    IsUniversalInclusion (parabolicInclusion b hb) M K
      (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) := by
  obtain ⟨K₀, gens₀, h₀, u, hu, hu'⟩ := exists_universalPushForward hF hF' hb M
  obtain ⟨e, he⟩ := h₀.isKoszulComplex.exists_iso h hF
  obtain rfl : u = h₀.isKoszulComplex.isConstantMap.hom := EquivariantFactorization.Hom.ext hu
  refine ⟨h.isConstantMap, fun N => (congrArg Function.Bijective (funext fun g => ?_)).mpr
    ((hu' N).comp e.homFromEquiv.symm.bijective)⟩
  exact (congrArg (· ≫ (parabolicInclusion b hb).pullbackHomotopy.map g) he.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))

end IsKoszulComplex

end FurtherTheory
