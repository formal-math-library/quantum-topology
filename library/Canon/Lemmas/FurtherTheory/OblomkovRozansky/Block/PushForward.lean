/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KoszulComplexUnique

/-!
# Push-forwards from a parabolic subgroup

A factorization on the points with `g` in a parabolic subgroup has a push-forward: the product of an
extension and the Koszul complex of the entries of `g` below the diagonal blocks.  Maps lift to the
push-forwards in exactly one way, up to homotopy.

The potential is a multiple of `W̄ = Tr(X Ad_g Y)`.

## Main definitions

* `FurtherTheory.pushObj`: the push-forward of a factorization.
* `FurtherTheory.pushMap`: the lift of a map.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open scoped TensorProduct

namespace FurtherTheory

variable {n : ℕ} {F : (reducedSpace n).Point → ℂ}

theorem neg_reducedPotential_mem_span :
    (fun z => -reducedPotential n z) ∈ ℂ ∙ reducedPotential n :=
  neg_mem (Submodule.mem_span_singleton_self (reducedPotential n))

variable (hF : F ∈ ℂ ∙ reducedPotential n)

include hF in
theorem mem_ring_of_mem_span : F ∈ (reducedSpace n).ring := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hF
  exact (reducedSpace n).ring.smul_mem (neg_mem_iff.1 neg_reducedPotential_mem) c

include hF in
theorem smul_of_mem_span (s : EquivGroup Unit n 2) (z : (reducedSpace n).Point) :
    F (s • z) = (s.2.2.2 : ℂ) ^ 2 * F z := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hF
  have h := neg_reducedPotential_smul s z
  rw [mul_neg, neg_inj] at h
  exact (congrArg (c * ·) h).trans (mul_left_comm _ _ _)

variable {b : Fin n → ℕ} (hb : Monotone b) (M N : LargeHomotopyCategory (split := false)
  (parabolicSpace b hb) fun z => F ((parabolicInclusion b hb).toFun z))

include hF in
/-- A factorization on the points with `g` in a parabolic subgroup has a push-forward: the product
of an extension and the Koszul complex of the entries of `g` below the diagonal blocks. -/
theorem exists_pushForward : ∃ (K : MixedFactorization (reducedSpace n) F)
    (gens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.as.carrier ≃ₗ[ℂ] K.carrier),
    IsPushForward (parabolicInclusion b hb).toFun (fun k => lowerG k.1) (fun k => lowerTwist k.1)
      gens :=
  let ⟨K, gens, h, _⟩ := exists_universalPushForward (mem_ring_of_mem_span hF)
    (smul_of_mem_span hF) hb M.as
  ⟨K, gens, h⟩

/-- The push-forward of a factorization: the product of an extension and the Koszul complex of the
entries of `g` below the diagonal blocks. -/
def pushObj : LargeHomotopyCategory (split := false) (reducedSpace n) F :=
  (CategoryTheory.Quotient.functor _).obj (exists_pushForward hF hb M).choose

/-- The push-forward consists of the exterior powers with values in the factorization. -/
def pushGens : ExteriorAlgebra ℂ (outerRoots b → ℂ) ⊗[ℂ] M.as.carrier ≃ₗ[ℂ]
    (pushObj hF hb M).as.carrier :=
  (exists_pushForward hF hb M).choose_spec.choose

theorem isKoszulComplex_pushGens : IsKoszulComplex (pushGens hF hb M) :=
  (exists_pushForward hF hb M).choose_spec.choose_spec.isKoszulComplex

/-- The inclusion `v ↦ 1 ⊗ v` of a factorization in the restriction of its push-forward. -/
def pushInclusion : M ⟶ (parabolicInclusion b hb).pullbackHomotopy.obj (pushObj hF hb M) :=
  (CategoryTheory.Quotient.functor _).map
    { field := Forms.single ∅ fun _ =>
        (pushGens hF hb M).toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1
      homogeneous := (isKoszulComplex_pushGens hF hb M).isConstantMap.isHomogeneous
      comm := (isKoszulComplex_pushGens hF hb M).isConstantMap.act_total }

theorem bijective_pushInclusion_comp
    (K : LargeHomotopyCategory (split := false) (reducedSpace n) F) :
    Function.Bijective fun f : pushObj hF hb M ⟶ K =>
      pushInclusion hF hb M ≫ (parabolicInclusion b hb).pullbackHomotopy.map f :=
  ((isKoszulComplex_pushGens hF hb M).isUniversalInclusion (mem_ring_of_mem_span hF)
    (smul_of_mem_span hF)).choose_spec K

/-- The values of a left adjoint of the restriction are push-forwards. -/
theorem nonempty_pushObj_iso
    {L : LargeHomotopyCategory (split := false) (parabolicSpace b hb)
        (fun z => F ((parabolicInclusion b hb).toFun z)) ⥤
      LargeHomotopyCategory (split := false) (reducedSpace n) F}
    (adj : L ⊣ (parabolicInclusion b hb).pullbackHomotopy) :
    Nonempty (L.obj M ≅ pushObj hF hb M) :=
  nonempty_leftAdjoint_obj_iso adj _ (bijective_pushInclusion_comp hF hb M)

variable {hb} {M N}

/-- A map lifts to the push-forwards in exactly one way, up to homotopy. -/
theorem existsUnique_pushMap (φ : M ⟶ N) : ∃! Φ : pushObj hF hb M ⟶ pushObj hF hb N,
    pushInclusion hF hb M ≫ (parabolicInclusion b hb).pullbackHomotopy.map Φ =
      φ ≫ pushInclusion hF hb N :=
  (bijective_pushInclusion_comp hF hb M _).existsUnique _

/-- The lift of a map to the push-forwards. -/
def pushMap (φ : M ⟶ N) : pushObj hF hb M ⟶ pushObj hF hb N :=
  (existsUnique_pushMap hF φ).choose

@[reassoc (attr := simp)]
theorem pushInclusion_map (φ : M ⟶ N) :
    pushInclusion hF hb M ≫ (parabolicInclusion b hb).pullbackHomotopy.map (pushMap hF φ) =
      φ ≫ pushInclusion hF hb N :=
  (existsUnique_pushMap hF φ).choose_spec.1

theorem pushMap_eq {φ : M ⟶ N} {Φ : pushObj hF hb M ⟶ pushObj hF hb N}
    (h : pushInclusion hF hb M ≫ (parabolicInclusion b hb).pullbackHomotopy.map Φ =
      φ ≫ pushInclusion hF hb N) : pushMap hF φ = Φ :=
  ((existsUnique_pushMap hF φ).choose_spec.2 _ h).symm

end FurtherTheory
