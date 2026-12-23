/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# A bigger PTFA group in which the elements are commutators

The wreath product of a PTFA group with `ℤ` is poly-torsion-free-abelian.  It contains the group as
the constant functions, and each of these is a commutator of two elements that commute with all
constant functions with which it commutes.  A homomorphism of the free group of a torus with a hole
takes a given commutator on the edge.

## Main definitions and results

* `FurtherTheory.RhoInvariant.wreathDiagonal`: the constant functions, and
  `FurtherTheory.RhoInvariant.isPolyTorsionFreeAbelian_wreath`: the wreath product is PTFA.
* `FurtherTheory.RhoInvariant.exists_commutator_wreath`: the constant functions are commutators.
* `FurtherTheory.RhoInvariant.exists_hom_commutator`: the homomorphism of the torus with a hole.
-/

open Topology
open Multiplicative (ofAdd toAdd)
open FundamentalGroup (puncturedTorus puncturedTorusBoundary fromPath)
open scoped unitInterval

noncomputable section

namespace FurtherTheory.RhoInvariant

section Wreath

variable {Γ : Type*} [Group Γ]

/-- The constant functions in the wreath product of a group with the integers. -/
def wreathDiagonal (Γ : Type*) [Group Γ] : Γ →* Γ ≀ᵣ Multiplicative ℤ where
  toFun g := ⟨fun _ => g, 1⟩
  map_one' := rfl
  map_mul' _ _ := RegularWreathProduct.ext rfl (mul_one 1).symm

/-- They form a copy of the group. -/
theorem wreathDiagonal_injective : Function.Injective (wreathDiagonal Γ) := fun _ _ h =>
  congrFun (congrArg RegularWreathProduct.left h) 1

/-- The functions with values in a subgroup. -/
def wreathBase (H : Subgroup Γ) : Subgroup (Γ ≀ᵣ Multiplicative ℤ) where
  carrier := {x | x.right = 1 ∧ ∀ k, x.left k ∈ H}
  mul_mem' hx hy := ⟨by simp [hx.1, hy.1], fun k => mul_mem (hx.2 k) (hy.2 _)⟩
  one_mem' := ⟨rfl, fun _ => one_mem H⟩
  inv_mem' hx := ⟨by simp [hx.1], fun k => inv_mem (hx.2 _)⟩

/-- **The wreath product of a PTFA group with the integers is PTFA.** -/
theorem isPolyTorsionFreeAbelian_wreath (h : Group.IsPolyTorsionFreeAbelian Γ) :
    Group.IsPolyTorsionFreeAbelian (Γ ≀ᵣ Multiplicative ℤ) := by
  obtain ⟨m, H, h0, hm, hH⟩ := h
  have hpow : ∀ (x : Γ ≀ᵣ Multiplicative ℤ) (n : ℕ), (x ^ n).right = x.right ^ n ∧
      (x.right = 1 → (x ^ n).left = x.left ^ n) := fun x n => by
    induction n with
    | zero => exact ⟨by simp, fun _ => by simp⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ, pow_succ, RegularWreathProduct.mul_right, ih.1], fun hx => ?_⟩
      rw [pow_succ, pow_succ, RegularWreathProduct.mul_left, ih.2 hx, ih.1, hx]
      simp
  refine ⟨m + 1, fun i => Nat.casesOn i ⊤ fun i => wreathBase (H i), rfl, ?_, fun i hi => ?_⟩
  · refine (Subgroup.eq_bot_iff_forall _).2 fun x hx =>
      RegularWreathProduct.ext (funext fun k => ?_) hx.1
    have h := hx.2 k
    rw [hm] at h
    exact Subgroup.mem_bot.1 h
  · rcases i with _ | i
    · refine ⟨le_top, fun x _ y _ => ⟨?_, fun k => h0 ▸ Subgroup.mem_top _⟩, fun x _ n hn hx =>
        ⟨?_, fun k => h0 ▸ Subgroup.mem_top _⟩⟩
      · simp [mul_comm x.right y.right]
      · have h1 := congrArg toAdd ((hpow x n).1.symm.trans hx.1)
        rw [toAdd_pow] at h1
        exact (smul_eq_zero.1 h1).resolve_left hn.ne'
    · obtain ⟨hle, hc, ht⟩ := hH i (by omega)
      refine ⟨fun x hx => ⟨hx.1, fun k => hle (hx.2 k)⟩, fun x hx y hy => ⟨?_, fun k => ?_⟩,
        fun x hx n hn hxn => ⟨hx.1, fun k => ht _ (hx.2 k) n hn ?_⟩⟩
      · simp [hx.1, hy.1]
      · have h := hc _ (hx.2 k) _ (hy.2 k)
        simpa [hx.1, hy.1] using h
      · have h := hxn.2 k
        rwa [(hpow x n).2 hx.1] at h

/-- **Every constant function is a commutator** of two elements that commute with all constant
functions with which it commutes: of its powers, as a function on `ℤ`, and the shift. -/
theorem exists_commutator_wreath (u : Γ) :
    ∃ a b : Γ ≀ᵣ Multiplicative ℤ, a * b * a⁻¹ * b⁻¹ = wreathDiagonal Γ u ∧
      ∀ g, Commute g u → Commute (wreathDiagonal Γ g) a ∧ Commute (wreathDiagonal Γ g) b := by
  refine ⟨⟨fun k => u ^ toAdd k, 1⟩, ⟨1, ofAdd 1⟩, ?_, fun g hg => ⟨?_, ?_⟩⟩
  · refine RegularWreathProduct.ext (funext fun k => ?_) (by simp [wreathDiagonal])
    simp only [wreathDiagonal, MonoidHom.coe_mk, OneHom.coe_mk]
    simp [← zpow_neg, ← zpow_add]
  · exact RegularWreathProduct.ext
      (funext fun k => by simpa [wreathDiagonal] using (hg.zpow_right _).eq) rfl
  · exact RegularWreathProduct.ext (funext fun k => by simp [wreathDiagonal])
      (by simp [wreathDiagonal])

end Wreath

variable {S : Type*} [Group S] (a b : S)

/-- A homomorphism of the group of the torus with a hole that sends the edge to a given
commutator. -/
theorem exists_hom_edge {y : puncturedTorus} (hy : y = puncturedTorusBoundary 1) :
    ∃ ψ : FundamentalGroup puncturedTorus y →* S, ∀ γ : Path y y,
      (∀ t : I, γ t = puncturedTorusBoundary (Circle.exp (2 * Real.pi * t))) →
        ψ (fromPath (Path.Homotopic.Quotient.mk γ)) = a * b * a⁻¹ * b⁻¹ := by
  subst hy
  obtain ⟨c, -, -, q, hq⟩ := FundamentalGroup.exists_freeGroupBasis_puncturedTorus
  refine ⟨(c.lift ![a, b]).comp
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom, fun γ hγ => ?_⟩
  have e : γ = FundamentalGroup.circleLoop puncturedTorusBoundary := Path.ext (funext hγ)
  rw [e, ← hq]
  show c.lift _ ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q _)) = _
  have h : ∀ i, c.lift ![a, b] (c i) = ![a, b] i := fun i => by simp
  rw [MulEquiv.symm_apply_apply, map_mul, map_mul, map_mul, map_inv, map_inv, h, h]
  rfl

/-- **A homomorphism of the group of the torus with a hole** that is on the edge a given commutator
to the power of the winding number. -/
theorem exists_hom_commutator (f : C(AddCircle (1 : ℝ), puncturedTorus))
    (hf : ∀ u, f u = puncturedTorusBoundary (AddCircle.toCircle u)) :
    ∃ ψ : FundamentalGroup puncturedTorus (f 0) →* S,
      ∀ β, ψ (FundamentalGroup.map f 0 β) =
        zpowersHom S (a * b * a⁻¹ * b⁻¹) (AddCircle.fundamentalGroupEquiv 1 0 β) := by
  obtain ⟨ψ, hψ⟩ := exists_hom_edge a b ((hf 0).trans (by rw [AddCircle.toCircle_zero]))
  let e := AddCircle.fundamentalGroupEquiv 1 0
  have h : (ψ.comp (FundamentalGroup.map f 0)).comp e.symm.toMonoidHom =
      zpowersHom S (a * b * a⁻¹ * b⁻¹) := by
    refine MonoidHom.ext_mint ?_
    let γ : Path (0 : AddCircle (1 : ℝ)) 0 := ⟨⟨fun t : I => ((t : ℝ) : AddCircle (1 : ℝ)),
      (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩, by simp, by simp⟩
    have hγ : e (fromPath (Path.Homotopic.Quotient.mk γ)) = ofAdd 1 :=
      (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 γ ⟨fun t => (t : ℝ), by fun_prop⟩
        (fun _ => rfl) 1).2 (by simp)
    show ψ (FundamentalGroup.map f 0 (e.symm (ofAdd 1))) = _
    rw [← hγ, MulEquiv.symm_apply_apply, hγ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
    refine hψ (γ.map f.continuous) fun t => (hf _).trans (congrArg _ ?_)
    exact (AddCircle.toCircle_apply_mk _).trans (by rw [div_one])
  exact ⟨ψ, fun β => (congrArg (fun β => ψ (FundamentalGroup.map f 0 β))
    (e.symm_apply_apply β).symm).trans (DFunLike.congr_fun h (e β))⟩

end FurtherTheory.RhoInvariant

end
