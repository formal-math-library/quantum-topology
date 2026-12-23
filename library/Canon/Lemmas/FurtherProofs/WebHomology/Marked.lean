/-
The functions of the Hopf link on the ball may be chosen.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SameZeros
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Marked bundles

A bundle which is that of a Hopf link on a ball is so for all functions which may be used.

## Main results

* `FurtherProofs.WebHomology.exists_isHopfBy_unitPart`: functions with the zeros of a Hopf link.
* `FurtherProofs.WebHomology.IsMarked.exists_isHopfBy`: the functions of a marked bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  [OrbifoldSpace (𝓡 3) N] {φ : OpenPartialHomeomorph N Space}

/-- **The functions of the Hopf link on the ball may be chosen**, if they have the right zeros and
their square roots are smooth on the orbifold. -/
theorem exists_isHopfBy_unitPart (hb : closedBall 0 1 ⊆ φ.target)
    {T : MetricFrame (𝓡 3) (unitPart φ) 3} {F : QuaternionBundle T} {ψ₀ ψ : unitPart φ → ℂ × ℂ}
    {U : unitPart φ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ₀ U) (hψ₀ : IsHopfMap (𝓡 3) ψ₀)
    (hψ : IsHopfMap (𝓡 3) ψ) (hψ' : IsHopfSpace (𝓡 3) ψ)
    (h₀ : ∀ x, ((ψ₀ x).1 = 0 ↔ (hopfFunctions (φ x)).1 = 0) ∧
      ((ψ₀ x).2 = 0 ↔ (hopfFunctions (φ x)).2 = 0))
    (h₁ : ∀ x, ((ψ x).1 = 0 ↔ (hopfFunctions (φ x)).1 = 0) ∧
      ((ψ x).2 = 0 ↔ (hopfFunctions (φ x)).2 = 0)) : ∃ U', F.IsHopfBy ψ U' := by
  have hb' {x : Space} (hx : x ∈ ball 0 1) : x ∈ φ.target := hb (ball_subset_closedBall hx)
  let e : unitPart φ ≃ₜ ball (0 : Space) 1 :=
  { toFun x := ⟨φ x, x.2.2⟩
    invFun x := ⟨φ.symm x, φ.map_target (hb' x.2), by
      rw [mem_preimage, φ.right_inv (hb' x.2)]
      exact x.2⟩
    left_inv x := Subtype.ext (φ.left_inv x.2.1)
    right_inv x := Subtype.ext (φ.right_inv (hb' x.2))
    continuous_toFun := (φ.continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2.1).subtype_mk _
    continuous_invFun := (φ.continuousOn_symm.comp_continuous continuous_subtype_val
      fun x => hb' x.2).subtype_mk _ }
  have := (convex_ball (0 : Space) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have := e.contractibleSpace
  have key {f : unitPart φ → ℂ} {k : Space → ℂ} (hf : ∀ x, f x = 0 ↔ k (φ x) = 0)
      (hk : IsPreconnected {x | k x = 0}) (hk' : ∀ x, k x = 0 → x ∈ ball 0 1) :
      IsPreconnected {x | f x = 0} := by
    refine (Topology.IsInducing.subtypeVal.comp e.isInducing).isPreconnected_image.1 ?_
    convert hk using 1
    ext x
    refine ⟨?_, fun hx => ⟨e.symm ⟨x, hk' x hx⟩, (hf _).2 ?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hf y).1 hy
    · exact (congrArg k (congrArg Subtype.val (e.apply_symm_apply ⟨x, hk' x hx⟩))).trans hx
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hk' x hx⟩)
  have hball {x : Space} (hx : x ∈ InstantonWeb.hopfLink 1) : x ∈ ball 0 1 :=
    mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink hx).trans (by norm_num))
  exact h.exists_of_isHopfSpace hψ₀ hψ hψ' (fun x => (h₀ x).1.trans (h₁ x).1.symm)
    (fun x => (h₀ x).2.trans (h₁ x).2.symm)
    (key (fun x => (h₀ x).1) isPreconnected_hopfFunctions.1
      fun x hx => hball (mem_hopfLink_iff.2 (.inl hx)))
    (key (fun x => (h₀ x).2) isPreconnected_hopfFunctions.2
      fun x hx => hball (mem_hopfLink_iff.2 (.inr hx)))

/-- **The functions of a marked bundle may be chosen**, if their square roots are smooth on the
orbifold. -/
theorem IsMarked.exists_isHopfBy {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
    (h : IsMarked F φ) (hb : closedBall 0 1 ⊆ φ.target) {ψ : unitPart φ → ℂ × ℂ}
    (hψ : IsHopfMap (𝓡 3) ψ) (hψ' : IsHopfSpace (𝓡 3) ψ) (hn : IsNearHopf φ ψ) :
    ∃ U, (F.onPart (unitPart φ)).IsHopfBy ψ U := by
  obtain ⟨ψ₀, hψ₀, hn₀, U, hU⟩ := h
  exact exists_isHopfBy_unitPart hb hU hψ₀ hψ hψ'
    (fun x => ⟨eq_zero_iff (hn₀.1 x), eq_zero_iff (hn₀.2 x)⟩)
    fun x => ⟨eq_zero_iff (hn.1 x), eq_zero_iff (hn.2 x)⟩

end FurtherProofs.WebHomology
