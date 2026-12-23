/-
Tangent vectors of the link of a conormal torus and a fibre sphere, and frames between the two.
-/
import Canon.Lemmas.Checks.KnotContact.LagrangianProjection
import Canon.Lemmas.KnotContact.ChordGrading.LiftTangents
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tangent planes of the link and planes between them

The conormal torus of a knot and the fibre sphere over a point off the knot are disjoint, so each
keeps its tangent vectors in their union.  From the tangent planes of the torus one comes to those
of the sphere through Legendrian planes that all project onto the tangent plane of the sphere of
covectors.

## Main results

* `KnotContact.tangentConeAt_link_torus`, `KnotContact.tangentConeAt_link_fibre`: the tangent
  vectors of the link.
* `KnotContact.exists_frames`: the planes; `KnotContact.exists_liftCurvature_neg`: a point of the
  torus from which they lead.
* `KnotContact.exists_int_of_exp_eq`: lifts of phases on a connected set differ by an integer.
-/

open Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- For a point off the knot the tangent vectors of the link at a point of the torus are those of
the torus. -/
theorem tangentConeAt_link_torus (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitConormal K) :
    tangentConeAt ℝ (unitConormal K ∪ unitFibre p) x = tangentConeAt ℝ (unitConormal K) x := by
  refine Checks.LagrangianProjection.tangentConeAt_union fun h => ?_
  obtain ⟨s, hs, -⟩ := hx
  exact hp s (hs.trans (closure_minimal (t := {x : Phase | x.1 = p}) (fun y hy => hy.1)
    (isClosed_eq continuous_fst continuous_const) h))

/-- For a point off the knot the tangent vectors of the link at a point of the fibre sphere are
those of the sphere. -/
theorem tangentConeAt_link_fibre (hp : ∀ s, K 0 s ≠ p) {x : Phase} (hx : x ∈ unitFibre p) :
    tangentConeAt ℝ (unitConormal K ∪ unitFibre p) x = tangentConeAt ℝ (unitFibre p) x := by
  rw [union_comm]
  refine Checks.LagrangianProjection.tangentConeAt_union fun h => ?_
  have hc : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous
    Real.two_pi_pos.ne' (K.contDiff 0).continuous).isClosed
  have hK : unitConormal K ⊆ {x : Phase | x.1 ∈ range (K 0)} := fun y ⟨s, hs, _⟩ => ⟨s, hs⟩
  obtain ⟨s, hs⟩ := closure_minimal hK (hc.preimage continuous_fst) h
  exact hp s (hs.trans hx.1)

/-- A unit tangent vector of the sphere and its rotation are independent. -/
theorem linearIndependent_cross {T u : Space} (hT : ‖T‖ = 1) (hu : ‖u‖ = 1) (huT : ⟪u, T⟫ = 0) :
    LinearIndependent ℝ ![T, cross T u] := by
  have hTB := (inner_self_cross T u).1
  have h1 : ⟪cross T u, cross T u⟫ = 1 := by
    rw [inner_cross_cross, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hT, hu,
      real_inner_comm, huT]
    norm_num
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · have h2 := congrArg (fun w => ⟪T, w⟫) hab
    simpa [inner_add_right, real_inner_smul_right, hTB, hT] using h2
  · have h2 := congrArg (fun w => ⟪cross T u, w⟫) hab
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm T, hTB, h1] at h2
    simpa using h2

/-- A knot is curved towards the inside at the point farthest from the origin. -/
theorem exists_liftCurvature_neg (K : SpaceKnot) : ∃ x ∈ unitConormal K, liftCurvature K x < 0 := by
  let f (s : ℝ) : ℝ := ‖K 0 s‖ ^ 2 / 2
  have hK (s : ℝ) : HasDerivAt (K 0) (deriv (K 0) s) s :=
    ((K.contDiff 0).differentiable (by simp) s).hasDerivAt
  have hK' (s : ℝ) : HasDerivAt (deriv (K 0)) (deriv (deriv (K 0)) s) s :=
    ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp) s).hasDerivAt
  have hf : deriv f = fun s => ⟪K 0 s, deriv (K 0) s⟫ :=
    funext fun s => ((hK s).norm_sq.div_const 2).deriv.trans (by ring)
  have hf' (s : ℝ) : deriv (deriv f) s =
      ⟪K 0 s, deriv (deriv (K 0)) s⟫ + ⟪deriv (K 0) s, deriv (K 0) s⟫ := by
    rw [hf, ((hK s).inner ℝ (hK' s)).deriv]
  obtain ⟨_, ⟨s, rfl⟩, hmax⟩ := ((K.periodic 0).compact_of_continuous Real.two_pi_pos.ne'
    (K.contDiff 0).continuous).exists_isMaxOn ⟨K 0 0, 0, rfl⟩
    (f := fun x => ‖x‖ ^ 2 / 2) (by fun_prop)
  have hle (t : ℝ) : f t ≤ f s := hmax ⟨t, rfl⟩
  have h0 : deriv f s = 0 := IsLocalMax.deriv_eq_zero (.of_forall hle)
  have h1 : deriv (deriv f) s ≤ 0 := by
    by_contra! h2
    have h3 := isLocalMin_of_deriv_deriv_pos h2 h0 (((hK s).continuousAt.norm.pow 2).div_const 2)
    have h4 : f =ᶠ[𝓝 s] fun _ => f s := h3.mono fun t ht => le_antisymm (hle t) ht
    exact h2.ne' (h4.deriv.deriv_eq.trans (by simp))
  have h2 : 0 < ⟪deriv (K 0) s, deriv (K 0) s⟫ := real_inner_self_pos.2 (K.deriv_ne_zero 0 s)
  have h3 : ⟪K 0 s, deriv (deriv (K 0)) s⟫ < 0 := by linarith [hf' s]
  have h4 : ‖K 0 s‖ ≠ 0 := fun h => by
    rw [norm_eq_zero.1 h, inner_zero_left] at h3
    exact h3.false
  refine ⟨(K 0 s, ‖K 0 s‖⁻¹ • K 0 s), ⟨s, rfl, ?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4]
  · rw [real_inner_smul_left, ← congrFun hf s, h0, mul_zero]
  · rw [liftCurvature, (deriv_parameter K s).1, (deriv_parameter K s).2, real_inner_smul_left]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h3)
      (pow_pos (norm_pos_iff.2 (K.deriv_ne_zero 0 s)) 2)

/-- **Frames between the components**: over a point of the torus at which the knot is curved in the
direction of the covector or against it, frames of Legendrian planes lead from the tangent plane of
the torus to that of the fibre sphere, and project onto the tangent plane of the sphere of
covectors. -/
theorem exists_frames {x : Phase} (hx : x ∈ unitConormal K) (h : liftCurvature K x ≠ 0)
    (p : Space) : ∃ v : C(unitInterval, Fin 2 → Phase),
      (∀ t i, ⟪x.2, (v t i).2⟫ = 0 ∧ ⟪x.2, (v t i).1⟫ = 0) ∧
      (∀ t, ⟪(v t 0).1, (v t 1).2⟫ = ⟪(v t 1).1, (v t 0).2⟫) ∧
      (∀ t, LinearIndependent ℝ fun i => (v t i).2) ∧
      (∀ i, v 0 i ∈ tangentConeAt ℝ (unitConormal K) x) ∧
      ∀ i, v 1 i ∈ tangentConeAt ℝ (unitFibre p) (p, x.2) := by
  obtain ⟨hT, hu, huT⟩ := isUnitPair_liftTangent hx
  have hv {v : Phase} := mem_tangentConeAt_iff hx (v := v)
  generalize liftTangent K x = T at *
  generalize liftCurvature K x = κ at *
  obtain ⟨hTB, hB⟩ := inner_self_cross T x.2
  let v (t : unitInterval) : Fin 2 → Phase := ![(((t - 1) / κ : ℝ) • T, T), (0, cross T x.2)]
  refine ⟨⟨v, continuous_pi fun i => ?_⟩, fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · fin_cases i
    · change Continuous fun t : unitInterval => (((t - 1) / κ : ℝ) • T, T)
      fun_prop
    · exact continuous_const
  · exact Fin.forall_fin_two.2 ⟨⟨huT, (real_inner_smul_right _ _ _).trans
      (mul_eq_zero_of_right _ huT)⟩, hB, inner_zero_right _⟩
  · exact ((real_inner_smul_left _ _ _).trans (mul_eq_zero_of_right _ hTB)).trans
      (inner_zero_left _).symm
  · have h1 := linearIndependent_cross hT hu huT
    rwa [show ![T, cross T x.2] = fun i => (v t i).2 from funext fun i => by fin_cases i <;> rfl]
      at h1
  · exact Fin.forall_fin_two.2 ⟨hv.2 ⟨-1 / κ, 0, by simp [v, h]⟩, hv.2 ⟨0, 1, by simp [v]⟩⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      refine (Checks.LagrangianProjection.mem_tangentConeAt_unitFibre hu).2 ⟨?_, ?_⟩
    exacts [by simp [v], huT, rfl, hB]

/-- Two continuous lifts of the same phases differ by an integer on a connected set. -/
theorem exists_int_of_exp_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {θ θ' : X → ℝ} (hθ : ContinuousOn θ S) (hθ' : ContinuousOn θ' S)
    (h : ∀ x ∈ S, Circle.exp (2 * Real.pi * θ x) = Circle.exp (2 * Real.pi * θ' x)) :
    ∃ m : ℤ, ∀ x ∈ S, θ x = θ' x + m := by
  have h1 : ∀ x ∈ S, ∃ m : ℤ, θ x = θ' x + m := fun x hx => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h x hx)
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linear_combination hm
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨m, hm⟩ := h1 x₀ hx₀
  refine ⟨m, fun x hx => ?_⟩
  have hZ : ((fun x => θ x - θ' x) '' S).Countable := by
    refine (countable_range ((↑) : ℤ → ℝ)).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := h1 y hy
    exact ⟨n, by linarith⟩
  have h2 := hZ.isTotallyDisconnected _ subset_rfl (hS.image _ (hθ.sub hθ')) ⟨x, hx, rfl⟩
    ⟨x₀, hx₀, rfl⟩
  dsimp only at h2
  linarith

end KnotContact

end
