/-
Orientations along trajectories over an orbifold by the operator `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallShifts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnperturbedLimits

/-!
# Orientations along trajectories and `∂̄ + ∂̄*`

The linearised equation along a trajectory over a closed three-orbifold may be moved to its complex
linear part or to the operator `∂̄ + ∂̄*`.  Transport along either path orients it.  This gives the
same orientation, if the framings of the limits for the two paths have the same coherent signs.

## Main definition

* `FurtherProofs.Orbifold.SlowOperators.AgreeAt`: framings with the same sign at a limit.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.transportSign_iff_dolbeault`: **the orientations.**
* `FurtherProofs.Orbifold.SlowOperators.exists_isComplexFraming_dolbeault`: both complex linear
  operators have complex framings.
-/

open scoped BoundedContinuousFunction Manifold Quaternion Topology
open Filter Module Set UniformSpace
open FarTopology.Excision.TwistedFloerData (slideTime)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (IsPathOperator IsSlidingTerm switchTime)
open SliceDatum (AreCoherentSigns)

/-- Terms between two others. -/
private theorem eq_of_coe {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SpectralFlow.SolvableOperator T} {k : EReal → EReal → End ℝ S}
    {K : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (hK : IsSlidingTerm hT k K)
    {p q : EReal} {β γ : Completion S →L[ℝ] Completion S} {D P H : End ℝ S}
    (hβ : ∀ u : S, β u = (D u - H u : S)) (hγ : ∀ u : S, γ u = (P u - H u : S)) {r : ℝ}
    (hk : k p q = (1 - r) • D + r • P - H) : K (p, q) = (1 - r) • β + r • γ := by
  refine DFunLike.coe_injective (Completion.ext (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) fun u => ?_)
  rw [hK.apply_eq, hk]
  simp only [_root_.add_apply, _root_.smul_apply, hβ, hγ, ← Completion.coe_smul,
    ← Completion.coe_add]
  congr 1
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

private theorem sub_comm_of_eq {S : Type*} [AddCommGroup S] [Module ℝ S] {J : S → S}
    {C D H k : End ℝ S} {r : ℝ} (hr : r = 1) (hJ : ∀ u, J (-u) = -J u)
    (hC : ∀ u, C (J u) = J (C u)) (hk : k = (1 - r) • D + r • C - H) (u : S) :
    (-H) (J u) - k (J u) = J ((-H) u - k u) := by
  have h (w : S) : (-H) w - k w = -C w := by
    rw [hk, hr]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply]
    module
  rw [h, h, hC, hJ]

variable {N : SliceDatum (𝓡 3)}

variable {v : N.UnitForm} {hv : v.IsSmooth} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A B : {B // N.term.IsCritical B}}

/-- The limits of the linearised equation at a critical connection, of its complex linear part and
of the operator `∂̄ + ∂̄*`. -/
private def limits (v : N.UnitForm) (A : {B // N.term.IsCritical B}) : Fin 3 → N.ZeroTerm :=
  ![N.term.limitTerm A.2.1, v.complexPart (N.term.limitTerm A.2.1),
    v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm A.2.1)]

/-- Coherent signs for the limits of two critical connections. -/
private theorem eventually_exists_areCoherentSigns (v : N.UnitForm)
    (A B : {B // N.term.IsCritical B}) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, AreCoherentSigns v
      (fun s : Fin 3 ⊕ Fin 3 => Sum.elim (limits v A) (limits v B) s - δ • .id ℝ _)
      {.inl 1, .inl 2, .inr 1, .inr 2} σ := by
  refine (eventually_all.2 fun s => SliceDatum.eventually_isInvertible_line_sub_smul
    (Sum.elim (limits v A) (limits v B) s)).mono fun δ h =>
      SliceDatum.exists_areCoherentSigns h (fun s hs => ?_) ⟨.inl 1, .inl rfl⟩
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact QuaternionBundle.Cobordism.line_sub_comp_jetStructure v _ δ

section Terms

variable (h : N.term.IsTrajectory A.1 B.1 a)

/-- The extensions of the terms along a trajectory which are moved to those of `∂̄ + ∂̄*`. -/
private theorem dolbeaultTerm_eq {K : C(EReal × EReal, N.ZeroTerm)}
    (hK : IsSlidingTerm N.solvableOperator (hv.dolbeaultTerm h) K) (p q : EReal) :
    K (p, q) = (1 - switchTime p) • N.term.limitTerm (h.isConnection_withEnds q) + switchTime p •
      v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm (h.isConnection_withEnds q)) :=
  eq_of_coe hK (N.term.limitTerm_coe (h.isConnection_withEnds q))
    (hv.dolbeaultPart_apply (SliceTerm.limitTerm_zero (h.isConnection_withEnds q)))
    (congrArg (_ - ·) (QuaternionBundle.hessian_eq_operator N.bundle.isConnection_zero.1))

/-- At early times these terms are complex linear. -/
private theorem dolbeaultTerm_comm (t : ℝ) (q : EReal) (u : SmoothSection N.bundle.imaginaryPairs) :
    (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
        hv.dolbeaultTerm h (t + ⊥) q (hv.isComplexField.sections u) =
      hv.isComplexField.sections
        ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - hv.dolbeaultTerm h (t + ⊥) q u) :=
  sub_comm_of_eq (congrArg switchTime (EReal.add_bot (t : EReal))) (map_neg _)
    (hv.dolbeaultHessian_comm _) rfl u

end Terms

namespace SlowOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- At the critical connection `A` the framings `b` and `f` have the same coherent sign: `b` frames
the operator which ends in the complex linear part of the linearised one, and `f` that which ends in
`∂̄ + ∂̄*`. -/
def AgreeAt (𝒮 : SlowOperators hv X) (A : {B // N.term.IsCritical B}) (b f : Border X X) : Prop :=
  ∀ ⦃d : ℝ →ᵇ N.ZeroTerm⦄, (∀ t : ℝ, d t = (1 - switchTime t) • N.term.limitTerm A.2.1 +
      switchTime t • v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm A.2.1)) →
    𝒮.HaveSameSigns (N.term.limitTerm A.2.1) (v.complexPart (N.term.limitTerm A.2.1))
      (v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm A.2.1))
      (v.switch (N.term.limitTerm A.2.1)) d b f

variable {𝒮 : SlowOperators hv X}

private theorem pathOperator_top (Y Z) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    𝒮.pathOperator Y Z a ⊤ 0 = 𝒮.operator a fun _ => 0 := by
  simp only [pathOperator, EReal.coe_add_top, add_zero]
  rfl

private theorem pathOperator_bot (Y Z) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    𝒮.pathOperator Y Z a ⊥ 0 = 𝒮.operator a fun _ => 1 := by
  simp only [pathOperator, EReal.add_bot, add_zero]
  rfl

variable {b b' f f' e c c' : Border X X} {D : EReal → EReal → X → X} {O : ℝ → ℝ → X → X}

/-- **The complex orientations of a trajectory.**  The operators `D` are moved to `∂̄ + ∂̄*`.  The
linearised equation has the same orientation by them as by the complex linear part, if the framings
of the limits have the same coherent signs. -/
theorem transportSign_iff_dolbeault (hN : N.term.IsRegular) (ha : N.term.IsTrajectory A.1 B.1 a)
    (hD : ∀ p q, IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t => hv.dolbeaultTerm ha (t + p) (t + q)) 𝒮.path (D p q))
    (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
    (hb : 𝒮.AgreeAt A b f) (hb' : 𝒮.AgreeAt B b' f')
    (qb : ∀ k, (fun u => b.Q u k) ∈ 𝒮.forms) (qb' : ∀ k, (fun u => b'.Q u k) ∈ 𝒮.forms)
    (qf : ∀ k, (fun u => f.Q u k) ∈ 𝒮.forms) (qf' : ∀ k, (fun u => f'.Q u k) ∈ 𝒮.forms)
    (he : e.IsFraming (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.space 𝒮.forms) (hm : e.m = 0)
    (hc : c.IsComplexFraming (𝒮.operator a fun _ => 1) 𝒮.product 𝒮.product 𝒮.space 𝒮.space
      𝒮.forms)
    (hc' : c'.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) {τ : ℤ} :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
        (fun r => 𝒮.operator (fun t => a (slideTime T r t))
          fun t => Real.smoothTransition (-slideTime (-T) r t)) 𝒮.space 𝒮.space 𝒮.forms
        ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
          (b.transport (𝒮.shift (-T)) (𝒮.shift T)))
        ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
          (b'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ) ↔
    ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) 𝒮.space 𝒮.space 𝒮.forms
        ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
          (f.transport (𝒮.shift (-T)) (𝒮.shift T)))
        ((c'.transport (𝒮.shift (-T)) (𝒮.shift T)).append
          (f'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ := by
  refine (hv.exists_isTrajectoryTerm ha).elim fun K hK => ?_
  refine (hv.exists_isSlidingTerm_dolbeaultTerm ha).elim fun K' hK' => ?_
  refine hK'.elim fun k' hK' => ?_
  have g := hK.eq_zero_of_isWeakEigenvector hN (q := ⊤) B.2
  have h := diagonal_of_switchTime (dolbeaultTerm_eq ha hK'.1)
  rw [← pathOperator_top A.1 B.1] at he
  rw [← pathOperator_bot A.1 B.1] at hc
  exact transportSign_iff_of_families (isFamily_pathOperator 𝒮 hK) ⟨hK'.1, hK'.2.1, hD⟩ g
    (by rw [hK'.2.2]; exact g) pathOperator_shift hO
    (fun t => trajectoryTerm_comm (hv := hv) ha t (t + 0))
    (fun t => dolbeaultTerm_comm (hv := hv) ha t (t + 0)) hK.apply_eq (dolbeaultTerm_eq ha hK'.1)
    (eventually_exists_areCoherentSigns v A B) (fun _ => rfl) (fun _ => rfl)
    (fun t => (h.2 t).2.2.1) (fun t => (h.2 t).2.2.2) (hb fun t => (h.2 t).2.2.1)
    (hb' fun t => (h.2 t).2.2.2) qb qb' qf qf' he hm hc hc' τ

/-- The complex linear part of the linearised equation has complex framings, and the operators which
are moved to `∂̄ + ∂̄*` have them. -/
theorem exists_isComplexFraming_dolbeault (ha : N.term.IsTrajectory A.1 B.1 a)
    (hD : ∀ p q, IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
      (fun t => hv.dolbeaultTerm ha (t + p) (t + q)) 𝒮.path (D p q)) :
    (∃ c : Border X X, c.IsComplexFraming (𝒮.operator a fun _ => 1) 𝒮.product 𝒮.product 𝒮.space
      𝒮.space 𝒮.forms) ∧
    ∃ c : Border X X, c.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms := by
  refine (hv.exists_isTrajectoryTerm ha).elim fun K hK => ?_
  refine (hv.exists_isSlidingTerm_dolbeaultTerm ha).elim fun K' hK' => ?_
  refine hK'.elim fun k' hK' => ?_
  rw [← pathOperator_bot A.1 B.1]
  exact ⟨(isFamily_pathOperator 𝒮 hK).exists_isComplexFraming
    fun t => trajectoryTerm_comm (hv := hv) ha t (t + 0),
    (⟨hK'.1, hK'.2.1, hD⟩ : 𝒮.IsFamily (hv.dolbeaultTerm ha) k' K' D).exists_isComplexFraming
      fun t => dolbeaultTerm_comm (hv := hv) ha t (t + 0)⟩

end SlowOperators

end FurtherProofs.Orbifold
