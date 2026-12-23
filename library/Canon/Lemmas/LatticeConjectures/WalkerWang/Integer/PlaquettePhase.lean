import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Character
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PlaquetteFlux

/-!
# The phase with which a chain of plaquettes moves lifted labels

A chain of plaquettes moves the lifted labels of the edges by its boundary. Its phase there is the
integer phase of `LatticeConjectures.PhaseForm`, on the rows of the fluxes of the plaquettes,
times the ratio of the gauge weights after and before.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.chainBoundary`: the boundary of a chain of plaquettes.
* `LatticeConjectures.PointedLift.plaquettePhase`: the phase, with the ratio of the weights.

## Main results

* `LatticeConjectures.PlaquetteCurves.outflow_chainBoundary`: a boundary has no outflow.
* `LatticeConjectures.PointedLift.plaquettePhase_add`: the cocycle law.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB PhaseForm

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]

namespace PlaquetteCurves

variable (L : PlaquetteCurves Γ P) (dir : E → D) {A : Type*} [AddCommGroup A]

/-- The change of the labels of the edges, read along `dir`, by a chain of plaquettes. -/
noncomputable def chainBoundary : (P → A) →+ (E → A) :=
  AddMonoidHom.mk' (boundary fun p => edgeChain Γ dir (L.flux p)) (boundary_add _)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The boundary of a chain by its definition. -/
theorem chainBoundary_apply (σ : P → A) :
    L.chainBoundary dir σ = boundary (fun p => edgeChain Γ dir (L.flux p)) σ :=
  rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Boundaries commute with maps of the values. -/
theorem map_chainBoundary {B : Type*} [AddCommGroup B] (f : A →+ B) (σ : P → A) (e : E) :
    f (L.chainBoundary dir σ e) = L.chainBoundary dir (fun p => f (σ p)) e := by
  simp [chainBoundary, boundary]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The flow of the boundary of a chain, as a sum over the plaquettes. -/
theorem edgeFlow_chainBoundary_eq_sum (hb : Γ.IsBranching dir) (σ : P → A) (d : D) :
    edgeFlow Γ dir (L.chainBoundary dir σ) d = ∑ p, chainOf Γ (L.flux p) d • σ p := by
  simp only [← edgeFlow_edgeChain Γ dir hb (L.flux_join _)]
  simp only [edgeFlow_apply, PointedLift.flow, chainBoundary_apply, boundary]
  split_ifs <;> simp [Finset.sum_neg_distrib]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The flow of the boundary of a chain is minus the chain of its weight on the points. -/
theorem edgeFlow_chainBoundary (hb : Γ.IsBranching dir) (σ : P → A) (d : D) :
    edgeFlow Γ dir (L.chainBoundary dir σ) d =
      -∑ x : Γ.SidePoint L.mid L.corner,
        if x.2.1 = false ∧ x.1 = d then curveWeight L.chord joinPoint L.start σ x else 0 := by
  rw [L.edgeFlow_chainBoundary_eq_sum dir hb, ← Finset.sum_neg_distrib]
  simp only [chainOf, Finset.sum_smul, L.curveWeight_eq_neg_sum_flux]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The boundary of a chain has no outflow. -/
theorem outflow_chainBoundary (hb : Γ.IsBranching dir) (σ : P → A) :
    PointedLift.outflow Γ dir (L.chainBoundary dir σ) = 0 := by
  funext v
  obtain ⟨r, ⟨rfl, -⟩, -⟩ := IsBranching.existsUnique_isRoot hb L.trivalent v
  simp only [PointedLift.outflow_eq L.trivalent, ← edgeFlow_apply, Pi.zero_apply,
    L.edgeFlow_chainBoundary_eq_sum dir hb, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [chainOf_balanced Γ L.trivalent (L.flux_join p) L.chord L.chord_chord L.chord_vert
    (L.flux_chord p), zero_smul]

end PlaquetteCurves

namespace PointedLift

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A) (L : PlaquetteCurves Γ P) (dir : E → D)
  (r : V → D)

/-- The phase with which a chain of plaquettes `σ` moves the labels `z`, written additively: the
integer phase and the ratio of the gauge weights after and before. -/
noncomputable def plaquettePhase (σ : P → A) (z : E → A) : Additive Circle :=
  phase K.bichar (fun p => edgeChain Γ dir (L.flux p))
      (fun p => ribbonRow Γ r dir (L.flux p)) (fun p => topRow Γ r dir (L.flux p)) σ z +
    Additive.ofMul (K.gaugeWeight Γ dir r (z + L.chainBoundary dir σ)) -
    Additive.ofMul (K.gaugeWeight Γ dir r z)

omit [DecidableEq V] in
/-- The phases obey the cocycle law, given that the intersection of two boundaries is the
antisymmetric part of their crossings in the upper sheet. -/
theorem plaquettePhase_add (hb : Γ.IsBranching dir)
    (h : ∀ p q, fluxPotential Γ r dir (L.flux p) (chainOf Γ (L.flux q)) =
      topFluxPotential Γ r dir (L.flux p) (chainOf Γ (L.flux q)) -
        topFluxPotential Γ r dir (L.flux q) (chainOf Γ (L.flux p)))
    (σ τ : P → A) (z : E → A) :
    K.plaquettePhase L dir r (σ + τ) z =
      K.plaquettePhase L dir r σ (z + L.chainBoundary dir τ) +
        K.plaquettePhase L dir r τ z := by
  unfold plaquettePhase
  rw [phase_add K.bichar (fun p => edgeChain Γ dir (L.flux p))
    (fun p => ribbonRow Γ r dir (L.flux p)) (fun p => topRow Γ r dir (L.flux p))
    (fun p q => by
      rw [pairing_ribbonRow Γ r dir hb L.flux_join, pairing_topRow Γ r dir hb L.flux_join,
        pairing_topRow Γ r dir hb L.flux_join, h]) σ τ z, ← L.chainBoundary_apply, map_add,
    add_assoc z, add_comm (L.chainBoundary dir τ)]
  abel

omit [DecidableEq V] in
/-- A chain without boundary has no phase on the vacuum. -/
theorem plaquettePhase_zero {σ : P → A} (hσ : L.chainBoundary dir σ = 0) :
    K.plaquettePhase L dir r σ 0 = 0 := by
  unfold plaquettePhase
  rw [zero_add]
  exact K.phase_stabiliser_zero (Γ := Γ) (dir := dir) (r := r) hσ

/-- On labels without outflow a chain whose boundary lies over the vacuum has as phase its phase
on the vacuum less the monodromy of its crossings in the upper sheet with the labels. -/
theorem plaquettePhase_stabiliser (hb : Γ.IsBranching dir) (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot dir (r v)) {σ : P → A} {z : E → A} (hz : outflow Γ dir z = 0)
    (hvac : ∀ e, K.proj (L.chainBoundary dir σ e) = T.one) :
    K.plaquettePhase L dir r σ z = K.plaquettePhase L dir r σ 0 -
      ∑ p, (K.bichar (topFluxPotential Γ r dir (L.flux p) (edgeFlow Γ dir z)) (σ p) +
        K.bichar (σ p) (topFluxPotential Γ r dir (L.flux p) (edgeFlow Γ dir z))) := by
  unfold plaquettePhase
  rw [zero_add]
  refine (K.phase_stabiliser L.trivalent hb hr hroot
    (fun p e => ribbonRow_eq_sum Γ r dir hb (L.flux_join p) e) (fun v => congrFun hz v)
    (fun v => congrFun (L.outflow_chainBoundary dir hb σ) v) hvac).trans ?_
  simp only [evalForm_topRow, L.chainBoundary_apply]

end PointedLift

end LatticeConjectures
