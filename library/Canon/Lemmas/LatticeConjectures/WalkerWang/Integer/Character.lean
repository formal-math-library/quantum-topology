import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.EdgeChains
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.GaugeShift

/-!
# The character of a plaquette chain that moves no flow

A chain of plaquettes whose boundary lies over the vacuum fixes every configuration. Its phase
there, made of the integer phase and of the ratio of gauge weights, is the phase at the vacuum
less the monodromy of the crossings in the upper sheet: the intersections on the ribbon surface
cancel against the change of the gauge weight.

## Main results

* `LatticeConjectures.PointedLift.bichar_swap_of_vacuum`: no monodromy with the vacuum.
* `LatticeConjectures.sum_ribbonMatrix_smul`: the ribbon matrix gives the ribbon form.
* `LatticeConjectures.PointedLift.phase_stabiliser`: the character.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB PhaseForm

universe u

section Matrix

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  (Γ : CombinatorialMapB D V E F) (r : V → D) (dir : E → D) {A B L : Type*} [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup L]

/-- The ribbon matrix of the edges, summed against a pairing of two chains, gives the ribbon form
of their flows. -/
theorem sum_ribbonMatrix_smul (m : A →+ B →+ L) (w : E → A) (z : E → B) :
    ∑ f, ∑ e, ribbonMatrix Γ r dir f e • m (w f) (z e) =
      ribbonForm Γ r dir m (edgeFlow Γ dir w) (edgeFlow Γ dir z) := by
  rw [edgeFlow_eq_sum Γ dir w, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [edgeFlow_eq_sum Γ dir z, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ribbonMatrix, ribbonForm_apply, Finset.sum_smul, smulAddHom_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := map_leftPotential Γ r dir (zmultiplesHom B (z e))
    (edgeFlow Γ dir (Pi.single e (1 : ℤ))) d
  simp only [zmultiplesHom_apply] at h
  rw [← h]
  simp only [map_zsmul, AddMonoidHom.zsmul_apply, smul_smul]
  rw [mul_comm]

end Matrix

namespace PointedLift

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)

/-- The bicharacter with an element over the vacuum changes sign when the arguments are
exchanged. -/
theorem bichar_swap_of_vacuum {l : A} (hl : K.proj l = T.one) (x : A) :
    K.bichar x l = -K.bichar l x := by
  rw [bichar_apply, bichar_apply, K.c_eq_inv_swap hl, ofMul_inv]

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {P : Type*} [Fintype P] {Γ : CombinatorialMapB D V E F}
  {dir : E → D} {r : V → D} {bd ω τ : P → E → ℤ}

/-- On balanced labels a chain of plaquettes with balanced boundary over the vacuum has as phase
its phase at the zero labels less the monodromy of its crossings in the upper sheet with the
labels. -/
theorem phase_stabiliser (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hr : ∀ v, Γ.vert (r v) = v) (hroot : ∀ v, Γ.IsRoot dir (r v))
    (hω : ∀ p e, ω p e = ∑ f, bd p f * ribbonMatrix Γ r dir f e) {σ : P → A} {z : E → A}
    (hz : ∀ v, outflow Γ dir z v = 0) (hσ : ∀ v, outflow Γ dir (boundary bd σ) v = 0)
    (hvac : ∀ e, K.proj (boundary bd σ e) = T.one) :
    phase K.bichar bd ω τ σ z + Additive.ofMul (K.gaugeWeight Γ dir r (z + boundary bd σ)) -
        Additive.ofMul (K.gaugeWeight Γ dir r z) =
      phase K.bichar bd ω τ σ 0 + Additive.ofMul (K.gaugeWeight Γ dir r (boundary bd σ)) -
        Additive.ofMul (K.gaugeWeight Γ dir r (0 : E → A)) -
        ∑ p, (K.bichar (evalForm (τ p) z) (σ p) + K.bichar (σ p) (evalForm (τ p) z)) := by
  have h0 : ∀ v, outflow Γ dir (0 : E → A) v = 0 := fun v => by rw [map_zero, Pi.zero_apply]
  have e0 := K.ofMul_gaugeWeight_shift hΓ hb hr hroot h0 hσ hvac
  have e1 := K.ofMul_gaugeWeight_shift hΓ hb hr hroot hz hσ hvac
  rw [zero_add] at e0
  have hlin := phase_add_chain K.bichar bd ω τ σ 0 z
  rw [zero_add, Finset.sum_sub_distrib, sum_eval_eq_of_bilinear K.bichar bd ω _ hω] at hlin
  have hrib : ∑ f, ∑ e, ribbonMatrix Γ r dir f e • K.bichar (z e) (boundary bd σ f) =
      -ribbonForm Γ r dir K.bichar (fun d => flow Γ dir d (boundary bd σ (Γ.edge d)))
        (fun d => flow Γ dir d (z (Γ.edge d))) := by
    refine Eq.trans ?_ (congrArg Neg.neg
      (sum_ribbonMatrix_smul Γ r dir K.bichar (boundary bd σ) z))
    simp only [← Finset.sum_neg_distrib, ← smul_neg, ← K.bichar_swap_of_vacuum (hvac _)]
  have hrib0 : ribbonForm Γ r dir K.bichar
      (fun d => flow Γ dir d (boundary bd σ (Γ.edge d)))
      (fun d => flow Γ dir d ((0 : E → A) (Γ.edge d))) = 0 := by
    simp only [Pi.zero_apply, flow_zero]
    exact map_zero _
  rw [hrib] at hlin
  rw [hrib0, add_zero] at e0
  rw [hlin, e1, e0]
  abel

omit [DecidableEq V] [DecidableEq E] in
/-- A chain of plaquettes without boundary has phase one on the vacuum. -/
theorem phase_stabiliser_zero {σ : P → A} (hσ : boundary bd σ = 0) :
    phase K.bichar bd ω τ σ 0 + Additive.ofMul (K.gaugeWeight Γ dir r (boundary bd σ)) -
        Additive.ofMul (K.gaugeWeight Γ dir r (0 : E → A)) = 0 := by
  rw [hσ, phase_of_boundary_eq_zero K.bichar bd ω τ hσ, zero_add, sub_self]

end PointedLift

end LatticeConjectures
