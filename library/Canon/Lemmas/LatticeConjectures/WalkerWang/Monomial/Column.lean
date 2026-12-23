/-
The columns of the string operators in terms of the phases of the plaquettes.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PlaquettePhase
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.WalkPhase
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.LoopOp
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Representation

/-!
# The columns of the string operators

The string of label `s` along the curve of the plaquette `p` moves a configuration with lifted
labels to the one whose labels differ by the boundary of `s` at `p`, with the phase of that
plaquette.

## Main results

* `LatticeConjectures.PointedLift.loopOp_column`: this column.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]
  [DecidableEq P] (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})

/-- **A column of a string operator**: the string of `s` along `p` adds the boundary of `s` at
`p` to the lifted labels and multiplies by the phase of that chain. -/
theorem loopOp_column {r : V → D} (hr : ∀ v, Γ.vert (r v) = v)
    (hroot : ∀ v, Γ.IsRoot b.1 (r v)) (p : P) (s : A) (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (lam : E → A) (hc : K.LiftsTo b.1 c lam) :
    ∃ c', K.LiftsTo b.1 c' (lam + L.chainBoundary b.1 (Pi.single p s)) ∧
      L.loopOp T B b p (K.proj s) (EuclideanSpace.single c 1) =
        ((K.plaquettePhase L b.1 r (Pi.single p s) lam).toMul : ℂ) •
          EuclideanSpace.single c' 1 := by
  obtain ⟨c₁, lam₁, h1, h2, h3, h4⟩ := K.loopOp_single L b hr hroot p s hc.1 hc.2
  have hz : ∀ d, edgeFlow Γ b.1 lam d + edgeFlow Γ b.1 lam (Γ.rot d) +
      edgeFlow Γ b.1 lam (Γ.rot (Γ.rot d)) = 0 :=
    outflow_balanced L.trivalent fun v => congrFun hc.2 v
  have hlam : lam₁ = lam + L.chainBoundary b.1 (Pi.single p s) := by
    funext e
    have h := K.flow_labelsAfter_loopSteps L b r s hr p hz (ℓ := fun d => lam (Γ.edge d))
      (fun d => (edgeFlow_apply Γ b.1 lam d).symm) (b.1 e)
    have hb := L.edgeFlow_chainBoundary_eq_sum b.1 b.2 (Pi.single p s) (b.1 e)
    rw [h3] at h
    simp only [edgeFlow_apply, flow, b.2.1 e, if_true] at h hb
    rw [h, Pi.add_apply, hb, Finset.sum_eq_single p (fun q _ hq => by
      rw [Pi.single_eq_of_ne hq, smul_zero]) (fun hp => absurd (Finset.mem_univ p) hp),
      Pi.single_eq_same]
  subst hlam
  refine ⟨c₁, ⟨h1, h2⟩, ?_⟩
  rw [h4, plaquettePhase, ← K.ofMul_walkPhase_eq_phase L b r hr p s lam hz
    (ℓ := fun d => lam (Γ.edge d)) (fun d => (edgeFlow_apply Γ b.1 lam d).symm)]
  simp [mul_div_assoc]

end LatticeConjectures.PointedLift
