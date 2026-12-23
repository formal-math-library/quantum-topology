/-
The class of a knot off a framed link in the homology of the manifold obtained by surgery.
-/
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# Homotopic closed curves have the same class

* `FurtherTheory.ChargeChern.cycleClass_eq_of_homotopy`: closed curves joined by a homotopy of
  closed curves have the same class.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function AlgebraicTopology FundamentalGroup

noncomputable section

namespace FurtherTheory.ChargeChern

/-- Closed curves joined by a homotopy of closed curves have the same class. -/
theorem cycleClass_eq_of_homotopy {X : Type} [TopologicalSpace X] {g : unitInterval × ℝ → X}
    (hg : Continuous g) (hper : ∀ r, Periodic (fun t => g (r, t)) (2 * Real.pi))
    {γ₀ γ₁ : C(stdSimplex ℝ (Fin 2), X)}
    (h0 : ∀ x, γ₀ x = g (0, 2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (h1 : ∀ x, γ₁ x = g (1, 2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ₀) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ₁) := by
  let G₀ : unitInterval × Circle → X := fun p => g (p.1, Complex.arg p.2)
  have hG₀ : ∀ r t, G₀ (r, Circle.exp t) = g (r, t) := fun r t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    show g (r, Complex.arg (Circle.exp t : ℂ)) = _
    rw [hm]
    exact (hper r).int_mul m t
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) Circle.exp) :=
    ⟨surjective_id.prodMap fun z => ⟨_, Circle.exp_arg z⟩,
      continuous_id.prodMap Circle.exp.continuous,
      IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isOpenMap⟩
  let G : C(unitInterval × Circle, X) := ⟨G₀, hq.continuous_comp_iff.1
    (hg.congr fun p => (hG₀ p.1 p.2).symm)⟩
  let c : unitInterval → C(Circle, X) := fun r =>
    G.comp ((ContinuousMap.const _ r).prodMk (ContinuousMap.id _))
  have hc : ∀ r (x : stdSimplex ℝ (Fin 2)), (c r).comp Circle.loopSimplex x =
      g (r, 2 * Real.pi * (x : Fin 2 → ℝ) 1) := fun r x => hG₀ r _
  rw [← ContinuousMap.ext fun x => (hc 0 x).trans (h0 x).symm,
    ← ContinuousMap.ext fun x => (hc 1 x).trans (h1 x).symm, ← symm_loopChain, ← symm_loopChain]
  exact ((cycleClass_symm_eq_iff (loopChain (c 1)) (loopChain (c 0))
    (singularChainBoundary_loopChain _) (singularChainBoundary_loopChain _)).2
    ⟨annulusChain G, singularChainBoundary_annulusChain G _ _ (fun _ => rfl) fun _ => rfl⟩).symm

end FurtherTheory.ChargeChern
