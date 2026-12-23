/-
A sweep and the opposite sweep with proportional parts have one map on homology.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SweepParts

/-!
# The test of a sweep

A sweep is a map born balanced at the pair, twin maps along the middle and a map read balanced.
If along the three stretches the parts at the pairs of webs are proportional, the parts through
the pairs smoothed are the identity, and both sweeps carry a dot to a place that a survivor
colours otherwise, then the two sweeps have one map on homology.

* `FurtherProofs.LasagnaBraid.homologyMap_eq_of_twinParts`: **one map on homology**.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D₀ D D' E E' : DrawnDiagram}

/-- **A sweep and the opposite sweep agree on homology.** -/
theorem homologyMap_eq_of_twinParts (k : Type) [CommRing k] (hD₀ : D₀.IsUncoloured)
    (hD : D.IsUncoloured) (hE : E.IsUncoloured)
    {R : ∀ ⦃A A' : DrawnDiagram⦄, Fin A.numCrossings → Fin A.numCrossings →
      Fin A'.numCrossings → Fin A'.numCrossings → GradedChainMap N A A' 0 → Prop}
    {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings} {u v : Fin E.numCrossings}
    {u' v' : Fin E'.numCrossings} (hxy : x ≠ y) (hxy' : x' ≠ y') (huv : u ≠ v) (huv' : u' ≠ v')
    (hsx : D.crossingSign x = -D.crossingSign y) (hsx' : D'.crossingSign x' = -D'.crossingSign y')
    (hsu : E.crossingSign u = -E.crossingSign v) (hsu' : E'.crossingSign u' = -E'.crossingSign v')
    {B : GradedChainMap N D₀ D 0} {F : GradedChainMap N D D' 0} {C : GradedChainMap N D' D₀ 0}
    {B₂ : GradedChainMap N D₀ E 0} {G : GradedChainMap N E E' 0}
    {C₂ : GradedChainMap N E' D₀ 0} {Φ Ψ : GradedChainMap N D₀ D₀ 0}
    (hΦ : FoamKom.IsHomotopic Φ (FoamKom.compose (FoamKom.compose B F) C))
    (hΨ : FoamKom.IsHomotopic Ψ (FoamKom.compose (FoamKom.compose B₂ G) C₂))
    (hB : ∀ r s, B.component r s ≠ 0 → pairDegree D x y s = 0)
    (hC : ∀ s r, C.component s r ≠ 0 → pairDegree D' x' y' s = 0)
    (hB₂ : ∀ r s, B₂.component r s ≠ 0 → pairDegree E u v s = 0)
    (hC₂ : ∀ s r, C₂.component s r ≠ 0 → pairDegree E' u' v' s = 0)
    {ι : PartMap N D E (pairStates D x y 1) (pairStates E u v 1) 0}
    {ι' : PartMap N D' E' (pairStates D' x' y' 1) (pairStates E' u' v' 1) 0}
    (hpB : IsProportional (wholePart N D₀) ι (cutBorn hxy hB fun _ => pairDegree_eq_zero hsx)
      (cutBorn huv hB₂ fun _ => pairDegree_eq_zero hsu))
    (hpM : HasTwinParts R ι ι' F G)
    (hpC : IsProportional ι' (wholePart N D₀) (cutRead hxy' hC fun _ => pairDegree_eq_zero hsx')
      (cutRead huv' hC₂ fun _ => pairDegree_eq_zero hsu'))
    (hS : ∀ f, R x y x' y' f → IsPairMonotone x y x' y' f → ∀ i, (C.toFun i).comp
      ((f.toFun i).comp ((gate D (pairStates D x y 0) i).comp (B.toFun i))) = LinearMap.id)
    (hS₂ : ∀ g, R u v u' v' g → IsPairMonotone u v u' v' g → ∀ i, (C₂.toFun i).comp
      ((g.toFun i).comp ((gate E (pairStates E u v 0) i).comp (B₂.toFun i))) = LinearMap.id)
    {α α' γ : Type*} {m₁ m₂ : α → Fin D₀.numCrossings} {n₁ n₂ : α' → Fin D₀.numCrossings}
    {π π' : γ → D₀.Piece} (hcΦ : IsCarried Φ m₁ m₂ π π') (hcΨ : IsCarried Ψ n₁ n₂ π π')
    {w : Coloured N D₀} (hw : IsSurvivor w) {p : γ}
    (hne : dotValue w (π p) ≠ dotValue w (π' p)) : Φ.homologyMap k = Ψ.homologyMap k := by
  obtain ⟨f, g, hf, hg, hFf, hGg, hRf, hRg, hp⟩ := hpM
  obtain ⟨P, Q, zP, z, hP, hQ, hzP, hzQ⟩ := exists_proportional_of_sweep hD hE hxy hxy' huv huv'
    hsx hsu hf hg hB hC hB₂ hC₂ hpB hp hpC (S := FoamKom.identity N D₀) (hS f hRf hf)
    (hS₂ g hRg hg)
  exact homologyMap_eq_of_proportional k hD₀
    (f' := FoamKom.compose (FoamKom.compose B f) C)
    (g' := FoamKom.compose (FoamKom.compose B₂ g) C₂)
    (hΦ.trans ((hFf.compose_left B).compose_right C))
    (hΨ.trans ((hGg.compose_left B₂).compose_right C₂)) hP hQ hzP hzQ hcΦ hcΨ hw hne

end FurtherProofs.LasagnaBraid

end
