/-
Circles with integer corners that appear and disappear.
-/
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.FoamCategories.Lasagna.LatticeSteps
import Canon.Lemmas.FoamCategories.Reidemeister.CircleAway

/-!
# Circles on the lattice

A step round a polygon away from the segments of the first web puts in a circle, and the step back
takes it out.  Both are chain maps of degree `2 i - (N - 1)` if there are `i` dots, and with
`N - 1` dots in all their composite is minus the identity on homology.

## Main results

* `Supplements.LatticeStep.IsStep.exists_isStepMap_rev`: the chain map that takes the circle out.
* `Supplements.LatticeStep.IsStep.homologyMap_comp_eq_neg_id`: the composite.
-/

open GlFoam GlFoam.Witness FoamCat

namespace Supplements.LatticeStep.IsStep

variable {n : ℕ} [NeZero n] {L L' : List ((ℤ × ℤ) × ℤ × ℤ)} {P : Fin n → ℤ × ℤ} {C : ℤ × ℤ}
  {Γ Γ' : PlaneWeb}

omit [NeZero n] in
/-- A web drawn by a list away from the polygon is away from it. -/
theorem away (h₀ : IsDrawnBy Γ L) (ha : ∀ s ∈ L, ∀ k, s.1 ≠ P k ∧ s.2 ≠ P k)
    (e : Fin Γ.numEdges) (k : Fin n) : Γ.tail e ≠ intPoint (P k) ∧ Γ.head e ≠ intPoint (P k) := by
  obtain ⟨σ, hσ⟩ := h₀
  rw [(hσ e).1, (hσ e).2.1, intPoint_injective.ne_iff, intPoint_injective.ne_iff]
  exact ha _ (List.get_mem L (σ e)) k

variable (h : IsStep L L' P C) (ha : ∀ s ∈ L, ∀ k, s.1 ≠ P k ∧ s.2 ≠ P k)

include h ha

/-- No circle closes up along the polygon. -/
theorem hasExits_of_away (h₀ : IsDrawnBy Γ L) (h₁ : IsDrawnBy Γ' L') :
    HasExits Γ Γ' fun j => intPoint (P j) := by
  obtain ⟨left, hc⟩ := h.exists_isCycleStep h₀ h₁
  have e := netFlow_side_of_away (away h₀ ha) 0
  exact hc.hasExits_of_bottom ⟨0, e.le⟩ ⟨0, e.ge⟩

variable {N : ℕ} {D D' : DrawnDiagram} (hD : D.numCrossings = 0) (hD' : D'.numCrossings = 0)
  (h₀ : ∀ r, IsDrawnBy (D.resolution r) L) (h₁ : ∀ s, IsDrawnBy (D'.resolution s) L')

include hD hD' h₀ h₁

/-- **The chain map that takes the circle out.** -/
theorem exists_isStepMap_rev (i : ℕ) :
    ∃ G : GradedChainMap N D' D (2 * (i : ℤ) - ((N : ℤ) - 1)), IsStepMap (P ∘ Fin.rev) C i G := by
  obtain ⟨G, hG⟩ := Crossingless.exists_chainMap_of_maps (d := 2 * (i : ℤ) - ((N : ℤ) - 1)) hD' hD
    (fun s r => StateSpace.foamMap N ℤ
      (FoamBetween.polygonStep (h.isPolygonStep (h₀ r) (h₁ s)).symm (dotPower i)))
    fun s r j x hx => by
      obtain ⟨left, hc⟩ := h.exists_isCycleStep (h₀ r) (h₁ s)
      have hdot : (dotPower i).1.IsHomogeneous i := by
        simpa [dotPower] using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 1)).pow i
      refine foamMap_polygonStep_mem_part _ hc.symm
        (hasExits_symm (h.hasExits_of_away ha (h₀ r) (h₁ s)))
        (hc.hasWeightDegree_plain (fun k => ?_) hdot).2
        (D'.hasIntegralSplitting_resolution N s).isDualWeb
        (D.hasIntegralSplitting_resolution N r).isDualWeb hx
      rw [hc.netFlow_side, netFlow_side_of_away (away (h₀ r) ha), zero_add, Nat.cast_one]
  exact ⟨G, fun s r => ⟨_, hG s r⟩⟩

/-- **A circle put in and taken out** with `N - 1` dots in all is minus the identity. -/
theorem homologyMap_comp_eq_neg_id {a b : ℕ} (hab : a + b + 1 = N) {d d' : ℤ} (hd : d + d' = 0)
    {F : GradedChainMap N D D' d} {G : GradedChainMap N D' D d'} (hF : IsStepMap P C a F)
    (hG : IsStepMap (P ∘ Fin.rev) C b G) (k : Type) [CommRing k] :
    (G.homologyMap k).comp (F.homologyMap k) = -LinearMap.id := by
  refine FoamCat.homologyMap_comp_eq_neg_id k F G hd
    (Crossingless.toFun_comp_eq_neg_id hD hD' F G fun r s => ?_)
  obtain ⟨hp, hF⟩ := hF r s
  obtain ⟨hp', hG⟩ := hG s r
  obtain ⟨left, hc⟩ := h.exists_isCycleStep (h₀ r) (h₁ s)
  have ex := h.hasExits_of_away ha (h₀ r) (h₁ s)
  have dual := (D.hasIntegralSplitting_resolution N r).isDualWeb
  have dual' := (D'.hasIntegralSplitting_resolution N s).isDualWeb
  rw [hF, hG, foamMap_polygonStep _ hc _ ex dual dual',
    foamMap_polygonStep hp' hc.symm _ (hasExits_symm ex) dual' dual]
  exact map_comp_map_of_away hc (away (h₀ r) ha) ex dual dual' hab

end Supplements.LatticeStep.IsStep
