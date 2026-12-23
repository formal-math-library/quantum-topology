/-
The sign of conditions that do not change when a disc is translated.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Orientation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Velocity

/-!
# The sign of a disc up to translation

A disc is cut out up to translation by one condition less than its index, and these conditions do
not change along its translates.  With any further condition that grows when the disc is translated
they have one sign.  For a rigid disc without conditions it is the sign of its orbit.

## Main definition and results

* `SeidelSmith.HasFreeSign`: the sign.
* `SeidelSmith.HasFreeSign.hasFieldSign`: it does not depend on the further condition.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}

/-- The conditions of `h` at the disc `v`, which do not change when the disc is translated, have the
sign `ε`: together with one more condition that grows under translations they have this sign. -/
def HasFreeSign (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (x : X) y) (v : C(closedBall (0 : ℂ) 1, X)) (h : MeanCondition d X k)
    (ε : ℤ) : Prop :=
  h.IsDefinedAt (stripForm v) ∧ HasDerivAt (fun t => h.value (stripForm (translate t v))) 0 0 ∧
    ∃ g : MeanCondition d X 1, g.IsDefinedAt (stripForm v) ∧
      (∃ c > 0, HasDerivAt (fun t => g.value (stripForm (translate t v)) 0) c 0) ∧
      HasFieldSign o J φ v (fun w => Fin.append (h.slope (stripForm v) w)
        (g.slope (stripForm v) w)) ε

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {o : CoherentOrientation 𝒥 Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
  {v : C(closedBall (0 : ℂ) 1, X)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
  (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
include hp hp' hα hβ hT hJ hF hv

/-- **The sign does not depend on the condition that grows** under translations. -/
theorem HasFreeSign.hasFieldSign {h : MeanCondition d X k} {ε : ℤ} (hε : ε ≠ 0)
    (hs : HasFreeSign o J φ v h ε) {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm v))
    {c : ℝ} (hc : 0 < c) (hgc : HasDerivAt (fun t => g.value (stripForm (translate t v)) 0) c 0) :
    HasFieldSign o J φ v (fun w => Fin.append (h.slope (stripForm v) w)
      (g.slope (stripForm v) w)) ε := by
  obtain ⟨hh, hh0, g', hg', ⟨c', hc', hgc'⟩, hs⟩ := hs
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ, η, hξ, hη, hve⟩ := MeanCondition.exists_velocity hp hp' hT hJ
    ((mem_moduliSpace_iff hJ.1 x.2 y.2).1 hv).1
  obtain ⟨Lh, -, hLh⟩ := h.exists_slopeForm hp hp' hD hξ hh
  obtain ⟨Lg, -, hLg⟩ := g.exists_slopeForm hp hp' hD hξ hg
  obtain ⟨Lg', -, hLg'⟩ := g'.exists_slopeForm hp hp' hD hξ hg'
  obtain ⟨b, hb, hbη⟩ := HasFieldSign.exists_last hp hp' hα hβ hT hJ hF hv hD hξ hε hs
    (Λ' := h.slope (stripForm v)) (g' := g.slope (stripForm v)) (L := Lh.toLinearMap)
    (l := Lg'.toLinearMap) (l' := Lg.toLinearMap) hLh (fun w _ => hLh w) hLg' hLg
  have h1 : Lh η = 0 := (hLh η).trans ((hve hh).unique hh0)
  have h2 : Lg η 0 = c := (congrFun (hLg η) 0).trans ((hasDerivAt_pi.1 (hve hg) 0).unique hgc)
  have h3 : Lg' η 0 = c' := (congrFun (hLg' η) 0).trans ((hasDerivAt_pi.1 (hve hg') 0).unique hgc')
  have h4 : c = c' * b := by
    rw [← h2, ← h3]
    exact hbη η hη h1
  have hb0 : 0 < b := pos_of_mul_pos_right (h4 ▸ hc) hc'.le
  rwa [sign_pos hb0, SignType.coe_one, one_mul] at hb

end SeidelSmith
