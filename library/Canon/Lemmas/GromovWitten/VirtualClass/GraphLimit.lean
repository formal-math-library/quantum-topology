/-
Limits of stable maps glued along a graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedLimit
import Canon.Lemmas.GromovWitten.VirtualClass.GraphMap
import Canon.Lemmas.GromovWitten.VirtualClass.SumLimit

/-!
# Limits of stable maps glued along a graph

Stable maps that are glued along a graph converge when the polar maps at its vertices do so.

## Main results

* `GromovWitten.IsGraphGlued.tendsto_toModuli`
-/

open Filter Topology GromovWitten.TorusKnotBrane GromovWitten.FixedMaps

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  StableMappingClass.Moduli.sigmaChartedSpace StableMappingClass.Moduli.riemannSurface_sigma

noncomputable section

namespace GromovWitten

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {α : Type*} {l : Filter α} {R : ℝ}
  {P₀ : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i}
  {D₀ : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P₀ v).curve.carrier}
  {P : ∀ v, α → PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i}
  {D : ∀ v c, Fin (slots Γ ![] v).length → ℂ → (P v c).curve.carrier}

/-- **Stable maps glued along a graph converge** when the polar maps at its vertices do so. -/
theorem IsGraphGlued.tendsto_toModuli (hd : 0 < d) (hR : 1 < R)
    (h : ∀ v, (P₀ v).IsLimit l R (D₀ v) (P v) (D v)) (hD₀ : ∀ v, (P₀ v).IsRoots R (D₀ v))
    (hD : ∀ᶠ c in l, ∀ v, (P v c).IsRoots R (D v c)) {f₀ : StableMap g 0 d}
    {f : α → StableMap g 0 d} (hf₀ : ∃ j, IsGraphGlued Γ f₀ P₀ R D₀ j)
    (hf : ∀ᶠ c in l, ∃ j, IsGraphGlued Γ (f c) (fun v => P v c) R (fun v => D v c) j) :
    Tendsto (fun c => (f c).toModuli) l (𝓝 f₀.toModuli) :=
  tendsto_toModuli_of_isLimit hd hR (.sum (degree_leftSlots Γ) fun v => h (.inl v))
    (.sum (degree_rightSlots Γ) fun v => h (.inr v))
    (PolarMap.isRoots_sum (degree_leftSlots Γ) fun v => hD₀ (.inl v))
    (PolarMap.isRoots_sum (degree_rightSlots Γ) fun v => hD₀ (.inr v))
    (hD.mono fun _ hc => PolarMap.isRoots_sum (degree_leftSlots Γ) fun v => hc (.inl v))
    (hD.mono fun _ hc => PolarMap.isRoots_sum (degree_rightSlots Γ) fun v => hc (.inr v))
    (hf₀.elim fun _ hj => ⟨_, _, hj⟩) (hf.mono fun _ hc => hc.elim fun _ hj => ⟨_, _, hj⟩)

end GromovWitten
