/-
The loops at the meridian of two steps.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLoopJumps

/-!
# Loops at the meridian of two steps

Where the hat differential of two families of waves vanishes for generic paths, some path of the
data also counts a lens at the meridian oddly and sees no negative multiplicity.  For two steps,
whose jumps at the meridian cancel, the loops at the meridian then exist: every number is the
jump on the curve of the upper step of a loop of index zero at the rising corner.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.multiplicity_nonneg`: discs at a path of the data.
* `KnotFloer.SurgeryFormula.IsMovePair.exists_good_path`: the path.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_loops`: the loops.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
  SymmetricProductSpace
open FloerAnalysis.Degeneration (Gen Cls Orbits)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : WindingFrame S (t + 1)}

section Pair

variable {va vb : ℝ × ℝ} {γa γb : Circle → S} (h : IsMovePair F va vb γa γb) {p₀ : S}
  (hp₀ : p₀ ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))
  (A : NearlySymmetricData (h.diagram hp₀))
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

/-- **Positivity**: at a path of the data no class with a disc has a negative multiplicity. -/
theorem IsMovePair.multiplicity_nonneg (hJ : A.IsPath J)
    (x y : Gen (waveFamily F va γa) (waveFamily F vb γb))
    (φ : Cls (waveFamily F va γa) (waveFamily F vb γb) x y)
    (hne : (Orbits (waveFamily F va γa) (waveFamily F vb γb) J φ).Nonempty) (p : S)
    (hp : p ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb)) (n : ℤ)
    (hn : IsClassMultiplicity (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) p φ n) :
    0 ≤ n := by
  obtain ⟨o, V, hV, -⟩ := hne
  exact GLUA.isClassMultiplicity_nonneg A hJ hV hp hn

end Pair

/-- **A path for a lens**: where the hat differential vanishes generically, it does so at a path of
the data that counts the lens oddly. -/
theorem IsMovePair.exists_good_path {va vb : ℝ × ℝ} {γa γb : Circle → S}
    (h : IsMovePair F va vb γa γb) {p₀ : S}
    (hp₀ : p₀ ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))
    (A : AnalyticData (h.diagram hp₀)) {G : ℝ × ℝ → S} {lo hi ρ θ₁ θ₂ : ℝ} {hh : ℝ → ℝ}
    (L : IsLensWindow (h.diagram hp₀) G lo hi ρ θ₁ θ₂ hh F.μ F.μ)
    (hwL : p₀ ∉ G '' lensSet θ₁ θ₂ hh)
    (hhat : A.HoldsForGenericPath fun J => (h.diagram hp₀).hatDifferential J = 0) :
    ∃ J, A.IsPath J ∧ (h.diagram hp₀).hatDifferential J = 0 ∧
      ∀ (x y : (h.diagram hp₀).Generator) (R : Multiset (h.diagram hp₀).Surface),
        points x.1 = G (θ₁, 0) ::ₘ R → points y.1 = G (θ₂, 0) ::ₘ R →
        Odd (⋃ (ψ : WhitneyClass (torus (range ∘ (h.diagram hp₀).lower))
            (torus (range ∘ (h.diagram hp₀).upper)) x.1 y.1)
            (_ : IsDomain (range ∘ (h.diagram hp₀).lower) (range ∘ (h.diagram hp₀).upper) ψ
              ((G '' lensSet θ₁ θ₂ hh).indicator 1)),
          unparametrizedModuli 𝓘(ℝ, Fin (h.diagram hp₀).d → ℂ) J
            (torus (range ∘ (h.diagram hp₀).lower))
            (torus (range ∘ (h.diagram hp₀).upper)) x.1 y.1 ψ).ncard := by
  obtain ⟨J, ⟨hJ, hzero⟩, hodd⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
    (A.toNearlySymmetricData.holdsForGenericPath_isPath_and hhat)
    (L.holdsForGenericPath_odd (fun _ => hwL) A)
  exact ⟨J, hJ, hzero, hodd⟩

/-- **The loops of two steps**: at the rising corner of a lens every number is the jump, on the
curve of the upper step at the meridian, of a loop of index zero off the basepoint. -/
theorem IsStepSystem.exists_loops {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
    {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ}
    {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂) {x₀ : S}
    (hp₀ : x₀ ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))
    (A : AnalyticData (D.isMovePair.diagram hp₀))
    (hadm : (D.isMovePair.diagram hp₀).IsAdmissible)
    (hX : IsPreconnected (circleSet (waveFamily F 0 γ))ᶜ)
    (hp₀t : x₀ ∈ tunnelOutside F (waveFamily F v' γ') (waveFamily F v γ))
    {G : ℝ × ℝ → S} {lo hi ρ s₁ s₂ : ℝ} {hh : ℝ → ℝ}
    (W : IsLensWindow (D.isMovePair.diagram hp₀) G lo hi ρ s₁ s₂ hh F.μ F.μ)
    (hwL : x₀ ∉ G '' lensSet s₁ s₂ hh)
    (hhat : A.HoldsForGenericPath fun J => (D.isMovePair.diagram hp₀).hatDifferential J = 0)
    {x : Gen (waveFamily F v' γ') (waveFamily F v γ)}
    (hx : x.1 = moveTuple F v' v (G (s₁, 0))) (n : ℤ) :
    ∃ (c : Cls (waveFamily F v' γ') (waveFamily F v γ) x x) (g : S → ℤ),
      IsDomain (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) c g ∧
      IsMaslovIndex (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) c 0 ∧ g x₀ = 0 ∧
      ∀ θ, (∀ j, waveFamily F v' γ' F.μ (Circle.exp θ) ∉ range (waveFamily F v γ j)) →
        HasJump g (waveFamily F v' γ' F.μ) θ n := by
  obtain ⟨J, hJ, hzero, hodd⟩ := D.isMovePair.exists_good_path hp₀ A W hwL hhat
  obtain ⟨T₀, -, -, hloops⟩ := D.isMovePair.exists_meridian_loops hp₀ W hwL hadm hX hp₀t
    (fun _ _ _ _ _ hg _ ha hb => D.jumps_add_eq_zero hg ha hb)
    (D.isMovePair.multiplicity_nonneg hp₀ A.toNearlySymmetricData hJ) hzero hodd hx (U := univ)
    univ_mem
  obtain ⟨c, g, hg, hμ, hg0, hja, -, -⟩ := hloops (-n)
  exact ⟨c, g, hg, hμ, hg0, fun θ hθ => by simpa using hja θ hθ⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
