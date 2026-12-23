/-
The conjugate of a regular solution of a family of paths is regular.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularDiscs

/-!
# Regular members under conjugation

A solution of the equation of a family of paths that depends on the time is regular when the
linearised equation is onto.  A diffeomorphism that carries one family to another carries regular
solutions to regular solutions.  So does the reflection of the strip in its middle line, which keeps
the time, when every path is reversed and taken with the opposite sign.  Hence the conjugate of a
regular solution is regular for the conjugate paths.

## Main results

* `FurtherProofs.FloerNaturality.isRegularMember_comp_diffeomorph`: the image.
* `FurtherProofs.FloerNaturality.isRegularMember_conjPath`: the conjugate.
-/

open HeegaardFloer HeegaardFloer.Conjugation HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.TR
open FloerAnalysis.Continuation (familyLead familyZero IsRegularMember)
open Set Metric
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The image of a regular solution is regular**, under a diffeomorphism that carries the one
family to the other. -/
theorem isRegularMember_comp_diffeomorph {Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
    {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {Tα' Tβ' : Set X'}
    (h : IsRegularMember p K Tα Tβ x y u) (hK : ∀ t, Intertwines Ψ (K t) (K' t))
    (hα : ∀ z, Ψ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z, Ψ z ∈ Tβ' ↔ z ∈ Tβ) :
    IsRegularMember p K' Tα' Tβ' (Ψ x) (Ψ y) ((Ψ.toHomeomorph : C(X, X')).comp u) := by
  obtain ⟨Φ, Φi, V, W, ρ, R, hΦ, ξ, ⟨hr, hu⟩, hreg⟩ := h
  refine ⟨_, _, _, _, ρ, R, hΦ.comp_diffeomorph hα hβ, ξ, ⟨hr, fun q hq => ?_⟩, ?_⟩
  · exact (MaslovTransport.diskExtension_comp _ u _).trans (congrArg Ψ (hu q hq))
  · have ha : (familyLead (Ψ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => K') =
        familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K :=
      funext fun q => funext fun _ => chartA_comp_diffeomorph (hK q.2) Φ _
    have hb : (familyZero (Ψ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => K') =
        familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K :=
      funext fun q => funext fun _ => chartB_comp_diffeomorph (hK q.2) Φ _
    rwa [ha, hb]

/-- A reflected solution is regular for the paths `-J_{1-s}`. -/
theorem isRegularMember_reflect (h : IsRegularMember p K Tα Tβ x y u) :
    IsRegularMember p (fun t => mirrorPath (K t)) Tβ Tα x y (u.comp reflect) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, ⟨⟨r, hr, hle⟩, hξ⟩, hreg⟩ := h
  refine ⟨_, _, _, _, ρ, R, isDiscChart_mirror hc, mirrorSection d p ξ, ⟨⟨r, hr, fun q => ?_⟩,
    fun q hq => ?_⟩, isRegularZero_mirror (fun x z => ?_) (fun x z => ?_) hreg⟩
  · rw [rep_mirrorSection]
    exact hle _
  · rw [stripForm_reflect u hq, hξ _ (mirror_mem_strip_iff.2 hq), rep_mirrorSection]
    rfl
  · exact chartA_mirrorFamily Φ (K x.2) (x, z.2)
  · exact chartB_mirrorFamily Φ (K x.2) (x, z.2)

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {h : S ≃ₜ S'}

/-- **The conjugate of a regular solution is regular** for the conjugate paths. -/
theorem isRegularMember_conjPath (hh : IsAntiBiholomorphic h)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {A B : Set (SymmetricProductSpace S d)} {A' B' : Set (SymmetricProductSpace S' d)}
    (hA : ∀ z, symHomeomorph h d z ∈ A' ↔ z ∈ B) (hB : ∀ z, symHomeomorph h d z ∈ B' ↔ z ∈ A)
    {a b : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsRegularMember p K A B a b u) :
    IsRegularMember p (fun t => conjPath hh (K t)) A' B' (symHomeomorph h d a)
      (symHomeomorph h d b) (conjDisk (symHomeomorph h d : C(_, _)) u) :=
  isRegularMember_reflect (isRegularMember_comp_diffeomorph hu
    (fun t => NearlySymmetricTransport.intertwines_transport (symDiffeomorph hh d) (K t)) hB hA)

end FurtherProofs.FloerNaturality
