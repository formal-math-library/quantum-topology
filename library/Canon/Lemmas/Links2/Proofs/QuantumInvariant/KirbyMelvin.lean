/-
The invariant of a 3-manifold in the normalisation of Kirby and Melvin: that of the proofs is the
official one.
-/
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Bridge.Proofs.WRT.KirbyMelvinValue
import Canon.Lemmas.Checks.KirbyMelvinFormula
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance

/-!
# The normalisation of Kirby and Melvin

Both sides compute `τ_r` of a closed oriented 3-manifold from a framed link that presents it.  The
proofs multiply the sum over the colours by `b ^ n * c ^ σ`, the official definition divides it by
the sums of the unknots with framing `±1`; these sums are `1 / (b * c ^ (±1))`, so both give one
number on every diagram.

## Main results

* `Published2.Links.KirbyMelvin.diagramValue_eq`: the numbers of a diagram agree.
* `Published2.Links.KirbyMelvin.isKirbyMelvinInvariant_iff`: so do the values of a manifold.
-/

noncomputable section

open Canon Canon.LinkDiagram Diagram WRT
open Metric (sphere)
open scoped Manifold ContDiff

namespace Published2.Links.KirbyMelvin

variable {r n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The official number of a diagram of a framed link of the sphere is the one that the proofs take
from any diagram of the same link with period one. -/
theorem diagramValue_eq (hr : 2 ≤ r) {P : PD} {o : P.Orientation} {f : P.Component → ℤ}
    (hP : P.IsFramedDiagramOfSphere o f L) {F : SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents}
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere)
    (hf : ∀ i, F.framingNumber (e i) = L.framing i) {D : LinkDiagram} (hD : D.RepresentsFramed F) :
    IsKirbyMelvinValue.diagramValue r P o f = D.kirbyMelvinValue r := by
  obtain ⟨G, e', D', hG, hfG, hD', hs, hp, hq⟩ := exists_colouredSum_and_inertia_eq hP
  have hiso := isIsotopicUnoriented_of_isotopicB_toSphere hG hL hfG hf
  obtain ⟨hp', hq'⟩ := hD'.indices_eq hD hiso
  obtain ⟨-, -, -, -, k, -⟩ := hP
  have hcard : Fintype.card P.Component = D.numComponents := by
    rw [hD.represents.numComponents_eq, Fintype.card_congr k, ← Fintype.card_congr e.symm,
      Fintype.card_fin]
  let a : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * r))) (Complex.exp_ne_zero _)
  have ha : wittenRoot r = -a := Units.ext rfl
  obtain ⟨H, hH, -⟩ := id hD'
  rw [Checks.KirbyMelvinFormula.diagramValue_eq hr, kirbyMelvinValue, hcard, hs, ha,
    ← hH.bracketEval_kirbyJones, hD'.kirbyJones_eq hD hiso r, Matrix.signature, hp, hq, hp', hq']

/-- **The values `Canon.ClosedOrientedManifold.IsKirbyMelvinInvariant` of the proofs are the
official ones**, `WRT.IsKirbyMelvinValue`, for every closed oriented 3-manifold and every level
`r ≥ 3`. For `r ≤ 2` there is no official value. -/
theorem isKirbyMelvinInvariant_iff {M : ClosedOrientedManifold 3} (hr : 3 ≤ r) {t : ℂ} :
    M.IsKirbyMelvinInvariant r t ↔
      IsKirbyMelvinValue r M.carrier (Manifold.Orientation.ofOther M.orientation) t := by
  constructor
  · rintro ⟨F, hF, -, D, hD, rfl⟩
    have := hF.connectedSpace
    have hS : Kirby.IsSurgery (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere M.carrier
        (Manifold.Orientation.ofOther M.orientation) :=
      hF.isSurgery ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, Manifold.Orientation.Preserves.id _⟩ rfl
        fun _ => rfl
    obtain ⟨P, o, f, hP⟩ :=
      exists_isFramedDiagramOfSphere (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere
    exact ⟨hr, P, o, f, ⟨_, _, hP, hS⟩, (diagramValue_eq (Nat.le_of_succ_le hr) hP
      (Knot.Link.IsotopicB.refl _) (fun _ => rfl) hD).symm⟩
  · intro h
    exact IsKirbyMelvinValue.isKirbyMelvinInvariant
      (M := BordismB.ClosedOrientedManifold.ofOther M)
      (Checks.KirbyMelvinFormula.mul_colouredStabilizer_one (Nat.le_of_succ_le hr))
      (Checks.KirbyMelvinFormula.mul_colouredStabilizer_neg_one (Nat.le_of_succ_le hr)) h

end Published2.Links.KirbyMelvin

end
