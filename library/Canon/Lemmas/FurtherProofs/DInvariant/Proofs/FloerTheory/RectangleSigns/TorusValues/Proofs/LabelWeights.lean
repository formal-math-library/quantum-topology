import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.MeridianJump
import Canon.Lemmas.FloerTheory.SignedRectangles.JumpWeight
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.TopTriangle

/-!
# The weights of classes at the meridian

Weight a class by a power of a unit, the exponent being the difference of its multiplicities at
the two points beside the meridian.  On a triangle of the three upper families the exponent is
its first label and the second label vanishes.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.jumpWeight_eq_meridianJump`: the weight of a
  domain.
* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.jumpWeight_upperTriangle`: it is the first
  label.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open FloerAnalysis.Degeneration (Gen)

open FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerTheory.SignedRectangles (jumpWeight jumpWeight_eq)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open _root_.FloerTheory.RectangleSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {ε : ℝ} {R : Type*} [CommRing R] (u : Rˣ)

/-- **The weight of a domain.**  Multiplicities that read a function at the two points beside the
meridian give the power of its jump there. -/
theorem jumpWeight_eq_meridianJump {M : S → ℤ → Prop} {g : S → ℤ}
    (hM : ∀ b n, M (FloerTheory.RectangleSigns.meridianPoint F ε b) n ↔ n = g
        (FloerTheory.RectangleSigns.meridianPoint F ε b)) :
    jumpWeight u (M (FloerTheory.RectangleSigns.meridianPoint F ε true)) (M
        (FloerTheory.RectangleSigns.meridianPoint F ε false)) =
      ↑(u ^ meridianJump F ε g) :=
  jumpWeight_eq u ⟨_, (hM true _).2 rfl, fun n hn => (hM true n).1 hn⟩
    ⟨_, (hM false _).2 rfl, fun n hn => (hM false n).1 hn⟩ ((hM true _).2 rfl) ((hM false _).2 rfl)

variable [RiemannSurface S] [Nonempty S] {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **On a triangle of the upper families the weight reads the first label**, and the second
label vanishes. -/
theorem jumpWeight_upperTriangle [CompactSpace S] {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {T : ℝ}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L)
    {x : Gen F.meridianSystem (F.middleSystem hε hε')}
    {y : Gen (F.middleSystem hε hε') (F.longitudeSystem ε)}
    {z : Gen F.meridianSystem (F.longitudeSystem ε)}
    (s : Triangle F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) L x y z) :
    let lab := ∑ i, triangleExponent F.meridianSystem (F.middleSystem hε hε')
      (F.longitudeSystem ε) (F.auxPoints ε) s.1.1 i • auxSteps t i
    jumpWeight u (fun n => IsTriangleMultiplicity (FloerTheory.RectangleSigns.meridianPoint F ε true)
        s.1.1 n)
        (fun n => IsTriangleMultiplicity (FloerTheory.RectangleSigns.meridianPoint F ε false) s.1.1
            n) = ↑(u ^ lab.1) ∧
      lab.2 = 0 := by
  intro lab
  have hε2 : ε < 1 / 2 := by linarith
  obtain ⟨g, hg, -, hmult, hsum⟩ := triangle_domain_and_label Δ hfam s
  have hoff : ∀ b, FloerTheory.RectangleSigns.meridianPoint F ε b ∉ F.upperSet hε hε' := fun b => by
    obtain ⟨-, h⟩ := meridianPoint_notMem F hε hε' hε2 hr b
    exact notMem_upperSet_iff.2 ⟨h 1, h 2, h 3⟩
  refine ⟨?_, ?_⟩
  · rw [jumpWeight_eq_meridianJump u (M := fun p n => IsTriangleMultiplicity p s.1.1 n)
      (g := g) fun b n => hmult _ (hoff b) n, meridianJump_of_triangle_upper F hε hε' hε2 hr hg,
      ← hsum]
  · simp only [lab]
    rw [hsum]
    exact F.label_of_triangle_upper hε hε' hε2 hr hg

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end
