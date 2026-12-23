/-
A class oriented through the orientations of its four frames.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.Oriented
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleAgreement
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Carries

/-!
# A class oriented through the orientations of four frames

Orientations of the four frames above the height a fifth glue to an orientation of the class once
the turn carries the first to the second with one sign and two turns carry each of these two frames
to the one two apart with one sign each.  The signs by
which the three turns carry it are products of these (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_isOrientedClass`: the oriented class.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Coordinates that hold those of sign one of a piece extend the frame. -/
theorem extendsFrame_of_push {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
    {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    {C : Set (Set M × (M → ℝ))} {o : RectangleSignFunction S d}
    (ho : IsRectangleOrientation a b c e J {q ∈ M | 1 / 5 < q.1} o)
    (hC : pushCoordinates (Set.inclusion (sep_subset M fun q => 1 / 5 < q.1)) 1
      (positiveRectangleCoordinates a b c e J {q ∈ M | 1 / 5 < q.1} o) ⊆ C) :
    ExtendsFrame a b c e J M C o :=
  ⟨ho, fun f hf w hw => ⟨_, hC ⟨f, hf, rfl⟩, ⟨w, hw, rfl⟩, Eventually.of_forall fun n => by
    simp [(inclusion_injective _).extend_apply]⟩⟩

variable [CompactSpace S] {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v x₀ y₀ z₀ v₀ x₁ y₁ z₁ v₁ x₂ y₂ z₂ v₂ x₃ y₃ z₃ v₃ : SymmetricProductSpace S d}
  {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
    (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
  {o₀ o₁ o₂ o₃ : RectangleSignFunction S d} {σ η₂ η₃ : ℤ}

/-- **The oriented class.**  With the turn of sign `σ` and two turns of signs `η₂`
and `η₃`, the turns carry with `-σ`, `-σ η₂` and `-σ η₂ η₃`. -/
theorem exists_isOrientedClass
    (hS : IsRectangleSpace a b c e J x₀ y₀ z₀ v₀ {q ∈ rectangleModuli J R | 1 / 5 < q.1})
    (ho : IsRectangleOrientation a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1} o₀)
    (hreg : HasRegularReadings a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1})
    (hS₁ : IsRectangleSpace b c e a (turnedFamily J) x₁ y₁ z₁ v₁
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1})
    (ho₁ : IsRectangleOrientation b c e a (turnedFamily J)
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} o₁)
    (hreg₁ : HasRegularReadings b c e a (turnedFamily J)
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1})
    (hS₂ : IsRectangleSpace c e a b (turnedFamily (turnedFamily J)) x₂ y₂ z₂ v₂
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1})
    (ho₂ : IsRectangleOrientation c e a b (turnedFamily (turnedFamily J))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) | 1 / 5 < q.1}
      o₂)
    (hreg₂ : HasRegularReadings c e a b (turnedFamily (turnedFamily J))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) |
        1 / 5 < q.1})
    (hS₃ : IsRectangleSpace e a b c (turnedFamily (turnedFamily (turnedFamily J))) x₃ y₃ z₃ v₃
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1})
    (ho₃ : IsRectangleOrientation e a b c (turnedFamily (turnedFamily (turnedFamily J)))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1} o₃)
    (hreg₃ : HasRegularReadings e a b c (turnedFamily (turnedFamily (turnedFamily J)))
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1})
    (hM : ∀ w : rectangleModuli J R,
      ∃ φ : OpenPartialHomeomorph (rectangleModuli J R) ℝ, w ∈ φ.source)
    (hσ : σ = 1 ∨ σ = -1) (hη₂ : η₂ = 1 ∨ η₂ = -1) (hη₃ : η₃ = 1 ∨ η₃ = -1)
    (hturn : IsTurnSign a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} o₀ o₁ σ)
    (h₀₂ : IsDoubleTurnSign a b c e J {q ∈ rectangleModuli J R | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass R)) | 1 / 5 < q.1}
      o₀ o₂ η₂)
    (h₁₃ : IsDoubleTurnSign b c e a (turnedFamily J)
      {q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1}
      {q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
        (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1} o₁ o₃ η₃) :
    ∃ C C₁ C₂ C₃, IsOrientedClass a b c e J R C C₁ C₂ C₃ (-σ) (-σ * η₂) (-σ * η₂ * η₃)
      o₀ o₁ o₂ o₃ := by
  have hM₁ : ∀ w : rectangleModuli (turnedFamily J) (turnClass R),
      ∃ φ : OpenPartialHomeomorph (rectangleModuli (turnedFamily J) (turnClass R)) ℝ,
        w ∈ φ.source := fun w => by
    obtain ⟨φ, hφ⟩ := hM ((turnHomeomorph (J := J) R).symm w)
    exact ⟨(turnHomeomorph (J := J) R).symm.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨C, C₁, C₂, C₃, hC, hc₁, hc₂, hc₃, hs₀, hs₁, hs₂, hs₃⟩ := exists_carriedCoordinates R
    (hS.isOrientingFamily_high ho hreg hM) (hS₁.isOrientingFamily_high ho₁ hreg₁ hM₁) hσ' hη₂
    (runTogether_turn hS ho hreg hS₁ ho₁ hreg₁ hM hσ hturn)
    (runTogether_doubleTurn hS ho hreg hS₂ ho₂ hreg₂ hM hη₂ h₀₂)
    (runTogether_doubleTurn hS₁ ho₁ hreg₁ hS₃ ho₃ hreg₃ hM₁ hη₃ h₁₃)
  refine ⟨C, C₁, C₂, C₃, hC, hc₁, hc₂, hc₃, hσ', ?_, ?_, extendsFrame_of_push ho hs₀,
    extendsFrame_of_push ho₁ hs₁, extendsFrame_of_push ho₂ hs₂, extendsFrame_of_push ho₃ hs₃⟩
  · rcases hσ' with h | h <;> rcases hη₂ with h' | h' <;> simp [h, h']
  · rcases hσ' with h | h <;> rcases hη₂ with h' | h' <;> rcases hη₃ with h'' | h'' <;>
      simp [h, h', h'']

end FloerTheory.RectangleSigns

end
