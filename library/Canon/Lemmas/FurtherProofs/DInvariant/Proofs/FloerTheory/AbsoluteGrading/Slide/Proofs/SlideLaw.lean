import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Slide.Proofs.PeriodicDiscs

/-!
# The law of slides

In a model of a handleslide the third corner of a class of triangles through the top corners has
torsion when the first has, the top corners have torsion, and the square of the first Chern class
and the signature are zero.  So a degree with the law of triangles, whose value at the top corners
of a slide pair is half the number of circles, changes by minus the shifted index along the class.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.sub_eq_of_slide`: the law of slides.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- **The law of slides.** -/
theorem sub_eq_of_slide {δ : PointedDegree}
    (htriangle : ∀ (D : PointedDiagram) {a b c : Fin D.d → Circle → D.Surface}
      (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)
      (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
      (hac : CurveFamily.Crosses a c) (m : Fin D.k) (x : (withCircles ha hb hab).Generator)
      (θ : (withCircles hb hc hbc).Generator) (y : (withCircles ha hc hac).Generator)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1)
      (F : ℤ) (q : ℚ) (σ : ℤ), D.k = 1 → IsPointedTriple a b c (D.w m) →
      IsTorsionAt (withCircles ha hb hab) x → IsTorsionAt (withCircles hb hc hbc) θ →
      IsTorsionAt (withCircles ha hc hac) y → HasShiftedIndex (D.w m) ψ F →
      HasTriangleChernSquare (D.w m) ψ q → IsTripleSignature a b c (D.w m) σ →
      δ (withCircles ha hc hac) y - δ (withCircles ha hb hab) x =
        δ (withCircles hb hc hbc) θ - (D.d : ℚ) / 2 - F + (q - 3 * σ) / 4)
    (hvalue : ∀ (D : PointedDiagram) {K : Set D.Surface} (B : HS.SlideBase D K)
      (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily)
      (hbc : CurveFamily.Crosses B.coreCurve B.slidFamily) (top : Fin D.d → D.Surface)
      (θ : (withCircles hcore hslid hbc).Generator), D.k = 1 → range D.w ⊆ K →
      B.IsTopCorners top → θ.1 = SymmetricProductSpace.mk top →
      δ (withCircles hcore hslid hbc) θ = (D.d : ℚ) / 2)
    (D : PointedDiagram) {a₀ c₀ : Fin D.d → Circle → D.Surface}
    (ha₀ : IsDiagramFamily D a₀) (hc₀ : IsDiagramFamily D c₀) (hx₀ : CurveFamily.Crosses a₀ c₀)
    {K : Set D.Surface} (B : HS.SlideBase (withCircles ha₀ hc₀ hx₀) K) (η : ℝ)
    (a : Fin D.d → Circle → D.Surface) (top : Fin D.d → D.Surface)
    (hG : ∀ i, IsDiagramFamily D (B.families a η i))
    (hX : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
    (hk : D.k = 1) (hw : range D.w ⊆ K) (htop : B.IsTopCorners top)
    (h3 : ∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (B.slidFamily k) = ∅)
    (x : (withCircles (hG 0) (hG 1) (hX 0 1 (by decide))).Generator)
    (y : (withCircles (hG 0) (hG 2) (hX 0 2 (by decide))).Generator) (μ n : ℤ)
    (ht : IsTorsionAt (withCircles (hG 0) (hG 1) (hX 0 1 (by decide))) x)
    (htri : HasTriangle D a B.coreCurve B.slidFamily x.1 (SymmetricProductSpace.mk top) y.1 μ n) :
    δ (withCircles (hG 0) (hG 2) (hX 0 2 (by decide))) y -
      δ (withCircles (hG 0) (hG 1) (hX 0 1 (by decide))) x = -((μ - 2 * n : ℤ) : ℚ) := by
  obtain ⟨ψ, hμ, hn⟩ := htri
  -- the families are those of the diagram of the base
  set E := withCircles ha₀ hc₀ hx₀
  let m : Fin E.k := ⟨0, by show 0 < D.k; omega⟩
  have hG' : ∀ i, IsDiagramFamily E (B.families a η i) := fun i =>
    ⟨(hG i).isSmoothEmbedding, (hG i).disjoint, (hG i).w_notMem, (hG i).component⟩
  have hbc : CurveFamily.Crosses B.coreCurve B.slidFamily := hX 1 2 (by decide)
  let θ : (withCircles (hG' 1) (hG' 2) hbc).Generator :=
    ⟨SymmetricProductSpace.mk top, ⟨_, fun l => (htop l).1.1, rfl⟩, ⟨_, fun l => (htop l).1.2, rfl⟩⟩
  obtain ⟨hq, hσ⟩ := hasTriangleChernSquare_zero_of_slide B hk hw (hG' 0) (hG' 1) (hG' 2)
    (hX 0 1 (by decide)) hbc h3 htop m x (hX 0 2 (by decide)) ψ ht
  have key := htriangle E (hG' 0) (hG' 1) (hG' 2) (hX 0 1 (by decide)) hbc (hX 0 2 (by decide)) m x
    θ y ψ (μ - 2 * n) 0 0 hk
    (isPointedTriple_of_isDiagramFamily (D := E) hk m (hG' 0) (hG' 1) (hG' 2) (hX 0 1 (by decide))
      (hX 0 2 (by decide)) hbc h3) ht (isTorsionAt_slidePair B hk hw (hG' 1) (hG' 2) hbc θ)
    (isTorsionAt_of_slide B hk hw (hG' 0) (hG' 1) (hG' 2) (hX 0 1 (by decide))
      (hX 0 2 (by decide)) hbc h3 htop x y ψ ht) ⟨μ, n, hμ, hn m, rfl⟩ hq hσ
  have hv := hvalue E B (hG' 1) (hG' 2) hbc top θ hk hw htop rfl
  refine key.trans ((congrArg (fun v : ℚ => v - (E.d : ℚ) / 2 - ((μ - 2 * n : ℤ) : ℚ) +
    ((0 : ℚ) - 3 * ((0 : ℤ) : ℚ)) / 4) hv).trans ?_)
  push_cast
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
