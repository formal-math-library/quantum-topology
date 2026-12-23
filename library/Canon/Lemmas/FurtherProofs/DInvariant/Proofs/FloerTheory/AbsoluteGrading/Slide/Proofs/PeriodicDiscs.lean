import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DiscTranslate
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.LoopIndex
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Periodic discs of a model of a handleslide

The cores and the slid family of a base of a slide bound, at each of their generators, periodic
discs of index zero with all jumps that vanish at the basepoints, whatever the third system is:
a first family in general position and small translates make a quadruple in which they are known.
So a triangle of a slide model from a generator with torsion ends at one with torsion, and the
square of its first Chern class and its signature are zero.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_periodicDiscs_of_slideBase`: the
  discs.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isTorsionAt_slidePair`: torsion at the
  second corner.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isPointedTriple_of_isDiagramFamily`: triples
  of diagram families.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isTorsionAt_of_slide`: torsion at the third
  corner.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasTriangleChernSquare_zero_of_slide`: the
  Chern class and signature. -/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- With one basepoint the periodic discs at a generator with torsion have index twice their
multiplicity there. -/
theorem eq_two_mul_of_isTorsionAt {E : PointedDiagram} (hk : E.k = 1) (j : Fin E.k)
    {x : E.Generator} (ht : IsTorsionAt E x)
    (γ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 x.1) (ν l : ℤ)
    (hν : IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) γ ν)
    (hl : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) (E.w j)
      γ l) : ν = 2 * l := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have h := ht (maslovDifference ν fun _ : Fin E.k => l)
    ⟨γ, ν, fun _ => l, hν, fun i => Subsingleton.elim j i ▸ hl, rfl⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ j] at h
  linarith

variable {D : PointedDiagram} {K : Set D.Surface} (B : HS.SlideBase D K)

/-- **The periodic discs of a slide**: at every generator of the cores and the slid family discs
of index zero, zero at the basepoints, with any jumps along either of the two families. -/
theorem exists_periodicDiscs_of_slideBase (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily)
    {θ : SymmetricProductSpace D.Surface D.d}
    (hθ : θ ∈ torus (range ∘ B.coreCurve) ∩ torus (range ∘ B.slidFamily)) (n : Fin D.d → ℤ) :
    (∃ (φT : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily)) θ θ)
      (fT : D.Surface → ℤ), IsDomain (range ∘ B.coreCurve) (range ∘ B.slidFamily) φT fT ∧
        IsMaslovIndex (range ∘ B.coreCurve) (range ∘ B.slidFamily) φT 0 ∧
        (∀ i, fT (D.w i) = 0) ∧
        ∀ k t, (∀ j, B.coreCurve k (Circle.exp t) ∉ range (B.slidFamily j)) →
          HasJump fT (B.coreCurve k) t (n k)) ∧
    ∃ (φT : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily)) θ θ)
      (fT : D.Surface → ℤ), IsDomain (range ∘ B.coreCurve) (range ∘ B.slidFamily) φT fT ∧
        IsMaslovIndex (range ∘ B.coreCurve) (range ∘ B.slidFamily) φT 0 ∧
        (∀ i, fT (D.w i) = 0) ∧
        ∀ k t, (∀ j, B.slidFamily k (Circle.exp t) ∉ range (B.coreCurve j)) →
          HasJump fT (B.slidFamily k) t (n k) := by
  -- the same base off the basepoints alone
  let B₀ : HS.SlideBase D (range D.w) :=
    { B with
      disjoint_avoid := B.disjoint_avoid.mono_right hw
      isBandFamily_shell := ⟨B.isBandFamily_shell.isBand, B.isBandFamily_shell.eq_of_apply_eq,
        fun i p hp h => B.isBandFamily_shell.notMem i p hp (hw h)⟩ }
  have hlow : Disjoint (range D.w) (circleSet D.lower) := disjoint_left.2 fun _ ⟨i, e⟩ h =>
    D.w_notMem i (Or.inl (e ▸ h))
  obtain ⟨a, Q, -, -, -, -, -, -, -, -, -, -, -, hev⟩ :=
    B₀.exists_firstFamily (finite_range _) subset_rfl hcore hslid hlow finite_empty
  obtain ⟨η, ⟨-, hc, hx, h3, -⟩, hjumps⟩ :=
    (hev.and (B₀.eventually_hasPrescribedJumps subset_rfl a)).exists
  exact ⟨(hjumps hc hx h3 ⟨θ, hθ⟩).1 n, (hjumps hc hx h3 ⟨θ, hθ⟩).2 n⟩

/-- The discs with jumps along the slid family, read at one basepoint. -/
theorem exists_periodicDisc_of_slideBase (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily) (m : Fin D.k)
    {θ : SymmetricProductSpace D.Surface D.d}
    (hθ : θ ∈ torus (range ∘ B.coreCurve) ∩ torus (range ∘ B.slidFamily)) (n : Fin D.d → ℤ) :
    ∃ (φT : WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ B.slidFamily)) θ θ)
      (fT : D.Surface → ℤ), IsDomain (range ∘ B.coreCurve) (range ∘ B.slidFamily) φT fT ∧
        IsMaslovIndex (range ∘ B.coreCurve) (range ∘ B.slidFamily) φT 0 ∧ fT (D.w m) = 0 ∧
        ∀ k t, (∀ j, B.slidFamily k (Circle.exp t) ∉ range (B.coreCurve j)) →
          HasJump fT (B.slidFamily k) t (n k) := by
  obtain ⟨φ, f, hf, hμ, hz, hjump⟩ := (exists_periodicDiscs_of_slideBase B hw hcore hslid hθ n).2
  exact ⟨φ, f, hf, hμ, hz m, hjump⟩

/-- **Every generator of a slide pair has torsion.** -/
theorem isTorsionAt_slidePair (hk : D.k = 1) (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily)
    (hbc : CurveFamily.Crosses B.coreCurve B.slidFamily)
    (θ : (withCircles hcore hslid hbc).Generator) :
    IsTorsionAt (withCircles hcore hslid hbc) θ := by
  let j : Fin D.k := ⟨0, by omega⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rintro k ⟨φ, ν, nw, hν, hn, rfl⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ j,
    PointedDiagram.maslovIndex_loop_of_jumps (D := withCircles hcore hslid hbc)
      (fun n => (exists_periodicDiscs_of_slideBase B hw hcore hslid θ.2 n).1) j hν (hn j)]
  ring

omit B in
/-- With one basepoint three diagram families in general position are a pointed triple. -/
theorem isPointedTriple_of_isDiagramFamily (hk : D.k = 1) (m : Fin D.k)
    {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b)
    (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b) (hac : CurveFamily.Crosses a c)
    (hbc : CurveFamily.Crosses b c) (h3 : ∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) :
    IsPointedTriple a b c (D.w m) := by
  have hsign : ∀ {g g' : Fin D.d → Circle → D.Surface}, CurveFamily.Crosses g g' →
      IsTransversePair g g' := fun h i j s t hst =>
    SmallTranslate.crossingSign_ne_zero (h i j s t hst)
  refine ⟨?_, isAttachingFamily_of_isDiagramFamily hk ha m,
    isAttachingFamily_of_isDiagramFamily hk hb m, isAttachingFamily_of_isDiagramFamily hk hc m,
    hsign hab, hsign hac, hsign hbc, ?_⟩
  · have := D.d_add_one
    rw [show D.d = D.genus by omega]
    exact D.isOfType
  · refine eq_empty_of_forall_notMem fun p ⟨⟨hpa, hpb⟩, hpc⟩ => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpa
    obtain ⟨j, hj⟩ := mem_iUnion.1 hpb
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpc
    exact (h3 i j k).subset ⟨⟨hi, hj⟩, hk⟩

variable (hk : D.k = 1) (hw : range D.w ⊆ K) {a : Fin D.d → Circle → D.Surface}
  (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
  (hslid : IsDiagramFamily D B.slidFamily) (hab : CurveFamily.Crosses a B.coreCurve)
  (hac : CurveFamily.Crosses a B.slidFamily) (hbc : CurveFamily.Crosses B.coreCurve B.slidFamily)
  (h3 : ∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (B.slidFamily k) = ∅)
  {top : Fin D.d → D.Surface} (htop : B.IsTopCorners top)

include hk hw ha hcore hslid hbc h3 htop

/-- **Torsion passes through a slide**: a class of triangles at the top corners of a slide model
from a generator with torsion ends at one with torsion. -/
theorem isTorsionAt_of_slide (x : (withCircles ha hcore hab).Generator)
    (y : (withCircles ha hslid hac).Generator)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ B.slidFamily)) x.1 (SymmetricProductSpace.mk top) y.1)
    (ht : IsTorsionAt (withCircles ha hcore hab) x) :
    IsTorsionAt (withCircles ha hslid hac) y := by
  let j : Fin D.k := ⟨0, by omega⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hθ : SymmetricProductSpace.mk top ∈
      torus (range ∘ B.coreCurve) ∩ torus (range ∘ B.slidFamily) :=
    ⟨⟨_, fun l => (htop l).1.1, rfl⟩, ⟨_, fun l => (htop l).1.2, rfl⟩⟩
  rintro k ⟨φ, ν, nw, hν, hn, rfl⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ j,
    eq_two_mul_of_periodicDiscs (isPointedTriple_of_isDiagramFamily hk j ha hcore hslid hab hac hbc
      h3) (exists_periodicDisc_of_slideBase B hw hcore hslid j hθ) x.2 hθ y.2
      (eq_two_mul_of_isTorsionAt (E := withCircles ha hcore hab) hk j ht) ψ hν (hn j)]
  ring

/-- **The number of a slide**: the square of the first Chern class and the signature are zero. -/
theorem hasTriangleChernSquare_zero_of_slide (m : Fin D.k)
    (x : (withCircles ha hcore hab).Generator) {y : SymmetricProductSpace D.Surface D.d}
    (hac : CurveFamily.Crosses a B.slidFamily)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ B.slidFamily)) x.1 (SymmetricProductSpace.mk top) y)
    (ht : IsTorsionAt (withCircles ha hcore hab) x) :
    HasTriangleChernSquare (D.w m) ψ 0 ∧
      IsTripleSignature a B.coreCurve B.slidFamily (D.w m) 0 := by
  have hθ : SymmetricProductSpace.mk top ∈
      torus (range ∘ B.coreCurve) ∩ torus (range ∘ B.slidFamily) :=
    ⟨⟨_, fun l => (htop l).1.1, rfl⟩, ⟨_, fun l => (htop l).1.2, rfl⟩⟩
  have hT := isPointedTriple_of_isDiagramFamily hk m ha hcore hslid hab hac hbc h3
  have hdisc := exists_periodicDisc_of_slideBase B hw hcore hslid m hθ
  exact ⟨hasTriangleChernSquare_zero_of_periodicDiscs hT hdisc x.2
    (eq_two_mul_of_isTorsionAt (E := withCircles ha hcore hab) hk m ht) ψ,
    isTripleSignature_zero_of_periodicDiscs hT hdisc⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
