/-
The shift of a triangle at the top of a frame between integral homology spheres is an integer.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Degrees.Proofs.IntegralSpan
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Degrees.RankOneShift
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.NullDomains
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.MiddleClass
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.TripleRankOne
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex

/-!
# The integral shift of a frame

When the intersection matrices of the lower circles of a frame with the meridian system and with
the middle family are unimodular, the last middle circle completes to the boundary of a periodic
domain and the intersection number of two domains is the product of the two determinants and of
their coefficients at that circle.  The domains without it have Chern value zero at the first top,
so every class of triangles there has an integral shift.

## Main results

* `FloerTheory.InvolutiveCobordism.exists_int_frameShift`: the shift is an integer.
-/

open scoped Manifold ContDiff Matrix
open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerTheory.AbsoluteGrading
  FloerTheory.NegativeDefinite

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The shift of a class of triangles at the first top of a frame with unimodular pairs is an
integer.** -/
theorem exists_int_frameShift (hs : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
    (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) (ht : 0 < t)
    (hab : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.meridianSystem j)).det)
    (hac : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.middleSystem hε hε' j)).det)
    {x v : SymmetricProductSpace S (t + 1)}
    (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.lower))
      (HeegaardFloer.torus (range ∘ F.meridianSystem))
      (HeegaardFloer.torus (range ∘ F.middleSystem hε hε')) x (F.topFirst ε) v) :
    ∃ k : ℤ, HasTriangleShift F.base 1 ψ k := by
  classical
  have hT := isPointedTriple_frame hs hS hc
  obtain ⟨-, ha, hb, hc', tab, tac, -, -⟩ := id hT
  have hbc : ∀ i j, (i ≠ Fin.last t ∨ j ≠ Fin.last t) →
      algebraicIntersection (F.meridianSystem i) (F.middleSystem hε hε' j) = 0 :=
    fun i j => algebraicIntersection_meridian_middle_eq_zero F hε hs.lt_half hs.le_radius
  have hlike : ∀ i j, j ≠ Fin.last t → algebraicIntersection (F.lower i)
      (F.middleSystem hε hε' j) = algebraicIntersection (F.lower i) (F.meridianSystem j) := by
    intro i j hj
    induction j using Fin.lastCases with
    | last => exact absurd rfl hj
    | cast k =>
      exact algebraicIntersection_middle_castSucc F hε hs.lt_half hs.le_radius ha.1 tab tac i k
  have hlast : algebraicIntersection (F.meridianSystem (Fin.last t))
      (F.middleSystem hε hε' (Fin.last t)) = -1 :=
    algebraicIntersection_last F hε hs.lt_half hs.le_radius
  set A : ℤ := (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.meridianSystem j)).det
  set B : ℤ := (Matrix.of fun i j =>
    algebraicIntersection (F.lower i) (F.middleSystem hε hε' j)).det
  have hA : A * A = 1 := by rcases Int.isUnit_iff.1 hab with h | h <;> simp [h]
  have hAB : A * B = 1 ∨ A * B = -1 := Int.isUnit_iff.1 (hab.mul hac)
  have hform : ∀ R R' ja jb jc ja' jb' jc',
      HasPeriodicBoundary F.lower F.meridianSystem (F.middleSystem hε hε') F.base R ja jb jc →
      HasPeriodicBoundary F.lower F.meridianSystem (F.middleSystem hε hε') F.base R' ja' jb' jc' →
      ∑ i, ∑ j, jb i * jc' j *
          algebraicIntersection (F.meridianSystem i) (F.middleSystem hε hε' j) =
        A * B * jc (Fin.last t) * jc' (Fin.last t) := by
    intro R R' ja jb jc ja' jb' jc' hR hR'
    have h : _ * A = -(_ * B) * _ * _ :=
      pairing_mul_det hT hlike hbc ⟨_, _, _, _, _, _, hR, hR', rfl⟩ hR hR'
    rw [hlast] at h
    linear_combination A * h - (∑ i, ∑ j, jb i * jc' j *
      algebraicIntersection (F.meridianSystem i) (F.middleSystem hε hε' j)) * hA
  -- the last middle circle completes to the boundary of a domain
  obtain ⟨ja, jb, hj⟩ := exists_circleSum_add_eq hS ha hb tab hab
    (-circleSum (F.middleSystem hε hε') hc'.isCurveFamily.continuous (Pi.single (Fin.last t) 1))
  obtain ⟨P, -, hP, -⟩ := exists_periodicBoundary_translate hT t.succ_pos ψ
    (ja := ja) (jb := jb) (jc := Pi.single (Fin.last t) 1) (by rw [hj, neg_add_cancel])
  have hP₁ : Pi.single (M := fun _ => ℤ) (Fin.last t) 1 (Fin.last t) = 1 := Pi.single_eq_same _ _
  refine exists_int_triangleShift (isTwoHandleTriple_frame hs hS hc) hAB
    (hT.hasQuadraticIndex (Nat.succ_le_succ ht)) hP hP₁ hform fun R ra rb rc hR h0 => ?_
  refine hasTriangleChernPairing_frame_null hs hε16 hεr hS hc hab.ne_zero
    (P := P) ⟨_, _, _, _, _, _, hP, hP, rfl⟩ ?_ ψ hR h0
  rw [hform _ _ _ _ _ _ _ _ hP hP, hP₁, mul_one, mul_one]
  exact (hab.mul hac).ne_zero

end FloerTheory.InvolutiveCobordism

end
