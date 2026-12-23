/-
Lemmas only: triangles with two torsion corners differ by loops.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedTriangles

/-!
# Triangles with two torsion corners

Let both corners of the triangles on the middle family be torsion generators.  Then two classes with
the same corners and the same index differ by a loop at the last corner and periodic domains as soon
as periodic domains of the middle family and one of the others jump across the circles of the middle
family as often as one likes.

## Main results

* `FurtherProofs.FloerNaturality.exists_periodicDomain`: periodic domains with given jumps.
* `FurtherProofs.FloerNaturality.exists_periodicLoop`: periodic domains are domains of loops.
* `FurtherProofs.FloerNaturality.hasCornerLoops_of_domains`: two torsion corners.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality
open Manifold3 (IsPeriodicDomain circleSet)
open FloerTheory (mem_offCurves_of_notMem)
open FurtherProofs.NeckTriangles (HasCornerLoops)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {B : AddSubgroup (D.Surface → ℤ)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

/-- **Periodic domains with given jumps** across the second of two families with one span. -/
theorem exists_periodicDomain (hk : D.k = 1)
    (h : windingSpan (range (range ∘ D.curve i)) = windingSpan (range (range ∘ D.curve j)))
    (x : D.Generator i j) (p : Fin D.d → ℤ) :
    ∃ P : D.Surface → ℤ,
      IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P ∧
      ∀ k t, (∀ n, D.curve j k (Circle.exp t) ∉ range (D.curve i n)) →
        HasJump P (D.curve j k) t (p k) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let m : Fin D.k := ⟨0, by omega⟩
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    omega
  obtain ⟨π, hπ⟩ := FloerTheory.TriangleEdges.exists_loop_jumps_second D.isOfType hd
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (fun k => (D.curve_isSmoothEmbedding i k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding) x.2 h p
  obtain ⟨e, he⟩ := exists_isDomain π
  refine ⟨fun q => e q - e (D.w m), he.isPeriodicDomain_sub_const
    (D.isCurveFamily_curve i).isClosed_range (D.isCurveFamily_curve j).isClosed_range ?_,
    fun k t hn => ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [Subsingleton.elim n m]
  · have := (hπ e he k t hn).sub (hasJump_const (e (D.w m)))
    rwa [sub_zero] at this

/-- **Loops at a torsion generator**: a periodic domain and a constant, which is half the index, are
the domain of a loop. -/
theorem exists_periodicLoop (m : Fin D.k) (hij : i ≠ j)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x) {P : D.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P) :
    ∃ (π : D.DiscClass x x) (n : ℤ),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) π (2 * n) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) π fun p => P p + n := by
  obtain ⟨π, n, hπ⟩ : ∃ (π : D.DiscClass x x) (n : ℤ),
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) π fun p => P p + n := by
    rcases (show 1 ≤ D.d from D.d_pos).eq_or_lt with hd | hd
    · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain (D := D.pair i j hij) hd.symm x.2
        hP
    · obtain ⟨π, hπ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain (D := D.pair i j hij) hd
        x hP
      exact ⟨π, 0, by simpa only [add_zero] using hπ⟩
  have h := isMaslovIndex_torsionLoop m hij hx hπ
  rw [hP.2.1 _ ⟨m, rfl⟩, zero_add] at h
  exact ⟨π, n, h, hπ⟩

/-- **Two torsion corners.** -/
theorem hasCornerLoops_of_domains (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hB : blockDomains D univ ≤ B)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) y)
    (h : ∀ p : Fin D.d → ℤ, ∃ (r s : Fin D.d → ℤ) (P P' : D.Surface → ℤ), r + s = p ∧
      IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) P ∧
      IsPeriodicDomain univ (circleSet (D.curve j)) (circleSet (D.curve l)) (range D.w) P' ∧
      (∀ k t, (∀ n, D.curve j k (Circle.exp t) ∉ range (D.curve i n)) →
        HasJump P (D.curve j k) t (r k)) ∧
      ∀ k t, (∀ n, D.curve j k (Circle.exp t) ∉ range (D.curve l n)) →
        HasJump P' (D.curve j k) t (s k)) : HasCornerLoops B x y v := by
  refine hasCornerLoops_of_splice hij hjl hil fun p _ ψ => ?_
  obtain ⟨r, s, P, P', rfl, hP, hP', hr, hs⟩ := h p
  obtain ⟨π, n, hν, hf⟩ := exists_periodicLoop m hij hx hP
  obtain ⟨π', n', hν', hf'⟩ := exists_periodicLoop m hjl hy hP'
  have hb := D.isCurveFamily_curve
  refine ⟨spliceFirst π (spliceSecond π' ψ), n + n', fun w => P w + n + (P' w + n'), ?_,
    fun μ hμ => ?_, fun g hg w h₁ h₂ h₃ => ?_, fun k t h₁ h₂ => ?_⟩
  · have h₁ : P ∈ B := hB (AddSubgroup.subset_closure ⟨i, mem_univ i, j, mem_univ j, hij, hP⟩)
    have h₂ : P' ∈ B := hB (AddSubgroup.subset_closure ⟨j, mem_univ j, l, mem_univ l, hjl, hP'⟩)
    convert add_mem h₁ h₂ using 1
    funext w
    simp only [Pi.add_apply]
    ring
  · rw [show 2 * (n + n') + μ = 2 * n + (2 * n' + μ) by ring]
    exact Polygon.isTriangleIndex_spliceFirst (hb i) (hb j) (hb l) (D.pair i j hij).crosses
      (D.pair j l hjl).crosses (D.pair i l hil).crosses hν
      (Polygon.isTriangleIndex_spliceSecond (hb i) (hb j) (hb l) (D.pair i j hij).crosses
        (D.pair j l hjl).crosses (D.pair i l hil).crosses hν' hμ)
  · rw [Pi.add_apply, add_assoc]
    exact isTriangleMultiplicity_spliceFirst (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) h₁ h₂ h₃ ((hf w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl)
      (isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i) (b := range ∘ D.curve j)
        (c := range ∘ D.curve l) h₁ h₂ h₃ ((hf' w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl)
        (hg w h₁ h₂ h₃))
  · have h := ((hr k t h₁).add (hasJump_const n)).add ((hs k t h₂).add (hasJump_const n'))
    rw [add_zero, add_zero] at h
    exact h

end FurtherProofs.FloerNaturality
