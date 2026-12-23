import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Classes.Reduction
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Classes.Turns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.MiddleClass

/-!
# Members in every residue meet every class of a frame

In the triple of lower, meridian and middle circles of a surgery frame the cores of the bands
have the degrees of the graphs beside them, so the third vertex of a triangle depends only on
the turns of its middle edge round the last meridian, modulo the coefficient of a periodic domain
there.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_span_middle`: the circles in the
  bands.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_member_joined_frame`: the window. -/

open scoped Manifold ContDiff Real unitInterval

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Orientation FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {ε : ℝ}

/-- **The meridian circles in the bands are middle circles for all maps to the circle.** -/
theorem exists_span_middle (F : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hb : ∀ k, Continuous (F.meridianSystem k)) (hc : ∀ k, Continuous (F.middleSystem hε hε' k))
    (k : Fin (t + 1)) (hk : k ≠ Fin.last t) :
    ∃ ν : Fin (t + 1) → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨F.meridianSystem k, hb k⟩) =
        ∑ i, ν i * Circle.degree (u.comp ⟨F.middleSystem hε hε' i, hc i⟩) := by
  induction k using Fin.lastCases with
  | last => exact absurd rfl hk
  | cast j =>
    refine ⟨Pi.single (Fin.castSucc j) 1, fun u => ?_⟩
    rw [Finset.sum_eq_single (Fin.castSucc j) (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp)
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
    have hγ := hc (Fin.castSucc j)
    have hβ := hb (Fin.castSucc j)
    simp only [TriangleFrame.meridianSystem, TriangleFrame.middleSystem, Fin.snoc_castSucc]
      at hγ hβ
    have e := degree_band_graph F j (h := fun s => ε * Real.sin s) (by fun_prop)
      (fun s => by simp) u hγ hβ
    simp only [TriangleFrame.meridianSystem, TriangleFrame.middleSystem, Fin.snoc_castSucc]
    exact e.symm

variable [RiemannSurface S] [Nonempty S] {x θ v : SymmetricProductSpace S (t + 1)} {z : S}

/-- **The window.**  Members at one first and middle vertex, given by their three edges, whose
middle edges gain turns round the last meridian in every residue modulo the coefficient there of
a periodic domain, meet the third vertex of every class. -/
theorem exists_member_joined_frame (F : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hT : IsPointedTriple F.lower F.meridianSystem (F.middleSystem hε hε') z) {P : S → ℤ}
    {ja jb jc : Fin (t + 1) → ℤ}
    (hP : HasPeriodicBoundary F.lower F.meridianSystem (F.middleSystem hε hε') z P ja jb jc)
    {ι : Type*} (q : ι → SymmetricProductSpace S (t + 1)) (turn : ι → ℤ)
    (hall : ∀ r : ℤ, ∃ j, jb (Fin.last t) ∣ turn j - r)
    (pb₀ : Path x θ) (hpb₀ : ∀ r, pb₀ r ∈ torus (range ∘ F.meridianSystem))
    (pa : ∀ j, Path x (q j)) (pb : ∀ _j : ι, Path x θ) (pc : ∀ j, Path θ (q j))
    (hpa : ∀ j r, pa j r ∈ torus (range ∘ F.lower))
    (hpc : ∀ j r, pc j r ∈ torus (range ∘ F.middleSystem hε hε'))
    (hsum : ∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (pa j) =
      Circle.displacement (ClassExistence.productMap u) (pb j) +
        Circle.displacement (ClassExistence.productMap u) (pc j))
    (hturn : ∀ j (u : C(S, Circle)), Circle.displacement (ClassExistence.productMap u) (pb j) =
      Circle.displacement (ClassExistence.productMap u) pb₀ + turn j * Circle.degree (u.comp
        ⟨F.meridianSystem (Fin.last t), hT.2.2.1.isCurveFamily.continuous (Fin.last t)⟩))
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.meridianSystem))
      (torus (range ∘ F.middleSystem hε hε')) x θ v) :
    ∃ j, Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.middleSystem hε hε')) (q j) v) := by
  have hspan := exists_span_middle F hε hε' hT.2.2.1.isCurveFamily.continuous
    hT.2.2.2.1.isCurveFamily.continuous
  refine exists_member_joined hT.1 ?_ hT.2.1.isCurveFamily hT.2.2.1.isCurveFamily
    hT.2.2.2.1.isCurveFamily hspan (exists_outer_turns_of_periodic hT hP hspan) q turn hall pb₀
    hpb₀ pa pb pc hpa hpc hsum hturn ψ
  omega

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
