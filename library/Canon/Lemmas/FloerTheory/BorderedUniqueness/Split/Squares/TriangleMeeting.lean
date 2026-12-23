/-
A holomorphic triangle meets the diagonal and finitely many divisors at finitely many points.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# The points at which a holomorphic triangle meets a mark

On the symmetric product of a Riemann surface let a Whitney triangle be holomorphic for
multiplication by `i` inside.  If no tuple of its tori has a repeated point and the points `P` lie
off the sets, it has repeated points or a point in `P` at finitely many points only.

## Main result

* `FloerTheory.BorderedUniqueness.finite_setOf_triangle_meets_marks`: finitely many points.
-/

open Set Metric HeegaardFloer FloerAnalysis
open SymmetricProductSpace (points)
open scoped Manifold ContDiff

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}

/-- **Finitely many points.**  A holomorphic triangle has repeated points, or a point among
finitely many given ones off the sets, at finitely many points. -/
theorem finite_setOf_triangle_meets_marks {P : Set S} (hP : P.Finite)
    (hPoff : ∀ p ∈ P, (∀ k, p ∉ a k) ∧ (∀ k, p ∉ b k) ∧ ∀ k, p ∉ c k)
    (hnodup : ∀ q ∈ torus a ∪ torus b ∪ torus c,
      (points (q : SymmetricProductSpace S d)).Nodup)
    {x y v : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) z Complex.I =
      Complex.I • planeDeriv (diskExtension u) z 1) :
    {z : closedBall (0 : ℂ) 1 | ¬ (points (u z)).Nodup ∨ ∃ p ∈ P, p ∈ points (u z)}.Finite := by
  have htorus : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      u z ∈ torus a ∪ torus b ∪ torus c := fun z hz => by
    rcases le_total 0 (z : ℂ).re with hr | hr
    · exact Or.inl (Or.inl (hW.2.2.2.1 z hz hr))
    · rcases le_total (z : ℂ).im 0 with hi | hi
      exacts [Or.inl (Or.inr (hW.2.2.2.2.1 z hz hr hi)), Or.inr (hW.2.2.2.2.2 z hz hr hi)]
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => dif_pos z.2
  have hdiag := finite_diagonalPreimage_of_nodup_sphere isOpen_univ (subset_univ _) (u := u)
    (fun z hz => by
      rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)]
      exact hnodup _ (htorus ⟨z, _⟩ hz))
    hsm fun z hz _ => hhol z hz
  have hmark : ∀ p ∈ P, {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.Finite := by
    intro p hp
    obtain ⟨hpa, hpb, hpc⟩ := hPoff p hp
    have hoff := (triangle_boundary_off hpa hpb hpc hW).1
    obtain ⟨w, ⟨H⟩, n, hn⟩ := CLS.exists_homotopicRel_hasMultiplicity u hoff
    have hav : ∀ f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (f z)) →
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
          f z ∉ SymmetricProductSpace.mk '' {t | ∃ k, t k = p} := by
      rintro f hf z hz ⟨t, ht, htz⟩
      exact hf z hz (htz ▸ SymmetricProductSpace.mem_points_mk.2 ht)
    have hwu : ContinuousMap.HomotopicWith w u
        fun f => ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (f z) :=
      ⟨{ toHomotopy := H.toHomotopy.symm
         prop' := fun t z hz h => hoff z hz ((H.eq_fst (unitInterval.symm t) hz) ▸ h) }⟩
    obtain ⟨G, hG, hGl, hw⟩ := Polygon.exists_section_hasWinding_of_homotopicWith hav hwu hn
    exact (Polygon.finite_and_ncard_le_of_hasWinding isOpen_univ (subset_univ _)
      (J := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (fun _ _ _ _ _ => rfl) hsm (fun z hz _ => hhol z hz) (hav u hoff) hG hGl hw).1
  refine ((hdiag.union (hP.biUnion hmark)).preimage Subtype.val_injective.injOn).subset
    fun z hz => ?_
  have hzb : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne fun e => ?_)
    rcases hz with h | ⟨p, hp, hpz⟩
    · exact h (hnodup _ (htorus z e))
    · exact (triangle_boundary_off (hPoff p hp).1 (hPoff p hp).2.1 (hPoff p hp).2.2 hW).1 z e hpz
  rcases hz with h | ⟨p, hp, hpz⟩
  · exact Or.inl ⟨hzb, by rwa [hext]⟩
  · exact Or.inr (mem_biUnion hp ⟨hzb, by rwa [hext]⟩)

end FloerTheory.BorderedUniqueness
