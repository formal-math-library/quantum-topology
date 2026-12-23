/-
Lemmas only: the absolute degrees of the generators of waves.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.SubordinateValue
import Canon.Lemmas.Links2.Proofs.WindingTriple.TopGenerator
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.CrossedStages

/-!
# The absolute degrees of the generators of waves

Let the upper circles of a diagram be waves about the lower ones, but for the last circles, which
cross once.  Then all generators are joined, and the highest absolute degree of a generator is half
the number of the waves.

## Main results

* `FurtherNotions.KnotFloer.isGreatest_degree_of_waves`: the highest degree.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (IsBandFamily lensHeight abs_lensHeight_lt)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

section Waves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Q : Set S} {n : ℕ}
  {a b : Fin (n + 1) → Circle → S} {G : Fin n → ℝ × ℝ → S}
  (hG : IsBandFamily (Q ∪ (range (a (Fin.last n)) ∪ range (b (Fin.last n)))) G)
  (hlow : ∀ i : Fin n, range (a i.castSucc) = range fun u => G i (u, 0))
  (hup : ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u))
include hG hlow hup

/-- The bands of waves miss the circles of the other pairs. -/
theorem notMem_of_waves {i : Fin n} {p : ℝ × ℝ} (hp : |p.2| < 1) {j : Fin (n + 1)}
    (hj : j ≠ i.castSucc) : G i p ∉ range (a j) ∪ range (b j) := fun h => by
  induction j using Fin.lastCases with
  | last => exact hG.notMem i p hp (Or.inr h)
  | cast j =>
    rw [hlow, hup] at h
    rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hj (congrArg _ (hG.eq_of_apply_eq j i (u, 0) p (by simp) hp hu))
    · exact hj (congrArg _ (hG.eq_of_apply_eq j i (u, _) p
        ((abs_lensHeight_lt u).trans (by norm_num)) hp hu))

/-- Only the partners of waves meet. -/
theorem disjoint_of_waves {i j : Fin (n + 1)} (hij : i ≠ j) :
    Disjoint (range (a i)) (range (b j)) := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j =>
      rw [disjoint_right, hup]
      rintro _ ⟨u, rfl⟩ h
      exact notMem_of_waves hG hlow hup ((abs_lensHeight_lt u).trans (by norm_num)) hij (Or.inl h)
  | cast i =>
    rw [disjoint_left, hlow]
    rintro _ ⟨u, rfl⟩ h
    exact notMem_of_waves hG hlow hup (p := (u, 0)) (by simp) hij.symm (Or.inr h)

end Waves

variable {M : Canon.ClosedOrientedManifold 3} {C : Stage M} {n : ℕ}
  {a b : Fin (n + 1) → Circle → C.diagram.Surface} {G : Fin n → ℝ × ℝ → C.diagram.Surface}

/-- The bands of waves miss the basepoints and the circles of the other pairs. -/
theorem notMem_othersOfPair_of_waves (g : C.IsSystemPair a b)
    (hG : IsBandFamily (range C.diagram.w ∪ (range (a (Fin.last n)) ∪ range (b (Fin.last n)))) G)
    (hlow : ∀ i : Fin n, range (a i.castSucc) = range fun u => G i (u, 0))
    (hup : ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u)) {i : Fin n}
    {p : ℝ × ℝ} (hp : |p.2| < 1) : G i p ∉ othersOfPair g.diagram i.castSucc := by
  rintro (h | ⟨h | h⟩ | ⟨h | h⟩)
  · exact hG.notMem i p hp (Or.inl h)
  · exact h
  · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
    exact notMem_of_waves hG hlow hup hp hj (Or.inl h)
  · exact h
  · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
    exact notMem_of_waves hG hlow hup hp hj (Or.inr h)

/-- **The highest degree of waves.**  All generators are joined, and the greatest of their degrees
is half the number of the waves. -/
theorem isGreatest_degree_of_waves {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (g : C.IsSystemPair a b) (hq : ∃ q, range (a (Fin.last n)) ∩ range (b (Fin.last n)) = {q})
    (hG : IsBandFamily (range C.diagram.w ∪ (range (a (Fin.last n)) ∪ range (b (Fin.last n)))) G)
    (hlow : ∀ i : Fin n, range (a i.castSucc) = range fun u => G i (u, 0))
    (hup : ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u))
    (ht : ∀ x, IsTorsionAt g.diagram x) :
    (∀ x y, ∃ m, g.diagram.HasDegreeDifference x y m) ∧
      IsGreatest (range (δ g.diagram)) (n / 2) := by
  have hne := fun i j (hij : i ≠ j) => disjoint_of_waves hG hlow hup hij
  have hoff := fun (i : Fin n) (p : ℝ × ℝ) (hp : |p.2| < 1) =>
    notMem_othersOfPair_of_waves g hG hlow hup (i := i) hp
  -- the top generator
  obtain ⟨θ, hθ⟩ := Published2.Links.WindingTriple.exists_hasTopDegree (D := g.diagram) hne
    fun i => by
      induction i using Fin.lastCases with
      | last => exact Or.inl hq
      | cast i =>
        obtain ⟨R, top, bot, -, hR, hw, -⟩ :=
          exists_bandPairSwap (D := g.diagram) (hG.isBand i) (hoff i) (hlow i) (hup i)
        exact Or.inr ⟨R, top, bot, hR, hw⟩
  have htop : ∀ y, ∃ m : ℤ, 0 ≤ m ∧ g.diagram.HasDegreeDifference θ y m := fun y => by
    rcases eq_or_ne y θ with rfl | h
    · exact ⟨0, le_rfl, PointedDiagram.hasDegreeDifference_self _⟩
    · obtain ⟨m, hm, h⟩ := hθ y h
      exact ⟨m, hm.le, h⟩
  have hval : 2 * δ g.diagram θ = ((n + 1 : ℕ) : ℚ) - ((1 : ℕ) : ℚ) := two_mul_eq_of_normalForm
    (D := g.diagram) C.k_eq_one (hδ.classes _ C.k_eq_one) (fun e he =>
      hδ.diffeomorphism _ (Duality.dual g.diagram) e C.k_eq_one he rfl) (hδ.dual _ C.k_eq_one) hne
    {Fin.last n}
    (fun i hi => by
      rw [Finset.mem_singleton.1 hi]
      exact ncard_eq_one.2 hq)
    (fun i hi => by
      induction i using Fin.lastCases with
      | last => exact absurd (Finset.mem_singleton_self _) hi
      | cast i => exact ⟨G i, hG.isBand i, hoff i, hlow i, hup i⟩) htop (ht θ)
  push_cast at hval
  refine ⟨fun x y => ?_, ⟨θ, by linarith⟩, ?_⟩
  · obtain ⟨m, -, hm⟩ := htop x
    obtain ⟨m', -, hm'⟩ := htop y
    exact ⟨_, hm.symm.trans hm'⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨m, hm, h⟩ := htop y
    have := hδ.classes g.diagram C.k_eq_one θ y m (ht θ) h
    have : (0 : ℚ) ≤ m := by exact_mod_cast hm
    linarith

end FurtherNotions.KnotFloer

end
