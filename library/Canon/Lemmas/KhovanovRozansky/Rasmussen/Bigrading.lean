import Canon.Lemmas.KhovanovRozansky.Rasmussen.Convergence
import Mathlib.Algebra.DirectSum.Module

/-!
# Rasmussen's complex is the direct sum of its bidegrees

## Main results

* `KhovanovRozansky.Rasmussen.iSup_filtration_eq`: the component of a bidegree is the lowest
  step of its filtration.
* `KhovanovRozansky.Rasmussen.filtration_finiteLength`: the filtration has finite length.
* `KhovanovRozansky.Rasmussen.isInternal_iSup_filtration`: `H⁺` is the internal direct sum of
  its components of the bidegrees `(i, j)`.
-/

namespace KhovanovRozansky
namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The union of the filtration of a bidegree is its step `-writhe w - m`. -/
theorem iSup_filtration_eq (i j : ℤ) :
    ⨆ p : ℤ, filtration n w i j p = filtration n w i j (-writhe w - m) := by
  refine le_antisymm (iSup_le fun p => ?_) (le_iSup _ _)
  rcases le_total p (-writhe w - m) with h | h
  · exact (filtration_eq_of_le n w i j p h).le
  · exact filtration_antitone n w i j h

/-- The filtration has finite length: uniformly in the bidegrees its steps are the whole
component below one index and zero from another on. -/
theorem filtration_finiteLength : ∃ p₀ p₁ : ℤ, ∀ i j p : ℤ,
    (p ≤ p₀ → filtration n w i j p = ⨆ q, filtration n w i j q) ∧
      (p₁ ≤ p → filtration n w i j p = ⊥) := by
  refine ⟨-writhe w - m, 2 * (((w.length + 1) * m : ℕ) : ℤ) - writhe w - m + 1,
    fun i j p => ⟨fun hp => ?_, fun hp => filtration_eq_bot_of_lt n w i j p (by omega)⟩⟩
  rw [iSup_filtration_eq, filtration_eq_of_le n w i j p hp]

/-- The projection of a cycle of `d₊` onto a bidegree is a cycle. -/
theorem bidegreeProj_mem_ker (i j : ℤ) (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    bidegreeProj n w i j z ∈ LinearMap.ker (dPlusPoly n w) := by
  rw [LinearMap.mem_ker, ← bidegreeProj_dPlusPoly, LinearMap.mem_ker.mp z.2, map_zero]

/-- The endomorphism of the cycles of `d₊` given by the projection onto a bidegree. -/
noncomputable def bidegreeProjCycles (i j : ℤ) :
    ↥(LinearMap.ker (dPlusPoly n w)) →ₗ[ℚ] ↥(LinearMap.ker (dPlusPoly n w)) :=
  ((bidegreeProj n w i j).domRestrict _).codRestrict _ (bidegreeProj_mem_ker n w i j)

/-- The projection onto a bidegree carries the boundaries of `d₊` to boundaries: the component of
`d₊ u` is `d₊` of the component of `u` in the matching bidegree. -/
theorem cycleClass_bidegreeProjCycles_eq_zero (i j : ℤ) {z : ↥(LinearMap.ker (dPlusPoly n w))}
    (hz : cycleClass n w z = 0) : cycleClass n w (bidegreeProjCycles n w i j z) = 0 := by
  rw [cycleClass_eq_zero_iff] at hz ⊢
  obtain ⟨u, hu⟩ := hz
  refine ⟨bidegreeProj n w (i + 1) (j - 2 * n - 2) u, ?_⟩
  have h := bidegreeProj_dPlusPoly n w (i + 1) (j - 2 * n - 2) u
  rw [show i + 1 - 1 = i by ring, show j - 2 * (n : ℤ) - 2 + 2 * n + 2 = j by ring, hu] at h
  exact h.symm

/-- The projection of `H⁺` onto a bidegree. -/
noncomputable def homologyPlusProj (i j : ℤ) : homologyPlus n w →ₗ[ℚ] homologyPlus n w :=
  Submodule.liftQ _ (cycleClass n w ∘ₗ bidegreeProjCycles n w i j) fun _ hz =>
    cycleClass_bidegreeProjCycles_eq_zero n w i j ((cycleClass_eq_zero_iff n w _).2 hz)

/-- The projection of `H⁺` onto a bidegree on classes. -/
theorem homologyPlusProj_cycleClass (i j : ℤ) (z : ↥(LinearMap.ker (dPlusPoly n w))) :
    homologyPlusProj n w i j (cycleClass n w z) =
      cycleClass n w (bidegreeProjCycles n w i j z) :=
  rfl

/-- The projection of `H⁺` onto a bidegree fixes it and kills the other bidegrees. -/
theorem homologyPlusProj_of_mem {i j i' j' p : ℤ} {y : homologyPlus n w}
    (hy : y ∈ filtration n w i' j' p) :
    homologyPlusProj n w i j y = if i' = i ∧ j' = j then y else 0 := by
  obtain ⟨z, hz, rfl⟩ := (mem_filtration_iff n w i' j' p y).1 hy
  rw [homologyPlusProj_cycleClass]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact congrArg (cycleClass n w) (Subtype.ext (bidegreeProj_eq_self n w hz))
  · rw [show bidegreeProjCycles n w i j z = 0 from Subtype.ext (bidegreeProj_eq_zero n w h hz),
      map_zero]

/-- The cube is the sum of its projections onto finitely many bidegrees. -/
theorem exists_sum_bidegreeProj_eq (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) :
    ∃ s : Finset (ℤ × ℤ), ∑ q ∈ s, bidegreeProj n w q.1 q.2 z = z := by
  classical
  refine ⟨Finset.univ.biUnion fun ε : Fin w.length → Bool =>
    Finset.univ.biUnion fun I : Finset (Mark w) => (z ε I).support.image fun s =>
      (cubeDegree w ε + I.card - m, Finsupp.weight (fun _ => (2 : ℤ)) s +
        n * (writhe w + m - 2 * (I.card : ℤ)) + qShift w ε I), ?_⟩
  funext ε I
  ext s
  simp only [Finset.sum_apply, bidegreeProj_apply, apply_ite (MvPolynomial.coeff s),
    MvPolynomial.coeff_sum, MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_zero]
  by_cases hs : s ∈ (z ε I).support
  · rw [Finset.sum_eq_single (cubeDegree w ε + I.card - m, Finsupp.weight (fun _ => (2 : ℤ)) s +
      n * (writhe w + m - 2 * (I.card : ℤ)) + qShift w ε I)]
    · rw [if_pos rfl, if_pos (by dsimp only; ring)]
    · intro q _ hq
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1.symm (by dsimp only; omega)) hq
      · rfl
      · rfl
    · intro h
      refine absurd ?_ h
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨ε, I, s, hs, rfl⟩
  · rw [MvPolynomial.notMem_support_iff] at hs
    rw [hs]
    exact Finset.sum_eq_zero fun q _ => by split_ifs <;> rfl

/-- **`H⁺` is bigraded.** It is the internal direct sum over the bidegrees `(i, j)` of the
unions of their filtrations. -/
theorem isInternal_iSup_filtration :
    DirectSum.IsInternal fun q : ℤ × ℤ => ⨆ p : ℤ, filtration n w q.1 q.2 p := by
  classical
  simp only [iSup_filtration_eq]
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro q
    rw [Submodule.disjoint_def]
    intro y hy hy'
    have h1 : homologyPlusProj n w q.1 q.2 y = y := by
      rw [homologyPlusProj_of_mem n w hy, if_pos ⟨rfl, rfl⟩]
    have h2 : ⨆ (q') (_ : q' ≠ q), filtration n w (q' : ℤ × ℤ).1 q'.2 (-writhe w - m) ≤
        LinearMap.ker (homologyPlusProj n w q.1 q.2) :=
      iSup₂_le fun q' hq' x hx => by
        rw [LinearMap.mem_ker, homologyPlusProj_of_mem n w hx,
          if_neg fun h => hq' (Prod.ext h.1 h.2)]
    rw [← h1]
    exact h2 hy'
  · rw [eq_top_iff]
    rintro y -
    obtain ⟨z, rfl⟩ := cycleClass_surjective n w y
    obtain ⟨s, hs⟩ := exists_sum_bidegreeProj_eq n w (z : CubeSpace w _)
    have : z = ∑ q ∈ s, bidegreeProjCycles n w q.1 q.2 z := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hs.symm
    rw [this, map_sum]
    refine Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem q ?_
    exact (mem_filtration_iff n w _ _ _ _).2
      ⟨_, bidegreeProj_mem_cubePiece n w q.1 q.2 _, rfl⟩

end Rasmussen
end KhovanovRozansky
