/-
The absolute grading of the minus complex and the relative grading of the generators.
-/
import Canon.HeegaardFloer.MinusGrading

/-!
# Lifts of the relative grading at a vertex

The absolute grading of the minus complex at a vertex gives the pair `[x, i]` the degree `M x + 2 i`
for a relative grading `M` of the generators, up to one rational constant, and every lift of the
relative grading to the absolute degrees is such a grading.

## Main results

* `FloerAnalysis.FloerVertex.IsMinusGrading.exists_isLiftedGrading`: the relative grading.
* `FloerAnalysis.IsLiftedGrading.isMinusGrading`: the converse.
* `FloerAnalysis.FloerVertex.isMinusGrading_of_forall`: the degrees of the pairs are enough.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- Without circles every function on the generators is a relative grading. -/
theorem isRelativeGrading_of_genus_eq_zero {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (hD : D.genus = 0)
    (G : Set D.Generator) (M : D.Generator → ℤ) : D.IsRelativeGrading G M := by
  intro x hx y _ φ μ k hμ hk
  have : Subsingleton D.SymProduct := by
    change Subsingleton (SymmetricProductSpace D.Surface (D.genus + 1 - 1))
    rw [show D.genus + 1 - 1 = 0 by omega]
    exact inferInstanceAs (Subsingleton (Sym D.Surface 0))
  obtain rfl : x = y := Subtype.ext (Subsingleton.elim _ _)
  rw [sub_self]
  refine (Int.modEq_zero_iff_dvd.2 ?_).symm
  refine Int.natAbs_dvd.2 ((Submodule.IsPrincipal.mem_iff_generator_dvd _).1 ?_)
  exact Ideal.subset_span ⟨x, hx, φ, μ, k, hμ, hk, rfl⟩

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {deg : DegreeFamily} {n : FloerVertex X f s}

/-- **The grading of the minus complex** is the degree `M x + 2 i` for a relative grading `M` of the
generators whose lift are the absolute degrees. -/
theorem FloerVertex.IsMinusGrading.exists_isLiftedGrading
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (h : n.IsMinusGrading deg gr c) :
    ∃ M, IsLiftedGrading deg n.diagram s M c ∧
      gr = levelDegree fun x : n.diagram.spinGenerators s => M x := by
  obtain ⟨-, -, -, -, ⟨M, hM⟩, hgr⟩ := h
  refine ⟨M, hM, funext fun p => ?_⟩
  have h1 := hgr p
  rw [IsMinusGrading.pairDegree, hM.2 _ p.1.2] at h1
  exact_mod_cast (by linarith : (gr p : ℚ) = M p.1 + 2 * ((p.2 : ℤ) : ℚ))

/-- An integral function that with a shift gives each pair its absolute degree grades the minus
complex: the degrees then lift a relative grading with this shift. -/
theorem FloerVertex.isMinusGrading_of_forall
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ} (hf : f.levels = Iio 0)
    (ht : HasTorsionChernClass X.orientation s) (hdeg : IsAbsoluteGrading deg)
    (h0 : n.diagram.genus = 0 → ∀ x ∈ n.diagram.spinGenerators s, deg n.diagram x = 0)
    (hgr : ∀ p, (gr p : ℚ) + c = IsMinusGrading.pairDegree deg n.diagram p.1 p.2) :
    n.IsMinusGrading deg gr c := by
  have hl : (-1 : ℤ) ∈ f.levels := hf ▸ (by norm_num : (-1 : ℤ) < 0)
  have hM : ∀ x ∈ n.diagram.spinGenerators s,
      deg n.diagram x = (⌊deg n.diagram x - c⌋ : ℤ) + c := by
    intro x hx
    have h1 : deg n.diagram x - c = (gr (⟨x, hx⟩, ⟨-1, hl⟩) + 2 : ℤ) := by
      have := hgr (⟨x, hx⟩, ⟨-1, hl⟩)
      simp only [IsMinusGrading.pairDegree] at this
      push_cast at this ⊢
      linarith
    rw [h1, Int.floor_intCast, ← h1]
    ring
  refine ⟨hf, ht, hdeg, h0, ⟨fun x => ⌊deg n.diagram x - c⌋, ?_, hM, ht⟩, hgr⟩
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | h0
  · exact isRelativeGrading_of_genus_eq_zero h0 _ _
  · obtain ⟨M, a, hM', ha, -⟩ := hdeg.lifts n.diagram s h0 ht
    intro x hx y hy φ μ k hμ hk
    have h1 : ⌊deg n.diagram x - c⌋ - ⌊deg n.diagram y - c⌋ = M x - M y := by
      have := hM x hx
      have := hM y hy
      have := ha x hx
      have := ha y hy
      exact_mod_cast (by push_cast; linarith :
        ((⌊deg n.diagram x - c⌋ - ⌊deg n.diagram y - c⌋ : ℤ) : ℚ) = ((M x - M y : ℤ) : ℚ))
    rw [h1]
    exact hM' x hx y hy φ μ k hμ hk

/-- **A lift of the relative grading to the absolute degrees** grades the minus complex. -/
theorem IsLiftedGrading.isMinusGrading {M : n.diagram.Generator → ℤ} {a : ℚ}
    (hM : IsLiftedGrading deg n.diagram s M a) (hf : f.levels = Iio 0)
    (ht : HasTorsionChernClass X.orientation s) (hdeg : IsAbsoluteGrading deg)
    (h0 : n.diagram.genus = 0 → ∀ x ∈ n.diagram.spinGenerators s, deg n.diagram x = 0) :
    n.IsMinusGrading deg (levelDegree fun x : n.diagram.spinGenerators s => M x) a := by
  refine ⟨hf, ht, hdeg, h0, ⟨M, hM⟩, fun p => ?_⟩
  rw [FloerVertex.IsMinusGrading.pairDegree, hM.2 _ p.1.2, levelDegree]
  push_cast
  ring

end FloerAnalysis
