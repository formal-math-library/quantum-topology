/-
Counts that shift a relative degree uniformly.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.Lemmas.FloerTheory.ConjugationDegree.Algebra
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree

/-!
# Counts that shift a degree

Coefficients that carry `[x, i]` to `[y, i - n]` with `M' y - 2 n = M x + k` give a map of degree
`k`; a constant `k` exists as soon as any two of them agree.  In a structure with torsion first
Chern class the differences of a relative grading are the numbers `μ - 2 n` of all classes.

## Main results

* `FloerTheory.ConjugationDegree.ShiftsBy.isHomogeneous`: the degree of the map.
* `FloerTheory.ConjugationDegree.exists_shiftsBy`: the constant.
* `FloerTheory.ConjugationDegree.sub_eq_shiftedIndex`: the differences.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.ConjugationDegree

section Levels

variable {G G' : Type*} {M : G → ℤ} {M' : G' → ℤ} {c : G → G' → ℤ → ZMod 2} {L : Set ℤ}

/-- The non-zero coefficients shift the degree by `k`. -/
def ShiftsBy (M : G → ℤ) (M' : G' → ℤ) (k : ℤ) (c : G → G' → ℤ → ZMod 2) : Prop :=
  ∀ x y n, c x y n ≠ 0 → M' y - 2 * n = M x + k

/-- **Their map has degree `k`.** -/
theorem ShiftsBy.isHomogeneous {k : ℤ} (h : ShiftsBy M M' k c) :
    IsHomogeneous (levelDegree (L := L) M) (levelDegree M') k (levelMap c L) := by
  classical
  rintro ⟨x, i⟩ ⟨y, j⟩ hq
  obtain ⟨p', hp'⟩ : ∃ p' : G' × L,
      (y, j) ∈ (Finsupp.single p' (c x p'.1 ((i : ℤ) - p'.2))).support := by
    by_contra hno
    rw [levelMap, Finsupp.linearCombination_single, one_smul, Finsupp.mem_support_iff] at hq
    refine hq (finsum_induction (p := fun v : G' × L →₀ ZMod 2 => v (y, j) = 0) rfl ?_ fun p' => ?_)
    · intro u v hu hv
      simp [hu, hv]
    · by_contra hne
      exact hno ⟨p', Finsupp.mem_support_iff.2 hne⟩
  obtain ⟨rfl, hne⟩ := (Finsupp.mem_support_single _ _ _).1 hp'
  have := h x y _ hne
  simp only [levelDegree] at this ⊢
  omega

/-- **A uniform shift**, as soon as any two non-zero coefficients shift alike. -/
theorem exists_shiftsBy (h : ∀ x y n x' y' n', c x y n ≠ 0 → c x' y' n' ≠ 0 →
    M' y - 2 * n - M x = M' y' - 2 * n' - M x') : ∃ k, ShiftsBy M M' k c := by
  by_cases hc : ∃ x y n, c x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := hc
    exact ⟨M' y₀ - 2 * n₀ - M x₀, fun x y n hne => by
      have := h x y n x₀ y₀ n₀ hne h₀
      omega⟩
  · exact ⟨0, fun x y n hne => absurd ⟨x, y, n, hne⟩ hc⟩

end Levels

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The differences of a relative grading** of a torsion structure. -/
theorem sub_eq_shiftedIndex (ht : HasTorsionChernClass o s) {D : AnalyticDiagram o}
    {M : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M) {x y : D.Generator}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    {μ n : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n) :
    M x - M y = μ - 2 * n := by
  have h0 := TorsionGrading.gradingIndeterminacy_eq_zero ht D (subset_refl (D.spinGenerators s))
  have h := hM x hx y hy φ μ n hμ hn
  unfold AnalyticDiagram.gradingIndeterminacy at h0
  rwa [h0, Nat.cast_zero, Int.modEq_zero_iff] at h

omit [CompactSpace Y] in
/-- Between generators of one structure a class has an index and a multiplicity. -/
theorem exists_class [CompactSpace Y] {D : AnalyticDiagram o} {x y : D.Generator}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      (μ n : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n := by
  obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D hx hy
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  exact ⟨φ, μ, n, hμ, hn⟩

end FloerTheory.ConjugationDegree
