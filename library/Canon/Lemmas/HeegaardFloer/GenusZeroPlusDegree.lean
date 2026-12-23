/-
The degrees of plus homology where nothing is counted, and on the diagram of genus zero.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.GenusZeroVertex
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.PolynomialHomology

/-!
# The degrees of `HF⁺` where nothing is counted

If no disk is counted between the generators in `G` and their grading has no indeterminacy, the
degrees with a non-zero class are `M x + 2 i` with `x ∈ G` and `i ≥ 0`.  This is so on the diagram
of genus zero of the three-sphere, whose symmetric product is one point.

## Main results

* `HeegaardFloer.exists_ne_zero_homologyDegree_iff`: the degrees.
* `HeegaardFloer.SphereDiagram.exists_ne_zero_homologyDegree_iff`: on the diagram of genus zero.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer

open PolynomialHomology

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

/-- Where nothing is counted and the grading has no indeterminacy, the degrees with a non-zero
class are those of the pairs. -/
theorem exists_ne_zero_homologyDegree_iff (J : D.StructurePath) {G : Set D.Generator}
    (hd : D.gradingIndeterminacy G = 0)
    (hc : ∀ (x y : G) n, levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct) n = 0)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (k : ℤ) :
    (∃ h ∈ D.homologyDegree J .plus G M k, h ≠ 0) ↔ ∃ x ∈ G, ∃ i : ℕ, k = M.1 x + 2 * i := by
  classical
  have hgr : levelResidue (L := Flavour.plus.levels) 0 (fun x : G => M.1 x) =
      levelDegree fun x : G => M.1 x := funext fun p => Int.emod_zero _
  rw [AnalyticDiagram.homologyDegree, hd, Nat.cast_zero, Int.emod_zero, hgr]
  have hδ : levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
      (y.1 : D.SymProduct)) Flavour.plus.levels = 0 := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext fun r => ?_
    simp [levelDifferential, hc]
  have hcomm : Commute (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk
        (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) Flavour.plus.levels) := hδ.symm ▸ Commute.zero_right _
  constructor
  · rintro ⟨h, hh, h0⟩
    by_contra hno
    refine h0 (eq_zero_of_mem_piece hcomm (fun p e => hno ?_) hh)
    have hp : (0 : ℤ) ≤ p.2 := p.2.2
    exact ⟨p.1, p.1.2, (p.2 : ℤ).toNat, by
      simp only [levelDegree] at e
      rw [Int.toNat_of_nonneg hp, ← e]⟩
  · rintro ⟨x, hx, i, rfl⟩
    let v : G × Flavour.plus.levels →₀ ZMod 2 :=
      Finsupp.single ((⟨x, hx⟩ : G), (⟨i, by exact Int.natCast_nonneg i⟩ : Flavour.plus.levels)) 1
    refine ⟨cycleClass hcomm v (LinearMap.congr_fun hδ v), cycleClass_mem_piece hcomm
      (Finsupp.single_mem_supported (ZMod 2) 1 (by simp [levelDegree])), fun h => ?_⟩
    obtain ⟨w, hw⟩ := (cycleClass_eq_zero hcomm).1 h
    replace hw := (LinearMap.congr_fun hδ w).symm.trans hw
    exact one_ne_zero (Finsupp.single_eq_zero.1 hw.symm)

namespace SphereDiagram

/-- The diagram of genus zero has a path of structures. -/
theorem nonempty_structurePath : Nonempty analyticDiagram.StructurePath :=
  ⟨fun _ _ => 0⟩

/-- In a symmetric product of dimension zero every class has index zero and multiplicity zero. -/
theorem index_eq_zero_and_multiplicity_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] (a b : Fin 0 → Set S) (z : S)
    {u v : SymmetricProductSpace S 0}
    (φ : WhitneyClass (torus.model SymmetricProductSpace.mk a)
      (torus.model SymmetricProductSpace.mk b) u v) :
    (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 0) ∧
      ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → n = 0 := by
  have := subsingleton_symmetricProduct S
  exact ⟨fun μ => (PointModel.hasClassMaslovIndex_iff _ a b φ μ).1,
    fun n => (PointModel.hasClassMultiplicity_iff _ a b z φ n).1⟩

/-- The diagram of genus zero has no indeterminacy. -/
theorem gradingIndeterminacy_analyticDiagram (G : Set analyticDiagram.Generator) :
    analyticDiagram.gradingIndeterminacy G = 0 := by
  refine Int.natAbs_eq_zero.2 ?_
  have h := (Submodule.IsPrincipal.generator_mem (Ideal.span {k : ℤ | ∃ x ∈ G,
    ∃ (ψ : WhitneyClass (torus.model SymmetricProductSpace.mk (Set.range ∘ analyticDiagram.lower))
      (torus.model SymmetricProductSpace.mk (Set.range ∘ analyticDiagram.upper))
      (x : analyticDiagram.SymProduct) (x : analyticDiagram.SymProduct)) (μ n : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ analyticDiagram.lower)
        (Set.range ∘ analyticDiagram.upper) ψ μ ∧
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ analyticDiagram.lower)
        (Set.range ∘ analyticDiagram.upper) analyticDiagram.basepoint ψ n ∧ k = μ - 2 * n}))
  refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) h)
  rintro _ ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  have key := index_eq_zero_and_multiplicity_eq_zero (S := analyticDiagram.Surface)
    (Set.range ∘ analyticDiagram.lower) (Set.range ∘ analyticDiagram.upper)
    analyticDiagram.basepoint ψ
  rw [key.1 μ hμ, key.2 n hn]
  simp

/-- Nothing is counted on the diagram of genus zero: there is no class of index one. -/
theorem levelCount_analyticDiagram (J : analyticDiagram.StructurePath)
    (x y : analyticDiagram.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (Set.range ∘ analyticDiagram.lower)
      (Set.range ∘ analyticDiagram.upper) analyticDiagram.basepoint J
      (x.1 : analyticDiagram.SymProduct) (y.1 : analyticDiagram.SymProduct) n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((index_eq_zero_and_multiplicity_eq_zero (S := analyticDiagram.Surface)
        _ _ analyticDiagram.basepoint φ).1 1 h.1)

/-- On the diagram of genus zero the degrees with a non-zero class are those of the pairs. -/
theorem exists_ne_zero_homologyDegree_iff (J : analyticDiagram.StructurePath)
    (G : Set analyticDiagram.Generator)
    (M : {M : analyticDiagram.Generator → ℤ // analyticDiagram.IsRelativeGrading G M}) (k : ℤ) :
    (∃ h ∈ analyticDiagram.homologyDegree J .plus G M k, h ≠ 0) ↔
      ∃ x ∈ G, ∃ i : ℕ, k = M.1 x + 2 * i :=
  HeegaardFloer.exists_ne_zero_homologyDegree_iff _ J (gradingIndeterminacy_analyticDiagram G)
    (fun x y => levelCount_analyticDiagram J x.1 y.1) M k

end SphereDiagram

end HeegaardFloer
