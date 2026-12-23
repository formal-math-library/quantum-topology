import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Relative gradings exist

The degrees `μ - 2 n` of the classes of Whitney disks from the generators of a Heegaard diagram to
fixed ones give one function on the generators that is a relative grading of every set of
generators.

## Main results

* `FurtherNotions.RelativeGradings.exists_isRelativeGrading`: the function.
-/

open Set HeegaardFloer FloerAnalysis WhitneyPath
open scoped Manifold ContDiff

namespace FurtherNotions.RelativeGradings

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

/-- The classes of Whitney disks between two generators. -/
abbrev Cls (x y : D.Generator) : Type _ :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y

variable {D}

/-- The degree `μ - 2 n` of a class, by its index and its multiplicity at the basepoint. -/
def HasDegree {x y : D.Generator} (φ : Cls D x y) (k : ℤ) : Prop :=
  ∃ μ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ n ∧ μ - 2 * n = k

theorem basepoint_notMem (k : Fin (D.genus + 1 - 1)) :
    D.basepoint ∉ range (D.lower k) ∧ D.basepoint ∉ range (D.upper k) :=
  DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ : Fin 1 => D.basepoint) (fun _ => rfl) 0 k

/-- Every class has a degree. -/
theorem exists_hasDegree {x y : D.Generator} (φ : Cls D x y) : ∃ k, HasDegree φ k := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k => (basepoint_notMem (D := D) k).1)
    (fun k => (basepoint_notMem k).2) φ
  exact ⟨_, μ, n, hμ, hn, rfl⟩

/-- Degrees add under composition. -/
theorem HasDegree.exists_trans {x y z : D.Generator} {φ : Cls D x y} {ψ : Cls D y z} {k l : ℤ}
    (hφ : HasDegree φ k) (hψ : HasDegree ψ l) : ∃ χ : Cls D x z, HasDegree χ (k + l) := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨μ, n, hμ, hn, rfl⟩ := hφ
  obtain ⟨ν, m, hν, hm, rfl⟩ := hψ
  let χ : Cls D x z :=
    (classEquiv x.2 z.2).symm ((classEquiv x.2 y.2 φ).trans (classEquiv y.2 z.2 ψ))
  obtain ⟨_, r, i, hr, hi, rfl⟩ := exists_hasDegree χ
  obtain rfl := MaslovSplice.maslovIndex_trans ha hb hab x.2 y.2 z.2 hμ hν hr
  obtain rfl := hasClassMultiplicity_trans SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun k => (basepoint_notMem k).1)
    (fun k => (basepoint_notMem k).2) x.2 y.2 z.2 (χ := χ) (Equiv.apply_symm_apply _ _) hn hm hi
  exact ⟨χ, _, _, hr, hi, by ring⟩

/-- The indeterminacy divides the degrees of the classes from a generator to itself. -/
theorem HasDegree.gradingIndeterminacy_dvd {G : Set D.Generator} {x : D.Generator} (hx : x ∈ G)
    {φ : Cls D x x} {k : ℤ} (h : HasDegree φ k) : (D.gradingIndeterminacy G : ℤ) ∣ k := by
  obtain ⟨μ, n, hμ, hn, rfl⟩ := h
  exact Int.natAbs_dvd.2 ((Submodule.IsPrincipal.mem_iff_generator_dvd _).1
    (Ideal.subset_span ⟨x, hx, φ, μ, n, hμ, hn, rfl⟩))

variable (D)

/-- **One function is a relative grading** of all sets of generators. -/
theorem exists_isRelativeGrading :
    ∃ M : D.Generator → ℤ, ∀ G : Set D.Generator, D.IsRelativeGrading G M := by
  let r : Setoid D.Generator := ⟨fun x y => Nonempty (Cls D x y),
    fun x => ⟨(classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
    fun {x y} ⟨φ⟩ => ⟨(classEquiv y.2 x.2).symm (classEquiv x.2 y.2 φ).symm⟩,
    fun {x y z} ⟨φ⟩ ⟨ψ⟩ => ⟨(classEquiv x.2 z.2).symm
      ((classEquiv x.2 y.2 φ).trans (classEquiv y.2 z.2 ψ))⟩⟩
  have hr (x) : ∃ (k : ℤ) (φ : Cls D x (Quotient.mk r x).out), HasDegree φ k :=
    let ⟨φ⟩ : r x (Quotient.mk r x).out := r.symm (Quotient.exact (Quotient.out_eq _))
    let ⟨k, h⟩ := exists_hasDegree φ
    ⟨k, φ, h⟩
  choose M hM using hr
  refine ⟨M, fun G x hx y hy φ μ n hμ hn => ?_⟩
  obtain ⟨φx, hφx⟩ := hM x
  obtain ⟨φy, hφy⟩ : ∃ φ : Cls D y (Quotient.mk r x).out, HasDegree φ (M y) := by
    rw [Quotient.sound (s := r) ⟨φ⟩]
    exact hM y
  obtain ⟨k, hk⟩ := exists_hasDegree (D := D)
    ((classEquiv (Quotient.mk r x).out.2 x.2).symm (classEquiv x.2 _ φx).symm)
  obtain ⟨χ, hχ⟩ := hφx.exists_trans hk
  obtain ⟨ξ, hξ⟩ := HasDegree.exists_trans (φ := φ) ⟨μ, n, hμ, hn, rfl⟩ hφy
  obtain ⟨ξ, hξ⟩ := hξ.exists_trans hk
  have h := dvd_sub (hξ.gradingIndeterminacy_dvd hx) (hχ.gradingIndeterminacy_dvd hx)
  rw [show μ - 2 * n + M y + k - (M x + k) = μ - 2 * n - (M x - M y) by ring] at h
  exact Int.modEq_iff_dvd.2 h

end FurtherNotions.RelativeGradings
