/-
Classes of Whitney disks whose given representative passes a divisor with both signs, touches it or
meets it in a double point.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.FoldedDisks
import Canon.Lemmas.FloerAnalysis.CLS.Representative

/-!
# The classes of the folded disks

The fold `x + i y ↦ x² + i y` of the closed disk and the disk `z ↦ {z, conj z}` of the symmetric
square are Whitney disks with both boundary arcs on one torus.  Off the curves their classes have
multiplicity zero and no other.

## Main results

* `FurtherTheory.FoldedDisks.hasClassMultiplicity_foldClass_iff`,
  `FurtherTheory.FoldedDisks.hasClassMultiplicity_pairClass_iff`: the multiplicities.
-/

noncomputable section

open Complex Metric Set HeegaardFloer FloerAnalysis FloerAnalysis.TriangleModel

namespace FurtherTheory.FoldedDisks

/-- The fold is a Whitney disk from `-i` to `i` with its boundary on the parabola. -/
theorem isWhitneyDisk_foldDisk :
    IsWhitneyDisk (torus (single parabola)) (torus (single parabola)) (pt (-I)) (pt I)
      (symDisk foldDisk) := by
  have hm : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      symDisk foldDisk z ∈ torus (single parabola) := fun z hz => by
    rw [symDisk_apply, pt, mk_mem_torus_single_iff]
    exact foldDisk_mem_parabola hz
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz _ => hm z hz, fun z hz _ => hm z hz⟩ <;>
  · rw [symDisk_apply]
    refine congrArg pt (foldDisk_eq_iff.2 ?_)
    simp [hz]

/-- The class of the fold. -/
def foldClass : WhitneyClass (torus (single parabola)) (torus (single parabola)) (pt (-I)) (pt I) :=
  Quot.mk _ ⟨symDisk foldDisk, isWhitneyDisk_foldDisk⟩

/-- The class of the fold has multiplicity zero at every point off the parabola, and no other. -/
theorem hasClassMultiplicity_foldClass_iff {w : ℂ} (hw : w ∉ parabola) {n : ℤ} :
    HasClassMultiplicity SymmetricProductSpace.mk (single parabola) (single parabola) w foldClass n ↔
      n = 0 := by
  have hw' : ∀ k, w ∉ single parabola k := fun _ => hw
  exact (CLS.hasClassMultiplicity_iff_hasWindingAt hw' hw' isWhitneyDisk_foldDisk).trans
    ⟨fun h => HasWindingAt.unique h (hasDiscWinding_foldDisk hw),
      fun h => h ▸ hasDiscWinding_foldDisk hw⟩

/-- The unit circle, twice: the pairs of its points are a torus in the symmetric square. -/
def circlePairs : Fin 2 → Set ℂ := fun _ => sphere 0 1

/-- The disk `z ↦ {z, conj z}` is a Whitney disk with its boundary on the pairs of points of the
circle. -/
theorem isWhitneyDisk_conjPair :
    IsWhitneyDisk (torus circlePairs) (torus circlePairs) (SymmetricProductSpace.mk ![-I, I])
      (SymmetricProductSpace.mk ![I, -I]) conjPair := by
  have hm : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → conjPair z ∈ torus circlePairs :=
    fun z hz => ⟨![(z : ℂ), (starRingEnd ℂ) z], fun k => by
      fin_cases k <;> simp [circlePairs, hz], rfl⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz _ => hm z hz, fun z hz _ => hm z hz⟩ <;>
  · show SymmetricProductSpace.mk ![(z : ℂ), (starRingEnd ℂ) z] = _
    simp [hz]

/-- The class of the disk of conjugate pairs. -/
def pairClass : WhitneyClass (torus circlePairs) (torus circlePairs)
    (SymmetricProductSpace.mk ![-I, I]) (SymmetricProductSpace.mk ![I, -I]) :=
  Quot.mk _ ⟨conjPair, isWhitneyDisk_conjPair⟩

/-- The class of the disk of conjugate pairs has multiplicity zero at the centre, and no other. -/
theorem hasClassMultiplicity_pairClass_iff {n : ℤ} :
    HasClassMultiplicity SymmetricProductSpace.mk circlePairs circlePairs (0 : ℂ) pairClass n ↔
      n = 0 := by
  have hw : ∀ k, (0 : ℂ) ∉ circlePairs k := fun _ h => by simpa using mem_sphere_zero_iff_norm.1 h
  exact (CLS.hasClassMultiplicity_iff_hasWindingAt hw hw isWhitneyDisk_conjPair).trans
    ⟨fun h => HasWindingAt.unique h hasDiscWinding_conjPair, fun h => h ▸ hasDiscWinding_conjPair⟩

end FurtherTheory.FoldedDisks
