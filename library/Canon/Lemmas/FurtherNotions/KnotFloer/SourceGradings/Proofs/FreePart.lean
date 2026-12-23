/-
Lemmas only: the hat group of a graded part is free when its groups are.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.ReadRanks

/-!
# Free hat groups of graded parts

The hat group over the integers of the generators of a graded part is the product of the groups of
the part without marks in the single Maslov gradings.  So it is free exactly when these are.

## Main results

* `FurtherNotions.KnotFloer.free_integralHomology_iff`: free groups.
-/

open scoped Manifold ContDiff ENNReal
open Set Finsupp HeegaardFloer FloerAnalysis FurtherNotions.LinkKnotFloer ComparisonTheorems.HatHomology
open FarFloer.Signs (toBasedData toBasedDiagram)
open FarFloer.Based (hatSigned)
open FarFloer.Sutured (restrictMap restrictMap_single)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
  (hp' : p ≠ ⊤) (or : D.Orientations) {J : D.StructurePath} (hJ : (hatData D hd).IsPath J)
  (hr : (hatDiagram D hd).IsHatRegular p J) {z : Finset D.Surface}
  (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
  (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) z)

include hD hp hp' hJ hr hz in
/-- **Free hat groups.**  The hat group of the generators of a graded part is free exactly when its
groups without marks are. -/
theorem free_integralHomology_iff : Module.Free ℤ (D.integralHomology or J .hat N.gens) ↔
    ∀ e, Module.Free ℤ (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ e) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite ↥N.gens := Subtype.finite
  let d := restrictMap (N.levels univ) (N.levels univ)
    (hatSigned (A := toBasedData (AnalyticBridge.data D hd)) or J)
  let ε : ↥N.gens ≃ ↥(N.levels univ) := ⟨fun x => ⟨⟨x.1, mem_univ _⟩, x.2, mem_univ _⟩,
    fun x => ⟨x.1.1, x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  have : Finite ↥(N.levels univ) := .of_equiv _ ε
  have hentry : ∀ x y : ↥N.gens, AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
      (fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) 0 =
        d (single (ε x) 1) (ε y) := fun x y => by
    refine (count_eq_orbitCount hd or x.1 y.1 (FurtherNotions.SuturedPaths.finite_hatOrbit
      (hatData D hd) hp hp' (isAdmissible_hatDiagram D hd hD) hJ hr _ _)).trans ?_
    rw [restrictMap_single]
    refine Eq.trans ?_ (countMap_hatCount_single_apply hd hD hp hp' or hJ hr x.1 y.1)
    exact ((linearCombination_finsum_single_apply _ x.1 y.1).trans (Int.cast_id ..)).symm
  obtain ⟨e⟩ : Nonempty (D.integralHomology or J .hat N.gens ≃+ FarFloer.CyclesModBoundaries
      (linearCombination ℤ fun x => ∑ᶠ y, single y (d (single x 1) y))) :=
    nonempty_levelHomology_hat_equiv ε hentry
  have hlin : (linearCombination ℤ fun x => ∑ᶠ y, single y (d (single x 1) y)) = d :=
    lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y =>
      linearCombination_finsum_single_apply _ x y)
  rw [hlin] at e
  obtain ⟨e'⟩ := nonempty_cyclesModBoundaries_equiv_univ d
  have hM : ∀ x, d (single x 1) ∈ supported ℤ ℤ {y | N.maslov y.1.1 = N.maslov x.1.1 - 1} :=
    fun x => (mem_supported _ _).2 fun y hy => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, restrictMap_single] at hy
      exact ((N.isFilteredMap_hatSigned hz (A := toBasedData (AnalyticBridge.data D hd)) or hJ _ _
        hy).2 x.2.1).1
  constructor
  · intro h
    have := Module.Free.of_equiv (e.toIntLinearEquiv.trans e')
    exact (free_and_finsum_finrank hM).1
  · intro h
    obtain ⟨e''⟩ := nonempty_supportedHomology_univ_equiv_pi hM
    have := fun m => h m
    exact .of_equiv (e.toIntLinearEquiv.trans (e'.trans e'')).symm

end FurtherNotions.KnotFloer

end
