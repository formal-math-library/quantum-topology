/-
A curve as a quotient of the half-plane with one marked point.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Covered
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.Uniformised

/-!
# Curves with a marked point

A smooth projective curve over `ℂ` of genus at least two is the quotient of the upper half-plane by
the group of a point of Teichmüller space, in two charts the first of which is the complement of the
image of `i`.

## Main results

* `UnitaryBundles.exists_isPointed_of_isUniformisation`: the curve of a given point.
* `UnitaryBundles.exists_isPointed`: the points of a given curve.
-/

noncomputable section

open UpperHalfPlane CategoryTheory AlgebraicGeometry AlgebraicSet CurveField CurveField.Complex
open ClassicalLanglands.Picard FlatConnection LaszloLoops QuantumRep.SUn StackVerlinde.Bridge
open FurtherProofs.LaszloSection
open scoped MatrixGroups

namespace UnitaryBundles

variable {g : ℕ} {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]

/-- **The curve of a point of Teichmüller space in two charts**, the first of which is the
complement of the image of `i`. -/
theorem exists_isPointed_of_isUniformisation (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {P : ℂ → Surface (RationalFunctions X)}
    (hP : IsUniformisation (mirrorMarking h) P) :
    ∃ (C : TwoChartCover X.hom) (U : Cover (mirrorHom h) C.toTwoChartCurve) (d : ℕ),
      U.IsPointed d ∧ ∃ y : Surface (RationalFunctions X),
        ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y := by
  obtain ⟨C, hC⟩ := exists_twoChartCover_iff_ne (P I)
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  obtain ⟨U, hU, hv⟩ := exists_cover hg hh hP C
  set t := toRational C.U₀ C.t with ht
  have hy : t ∉ (P I).place.ring := by
    obtain ⟨y, hy⟩ := exists_toRational_notMem C.transcendental₀
    rwa [← not_not.1 fun h => hy (toRational_mem ((hC y).2 h) _)]
  have ht0 : t ≠ 0 := fun h => hy (h ▸ zero_mem _)
  rw [mem_ring_iff _ ht0, not_le] at hy
  refine ⟨C, U, (-ord (P I).place t).toNat, ⟨fun z => ?_, by omega, (value · t) ∘ P,
    fun z => hv z C.t, ?_⟩, P I, hC⟩
  · rw [hU, hC, not_not, eq_comm]
    exact apply_eq_iff hg hh hP I z
  · rw [← coe_I, ← hP.order_apply, order_value ht0, coe_I]
    exact_mod_cast (by omega : ord (P I).place t = -((-ord (P I).place t).toNat : ℤ))

/-- **The curve is a quotient of the half-plane**; the first chart of the curve is the complement of
one point. -/
theorem exists_isPointed (hg : 2 ≤ g) (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] (hX : Surface.IsOfType (analyticPoints X) g 0 0) :
    ∃ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (C : TwoChartCover X.hom)
      (U : Cover (mirrorHom h) C.toTwoChartCurve) (d : ℕ),
      IsTeichmullerPoint h ∧ U.IsPointed d ∧ ∃ y : Surface (RationalFunctions X),
        ∀ x : Surface (RationalFunctions X), (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y := by
  obtain ⟨h, P, hh, hP⟩ := exists_isUniformisation hg (Y := Surface (RationalFunctions X))
    (hX.of_homeomorph (surfaceHomeo X).symm)
  obtain ⟨C, U, d, hU⟩ := exists_isPointed_of_isUniformisation hg hh hP
  exact ⟨h, C, U, d, hh, hU⟩

end UnitaryBundles
