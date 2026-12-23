/-
The chains of a diagram at zero are Khovanov's complex.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovParts
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovVertex

/-!
# The complex of a diagram at zero and Khovanov's complex

For `N = 3`, integral coefficients and colour one the complex at `x₁ = x₂ = x₃ = 0` is Khovanov's
complex of the diagram.

## Main results

* `GlFoam.DrawnDiagram.exists_specialChain_equiv_khovanov`: the chains, degrees and differentials.
* `GlFoam.DrawnDiagram.exists_specialComplex_equiv_khovanov`: the complex in one degree.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace GlFoam.DrawnDiagram

open StateSpace

/-- A step foam has no decorations. -/
theorem numerator_stepFoam (D : DrawnDiagram) {c : Fin D.numCrossings} {r r' : D.State}
    (hs : D.IsStepAt c r r') (x : Colouring 3 (D.stepFoam hs).toFoam) :
    (D.stepFoam hs).numerator x = 1 := by
  have key : ∀ {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (hP : IsSquareStep Γ Γ' P)
      (x : Colouring 3 (FoamBetween.membrane hP).toFoam),
        (FoamBetween.membrane hP).numerator x = 1 := fun hP x =>
    Finset.prod_eq_one fun f _ => map_one _
  revert x
  by_cases hp : D.IsPositive c
  · rw [stepFoam, dif_pos hp]
    exact key _
  · rw [stepFoam, dif_neg hp]
    exact key _

/-- Khovanov's groups of the resolutions are their state spaces at zero, with the degrees and the
maps of the step foams. -/
theorem exists_vertexEquiv (D : DrawnDiagram) (h : D.IsUncoloured) :
    ∃ E : ∀ r : D.State, KhovanovFoam.Space ((D.resolution r).thinWeb (D.isGl_resolution h r)) ≃ₗ[ℤ]
        AtZero 3 ℤ (D.resolution r),
      (∀ r j x, x ∈ KhovanovFoam.Space.part ((D.resolution r).thinWeb (D.isGl_resolution h r)) j ↔
        E r x ∈ partAtZero 3 ℤ (D.resolution r) j) ∧
      ∀ {c r r'} (hs : D.IsStepAt c r r') x, E r' (KhovanovFoam.Space.map ((D.stepFoam hs).thinFoam
        ((D.stepFoam _).isThinLocal_of_thickness_le (D.thickness_stepFoam_le h _))
        (fun f => (D.thickness_stepFoam_le h _ f).trans (by norm_num)) (D.isGl_resolution h r)
        (D.isGl_resolution h r') 0) x) = mapAtZero 3 (foamMap 3 ℤ (D.stepFoam hs)) (E r x) := by
  refine ⟨fun r => (D.hasIntegralSplitting_resolution 3 r).spaceEquiv (D.isGl_resolution h r),
    fun r j x => mem_part_iff_mem_partAtZero _ _
      (fun F u hu => (D.hasIntegralSplitting_resolution 3 r).spaceEquiv_mk hu) x j,
    fun {c r r'} hs x => (D.hasIntegralSplitting_resolution 3 r).spaceEquiv_map
      (D.hasIntegralSplitting_resolution 3 r') _ (D.thickness_stepFoam_le h hs)
      (D.numerator_stepFoam hs) x⟩

/-- **The chains at `x₁ = x₂ = x₃ = 0` are the terms of Khovanov's complex `F(D)`**, for `N = 3`,
`k = L = ℤ` and an uncoloured diagram `D`.  His group `F(Γ)` of a web, `KhovanovFoam.Space Γ`, is
spanned by the foams from the empty web to `Γ`, divided by the combinations whose composites with
all foams from `Γ` to the empty web evaluate to zero by his rules.

With `p₋` crossings of writhe `1`, whose `0`-flattening has the thick edge, and `p₊` crossings of
writhe `-1`, the chains in homological degree `i - p₋` are the sum over the sets `J` of `i`
crossings of the groups `F(D_J)` with the degrees moved up by `3 p₋ - 2 p₊ - i`, and the
differential is the sum of the maps of the basic cobordisms, with any signs that make the squares of
the cube anticommute. -/
theorem exists_specialChain_equiv_khovanov (D : DrawnDiagram) (h : D.IsUncoloured)
    {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ} (hs : IsCubeSign s) :
    ∃ e : ∀ i : ℤ, D.SpecialChain 3 ℤ ℤ i ≃ₗ[ℤ]
        ∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
          KhovanovFoam.Space (D.flattening h J.1),
      (∀ i j x, x ∈ D.specialPart 3 ℤ ℤ i j ↔
        ∀ J, e i x J ∈ KhovanovFoam.Space.part (D.flattening h J.1)
          (j - (3 * D.numPositive - 2 * D.numNegative - J.1.card))) ∧
      ∀ i x J, e (i + 1) (D.specialDifferential 3 ℤ ℤ i (i + 1) x) J =
        ∑ b : {b // b ∈ J.1}, s (J.1.erase b) b •
          KhovanovFoam.Space.map (D.basicFoam h b.2) (e i x (eraseIndex J b)) := by
  obtain ⟨E, hpart, hmap⟩ := D.exists_vertexEquiv h
  obtain ⟨ε, hε⟩ := D.isCubeSign_flatteningSign.exists_vertexSigns hs
  exact ⟨chainEquiv h E ε, mem_specialPart_iff_chainEquiv h E ε hpart,
    chainEquiv_specialDifferential h E ε hmap hε⟩

/-- **The complex in degree `j` at `x₁ = x₂ = x₃ = 0` is the part of degree `j` of Khovanov's
complex `F(D)`**, for `N = 3`, `k = L = ℤ` and an uncoloured diagram `D`.  With `p₋` crossings of
writhe `1` and `p₊` crossings of writhe `-1`, its term in homological degree `i - p₋` is the sum
over the sets `J` of `i` crossings of the parts of degree `j - (3 p₋ - 2 p₊ - i)` of his groups
`F(D_J)`, `KhovanovFoam.Space`, and its differential is the sum of the maps of the basic cobordisms,
with any signs that make the squares of the cube anticommute. -/
theorem exists_specialComplex_equiv_khovanov (D : DrawnDiagram) (h : D.IsUncoloured)
    {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ} (hs : IsCubeSign s) (j : ℤ) :
    ∃ e : ∀ i : ℤ, (D.specialComplex 3 ℤ ℤ j).X i ≃ₗ[ℤ]
        ∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
          KhovanovFoam.Space.part (D.flattening h J.1)
            (j - (3 * D.numPositive - 2 * D.numNegative - J.1.card)),
      ∀ i x J, (e (i + 1) ((D.specialComplex 3 ℤ ℤ j).d i (i + 1) x) J :
          KhovanovFoam.Space (D.flattening h J.1)) =
        ∑ b : {b // b ∈ J.1}, s (J.1.erase b) b •
          KhovanovFoam.Space.map (D.basicFoam h b.2) (e i x (eraseIndex J b)) := by
  obtain ⟨e, hpart, hd⟩ := D.exists_specialChain_equiv_khovanov h hs
  refine ⟨fun i => {
    toFun := fun x J => ⟨e i x.1 J, (hpart i j x.1).1 x.2 J⟩
    map_add' := fun x y => funext fun J => Subtype.ext (congrFun (map_add (e i) x.1 y.1) J)
    map_smul' := fun n x => funext fun J => Subtype.ext (congrFun (map_smul (e i) n x.1) J)
    invFun := fun y => ⟨(e i).symm fun J => (y J).1, (hpart i j _).2 fun J => by
      rw [LinearEquiv.apply_symm_apply]; exact (y J).2⟩
    left_inv := fun x => Subtype.ext ((e i).symm_apply_apply x.1)
    right_inv := fun y => funext fun J => Subtype.ext (congrFun ((e i).apply_symm_apply _) J) },
    fun i x J => ?_⟩
  have hx : ((D.specialComplex 3 ℤ ℤ j).d i (i + 1) x : D.specialPart 3 ℤ ℤ (i + 1) j).1 =
      D.specialDifferential 3 ℤ ℤ i (i + 1) x.1 := by
    simp only [specialComplex, CochainComplex.of_d]
    rfl
  exact (congrArg (fun y => e (i + 1) y J) hx).trans (hd i x.1 J)

end GlFoam.DrawnDiagram
