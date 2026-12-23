import Canon.Lemmas.FurtherTheory.DijkgraafWitten.StateSum
import Canon.Lemmas.FurtherTheory.TuraevViro.Bases
import Canon.Lemmas.FurtherTheory.TuraevViro.FlatColourings

/-!
# The state sums of graded vector spaces

For the complex vector spaces graded by a finite group, with the associator twisted by a 3-cocycle,
the state sums of triangulated bordisms compute Dijkgraaf–Witten theory.

* `FurtherTheory.computes_dwTQFT`
-/

open CategoryTheory MonoidalCategory DefectTQFT FiniteGauge PreAbstractSimplicialComplex TensorCat
open groupCohomology FurtherTheory.StateSumBases

noncomputable section

namespace FurtherTheory

open GradedLines

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α) {n : ℕ}
  (f : Fin n ≃ G) {b : TriangleBases ℂ (VecG ℂ (invertedCocycle α hα))}

variable {hα f} in
/-- The state sums of the graded vector spaces are the sums over flat colourings. -/
theorem basisCoordinates_matrix_eq (hb : IsStandard (invertedCocycle α hα) f b)
    {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)
    (c₂ : Colouring ℂ (family (invertedCocycle α hα) f) _ _)
    (c₁ : Colouring ℂ (family (invertedCocycle α hα) f) _ _) :
    (basisCoordinates (family (invertedCocycle α hα) f) b).matrix t c₂ c₁ =
      (gaugeCoordinates α).matrix t (flatColouringEquiv _ f _ c₂)
        (flatColouringEquiv _ f _ c₁) := by
  classical
  let _ := Fintype.ofFinite (t.toTriangulation.FlatColouring G)
  change (colourDim ℂ (family (invertedCocycle α hα) f) Finset.univ)⁻¹ ^
    (Fintype.card (Fin _) - Fintype.card (Fin _)) * ∑ c, _ = (Nat.card G : ℂ)⁻¹ ^ _ * _
  rw [Fintype.card_fin, Fintype.card_fin, colourDim_family]
  refine congrArg _ (Eq.trans ?_ ((finsum_subtype_eq_finsum_cond
    (f := fun c => (colouringPhase α t.sign c : ℂ)) _).trans
      ((finsum_congr fun g => finsum_eq_if).trans (finsum_eq_sum_of_fintype _))).symm)
  refine Fintype.sum_equiv (flatColouringEquiv (invertedCocycle α hα) f t.toTriangulation) _ _
    fun c => if_congr ?_ ?_ rfl
  · rw [restrictFlat_flatColouringEquiv, restrictFlat_flatColouringEquiv, Equiv.apply_eq_iff_eq,
      Equiv.apply_eq_iff_eq]
    exact and_congr (restricts_iff_restrictEnd_eq _ _ _) (restricts_iff_restrictEnd_eq _ _ _)
  · refine (congrArg₂ (· * ·) (prod_tetrahedronWeight hb t.sign c)
      (finprod_eq_one_of_forall_eq_one fun e => ?_)).trans (mul_one _)
    split_ifs
    exacts [rfl, sphericalTrace_single _]

variable {hα f} in
/-- The change from flat colourings to colourings by lines. -/
def flatChange (hb : IsStandard (invertedCocycle α hα) f b) :
    Coordinates.Change (gaugeCoordinates α)
      (basisCoordinates (family (invertedCocycle α hα) f) b) :=
  .ofEquiv (fun τ => flatColouringEquiv _ f τ.toTriangulation) (basisCoordinates_matrix_eq hb)
    fun h _ _ _ hc => ⟨flatColouringEquiv_eq_of_restricts (isSubtriangulation_inl h) hc.1,
      flatColouringEquiv_eq_of_restricts (isSubtriangulation_inr h) hc.2⟩

/-- **Dijkgraaf–Witten theory** is computed by the state sums of the graded vector spaces. -/
theorem computes_dwTQFT (b : TriangleBases ℂ (VecG ℂ (invertedCocycle α hα))) :
    (basisCoordinates (family (invertedCocycle α hα) f) b).Computes (dwTQFT α hα) := by
  obtain ⟨b', hb'⟩ := exists_isStandard (invertedCocycle α hα) f
  exact ((gaugeCoordinates_computes hα).change (flatChange hb')).change (basisChange _ b' b)

end FurtherTheory

end
