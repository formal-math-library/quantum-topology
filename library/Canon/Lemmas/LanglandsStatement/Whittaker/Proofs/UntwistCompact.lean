import Canon.Lemmas.InfinityCat.CompactObjects.ShiftCompact
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistField

/-!
# The untwisted sheaf is compact

The sheaf by which twisted cohomology is untwisted is the inverse twist tensored with a pulled
back shift of the structure sheaf of the point.  Pullback carries shifts to shifts and tensoring
with an invertible sheaf is an equivalence, so it is compact as soon as the structure sheaf is.

## Main results

* `LanglandsStatement.isCardinalCompact_untwist`: compactness of the untwisted sheaf.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **The untwisted sheaf is compact** when the structure sheaf is. -/
theorem isCardinalCompact_untwist {Z : Prestack k}
    (hO : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (Prestack.structureSheaf Z))
    {x x' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    {n : ℤ} {w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n
      (Prestack.structureSheaf (Prestack.point k)) w)
    {y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hy : IsTensorWith x'
      (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w) :
        Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} y := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hS := Prestack.isStableCategory_qcoh Z
  have hcoc := (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Z).2.1
  have := hS.quasicategory
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  have := (Prestack.isStableCategory_qcoh (Prestack.point k)).quasicategory
  have hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) (Prestack.QCoh Z : SSet.{u + 1}) :=
    hasColimitsOfShape_of_isCocomplete hcoc fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _
  have hπ := Prestack.preservesSmallColimits_underlyingPullback_field (Prestack.toPoint Z)
  have hπO : (Prestack.underlyingPullback (Prestack.toPoint Z)).app _
      (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Z :=
    Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))
  have hπw := hw.map (F := Prestack.underlyingPullback (Prestack.toPoint Z)) fun a b =>
    isSuspension_map ((preservesSmallColimits_iff _).1 hπ _ fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _)
      fun v hv => isZeroVertex_app_of_preservesSmallColimits hπ hS.exists_zero hv
  rw [hπO] at hπw
  have hc := (hπw.isCardinalCompact_iff hS hp).1 hO
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hM Z
  have he := Prestack.isUnitVertex_structureSheaf (k := k) Z
  obtain ⟨U, hU⟩ := exists_isTensorWith hZ x' (𝟙 _)
  generalize (Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w = p at hc hy
  have hE : IsEquivalence U := isEquivalence_of_isTensorWith hZ he hx hU
  have hUc : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (U.app _ p) :=
    (hE.isCardinalCompact_iff Cardinal.aleph0.{u} p).2 hc
  have hU₀ : IsTensorWith x' (SSet.const p : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (U.app _ p)) := by
    simpa only [Category.comp_id, const_comp] using hU.comp_left (SSet.const p)
  obtain ⟨e⟩ : (Prestack.QCoh Z : SSet.{u + 1}).VertexIso y (U.app _ p) := by
    have h := vertexIso_app_of_areNaturallyEquivalent
      (hy.unique hZ hU₀ (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _))
      (stdSimplex.obj₀Equiv.symm 0)
    have hc₀ : ∀ q : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
        (SSet.const q : (Δ[0] : SSet.{u + 1}) ⟶ Prestack.QCoh Z).app _
          (stdSimplex.obj₀Equiv.symm 0) = q := fun q => by
      simp [SSet.const]
      rfl
    rwa [hc₀, hc₀] at h
  exact isCardinalCompact_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ hUc

end LanglandsStatement

end
