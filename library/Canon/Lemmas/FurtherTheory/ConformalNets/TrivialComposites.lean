/-
Nonzero composite sectors over the trivial net.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.ChoicesExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityValues
import Canon.Lemmas.FieldTheoryResults.ConformalNets.NegatedUnit

/-!
# Nonzero composites over the trivial net

Horizontal fusions of nonzero sectors over the trivial net are nonzero, so the composites of the
vacuum sector of its identity defect are.

## Main results

* `FurtherTheory.ConformalNets.nontrivial_horizontalFusion`: horizontal fusions.
* `FurtherTheory.ConformalNets.isFusedOperator_zero`: zero maps are induced by zero maps.
* `FurtherTheory.ConformalNets.nontrivial_vertical_trivial`,
  `FurtherTheory.ConformalNets.nontrivial_vacuum_comp_trivial`: the composites.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A horizontal fusion of nonzero sectors over the trivial net is nonzero. -/
theorem nontrivial_horizontalFusion {A C : FiniteNet} {D₁ E₁ : Defect A FiniteNet.trivial}
    {D₂ E₂ : Defect FiniteNet.trivial C} {F₁ F₂ : Defect A C}
    {S : StandardForm (FiniteNet.trivial.net.alg gluingInterval).alg}
    {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
    (c : HorizontalFusion S φ ψ H.sector K.sector L.sector) [Nontrivial H.sector.space]
    [Nontrivial K.sector.space] : Nontrivial L.sector.space := by
  have : Nontrivial (FiniteNet.trivial.net.alg gluingInterval).space :=
    inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  obtain ⟨x, hx⟩ := exists_ne (0 : H.sector.space)
  obtain ⟨y, hy⟩ := exists_ne (0 : K.sector.space)
  let ξ := (isScalar_trivial gluingInterval).vector S H.sector.firstBimodule v x
  have h : c.product.tmul ξ y ≠ 0 :=
    exists_tmul_ne_zero (isScalar_trivial gluingInterval) c.product hv hx hy
  exact ⟨c.iso (c.product.tmul ξ y), 0, fun h0 =>
    h (c.iso.injective (h0.trans c.iso.map_zero.symm))⟩

/-- An isomorphism keeps a nonzero sector nonzero. -/
theorem nontrivial_of_iso {X Y : SectorObj} (e : X ≅ Y) [Nontrivial Y.sector.sector.space] :
    Nontrivial X.sector.sector.space := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.sector.sector.space)
  exact ⟨SectorHom.toCLM e.inv v, 0, fun h => hv (by
    rw [← show SectorHom.toCLM e.hom (SectorHom.toCLM e.inv v) = v from
      DFunLike.congr_fun (congrArg SectorHom.toCLM e.inv_hom_id) v, h, map_zero])⟩

/-- The zero map is induced by two linear maps one of which is zero. -/
theorem isFusedOperator_zero {M M' N P P' : VonNeumannAlgCat.{0}} {S : StandardForm N.alg}
    {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N.alg}
    {Y' : Bimodule N.alg P'.alg} (R : RelativeTensorProduct S X Y)
    (R' : RelativeTensorProduct S X' Y') {f : X.space →L[ℂ] X'.space}
    {g : Y.space →L[ℂ] Y'.space} (hf : ∀ n, f ∘L (X.right n).unop = (X'.right n).unop ∘L f)
    (hg : ∀ n, g ∘L Y.left n = Y'.left n ∘L g) (h : f = 0 ∨ g = 0) :
    IsFusedOperator (NormalStarAlgHom.id _) R R' (LinearIsometryEquiv.refl ℂ S.space) f g 0 := by
  refine isFusedOperator_of_linear hf hg fun ξ ξ' η e => ?_
  refine (zero_apply _).trans (Eq.symm ?_)
  rcases h with rfl | rfl
  · obtain rfl : ξ' = 0 := Subtype.ext (ContinuousLinearMap.ext fun v => (e v).trans rfl)
    exact LinearMap.map_zero₂ R'.tmulₗ _
  · exact (R'.tmulₗ ξ').map_zero

/-- An isomorphism of a nonzero sector is not zero. -/
theorem toCLM_iso_ne_zero {X Y : SectorObj} (e : X ≅ Y) [Nontrivial X.sector.sector.space] :
    SectorHom.toCLM e.hom ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : X.sector.sector.space)
  refine hv ((show SectorHom.toCLM e.inv (SectorHom.toCLM e.hom v) = v from
    DFunLike.congr_fun (congrArg SectorHom.toCLM e.hom_inv_id) v).symm.trans ?_)
  rw [h, zero_apply, map_zero]

/-- Two vertically composed vacuum sectors of the identity defect of the trivial net are
nonzero. -/
theorem nontrivial_vertical_trivial (O : FieldTheoryResults.ConformalNets.Operations) :
    Nontrivial (O.vertical (O.vacuum (Defect.identity FiniteNet.trivial))
      (O.vacuum (Defect.identity FiniteNet.trivial))).sector.space :=
  have := nontrivial_vacuum O
  nontrivial_of_iso (O.exists_isBottomUnit (O.vacuum (Defect.identity FiniteNet.trivial))).choose

/-- The vacuum sector of the identity defect of the trivial net fused with itself is nonzero. -/
theorem nontrivial_vacuum_comp_trivial (O : FieldTheoryResults.ConformalNets.Operations) :
    Nontrivial (O.vacuum (O.comp (Defect.identity FiniteNet.trivial)
      (Defect.identity FiniteNet.trivial))).sector.space := by
  obtain ⟨Ch, rfl, -⟩ := exists_choices O
  have := nontrivial_vacuum Ch.op
  exact nontrivial_horizontalFusion (Ch.presentation (Defect.identity FiniteNet.trivial)
    (Defect.identity FiniteNet.trivial))

end FurtherTheory.ConformalNets

end
