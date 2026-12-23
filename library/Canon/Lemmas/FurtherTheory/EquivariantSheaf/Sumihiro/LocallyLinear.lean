import Canon.Lemmas.AlgebraicGeometry.SmoothLifting.Coordinates
import Canon.Lemmas.AlgebraicGeometry.Sumihiro.Translates
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.Sumihiro.LaurentAction
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.Sumihiro.NumberStable
import Canon.Lemmas.MainEquivalence.Connected.SmoothComponent

/-!
# Sumihiro's theorem for the multiplicative group

Every action of the multiplicative group on a smooth separated scheme over the complex numbers is
locally linear: each point has an affine neighbourhood that the action preserves.

## Main result

* `FurtherTheory.EquivariantSheaf.isLocallyLinearAction`

## See more

* H. Sumihiro, *Equivariant completion*.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LaurentPolynomial
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {Y : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup Y]

/-- Numbers act one after the other. -/
theorem numberPoint_smul_comp (s t : ℂˣ) :
    (numberPoint Y s • 𝟙 Y) ≫ (numberPoint Y t • 𝟙 Y) = numberPoint Y (s * t) • 𝟙 Y := by
  rw [ModObj.comp_smul, Category.comp_id, mul_comm, map_mul, mul_smul]
  exact congrArg (· • _) (SpecAction.comp_constantPoint _ _)

variable (Y) in
/-- **Sumihiro's theorem for the multiplicative group**: its actions on smooth separated schemes
over the complex numbers are locally linear. -/
theorem isLocallyLinearAction [Smooth Y.hom] [IsSeparated Y.hom] :
    IsLocallyLinearAction multiplicativeGroup Y := by
  intro y
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let B := SmoothLifting.Functions Y.hom U
  have : Algebra.Smooth ℂ B := SmoothLifting.smooth_functions hU
  let q : PrimeSpectrum B := hU.primeIdealOf ⟨y, hy⟩
  obtain ⟨g, hg, -, hdom⟩ := Algebra.Smooth.exists_isDomain_away ℂ (p₀ := q.asIdeal)
    (p₁ := q.asIdeal) (p₂ := q.asIdeal) le_rfl le_rfl le_rfl le_rfl
  let A := Localization.Away g
  have : Algebra.Smooth B A := .of_isLocalization_Away g
  have : Algebra.Smooth ℂ A := .comp ℂ B A
  let j : Spec (.of B) ⟶ Y.left := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B A))) :=
    IsOpenImmersion.of_isLocalization g
  let u : Spec (.of A) ⟶ Y.left := Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ j
  have hu : u ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
    SmoothLifting.point_comp_over hU (IsScalarTower.toAlgHom ℂ B A)
  have : Y.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from Y.hom]
    infer_instance⟩
  obtain ⟨α, hα⟩ := exists_laurentEval_comp_eq (Over.homMk u hu)
  obtain ⟨x, hx⟩ := (PrimeSpectrum.localization_away_comap_range A g).ge hg
  obtain ⟨V, hV, hxV, hst⟩ := exists_isAffineOpen_preimage_eq (k := ℂ) (u := u) (p := Y.hom)
    (ρ := fun t => (numberPoint Y t • 𝟙 Y).left)
    (by rw [map_one, one_smul]; rfl)
    (fun s t => congrArg (fun f : Y ⟶ Y => f.left) (numberPoint_smul_comp s t)) hu
    (fun t => Over.w _) hα x
  have hxy : u x = y := (congrArg j hx).trans (hU.fromSpec_primeIdealOf ⟨y, hy⟩)
  exact ⟨V, hV, hxy ▸ hxV, isStableOpen_of_number hst⟩

end FurtherTheory.EquivariantSheaf
