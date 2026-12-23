import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.FreeChart
import Canon.Lemmas.FurtherNotions.StableMap.AxesChart
import Canon.Lemmas.FurtherNotions.StableMap.FiniteAutomorphisms
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily

/-!
# Maps that contract no component are stable

## Main results

* `FurtherNotions.StableMap.isStableMap_of_dense`: a map from a connected nodal curve that contracts no
  component is stable.
* `FurtherNotions.StableMap.isStableMap_of_smooth`: a map of positive degree from a smooth curve is
  stable.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace StatementNotions.GromovWitten
open GromovWitten

namespace FurtherNotions.StableMap

variable {C : Scheme.{0}}

/-- A scheme with étale charts to the union of the axes is reduced. -/
theorem isReduced_of_hasAxesChart {p : C ⟶ Spec (CommRingCat.of ℂ)}
    (hx : ∀ x, HasAxesChart p x) : IsReduced C :=
  have : IsReduced (Spec (CommRingCat.of AxesRing)) := isReduced_planeAxes
  isReduced_of_forall_flat fun x =>
    let ⟨U, i, j, _, _, hx, _⟩ := hx x
    ⟨U, i, inferInstance, isReduced_of_etale j, hx⟩

/-- A scheme with étale charts to the union of the axes has dimension at most one. -/
theorem topologicalKrullDim_le_of_hasAxesChart {p : C ⟶ Spec (CommRingCat.of ℂ)}
    (hx : ∀ x, HasAxesChart p x) : topologicalKrullDim C ≤ 1 :=
  topologicalKrullDim_le_of_forall_flat fun x =>
    let ⟨U, i, j, _, _, hx, _⟩ := hx x
    ⟨U, _, i, j, inferInstance, locallyQuasiFinite_of_etale j,
      topologicalKrullDim_planeAxes_le, hx⟩

variable (φ : C ⟶ (projectiveLine ℂ).left) {g d : ℕ}

/-- **A map from a connected nodal curve that contracts no component is stable.** -/
theorem isStableMap_of_dense [IsProper (φ ≫ (projectiveLine ℂ).hom)] [ConnectedSpace C]
    (hx : ∀ x, HasAxesChart (φ ≫ (projectiveLine ℂ).hom) x)
    (hg : ∀ [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)],
      Module.finrank ℂ (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
        (SheafOfModules.unit C.ringCatSheaf) 1) = g)
    {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ) (hd : φ.finrank η = d)
    (hdense : ∀ V : (projectiveLine ℂ).left.Opens, η ∈ V → Dense (φ ⁻¹ᵁ V : Set C)) :
    IsStableMap φ g d where
  isProper := inferInstance
  connectedSpace := inferInstance
  exists_etale := hx
  genus := hg
  degree η' hη' := by rw [hη'.eq hη, hd]
  finite_automorphisms := by
    let f := φ ≫ (projectiveLine ℂ).hom
    have : IsReduced C := isReduced_of_hasAxesChart hx
    have : IsProper φ := .of_comp φ (projectiveLine ℂ).hom
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
    have : IsNoetherian C := {}
    have : C.IsSeparated := Scheme.Modules.isSeparated_of_spec f
    obtain ⟨h, -, hηV, haff, ⟨-, hfin⟩, -⟩ :=
      exists_free_chart φ (topologicalKrullDim_le_of_hasAxesChart hx) hη
    have := IsLocallyNoetherian.component_noetherian ⟨_, haff⟩
    exact finite_automorphisms φ haff hfin (hdense _ hηV)

/-- A map of positive degree from a curve meets the generic point of the line. -/
theorem exists_eq_of_finrank_pos [IsProper φ] [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ) (hd : 0 < φ.finrank η) :
    ∃ x, φ x = η := by
  obtain ⟨h, -, hηV, haff, ⟨hfree, hfin⟩, hrank⟩ := exists_free_chart φ hdim hη
  have hV : IsAffineOpen ((projectiveLine ℂ).left.basicOpen h) :=
    (isAffineOpen_standardChart ℂ 0).basicOpen h
  algebraize [(φ.app ((projectiveLine ℂ).left.basicOpen h)).hom]
  have := isIntegral_projectiveLine ℂ hη
  have : Nonempty ((projectiveLine ℂ).left.basicOpen h) := ⟨⟨η, hηV⟩⟩
  have : Nontrivial Γ(C, φ ⁻¹ᵁ (projectiveLine ℂ).left.basicOpen h) :=
    Module.nontrivial_of_finrank_pos (R := Γ((projectiveLine ℂ).left,
      (projectiveLine ℂ).left.basicOpen h)) (hd.trans_eq hrank.symm)
  obtain ⟨y, hy⟩ : η ∈ Set.range hV.fromSpec := hV.range_fromSpec ▸ hηV
  obtain ⟨z, hz⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := Γ((projectiveLine ℂ).left, (projectiveLine ℂ).left.basicOpen h))
    (B := Γ(C, φ ⁻¹ᵁ (projectiveLine ℂ).left.basicOpen h)) y
  let w : Spec Γ(C, φ ⁻¹ᵁ (projectiveLine ℂ).left.basicOpen h) := z
  have hw := congrArg (fun m : Spec Γ(C, φ ⁻¹ᵁ (projectiveLine ℂ).left.basicOpen h) ⟶ _ => m w)
    (hV.SpecMap_appLE_fromSpec φ haff le_rfl)
  rw [← Scheme.Hom.app_eq_appLE] at hw
  exact ⟨haff.fromSpec w, hw.symm.trans ((congrArg hV.fromSpec hz).trans hy)⟩

/-- **A map of positive degree from a smooth curve is stable.** -/
theorem isStableMap_of_smooth [hC : IsSmoothProjectiveCurve (φ ≫ (projectiveLine ℂ).hom)]
    (hg : ∀ [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)],
      Module.finrank ℂ (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
        (SheafOfModules.unit C.ringCatSheaf) 1) = g)
    {η : (projectiveLine ℂ).left} (hη : IsGenericPoint η Set.univ) (hd : φ.finrank η = d)
    (hpos : 0 < d) : IsStableMap φ g d := by
  have := hC.connectedSpace
  have hx := hasAxesChart_of_smooth (φ ≫ (projectiveLine ℂ).hom)
  refine isStableMap_of_dense φ hx hg hη hd fun V hV => ?_
  have := ClassicalLanglands.CurveBridge.isIntegral (φ ≫ (projectiveLine ℂ).hom)
  have : IsProper φ := .of_comp φ (projectiveLine ℂ).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (φ ≫ (projectiveLine ℂ).hom)
  have : CompactSpace C :=
    QuasiCompact.compactSpace_of_compactSpace (φ ≫ (projectiveLine ℂ).hom)
  have : IsNoetherian C := {}
  obtain ⟨x, rfl⟩ := exists_eq_of_finrank_pos φ (topologicalKrullDim_le_of_hasAxesChart hx) hη
    (hpos.trans_eq hd.symm)
  exact (φ ⁻¹ᵁ V).isOpen.dense ⟨x, hV⟩

end FurtherNotions.StableMap
