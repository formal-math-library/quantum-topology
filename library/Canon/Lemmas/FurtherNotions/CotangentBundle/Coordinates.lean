import Canon.Lemmas.ClassicalLanglands.DModule.Cotangent
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Symbols
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.OperatorAction
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# The cotangent bundle in coordinates

On an affine scheme with coordinates in characteristic zero `gr D_X` is quasi-coherent, and over an
affine open with `n` coordinates the cotangent bundle is affine `n`-space.

## Main results

* `FurtherNotions.CotangentBundle.functionSymbols_coequifibered_of_coordinates`.
* `FurtherNotions.CotangentBundle.isPullback_affineSpaceIso`.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

section

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Up to isomorphism, polynomials over a localisation are a localisation of the polynomials. -/
theorem isLocalization_away_of_mvPolynomial {A B R S σ : Type*} [CommRing A] [CommRing B]
    [CommRing R] [CommRing S] [Algebra A B] [Algebra R S] (g : A) [IsLocalization.Away g B]
    (e : MvPolynomial σ A ≃+* R) (e' : MvPolynomial σ B ≃+* S)
    (h : ∀ p, algebraMap R S (e p) = e' (MvPolynomial.map (algebraMap A B) p)) :
    IsLocalization.Away (e (MvPolynomial.C g)) S := by
  have h0 := MvPolynomial.isLocalization (σ := σ) (Submonoid.powers g) B
  let := ((algebraMap (MvPolynomial σ A) (MvPolynomial σ B)).comp e.symm.toRingHom).toAlgebra
  have h1 : IsLocalization (((Submonoid.powers g).map MvPolynomial.C).map e) (MvPolynomial σ B) :=
    IsLocalization.isLocalization_of_base_ringEquiv _ _ e
  rw [Submonoid.map_powers, Submonoid.map_powers] at h1
  exact IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofRingEquiv (f := e') fun x => by
      obtain ⟨r, rfl⟩ := e.surjective x
      rw [h]
      exact congrArg e' (congrArg (algebraMap _ _) (e.symm_apply_apply r)))

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {n : ℕ}

/-- Coordinates on an affine open restrict to every affine open inside it. -/
theorem exists_coordinateSystem_of_le {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) (c : CoordinateSystem k Γ(X.left, U) (Fin n)) :
    Nonempty (CoordinateSystem k Γ(X.left, V) (Fin n)) := by
  let := (restrictSections X h).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, V) :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X h).comp_algebraMap.symm
  have : Algebra.FormallyEtale Γ(X.left, U) Γ(X.left, V) :=
    SmoothCrystals.formallyEtale_restrictSections hU hV h
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale k Γ(X.left, U) Γ(X.left, V)
  exact ⟨⟨fun i => restrictSections X h (c.coord i), hb.basis c.basis, fun i => by
    rw [hb.basis_apply, c.basis_apply]
    exact KaehlerDifferential.map_D _ _ _ _ _⟩⟩

variable [CharZero k]

/-- On an affine open with coordinates, restriction to a basic open inverts the symbol of the
function. -/
theorem isLocalization_restrictSymbols_of_coordinates {U : X.left.Opens} (hU : IsAffineOpen U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (g : Γ(X.left, U)) :
    letI := (restrictSymbols X (X.left.basicOpen_le g)).toAlgebra
    IsLocalization.Away (functionSymbol X U g) (SymbolRing X (X.left.basicOpen g)) := by
  let := (restrictSymbols X (X.left.basicOpen_le g)).toAlgebra
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
  have h := isLocalization_away_of_mvPolynomial g
    (RingEquiv.ofBijective (symbolHom hU c) (symbolHom_bijective hU c))
    (RingEquiv.ofBijective (symbolHom (hU.basicOpen g) (basicOpenCoordinates X hU g c))
      (symbolHom_bijective (hU.basicOpen g) (basicOpenCoordinates X hU g c)))
    fun r => RingHom.congr_fun (restrictSymbols_symbolHom hU c g) r
  exact (MvPolynomial.eval₂Hom_C (functionSymbol X U) _ g) ▸ h

/-- On an affine scheme with coordinates `gr D_X` is quasi-coherent. -/
theorem functionSymbols_coequifibered_of_coordinates [IsAffine X.left]
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n)) : (functionSymbols X).Coequifibered :=
  Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.2 fun U g =>
    (exists_coordinateSystem_of_le (isAffineOpen_top X.left) U.2 le_top c).elim fun d =>
      isLocalization_restrictSymbols_of_coordinates U.2 d g

/-- On an affine scheme with coordinates the chart of the whole scheme is the cotangent bundle. -/
theorem isIso_cotangentChartHom [IsAffine X.left] (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n)) :
    IsIso (cotangentChartHom X ⟨⊤, isAffineOpen_top X.left⟩) := by
  have : IsIso (⊤ : X.left.Opens).ι := inferInstanceAs (IsIso X.left.topIso.hom)
  have hX := functionSymbols_coequifibered_of_coordinates c
  exact (isPullback_cotangentChartHom_of_coequifibered hX
    ⟨⊤, isAffineOpen_top X.left⟩).isIso_fst_of_isIso

variable (U : X.left.affineOpens) (c : CoordinateSystem k Γ(X.left, U.1) (Fin n))

/-- The symbols on an affine open with coordinates as polynomials in the coordinate derivations. -/
def symbolCoordinates : SymbolRing X U.1 ≃+* MvPolynomial (ULift.{u} (Fin n)) Γ(X.left, U.1) :=
  (RingEquiv.ofBijective _ (symbolHom_bijective U.2 c)).symm.trans
    (MvPolynomial.renameEquiv Γ(X.left, U.1) Equiv.ulift.symm).toRingEquiv

theorem symbolCoordinates_functionSymbol (a : Γ(X.left, U.1)) :
    symbolCoordinates U c (functionSymbol X U.1 a) = MvPolynomial.C a := by
  have h : (RingEquiv.ofBijective _ (symbolHom_bijective U.2 c)).symm (functionSymbol X U.1 a) =
      MvPolynomial.C a :=
    (RingEquiv.symm_apply_eq _).2 (MvPolynomial.eval₂Hom_C (functionSymbol X U.1) _ a).symm
  exact (congrArg (MvPolynomial.rename Equiv.ulift.symm) h).trans (MvPolynomial.rename_C _ a)

/-- With coordinates the affine space over an affine open is the chart of the cotangent bundle. -/
def affineSpaceIso :
    𝔸(ULift.{u} (Fin n); U.1) ≅ Spec (CommRingCat.of (SymbolRing X U.1)) :=
  (AffineSpace.functor.obj (.op _)).mapIso U.2.isoSpec ≪≫ AffineSpace.SpecIso _ Γ(X.left, U.1) ≪≫
    Scheme.Spec.mapIso (symbolCoordinates U c).toCommRingCatIso.op

theorem affineSpaceIso_hom_comp :
    (affineSpaceIso U c).hom ≫ Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) ≫
      U.2.isoSpec.inv = 𝔸(ULift.{u} (Fin n); U.1) ↘ U.1.toScheme := by
  have h : Spec.map (symbolCoordinates U c).toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) =
        Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (symbolCoordinates_functionSymbol U c)))
  have h' : (affineSpaceIso U c).hom = AffineSpace.map _ U.2.isoSpec.hom ≫
    (AffineSpace.SpecIso _ Γ(X.left, U.1)).hom ≫
      Spec.map (symbolCoordinates U c).toCommRingCatIso.hom := rfl
  rw [h', Category.assoc, Category.assoc, reassoc_of% h, ← AffineSpace.SpecIso_inv_over_assoc,
    Iso.hom_inv_id_assoc, AffineSpace.map_over_assoc, Iso.hom_inv_id, Category.comp_id]

/-- With coordinates the part of the cotangent bundle over an affine open is the affine space over
it. -/
theorem isPullback_affineSpaceIso (hX : (functionSymbols X).Coequifibered) :
    IsPullback ((affineSpaceIso U c).hom ≫ cotangentChartHom X U)
      (𝔸(ULift.{u} (Fin n); U.1) ↘ U.1.toScheme) (cotangentProjection X) U.1.ι :=
  (isPullback_cotangentChartHom_of_coequifibered hX U).of_iso' (affineSpaceIso U c) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
    ((affineSpaceIso_hom_comp U c).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

include c in
/-- The fibre of the cotangent bundle over a point with `n` coordinates around it is affine
`n`-space over the residue field. -/
theorem exists_isPullback_fibre (hX : (functionSymbols X).Coequifibered) {x : X.left}
    (hx : x ∈ U.1) :
    ∃ f : 𝔸(ULift.{u} (Fin n); Spec (X.left.residueField x)) ⟶ cotangentBundle X,
      IsPullback f (𝔸(ULift.{u} (Fin n); Spec (X.left.residueField x)) ↘ _)
        (cotangentProjection X) (X.left.fromSpecResidueField x) := by
  let g := IsOpenImmersion.lift U.1.ι (X.left.fromSpecResidueField x) (by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.2 hx)
  have h := (AffineSpace.isPullback_map (n := ULift.{u} (Fin n)) g).paste_horiz
    (isPullback_affineSpaceIso U c hX)
  rw [IsOpenImmersion.lift_fac] at h
  exact ⟨_, h⟩

end FurtherNotions.CotangentBundle
