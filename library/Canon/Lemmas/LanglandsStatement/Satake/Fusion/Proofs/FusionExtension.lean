import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.ExtensionSums
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.ExteriorSum
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.SolutionSheaf
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.SummandExtension
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.UniqueExtension
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.SheafSections
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.BundleImages

/-!
# The fusion product is an intermediate extension

Let `F` and `G` be the D-modules on the Grassmannian `Gr_{T,X}` of a torus that belong to objects
`A` and `B` of the Satake category.  Their exterior product over the pairs of different points of
the curve has an intermediate extension `j_!*(F ⊠ G)` to `Gr_{T,X²}`, which is unique, and the sheaf
of its solutions, the maps to the structure sheaf `O[-2]`, is the fusion product of `A` and `B`.
Such `F` and `G` exist for all `A` and `B` (`LanglandsStatement.exists_isSpreadOverCurve`).

## Main results

* `LanglandsStatement.exists_isIntermediateExtensionFrom_isExteriorProduct` and
  `LanglandsStatement.nonempty_iso_of_isExteriorProduct`: existence and uniqueness.
* `LanglandsStatement.nonempty_mapsPresheaf_iso_fusionProduct`: the sheaf of its solutions.
* `LanglandsStatement.exists_iso_forall_isFusionProductSection_iff`: its sections.
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry SSet Limits DerivedGeometry InfinityCat Opposite
open AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry.ClassicalPrestack TopologicalSpace
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh sheafClass_eq_iff)
open ClassicalLanglands.CurveBridge (quasiCompact_of_isSeparated)
open LanglandsSatake.Torus MonoidalCategory
open SatakeTheory (StableHomotopy)
open SatakeTheory.CoarseFunctor (unitObject)
open SatakeTheory.MainEquivalence (isShift_shift)

namespace LanglandsStatement

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {A B : TorusSatakeCat k M}

variable (X A B) in
/-- A finite sum of pushforwards along sections has all the properties. -/
theorem exists_isIntermediateExtensionFrom_iso :
    ∃ N : StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham),
      (∀ F G, IsSpreadOverCurve A F → IsSpreadOverCurve B G → IsExteriorProduct F G N.as.as) ∧
      IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N.as.as ∧
      Nonempty (mapsPresheaf N ((unitObject _)⟦(-2 : ℤ)⟧) ≅ (fusionProduct X A B).obj) := by
  let d (q : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M) : ℕ := Module.finrank k
    ((TorusSatakeCat.stalks.obj A) q.1 ⊗ (TorusSatakeCat.stalks.obj B) q.2 : ModuleCat.{u} k)
  have : Finite (Σ q, Fin (d q)) := finite_sigma_tensor_stalks A B
  have := Fintype.ofFinite (Σ q, Fin (d q))
  choose s hs using fun i : Σ q, Fin (d q) => exists_isFusionSection X i.1.1 i.1.2
  choose S O N h₁ h₂ h₃ h₄ h₅ using fun i => exists_isIntermediateExtensionFrom (s i)
  obtain ⟨b, ⟨hb⟩⟩ := exists_isBilimit N
  have hd (q) : Nat.card {i : Σ q, Fin (d q) // i.1 = q} = d q :=
    (Nat.card_congr (Equiv.sigmaSubtype q)).trans (Nat.card_fin _)
  exact ⟨b.pt, fun F G hF hG => isExteriorProduct_of_isBilimit hb hF hG hd fun i =>
      ⟨_, _, _, hs i, h₁ i, h₂ i, h₃ i, h₄ i⟩,
    isIntermediateExtensionFrom_of_isBilimit hb h₅,
    nonempty_mapsPresheaf_iso hd hb (isShift_shift (unitObject _) _) fun i =>
      ⟨_, _, _, hs i, h₁ i, h₂ i, h₃ i, h₄ i⟩⟩

variable {F : (QCoh (curvePrestack M X ⟨false⟩).deRham : SSet.{u + 1}) _⦋0⦌}
  {G : (QCoh (curvePrestack M X ⟨true⟩).deRham : SSet.{u + 1}) _⦋0⦌}
  {N N' : (QCoh (pairPrestack M X).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The exterior product has an intermediate extension** to `Gr_{T,X²}`. -/
theorem exists_isIntermediateExtensionFrom_isExteriorProduct (hF : IsSpreadOverCurve A F)
    (hG : IsSpreadOverCurve B G) :
    ∃ N, IsExteriorProduct F G N ∧
      IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N :=
  let ⟨N, h, h', _⟩ := exists_isIntermediateExtensionFrom_iso X A B
  ⟨N.as.as, h F G hF hG, h'⟩

omit [Module.Free ℤ M] in
/-- **The intermediate extension of an exterior product is unique.** -/
theorem nonempty_iso_of_isExteriorProduct (h : IsExteriorProduct F G N)
    (h' : IsExteriorProduct F G N')
    (hN : IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N)
    (hN' : IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N') :
    Nonempty (hoObj N ≅ hoObj N') := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain rfl := (BeilinsonDrinfeldGrassmannian.existsUnique_isFactorisation (X := X)
    (G := torusScheme k M) (φ := (id : ULift.{u} Bool → _))).unique hc hc'
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := quasiCompact_of_isSeparated X.hom
  obtain ⟨e⟩ := sheafClass_eq_iff.1 ((SatakeTheory.isTensorOf_pair_iff_sheafClass.1 h).trans
    (SatakeTheory.isTensorOf_pair_iff_sheafClass.1 h').symm)
  exact (hN.existsUnique_mapIso_separatedι_eq hN' e).exists.nonempty

/-- **The fusion product is the intermediate extension of the exterior product**, given by the sheaf
of its solutions: the maps to the structure sheaf. -/
theorem nonempty_mapsPresheaf_iso_fusionProduct (hF : IsSpreadOverCurve A F)
    (hG : IsSpreadOverCurve B G) (hN : IsExteriorProduct F G N)
    (hN' : IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N) :
    Nonempty (mapsPresheaf (hoObj N) ((unitObject _)⟦(-2 : ℤ)⟧) ≅ (fusionProduct X A B).obj) := by
  obtain ⟨N', h, h', ⟨e⟩⟩ := exists_isIntermediateExtensionFrom_iso X A B
  obtain ⟨i⟩ := nonempty_iso_of_isExteriorProduct hN (h F G hF hG) hN' h'
  exact ⟨mapsPresheafIso i (Iso.refl _) ≪≫ e⟩

/-- **The sections of the fusion product** are the solutions of the intermediate extension of the
exterior product. -/
theorem exists_iso_forall_isFusionProductSection_iff (hF : IsSpreadOverCurve A F)
    (hG : IsSpreadOverCurve B G) (hN : IsExteriorProduct F G N)
    (hN' : IsIntermediateExtensionFrom (pairPrestack M X) (rationalPoints (equalPairs M X)) N) :
    ∃ e : mapsPresheaf (hoObj N) ((unitObject _)⟦(-2 : ℤ)⟧) ≅ (fusionProduct X A B).obj,
      ∀ (V : Opens (PairPoint M X)) (f : PairPoint M X → pairCohomology A B),
        IsFusionProductSection A B f V ↔
          ∃ m, ∀ y : V, f y = fusionValue ((e.hom.app (op V)).hom m) y :=
  (nonempty_mapsPresheaf_iso_fusionProduct hF hG hN hN').elim fun e =>
    ⟨e, fun _ _ => isFusionProductSection_iff_exists e⟩

end LanglandsStatement

end
