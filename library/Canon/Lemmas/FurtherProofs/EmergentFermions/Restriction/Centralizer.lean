/-
The Drinfeld centre of the fusion 2-category of a centralizer.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.IsDrinfeldCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.BraidedSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Unique
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanLifts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanModel

/-!
# Nondegenerate point particles do not change the Drinfeld centre

Let `C` and `D` be connected fusion 2-categories, `N` a nondegenerate fusion subcategory of the
endomorphisms of the unit of `C`, and let the endomorphisms of the unit of `D` be the centralizer
of `N`. Then `C` and `D` have the same Drinfeld centre.

* `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_of_centralizer`: from `C` to `D`.
* `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_of_isCentralizer`: from `D` to `C`.
-/

universe w₀ w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits TensorCat HigherFusion

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [IsFusion k (EndMonoidal MC.tensorUnit.unit)]
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k N]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]

/-- The Drinfeld centre of a connected fusion 2-category is that of the connected fusion 2-category
of the centralizer of a nondegenerate fusion subcategory. -/
theorem isLinearDrinfeldCentre_of_centralizer (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hD : IsFusionTwoCategory k MD)
    (hconn' : ∀ d : D, ¬ IsZero (𝟙 d) → ∃ f : MD.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (θ' : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
    (φ : EndMonoidal MD.tensorUnit.unit ⥤ EndMonoidal MC.tensorUnit.unit)
    (hφ : letI := UnitBraiding.endSwapBraided MD.tensorUnit θ'
      letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      Nonempty φ.Braided)
    (hφk : φ.Additive ∧ φ.Linear k) [φ.Full] [φ.Faithful]
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      φ.essImage = centralizer N)
    (hZ : IsLinearDrinfeldCentre Br k MC) : IsLinearDrinfeldCentre Br k MD := by
  obtain ⟨hMZ, -, K, hK, hKl⟩ := hZ
  have := hC.isLinear.toLocallyLinear
  have hf := hC.isFiniteSemisimpleTwoCategory
  let := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have : MonoidalPreadditive (EndMonoidal MC.tensorUnit.unit) := monoidalPreadditive_end k _
  have : IsFusionSubcategory k (centralizer N) := IsThickMonoidal.isFusionSubcategory k _
  have hid (a b : M) : IsIdempotentComplete (a ⟶ b) := by
    have := (hf.isFiniteSemisimple a b).1
    infer_instance
  choose r _ _ using HigherFusion.Reduction.exists_pointRetraction_of_connected hf
    MC.tensorUnit.unit hconn
  obtain ⟨u, hι, hu⟩ := exists_unitBraiding r hid K
  obtain ⟨m, hm, hp⟩ := exists_lifts hC hconn θ N (centralizer N) hN rfl u
    (hu.imp fun γ h p _ => h p trivial) K (hι.imp fun γ h p _ => h p trivial)
  have hl := (span (centralizer N)).isLinear_monoidal k hC.isLinear
  have := hl.toLocallyLinear
  exact isLinearDrinfeldCentre_of_areMonoidallyEquivalent k
    (areMonoidallyEquivalent_span (centralizer N) hC θ hD hconn' θ' φ hφ hφk hS)
    ⟨hMZ, hl, hm.central, isDrinfeldCentre_central θ N (centralizer N) hC hconn hN rfl u hK hm hp,
      ⟨fun X Y => ⟨fun {f g η η'} => Restriction.Cell.ext (hKl.additive X Y).map_add⟩,
        fun X Y => ⟨fun {f g} η c => Restriction.Cell.ext ((hKl.linear X Y).map_smul η c)⟩⟩⟩

/-- The Drinfeld centre of the connected fusion 2-category of the centralizer of a nondegenerate
fusion subcategory of the point particles of `C` is that of `C`. -/
theorem isLinearDrinfeldCentre_of_isCentralizer (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hD : IsFusionTwoCategory k MD)
    (hconn' : ∀ d : D, ¬ IsZero (𝟙 d) → ∃ f : MD.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (θ' : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
    (φ : EndMonoidal MD.tensorUnit.unit ⥤ EndMonoidal MC.tensorUnit.unit)
    (hφ : letI := UnitBraiding.endSwapBraided MD.tensorUnit θ'
      letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      Nonempty φ.Braided)
    (hφk : φ.Additive ∧ φ.Linear k) [φ.Full] [φ.Faithful]
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      φ.essImage = centralizer N)
    (hZ : IsLinearDrinfeldCentre Br k MD) : IsLinearDrinfeldCentre Br k MC := by
  have L := centreLaws_of_connected hC hconn
  have L' := centreLaws_of_connected hD hconn'
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  let _ := preadditiveHalfBraided hD.isLinear
  let _ := linearHalfBraided hD.isLinear
  have := locallyLinear_halfBraided hD.isLinear
  have h := isLinearDrinfeldCentre_of_centralizer θ N hC hconn hN hD hconn' θ' φ hφ hφk hS
    (L.isLinearDrinfeldCentre hC.isLinear)
  exact L.isLinearDrinfeldCentre_of_areBraidedEquivalent k hC.isLinear
    (areBraidedEquivalent_of_common k (L'.areBraidedEquivalent k hD.isLinear hZ)
      (L'.areBraidedEquivalent k hD.isLinear h))

end FurtherProofs.EmergentFermions
