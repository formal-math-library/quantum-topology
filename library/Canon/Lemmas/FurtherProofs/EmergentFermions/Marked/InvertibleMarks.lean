/-
Invertible objects have involutive cells.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveSign
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Anticommuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.InvertibleObject

/-!
# Involutive cells at invertible objects

Let `s` be an involution of the unit such that every simple endomorphism of the unit is isomorphic
to the identity or to `s`. An invertible object passes `s` as a simple endomorphism of the unit that
is not the identity, so there is a cell over `s` at it, and a multiple of this cell is involutive.

## Main results

* `FurtherProofs.EmergentFermions.exists_isInvolutive_of_cellAt`: a multiple of a cell is
  involutive.
* `FurtherProofs.EmergentFermions.exists_isInvolutive_of_invertible`: involutive cells at
  invertible objects.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- If there is a cell over an involution of `X` at `y` then there is an involutive one, when the
2-endomorphisms of the identity of `X ⊗ y` are the scalars. -/
theorem exists_isInvolutive_of_cellAt (hD : MD.IsLinear k) {X : HalfBraided MD} {s : X.obj ⟶ X.obj}
    (μ : s ≫ s ≅ 𝟙 X.obj) {y : D}
    (hy : ∀ φ : 𝟙 (MD.tensorObj X.obj y) ⟶ 𝟙 (MD.tensorObj X.obj y), ∃ c : k, φ = c • 𝟙 _)
    (κ₀ : CellAt X.braiding.app X.braiding.app s y) :
    ∃ κ : CellAt X.braiding.app X.braiding.app s y, IsInvolutive μ κ := by
  have := hD.toLocallyLinear
  have hs : Bicategory.IsEquivalence s := ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩
  have hX : Bicategory.IsEquivalence (X.braiding.app y) := by
    obtain ⟨E, hE⟩ := X.braiding.isEquivalence y
    exact (show Bicategory.IsEquivalence (X.braiding.braid.app y) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  let i : MD.tensorHom (s ≫ s) (𝟙 y) ≫ X.braiding.app y ≅
      X.braiding.app y ≫ MD.tensorHom (𝟙 y) (𝟙 X.obj) :=
    compCellAt κ₀ κ₀ ≪≫ whiskerLeftIso _ ((tensorLeftBy MD.toTensorAssociator y).map₂Iso μ)
  let j : MD.tensorHom (s ≫ s) (𝟙 y) ≫ X.braiding.app y ≅
      X.braiding.app y ≫ MD.tensorHom (𝟙 y) (𝟙 X.obj) :=
    whiskerRightIso ((tensorRightBy MD.toTensorAssociator y).map₂Iso μ) _ ≪≫
      idCell X.braiding.app y
  obtain ⟨c, hc⟩ := exists_eq_smul_of_isEquivalence
    ((SymBicatGeneral.isEquivalence_tensorHom _ (hs.comp hs) (.id y)).comp hX) hy i j
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  by_cases ha : a = 0
  · have hj : j.hom = 0 := by rw [hc, ha, mul_zero, zero_smul]
    have hi : i.hom = 0 := by rw [← Category.comp_id i.hom, ← j.inv_hom_id, hj]; simp
    exact ⟨κ₀, hj.trans hi.symm⟩
  · let κ : CellAt X.braiding.app X.braiding.app s y :=
      ⟨a • κ₀.hom, a⁻¹ • κ₀.inv, by simp [smul_smul, ha], by simp [smul_smul, ha]⟩
    have h₃ : (compCellAt κ κ).hom = (a * a) • (compCellAt κ₀ κ₀).hom := by
      simp only [κ, compCellAt, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, smul_smul]
    refine ⟨κ, hc.trans ?_⟩
    rw [h₃, Linear.smul_comp]
    rfl

/-- **Invertible objects have involutive cells.** -/
theorem exists_isInvolutive_of_invertible (hD : IsFusionTwoCategory k MD) {U : CentreUnit MD}
    {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
    (hs : IsEmpty (s ≅ 𝟙 _)) (hs' : ∀ t : (unitBraided U).obj ⟶ (unitBraided U).obj, Simple t →
      Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s))
    {y y' : D} (e : Bicategory.Equivalence (MD.tensorObj y y') MD.tensorUnit.unit)
    (e' : Bicategory.Equivalence (MD.tensorObj y' y) MD.tensorUnit.unit) :
    ∃ κ : CellAt U.braiding.app U.braiding.app s y, IsInvolutive μ κ := by
  have := hD.isLinear.toLocallyLinear
  have : Simple (𝟙 MD.tensorUnit.unit) := hD.simple_unit
  have h₁ : Equivalent D MD.tensorUnit.unit (MD.tensorObj y y') :=
    ⟨e.inv, e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
  have h₂ : Equivalent D MD.tensorUnit.unit (MD.tensorObj y' y) :=
    ⟨e'.inv, e'.hom, ⟨e'.counit.symm⟩, ⟨e'.unit.symm⟩⟩
  have hR := isEquivalence_tensorRightBy MD h₁ h₂ MD.tensorUnit.unit MD.tensorUnit.unit
  have hL := isEquivalence_tensorLeftBy MD h₁ h₂ MD.tensorUnit.unit MD.tensorUnit.unit
  obtain ⟨f, ⟨η⟩, ⟨θ⟩⟩ : Bicategory.IsEquivalence (U.braiding.app y) := by
    obtain ⟨E, hE⟩ := U.braiding.isEquivalence y
    exact (show Bicategory.IsEquivalence (U.braiding.braid.app y) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  let Φ := (tensorRightBy MD.toTensorAssociator y).mapFunctor MD.tensorUnit.unit
    MD.tensorUnit.unit ⋙ postcomp _ (U.braiding.app y)
  let Ψ := (tensorLeftBy MD.toTensorAssociator y).mapFunctor MD.tensorUnit.unit
    MD.tensorUnit.unit ⋙ precomp _ (U.braiding.app y)
  have hΦ : Φ.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hR
    (postcompEquivalenceOfIso η θ _).isEquivalence_functor
  have hΨ : Ψ.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hL
    (Reduction.isEquivalence_precomp ⟨f, ⟨η⟩, ⟨θ⟩⟩)
  have : Simple s := simple_of_isEquivalence ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩
  obtain ⟨κ₀⟩ : Nonempty (CellAt U.braiding.app U.braiding.app s y) := by
    let i : Ψ.obj (Ψ.objPreimage (Φ.obj s)) ≅ Φ.obj s := Ψ.objObjPreimageIso _
    rcases hs' _ ((simple_obj_iff Ψ _).1 (@Simple.of_iso _ _ _ _ _ (simple_obj Φ s) i)) with
      ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩
    · exact (hs.false (Φ.preimageIso (i.symm ≪≫ Ψ.mapIso j ≪≫
        (idCell U.braiding.app y).symm))).elim
    · exact ⟨i.symm ≪≫ Ψ.mapIso j⟩
  have hM := hD.isFiniteSemisimpleTwoCategory
  have : Simple (𝟙 (MD.tensorObj MD.tensorUnit.unit y)) :=
    @Simple.of_iso _ _ _ _ _ (simple_obj ((tensorRightBy MD.toTensorAssociator y).mapFunctor
      MD.tensorUnit.unit MD.tensorUnit.unit) (𝟙 _)) (MD.tensorIdIso _ y).symm
  exact exists_isInvolutive_of_cellAt (X := unitBraided U) hD.isLinear μ
    (SemisimpleAbelian.exists_smul_id_of_division k
      (fun _ => (eq_or_ne _ 0).imp_right (hM.isFiniteSemisimple _ _).isIso_of_ne_zero)
      ((hM.isFiniteSemisimple _ _).2.1 _ _)) κ₀

end FurtherProofs.EmergentFermions
