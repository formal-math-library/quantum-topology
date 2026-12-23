/-
Fusion 2-categories from the data of a fermion.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ScalarEnd
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SmallBraided
import Canon.Lemmas.FurtherNotions.Presemisimple.SimpleIdentity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.ConnectedModel
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.InvertibleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Push
import Canon.Lemmas.FurtherProofs.EmergentFermions.LiftHom.Fusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Unit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedSemisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SimpleGraded
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Steps
import Canon.Lemmas.TensorCat.Functor

/-!
# All data of a fermion present a fusion 2-category

The delooping of a datum over an Ising category consists of the labelled units among the graded
objects of a connected fusion 2-category. Its monoidal structure passes to all graded objects, which
are a fusion 2-category.

* `FurtherProofs.EmergentFermions.exists_fusionTwoCategory_of_delooping`: for any monoidal
  structure on the delooping with the usual tensor product and unit.
* `FurtherProofs.EmergentFermions.exists_fusionTwoCategory`: for the data.
-/

universe w₀ w w₁ v u

open CategoryTheory Bicategory Limits TensorCat HigherFusion HigherFusion.Reduction
open FurtherNotions.Presemisimple
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Simple

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  [∀ a b : M, Preadditive (a ⟶ b)] {k : Type w₀} [Field k] [IsAlgClosed k]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- The unit of a finite semisimple restriction of a fusion 2-category is simple. -/
theorem simple_restriction_unit (hC : IsFusionTwoCategory k MC) (R : Restriction.{w} MC)
    (hR : Linear.IsFiniteSemisimple k (R.monoidal.tensorUnit.unit ⟶ R.monoidal.tensorUnit.unit)) :
    Simple (𝟙 R.monoidal.tensorUnit.unit) := by
  have := hC.isLinear.toLocallyLinear
  have := hC.simple_unit
  have := hR.1
  refine IsPresemisimple.simple_of_end_scalar k (fun h => ?_) fun φ => ?_
  · exact id_nonzero (𝟙 MC.tensorUnit.unit)
      (congrArg Restriction.Cell.val ((IsZero.iff_id_eq_zero _).1 h))
  · have hs := hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple MC.tensorUnit.unit
      MC.tensorUnit.unit
    have := hs.2.1 (𝟙 MC.tensorUnit.unit) (𝟙 MC.tensorUnit.unit)
    have h0 := id_nonzero (𝟙 MC.tensorUnit.unit)
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 (finrank_endomorphism_eq_one k
      fun f => ⟨fun _ hf => h0 ((cancel_epi f).1 (by simp [hf])), hs.isIso_of_ne_zero⟩)
        (Restriction.Cell.val φ)
    exact ⟨r, Restriction.Cell.ext hr.symm⟩

end Simple

section Delooping

variable {E : Type 1} [Category.{0} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [TensorCat.IsFusion ℂ E]
  {F : FermionLines E} {K : Type} [Group K] [Finite K] {c : CentralInvolution K}

/-- Over an Ising category a monoidal structure on the delooping, with the usual tensor product and
unit, extends to a fusion 2-category. -/
theorem exists_fusionTwoCategory_of_delooping (hF : F.IsIsing) (hc : c.elt ≠ 1)
    (MB : MonoidalBicategory (FermionDelooping F c))
    (hT : MB.tensor = StepDelooping.tensor (F.steps c)) (hU : MB.tensorUnit.unit = ⟨1⟩) :
    ∃ (D : Type 1) (_ : Bicategory.{0, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (MD : MonoidalBicategory D),
      IsFusionTwoCategory ℂ MD ∧ ∃ H : MonoidalHomomorphism MB MD,
        (∀ x y, (H.toPseudofunctor.mapFunctor x y).IsEquivalence) ∧
          H.toPseudofunctor.IsLinear ℂ ∧
          ∀ X : D, Simple (𝟙 X) → ∃ x, Nonempty (Bicategory.Equivalence X (H.obj x)) := by
  obtain ⟨B₀, _, _, _, _, _, hB₀, Q, iQ, hQ, hQe⟩ := exists_isBraidedEquivalent_small ℂ E
  obtain ⟨C, _, _, _, MC, hC, -, Φ₀, iΦ₀, hΦ₀e, hΦ₀, hΦ₀b⟩ := exists_connected_of_isFusion ℂ B₀
  have := hC.isLinear.toLocallyLinear
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  -- the equivalence with the endomorphisms of the unit
  obtain ⟨Φ, iΦ, hΦe, hΦa, hΦl, hβ⟩ : ∃ (Φ : E ⥤ EndMonoidal MC.tensorUnit.unit) (_ : Φ.Monoidal),
      Φ.IsEquivalence ∧ Φ.Additive ∧ Φ.Linear ℂ ∧ ∀ X Y : E,
        Functor.LaxMonoidal.μ Φ X Y ≫ Φ.map (BraidedCategory.braiding X Y).hom =
          (MC.tensorUnit.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ Functor.LaxMonoidal.μ Φ Y X := by
    let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
    let _ : Φ₀.Braided := ⟨hΦ₀b θ⟩
    let e := Q.asEquivalence
    let _ : e.functor.Braided := iQ
    let _ := inverseBraided e
    have : e.functor.Additive := hQ.1
    have : e.functor.Linear ℂ := hQ.2.1
    have : e.inverse.Additive := e.inverse_additive
    have : e.inverse.Linear ℂ := e.inverseLinear ℂ
    have := hΦ₀.1
    have := hΦ₀.2.1
    exact ⟨e.inverse ⋙ Φ₀, inferInstance, inferInstance, inferInstance, inferInstance,
      fun X Y => Functor.LaxBraided.braided (F := e.inverse ⋙ Φ₀) X Y⟩
  -- the graded objects
  have := F.isAdditive_steps c hc
  have := F.hasDuals_steps c
  have := StepRelation.isAdditive_map Φ (F.steps c)
  have := StepRelation.hasDuals_map Φ (F.steps c)
  let G := graded ((F.steps c).map Φ) hC.isLinear
  have hl : G.monoidal.IsLinear ℂ := G.isLinear_monoidal ℂ hC.isLinear
  have := hl.toLocallyLinear
  have hf : IsFiniteSemisimpleTwoCategory G.Obj ℂ := isFiniteSemisimpleTwoCategory_graded _ hC
  have (a b : G.Obj) := (hf.isFiniteSemisimple a b).1
  let J := labelling hC.isLinear (F.steps c) Φ
  have hJe (x y) : (J.mapFunctor x y).IsEquivalence :=
    isEquivalence_labelling_mapFunctor hC.isLinear (F.steps c) Φ x y
  have hJl : J.IsLinear ℂ := isLinear_labelling hC.isLinear (F.steps c) Φ
  have hJ := exists_cover_labelling hC.isLinear (F.steps c) Φ
  -- the monoidal structure
  obtain ⟨χ⟩ : Nonempty (Bicategory.Equivalence ((J.prod J).comp G.monoidal.tensor)
      (MB.tensor.comp J)) := by
    rw [hT]
    obtain ⟨e, -⟩ := (isEquivalence_iff_exists_equivalence _).1
      (isEquivalence_labellingComparison hC.isLinear (F.steps c) Φ θ hβ)
    exact ⟨e⟩
  obtain ⟨MN, -, hu, hMN, H, hH⟩ :=
    exists_pushed_monoidalBicategory (MB := MB) hl (fun _ _ => inferInstance) hJ χ
  have hl' : H.toPseudofunctor.IsLinear ℂ := by
    rw [hH]
    exact hJl
  have ht (x y) : MB.tensorObj x y = ⟨x.elt * y.elt⟩ := congrArg (fun T => T.obj (x, y)) hT
  have hN : IsFusionTwoCategory ℂ MN := by
    refine isFusionTwoCategory_of_cover hMN hf ?_ H (hH ▸ hJ) fun x => ⟨⟨x.elt⁻¹⟩, ?_⟩
    · rw [hu]
      exact simple_restriction_unit hC G (hf.isFiniteSemisimple _ _)
    · rw [hU, ht, ht, mul_inv_cancel, inv_mul_cancel]
      exact ⟨⟨.id _⟩, ⟨.id _⟩⟩
  -- the universe
  obtain ⟨D, _, _, _, MD, hD, L, hL⟩ := exists_lift.{1, 0, 0, 0, 1} hN
  obtain ⟨hLo, hLe⟩ := hL.isEquivalence.isBiequivalence
  refine ⟨D, _, _, _, MD, hD, MonoidalHomomorphism.ofData
    (SymBicatComp.compMonoidal H.toMonoidalHomomorphismData L.toMonoidalHomomorphismData)
    (MonoidalHomomorphismData.compMonoidal_hta1 _ _ H.hta1 L.hta1)
    (MonoidalHomomorphismData.compMonoidal_hta2 _ _ H.hta2 L.hta2), fun x y => ?_,
    ⟨fun x y => ?_, fun x y => ?_⟩, fun X hX => ?_⟩
  · have : (H.mapFunctor x y).IsEquivalence := hH ▸ hJe x y
    have := hLe (H.obj x) (H.obj y)
    exact inferInstanceAs (H.mapFunctor x y ⋙ L.mapFunctor (H.obj x) (H.obj y)).IsEquivalence
  · have : (H.mapFunctor x y).Additive := hl'.additive x y
    have := hL.isLinear.additive (H.obj x) (H.obj y)
    exact inferInstanceAs (H.mapFunctor x y ⋙ L.mapFunctor (H.obj x) (H.obj y)).Additive
  · have : Functor.Linear ℂ (H.mapFunctor x y) := hl'.linear x y
    have := hL.isLinear.linear (H.obj x) (H.obj y)
    exact inferInstanceAs
      (Functor.Linear ℂ (H.mapFunctor x y ⋙ L.mapFunctor (H.obj x) (H.obj y)))
  · obtain ⟨Y, ⟨e⟩⟩ := hLo X
    have := hLe Y Y
    have hY : Simple (𝟙 Y) := (simple_obj_iff (L.mapFunctor Y Y) (𝟙 Y)).1 <|
      (Simple.iff_of_iso (L.mapId Y)).2 <| (simple_id_iff_of_equivalent
        ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩).2 hX
    obtain ⟨x, ⟨e'⟩⟩ := exists_equivalence_labelled F c hC Φ hF hc Y hY
    have hx : H.obj ⟨x⟩ = labelled hC.isLinear (F.steps c) Φ x := congrArg (fun J => J.obj ⟨x⟩) hH
    rw [← hx] at e'
    have he : Bicategory.IsEquivalence e.inv := ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
    obtain ⟨E, -⟩ := (isEquivalence_iff_exists_equivalence _).1
      (he.comp (isEquivalence_map L.toPseudofunctor ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩))
    exact ⟨⟨x⟩, ⟨E⟩⟩

end Delooping

/-- **All data of a fermion present a fusion 2-category.** -/
theorem exists_fusionTwoCategory {E : Type 1} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
    [TensorCat.IsFusion ℂ E] {F : FermionLines E} (P : LineCrossing F) (d : FermionDatum)
    (hF : F.IsIsing) :
    ∃ (D : Type 1) (_ : Bicategory.{0, 1} D) (_ : ∀ a b : D, Preadditive (a ⟶ b))
      (_ : ∀ a b : D, Linear ℂ (a ⟶ b)) (MD : MonoidalBicategory D),
      IsFusionTwoCategory ℂ MD ∧ Nonempty (d.Presentation P MD) := by
  obtain ⟨D, _, _, _, MD, hD, H, he, hl, hs⟩ := exists_fusionTwoCategory_of_delooping hF d.ne_one
    (monoidalOfUnit (d.associahedron P) (FermionDelooping.tensorUnit P d.cochain)) rfl rfl
  exact ⟨D, _, _, _, MD, hD, ⟨{
    functor := H.toPseudofunctor
    isEquivalence_mapFunctor := he
    locallyLinear := ⟨fun _ _ => (hl.additive _ _).map_add, fun r η => (hl.linear _ _).map_smul η r⟩
    χ := H.χ
    ω := H.ω
    ω_naturality := H.ω_naturality
    hta1 := H.hta1
    unit := H.ι
    exists_equivalence := hs }⟩⟩

end FurtherProofs.EmergentFermions
