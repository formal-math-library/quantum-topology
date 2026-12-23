import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.MarkedComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveSign
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Lifts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Odd
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.AbsorbingBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ModelMarks
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PullbackHomomorphism

/-!
# Marks of the objects of a model

Let a fermion datum present a fusion 2-category whose unit has a fermion. By the half-braiding of
the unit, each object of the model has two marks over the fermion, which lie over the cells of the
fermion in the model. Hence a 1-morphism commutes with the marks if and only if it comes from the
marked datum, and the deck element is the unit with the odd mark.

## Main results

* `FurtherProofs.EmergentFermions.exists_presentedMarks_over`: the marks, numbered by bits.
* `FurtherProofs.EmergentFermions.monoidalLifts_presentedMarks`: the homomorphism of the marked
  datum lifts to the marked objects.
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

section Marks

open FermionDelooping

variable (hF : F.IsIsing) (hd : d.IsNormal) (hD : IsFusionTwoCategory ℂ MD)
  (p : d.Presentation P MD) {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)

section Over

variable {e : MD.tensorUnit.unit ⟶ p.functor.obj ⟨1⟩} (he : Bicategory.IsEquivalence e)
  {sq : BraidSquares p.homomorphism.toMonoidalHomomorphismData e
    (strictCells P hd.cochain.isTrivialAt_one).app U.braiding.app}
  (hn : SquaresNatural sq (strictCells P hd.cochain.isTrivialAt_one).squares U.braiding.squares)
  (hm : SquaresMonoidal sq (strictCells P hd.cochain.isTrivialAt_one).monoidality
    U.braiding.monoidality) (nf : s ≫ e ≅ e ≫ p.functor.map (loop F ⟨1⟩))
include hF he hn hm

/-- The marks of the objects of the model lie over the cells of the fermion. -/
theorem exists_presentedMarks_over :
    ∃ q : ∀ (k : d.group) (_ : ZMod 2), (marked μ).Mark (p.functor.obj ⟨k⟩),
      (∀ k b, CellAtOver sq sq nf (𝟙 _) (q k b).1
        (loopCell P hd.cochain.isTrivialAt_one (fun _ => b) ⟨k⟩)) ∧
      (∀ k l b b' (f : (⟨k⟩ : FermionDelooping F d.involution) ⟶ ⟨l⟩),
        (marked μ).Mem (q k b) (q l b') (p.functor.map f) ↔
          F.HasCharge (b + b') (StepDelooping.Hom.obj f)) ∧
      ∀ k l b b', (marked μ).Mem ((marked μ).tensorMark (q k b) (q l b'))
        (q (k * l) (b + b' + d.cochain.twist k l)) (p.χ.hom.app (⟨k⟩, ⟨l⟩)) := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  let H := p.homomorphism.toMonoidalHomomorphismData
  have : ∀ a b, (H.mapFunctor a b).IsEquivalence := p.isEquivalence_mapFunctor
  let ν := H.toPseudofunctor.reflect₂Iso he (H.toPseudofunctor.compOver nf nf)
    (H.toPseudofunctor.idOver e) μ
  have hν : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver nf nf)
      (H.toPseudofunctor.idOver e) μ.hom ν.hom := H.toPseudofunctor.overCell_reflect₂ he _ _ _
  let hu := hd.cochain.isTrivialAt_one
  let c (k : d.group) (b : ZMod 2) := loopCell P hu (fun _ => b) ⟨k⟩
  choose q hq using fun k b => exists_cellAtOver sq sq nf he (.id (H.obj ⟨k⟩)) (c k b)
  refine ⟨fun k b => ⟨q k b, (hq k b).isInvolutive he hν (.id _) (isInvolutive_loopCell hu ν _)⟩,
    hq, fun k l b b' f => ?_, fun k l b b' => ?_⟩
  · let n : H.map f ≫ 𝟙 _ ≅ 𝟙 _ ≫ H.map f := ρ_ _ ≪≫ (λ_ _).symm
    have h₁ : CellsCommute U.braiding.squares U.braiding.squares (H.map f) (q k b) (q l b') ↔
        CellsCommute _ _ f (c k b) (c l b') :=
      ⟨(hq k b).cellsCommute_over he hn hn (.id _) n (hq l b'),
        (hq k b).cellsCommute he hn hn (.id _) (.id _) n (hq l b')⟩
    refine h₁.trans ?_
    by_cases hf : Limits.IsZero (StepDelooping.Hom.obj f)
    · exact iff_of_true ((isZero_tensor_left (isZero_tensor_right _ hf) _).eq_of_src (C := M) _ _)
        (.of_isZero hf)
    · exact cellsCommute_loopCell_iff hu hF d.ne_one hf
  · have hi : Bicategory.IsEquivalence (H.tensorEnd (𝟙 (H.obj ⟨k⟩)) (𝟙 (H.obj ⟨l⟩))) :=
      isEquivalence_tensorEnd (.id _) (.id _)
    obtain ⟨r, hr⟩ := exists_cellAtOver sq sq nf he hi (c (k * l) (b + b' + d.cochain.twist k l))
    have h₁ := (hq k b).cellsPaste he hm hm (.id _) (.id _) (hq l b') hr
      (cellsPaste_loopCell hu hF d.ne_one rfl)
    have h₂ : (passing (unitBraided U) (unitBraided U) s).tensorMark (q k b) (q l b') = r :=
      CellsPaste.unique (exists_cellsPaste _ _ _ _).choose_spec h₁
    let n : H.χApp ⟨k⟩ ⟨l⟩ ≫ 𝟙 _ ≅
        H.tensorEnd (𝟙 (H.obj ⟨k⟩)) (𝟙 (H.obj ⟨l⟩)) ≫ H.map (𝟙 (⟨k * l⟩ : FermionDelooping F _)) :=
      ρ_ _ ≪≫ (H.unitEnd _ _).symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (H.mapId _).symm
    have h₃ : CellsCommute U.braiding.squares U.braiding.squares (H.χApp ⟨k⟩ ⟨l⟩) r
        (q (k * l) (b + b' + d.cochain.twist k l)) :=
      hr.cellsCommute he hn hn hi (.id _) n (hq _ _) ((cellsCommute_loopCell_iff hu hF d.ne_one
        (Simple.not_isZero (MonoidalCategoryStruct.tensorUnit M))).2
          (CharTwo.add_self_eq_zero (b + b' + d.cochain.twist k l) ▸ F.hasCharge_unit))
    rw [← h₂] at h₃
    exact h₃

end Over

include hF hd hD p

/-- The marks of the objects of the model, under the half-braiding of the unit. -/
theorem exists_presentedMarks (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) :
    ∃ q : ∀ (k : d.group) (_ : ZMod 2), (marked μ).Mark (p.functor.obj ⟨k⟩),
      (∀ k l b b' (f : (⟨k⟩ : FermionDelooping F d.involution) ⟶ ⟨l⟩),
        (marked μ).Mem (q k b) (q l b') (p.functor.map f) ↔
          F.HasCharge (b + b') (StepDelooping.Hom.obj f)) ∧
      ∀ k l b b', (marked μ).Mem ((marked μ).tensorMark (q k b) (q l b'))
        (q (k * l) (b + b' + d.cochain.twist k l)) (p.χ.hom.app (⟨k⟩, ⟨l⟩)) := by
  have := hD.simple_unit
  obtain ⟨e, sq, he, hn, hm⟩ := isImage_unitBraided hF hd p U
  obtain ⟨nf⟩ := p.nonempty_over_loop hF he μ hs
  obtain ⟨q, -, hq⟩ := exists_presentedMarks_over hF hd p μ he hn hm nf
  exact ⟨q, hq⟩

end Marks

/-- The involution of the marked elements changes the bit. -/
theorem FermionDatum.bit_shift_marked (hd : d.IsNormal)
    (e : ZMod 2) (g : d.marked.group) :
    (d.marked.involution.shift e g).bit = g.bit + e := by
  obtain rfl | rfl := bit_cases e
  · rw [CentralInvolution.shift_zero, add_zero]
  · rw [CentralInvolution.shift_one]
    change d.cochain.twist 1 1 + 1 + g.bit + d.cochain.twist d.involution.elt g.elt = g.bit + 1
    rw [d.twist_involution_left, hd.cochain.twist_one_left]
    ring

section Presented

variable {p : d.Presentation P MD} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {q : ∀ (k : d.group) (_ : ZMod 2), (marked μ).Mark (p.functor.obj ⟨k⟩)}

/-- The marks of an object differ by a sign. -/
theorem eq_or_eq_neg_of_mark (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD) {k : d.group}
    (κ κ' : (marked μ).Mark (p.functor.obj ⟨k⟩)) : κ'.1 = κ.1 ∨ κ'.1 = negCell κ.1 := by
  have := p.isEquivalence_mapFunctor
  have := hD.isLinear.toLocallyLinear
  have := (FermionDelooping.isFermion_loop hF d.ne_one
    (⟨k⟩ : FermionDelooping F d.involution)).simple_id
  let x := p.functor.obj ⟨k⟩
  have h₁ : Simple (𝟙 x) := @Simple.of_iso _ _ _ _ _
    (simple_obj (p.functor.mapFunctor ⟨k⟩ ⟨k⟩) (𝟙 _)) (p.functor.mapId _).symm
  have : ((Pseudofunctor.id D).mapFunctor x x).IsEquivalence :=
    inferInstanceAs (𝟭 (x ⟶ x)).IsEquivalence
  have h₂ := FurtherTheory.isEquivalence_mapFunctor_of_equivalence MD.tensorUnit.leftUnitor x x
  have : Simple (𝟙 (MD.tensorObj MD.tensorUnit.unit x)) :=
    @Simple.of_iso _ _ _ _ _ (simple_obj ((tensorLeftBy MD.toTensorAssociator
      MD.tensorUnit.unit).mapFunctor _ _) (𝟙 x)) (MD.tensorIdIso _ _).symm
  have hM := hD.isFiniteSemisimpleTwoCategory
  exact eq_or_eq_neg_of_isInvolutive (X := unitBraided U) hD.isLinear
    (SemisimpleAbelian.exists_smul_id_of_division ℂ
      (fun _ => (eq_or_ne _ 0).imp_right (hM.isFiniteSemisimple _ _).isIso_of_ne_zero)
      ((hM.isFiniteSemisimple _ _).2.1 _ _)) κ.2 κ'.2

variable (hq : ∀ k l b b' (f : (⟨k⟩ : FermionDelooping F d.involution) ⟶ ⟨l⟩),
    (marked μ).Mem (q k b) (q l b') (p.functor.map f) ↔
      F.HasCharge (b + b') (StepDelooping.Hom.obj f))

include hq

omit [TensorCat.IsFusion ℂ M] in
/-- The marks, numbered by bits, are marks of the presentation by marked elements. -/
theorem monoidalLifts_presentedMarks (hd : d.IsNormal)
    (hq' : ∀ k l b b', (marked μ).Mem ((marked μ).tensorMark (q k b) (q l b'))
      (q (k * l) (b + b' + d.cochain.twist k l)) (p.χ.hom.app (⟨k⟩, ⟨l⟩))) :
    (marked μ).MonoidalLifts p.markedHomomorphism fun g => q g.elt.elt g.elt.bit := by
  let K := p.markedHomomorphism
  let m (g : FermionDelooping F d.marked.involution) : (marked μ).Mark (K.obj g) :=
    q g.elt.elt g.elt.bit
  have hm {y z : FermionDelooping F d.marked.involution} (f : y ⟶ z) :
      (marked μ).Mem (m y) (m z) (K.map f) := by
    refine (hq _ _ _ _ _).2 ?_
    obtain hf | ⟨e, he, hf⟩ := StepDelooping.Hom.isStep f
    · exact .of_isZero hf
    · have h : y.elt.bit + z.elt.bit = e := by
        rw [hf, FermionDatum.bit_shift_marked hd, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      exact h ▸ he
  have hχ (y z : FermionDelooping F d.marked.involution) : (marked μ).Mem
      ((marked μ).tensorMark (m y) (m z)) (m ((d.marked.monoidal P).tensorObj y z))
        (K.χ.hom.app (y, z)) :=
    (marked μ).comp_mem (hq' _ _ _ _) ((hq _ _ _ _ _).2
      (CharTwo.add_self_eq_zero (y.elt.bit + z.elt.bit + d.cochain.twist _ _) ▸ F.hasCharge_line 0))
  exact monoidalLifts_marked hm hχ

omit [TensorCat.IsFusion ℂ M] in
/-- A 1-morphism that commutes with the marks comes from the marked elements. -/
theorem exists_map_iso_of_mem (hd : d.IsNormal) {g h : FermionDelooping F d.marked.involution}
    {f : p.markedHomomorphism.obj g ⟶ p.markedHomomorphism.obj h}
    (hf : (marked μ).Mem (q g.elt.elt g.elt.bit) (q h.elt.elt h.elt.bit) f) :
    ∃ f' : g ⟶ h, Nonempty (p.markedHomomorphism.map f' ≅ f) := by
  have := p.isEquivalence_mapFunctor
  let G := p.functor.mapFunctor ⟨g.elt.elt⟩ ⟨h.elt.elt⟩
  let f₀ := G.objPreimage f
  let i : p.functor.map f₀ ≅ f := G.objObjPreimageIso f
  have h₁ := (hq _ _ _ _ f₀).1 (CellsCommute.of_iso (X := unitBraided U) (X' := unitBraided U)
    i.symm hf)
  by_cases h₀ : Limits.IsZero (StepDelooping.Hom.obj f₀)
  · exact ⟨⟨_, .inl h₀⟩, ⟨i⟩⟩
  · obtain ⟨e, he, hh⟩ := (StepDelooping.Hom.isStep f₀).resolve_left h₀
    obtain rfl := he.eq h₁ h₀
    refine ⟨⟨_, .inr ⟨_, he, BitExtension.ext ?_ ?_⟩⟩, ⟨i⟩⟩
    · exact hh.trans (CentralInvolution.map_shift d.markedProj rfl _ _).symm
    · rw [FermionDatum.bit_shift_marked hd, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The two bits give different marks. -/
theorem presentedMark_one (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD) (k : d.group) :
    (q k 1).1 = negCell (q k 0).1 := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  refine (eq_or_eq_neg_of_mark hF hD (q k 0) (q k 1)).resolve_left fun h => ?_
  have h₁ := (hq k k 0 0 (𝟙 _)).2 ((add_zero (0 : ZMod 2)).symm ▸ F.hasCharge_unit)
  have h₂ : (marked μ).Mem (q k 0) (q k 1) (p.functor.map (𝟙 _)) := (Subtype.ext h) ▸ h₁
  exact zero_ne_one (F.hasCharge_unit.eq ((hq k k 0 1 (𝟙 _)).1 h₂) (Simple.not_isZero _))

/-- All marks of an object are numbered by bits. -/
theorem exists_eq_presentedMark (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD) {k : d.group}
    (κ : (marked μ).Mark (p.functor.obj ⟨k⟩)) : ∃ b, κ = q k b := by
  obtain h | h := eq_or_eq_neg_of_mark hF hD (q k 0) κ
  · exact ⟨0, Subtype.ext h⟩
  · exact ⟨1, Subtype.ext (h.trans (presentedMark_one hq hF hD k).symm)⟩

omit [TensorCat.IsFusion ℂ M] in
/-- The unit element is the unit with its own mark. -/
theorem mem_presentedMark_one (hd : d.IsNormal)
    (hq' : ∀ k l b b', (marked μ).Mem ((marked μ).tensorMark (q k b) (q l b'))
      (q (k * l) (b + b' + d.cochain.twist k l)) (p.χ.hom.app (⟨k⟩, ⟨l⟩)))
    (e : MD.tensorUnit.unit ⟶ p.functor.obj ⟨1⟩) :
    (marked μ).Mem (marked μ).unitMark (q 1 0) e := by
  have := p.isEquivalence_mapFunctor
  let K := p.markedHomomorphism
  have hι : Bicategory.IsEquivalence K.ι.hom := ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩
  obtain ⟨f₀, ⟨i⟩⟩ := p.functor.exists_over hι (𝟙 _) e
  have h₀ : F.HasCharge 0 (StepDelooping.Hom.obj f₀) := by
    obtain h | ⟨e, he, h⟩ := StepDelooping.Hom.isStep f₀
    · exact .of_isZero h
    · rwa [← d.involution.eq_of_shift_eq d.ne_one (h.symm.trans (d.involution.shift_zero _).symm)]
  exact CellsCommute.of_iso (X := unitBraided U) (X' := unitBraided U) (i.symm ≪≫ λ_ e)
    ((marked μ).comp_mem
      (hd.cochain.twist_one_left 1 ▸ (monoidalLifts_presentedMarks hq hd hq').ι)
      ((hq _ _ 0 0 f₀).2 ((add_zero (0 : ZMod 2)).symm ▸ h₀)))

/-- The deck element is the unit with the odd mark. -/
theorem mem_presentedMark_deck (hF : F.IsIsing) (hd : d.IsNormal) (hD : IsFusionTwoCategory ℂ MD)
    (hq' : ∀ k l b b', (marked μ).Mem ((marked μ).tensorMark (q k b) (q l b'))
      (q (k * l) (b + b' + d.cochain.twist k l)) (p.χ.hom.app (⟨k⟩, ⟨l⟩)))
    (e : MD.tensorUnit.unit ⟶ p.functor.obj ⟨1⟩) :
    (marked μ).Mem (oddObject μ hD.isLinear).mark (q d.deck.elt.elt d.deck.elt.bit) e := by
  have := hD.isLinear.toLocallyLinear
  have h₂ : q d.deck.elt.elt d.deck.elt.bit = q 1 1 := congrArg (q 1)
    (show d.cochain.twist 1 1 + 1 = 1 by rw [hd.cochain.twist_one_left 1, zero_add])
  rw [h₂]
  have h₃ := CellsCommute.neg (k := ℂ) (mem_presentedMark_one hq hd hq' e)
  rw [← presentedMark_one hq hF hD] at h₃
  exact h₃

end Presented

end FurtherProofs.EmergentFermions
