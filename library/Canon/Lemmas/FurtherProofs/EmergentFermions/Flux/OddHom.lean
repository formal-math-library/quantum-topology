/-
1-morphisms between images of the centre that do not commute with the marks of a fermion.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Nondegenerate
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.UnitBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkCommutes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.TransparentMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# Odd 1-morphisms between images of the centre

Let `s` be a nonzero endomorphism of the unit of a fusion 2-category without 2-morphisms from the
identity. The images of a central homomorphism are marked by cells over `s`. If they cover and all
1-morphisms between them commute with the marks, then `s` is a 1-morphism of the centre, and it is
transparent there. This is impossible when the centre is that of a connected fusion 2-category.

* `FurtherProofs.EmergentFermions.exists_not_cellsCommute`: there is a 1-morphism that does not
  commute with the marks.
-/

universe w₀ w w₂ v v₂ u u₂

open CategoryTheory Bicategory HigherFusion TensorCat FarTopology.Fusion Limits
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {k : Type w₀} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

omit [IsAlgClosed k] [CharZero k] in
variable (k) in
/-- A 1-morphism conjugate to one without 2-morphisms from the identity has none. -/
theorem eq_zero_of_conj [LocallyLinear k D] {I Y : D} {p : I ⟶ Y} (hp : Bicategory.IsEquivalence p)
    {s : I ⟶ I} {g : Y ⟶ Y} (e : p ≫ g ≅ s ≫ p) (hs : ∀ η : 𝟙 _ ⟶ s, η = 0) (η : 𝟙 Y ⟶ g) :
    η = 0 := by
  have := postcomp_additive k I p
  have := precomp_additive k Y p
  obtain ⟨p', ⟨i⟩, ⟨j⟩⟩ := id hp
  have : (postcomp I p).IsEquivalence := (postcompEquivalenceOfIso i j I).isEquivalence_functor
  obtain ⟨ψ, hψ : ψ ▷ p = (λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ η ≫ e.hom⟩ :=
    (postcomp I p).map_surjective ((λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ η ≫ e.hom)
  have h : p ◁ η = 0 := by
    have h₁ : ψ ▷ p = 0 := by
      rw [hs ψ]
      exact (postcomp I p).map_zero _ _
    rw [h₁, eq_comm] at hψ
    simpa using hψ
  exact hp.whiskerLeft_injective (h.trans ((precomp Y p).map_zero _ _).symm)

/-- **A 1-morphism between images of the centre that does not commute with the marks.** The images
of the Drinfeld centre of a connected fusion 2-category in a fusion 2-category are marked by cells
over a nonzero endomorphism of the unit without 2-morphisms from the identity. -/
theorem exists_not_cellsCommute (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : MC.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (L : CentreLaws MC) (hD : IsFusionTwoCategory k MD) {K : CentralHomomorphism L.braided MD}
    (hK : K.IsDrinfeldCentre)
    (hl : letI := preadditiveHalfBraided hC.isLinear
      letI := linearHalfBraided hC.isLinear
      K.toPseudofunctor.IsLinear k)
    (hR : ∀ z : D, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (hs : ∀ η : 𝟙 _ ⟶ s, η = 0)
    (hs' : ¬ IsZero s) {m : ∀ b, CellAt U.braiding.app U.braiding.app s (K.obj b)}
    (hm : ∀ b, IsMarkOf (K.halfBraiding b).squares (m b)) :
    ∃ (b b' : HalfBraided MC) (x : K.obj b ⟶ K.obj b'),
      ¬ CellsCommute U.braiding.squares U.braiding.squares x (m b) (m b') := by
  by_contra! H
  have := hC.isLinear.toLocallyLinear
  have := hD.isLinear.toLocallyLinear
  obtain ⟨γ, hγ, hγ', hγm⟩ := exists_cells_of_cover k (X := unitBraided U) (X' := unitBraided U)
    hD.isLinear hR (T := L.monoidal.tensorObj) (fun a b => K.χ.hom.app (a, b))
    (fun a b =>
      let e := Bicategory.Equivalence.appEquivalence K.χ (a, b)
      ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) (s := s) m (fun f => H _ _ f)
    fun a b r hr => ((hm a).tensor (hm b) hr).cellsCommute (hm _) (K.tensorLift_natural a b)
  let t : unitBraided U ⟶ unitBraided U := ⟨s, γ, hγ, hγ'⟩
  obtain ⟨p, hp⟩ := exists_isEquivalence_unitBraided U hK
  obtain ⟨p', hp', ⟨η⟩, ⟨ε⟩⟩ := id hp.exists_inverse
  have := hK.isEquivalence_lift L.unitObj L.unitObj
  let g := p' ≫ t ≫ p
  let f : L.unitObj ⟶ L.unitObj := (K.lift L.unitObj L.unitObj).objPreimage g
  let e : p ≫ (toHalfBraided K).map f ≅ t ≫ p :=
    whiskerLeftIso p ((K.lift L.unitObj L.unitObj).objObjPreimageIso g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso η.symm _ ≪≫ λ_ _
  have hf (b : HalfBraided MC) : IsTransparentAt L.braided f b :=
    isTransparentAt_of_isMarkOf (fun {a b _ _ _ _} h =>
        have := hK.isEquivalence_lift a b
        (K.lift a b).map_injective (Subtype.ext h))
      (nonempty_doubleBraiding_unit_iso L.braided b) hp e
      (show IsMarkOf (K.halfBraiding b).squares (γ (K.obj b)) from (hγm b).symm ▸ hm b)
  obtain ⟨n, j, q, hjq⟩ := exists_unit_sum_of_isTransparentAt hC hconn L hf
  have hp₀ : Bicategory.IsEquivalence (TwoHalfBraiding.Hom.hom p) :=
    isEquivalence_map (HalfBraided.forget MD) hp
  let e₀ : TwoHalfBraiding.Hom.hom p ≫ K.map f ≅ s ≫ TwoHalfBraiding.Hom.hom p :=
    ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
  have h0 (i) : K.map₂ (j i) = 0 := by
    rw [← cancel_epi (K.mapId L.unitObj).inv, comp_zero]
    exact eq_zero_of_conj k hp₀ e₀ hs _
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := hl.additive L.unitObj L.unitObj
  let F := K.toPseudofunctor.mapFunctor L.unitObj L.unitObj
  have hj₀ : ∑ i, q i ≫ j i = 𝟙 f := Subtype.ext
    ((map_sum (compatibleSubmodule hC.isLinear f f).subtype (fun i => q i ≫ j i) _).trans hjq)
  have hj : 𝟙 (K.map f) = 0 := by
    refine (F.map_id f).symm.trans ((congrArg F.map hj₀.symm).trans ((F.map_sum _ _).trans
      (Finset.sum_eq_zero fun i _ => ?_)))
    rw [F.map_comp]
    exact (congrArg (_ ≫ ·) (h0 i)).trans comp_zero
  obtain ⟨p₁, ⟨i⟩, -⟩ := hp₀
  have h₁ := (isZero_comp_right k (TwoHalfBraiding.Hom.hom p)
    ((IsZero.iff_id_eq_zero _).2 hj)).of_iso e₀.symm
  exact hs' ((isZero_comp_left k h₁ p₁).of_iso
    ((ρ_ s).symm ≪≫ whiskerLeftIso s i ≪≫ (α_ _ _ _).symm))

end FurtherProofs.EmergentFermions

end
