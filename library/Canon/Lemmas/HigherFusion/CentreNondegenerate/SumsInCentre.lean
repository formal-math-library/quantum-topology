/-
Sums of units in the sylleptic centre of a Drinfeld centre.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Centre
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Copies
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Simples
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesAbsorbed
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Fusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre

/-!
# Sums of units in the sylleptic centre

The double half-braidings of the unit with half-braided objects are trivial. So are those of a
retract of the unit, if the endomorphism of the retraction is a sum of identities. Over the Drinfeld
centre of a fusion 2-category these trivialisations come from the centre, so finite sums of units
are objects of its sylleptic centre.

## Main results

* `HigherFusion.CentreNondegenerate.exists_finrank_syllepticCentre`: sums of units of every length.
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory Limits FarTopology.Fusion
open FurtherProofs.EmergentFermions CentralHomomorphism
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.CentreNondegenerate

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {K : CentralHomomorphism Br C}

/-- **Objects that centralize lie in the sylleptic centre**, for the Drinfeld centre of a monoidal
2-category in which every object is a retract of the unit. -/
theorem exists_syllepticCentre_of_centralizes (L : CentreLaws C) (hK : K.IsDrinfeldCentre)
    (r : ∀ c, PointRetraction C.tensorUnit.unit c) {x : Z}
    (hx : Centralizes K ((toHalfBraided K).obj x)) : ∃ a : SyllepticCentre Br, a.obj = x := by
  obtain ⟨t, ht, hT⟩ := hx
  have (b b' : Z) : (K.lift b b').IsEquivalence := hK.isEquivalence_lift b b'
  let F := toHalfBraided K
  exact Descent.exists_syllepticCentre K x t (fun y => cellCompatible_of_retraction
    (F := L.braidApp (F.obj x) (F.obj y) ≫ L.braidApp (F.obj y) (F.obj x))
    (H := 𝟙 (L.tensor.obj (F.obj x, F.obj y))) r (t y).hom) ht hT

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- A retract of an object that centralizes does so too, if the endomorphism of the retraction is a
sum of identities. -/
theorem centralizes_of_sum (hC : C.IsLinear k) {X Y : HalfBraided C} (hX : Centralizes K X)
    (r : PointRetraction X Y) {J : Type*} [Fintype J] (i : J → (𝟙 X ⟶ r.point ≫ r.back))
    (p : J → (r.point ≫ r.back ⟶ 𝟙 X)) (h : ∑ j, (p j).1 ≫ (i j).1 = 𝟙 _) :
    Centralizes K Y := by
  obtain ⟨t, ht, hT⟩ := hX
  exact Centralizes.of_point r ht hT fun y =>
    squareComm_doubleSquare_of_cover hC (s := Finset.univ) i (fun j => (p j).1) h fun _ =>
      Pseudofunctor.StrongTrans.commutes_id (θ := braidingAt C (K.obj y) ≫
        braidingBack ⟨K.obj y, K.halfBraiding y⟩) (θ' := 𝟙 _) (a := X) (t y).hom

/-- An object equivalent to one that centralizes does so too. -/
theorem centralizes_of_isEquivalence (hC : C.IsLinear k) {X Y : HalfBraided C}
    (hX : Centralizes K X) {f : X ⟶ Y} (hf : Bicategory.IsEquivalence f) : Centralizes K Y := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact centralizes_of_sum hC hX ⟨f, g, ε.inv, ε.hom, ε.inv_hom_id⟩ (fun _ : Unit => η.hom)
    (fun _ => η.inv) ((Fintype.sum_unique _).trans (congrArg Subtype.val η.inv_hom_id))

variable [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]

/-- Retracts of an object whose image centralizes have that property, too, if the endomorphism of
the retraction is a sum of identities. -/
theorem centralizes_toHalfBraided_of_sum (hC : C.IsLinear k) (hK : K.toPseudofunctor.IsLinear k)
    {x y : Z} (hx : Centralizes K ((toHalfBraided K).obj x)) (r : PointRetraction x y) {J : Type*}
    [Fintype J] (i : J → (𝟙 x ⟶ r.point ≫ r.back)) (p : J → (r.point ≫ r.back ⟶ 𝟙 x))
    (h : ∑ j, p j ≫ i j = 𝟙 _) : Centralizes K ((toHalfBraided K).obj y) := by
  let F := toHalfBraided K
  let R := Reduction.mapRetract F r
  refine centralizes_of_sum hC hx ⟨F.map r.point, F.map r.back, R.i, R.r, R.retract⟩
    (fun j => (F.mapId _).inv ≫ F.map₂ (i j) ≫ (F.mapComp _ _).hom)
    (fun j => (F.mapComp _ _).inv ≫ F.map₂ (p j) ≫ (F.mapId _).hom) ?_
  change ∑ j, ((K.mapComp _ _).inv ≫ K.map₂ (p j) ≫ (K.mapId _).hom) ≫
    (K.mapId _).inv ≫ K.map₂ (i j) ≫ (K.mapComp _ _).hom = 𝟙 (K.map r.point ≫ K.map r.back)
  have := hK.additive x x
  calc _ = (K.mapComp _ _).inv ≫ (∑ j, K.map₂ (p j ≫ i j)) ≫ (K.mapComp _ _).hom := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
          Iso.hom_inv_id_assoc, K.map₂_comp]
    _ = _ := by
        rw [show ∑ j, K.map₂ (p j ≫ i j) = K.map₂ (∑ j, p j ≫ i j) from
          ((K.toPseudofunctor.mapFunctor x x).map_sum _ _).symm, h, K.map₂_id, Category.id_comp,
          Iso.inv_hom_id]

variable [IsAlgClosed k] [CharZero k]

/-- **Sums of units lie in the sylleptic centre** of the Drinfeld centre of a fusion 2-category. -/
theorem exists_syllepticCentre_of_retraction (hC : IsFusionTwoCategory k C)
    (h : IsLinearDrinfeldCentre Br k C) {x : Z} (r : PointRetraction MZ.tensorUnit.unit x)
    {J : Type*} [Fintype J] (i : J → (𝟙 _ ⟶ r.point ≫ r.back)) (p : J → (r.point ≫ r.back ⟶ 𝟙 _))
    (hs : ∑ j, p j ≫ i j = 𝟙 _) : ∃ a : SyllepticCentre Br, a.obj = x := by
  obtain ⟨N, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    Reduction.exists_connected_dual_of_freeRetraction hC
  obtain ⟨m, hm⟩ := hA.1
  obtain ⟨-, -, K, hK, hl⟩ := (isLinearDrinfeldCentre_dual_iff hC hE hM F hm).1 h
  let L := centreLaws_of_connected hE hconn
  obtain ⟨e, he⟩ := exists_isEquivalence_unitBraided L.centreUnit hK
  choose q _ using fun c => Reduction.exists_pointRetraction_of_connected
    hE.isFiniteSemisimpleTwoCategory _ hconn c
  have h₀ := centralizes_of_isEquivalence hE.isLinear (centralizes_unitBraided hE L.centreUnit K) he
  exact exists_syllepticCentre_of_centralizes L hK q
    (centralizes_toHalfBraided_of_sum hE.isLinear hl h₀ r i p hs)

variable (hC : IsFusionTwoCategory k C) (h : IsLinearDrinfeldCentre Br k C)
include hC h

/-- Sums of units of every length lie in the sylleptic centre. -/
theorem exists_finrank_syllepticCentre (n : ℕ) :
    ∃ a : SyllepticCentre Br, Module.finrank k (𝟙 a.obj ⟶ 𝟙 a.obj) = n := by
  have hZ := isFusionTwoCategory_of_isLinearDrinfeldCentre hC h
  have := hZ.isLinear.toLocallyLinear
  have hS := hZ.isFiniteSemisimpleTwoCategory
  have (a b : Z) : HasFiniteBiproducts (a ⟶ b) :=
    have := (hS.isFiniteSemisimple a b).1
    inferInstance
  have := hZ.simple_unit
  let I := MZ.tensorUnit.unit
  obtain ⟨x, S, hn, hS'⟩ := exists_simpleSummands_family hS (fun _ : Fin n => I) fun _ =>
    hZ.simple_unit
  let A : GradedTwoVect k PUnit.{1} := ⟨Fin S.n, fun _ => ⟨⟩⟩
  obtain ⟨L⟩ : Nonempty (Legs (fun _ => I) A x) := S.nonempty_legs (Equiv.refl _) fun j =>
    equivalent_symm (hS' j)
  obtain ⟨r, i, p, hs⟩ := exists_pointRetraction k L
  obtain ⟨a, rfl⟩ := exists_syllepticCentre_of_retraction hC h r i p hs
  refine ⟨a, (finrank_end_id (fun η => ?_) (id_nonzero _) L).trans ((Fintype.card_fin _).trans hn)⟩
  exact SemisimpleAbelian.exists_smul_id_of_division k
    (fun f => (eq_or_ne f 0).imp_right (hS.isFiniteSemisimple _ _).isIso_of_ne_zero)
    ((hS.isFiniteSemisimple _ _).2.1 _ _) η

end HigherFusion.CentreNondegenerate
