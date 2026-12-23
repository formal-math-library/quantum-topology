import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ModificationExtension
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Restriction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Sign
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.FermionExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.FermionTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.PointEndomorphisms
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.ProductLines
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.InvertibleObject

/-!
# The comparison of tensor products

Let a pseudofunctor from the delooping of an Ising category to a fusion 2-category be an equivalence
on 1-morphisms and respect the tensor products of objects. The fermions of two factors anticommute
on both sides. So the pseudofunctor respects the tensor products of morphisms as well.

## Main results

* `FurtherProofs.EmergentFermions.exists_tensorComparison`
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Interchange

open MonoidalCategory

variable {M : Type u} [Category.{v} M] [Preadditive M] [MonoidalCategory M] [BraidedCategory M]
  [MonoidalPreadditive M]

/-- The interchange of an object that braids with itself by the sign. -/
theorem tensorμ_eq_neg {X : M} (h : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    tensorδ X (𝟙_ M) (𝟙_ M) X ≫
        (((ρ_ X).hom ≫ (λ_ X).inv) ⊗ₘ ((λ_ X).hom ≫ (ρ_ X).inv)) ≫ tensorμ (𝟙_ M) X X (𝟙_ M) =
      -(((ρ_ X).hom ≫ (λ_ X).inv) ▷ (𝟙_ M ⊗ X) ≫ (𝟙_ M ⊗ X) ◁ ((λ_ X).hom ≫ (ρ_ X).inv)) := by
  have h₁ : (β_ (𝟙_ M) (𝟙_ M)).inv = 𝟙 _ := by
    rw [← cancel_epi (β_ (𝟙_ M) (𝟙_ M)).hom, Iso.hom_inv_id, braiding_tensorUnit_left,
      unitors_equal]
    simp
  have h₂ : tensorδ X (𝟙_ M) (𝟙_ M) X = 𝟙 _ := by
    simp only [tensorδ, h₁]
    monoidal
  have h₃ : 𝟙_ M ◁ (-𝟙 (X ⊗ X)) ▷ 𝟙_ M = -𝟙 _ :=
    (congrArg _ (tensorRight (𝟙_ M)).map_neg).trans ((tensorLeft (𝟙_ M)).map_neg.trans (by simp))
  have h₄ : tensorμ (𝟙_ M) X X (𝟙_ M) = -𝟙 _ := by
    rw [tensorμ, h, h₃]
    simp
  rw [h₂, h₄, MonoidalCategory.tensorHom_def, Preadditive.comp_neg, Category.comp_id,
    Preadditive.comp_neg, Category.id_comp]

end Interchange

open Bicategory FermionDelooping

section Exchange

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [∀ a b : D, Preadditive (a ⟶ b)]

/-- Fermions of two variables exchanged by a composite. -/
theorem Anticommutes.prod_comp (P : A ⥤ᵖ D) {G : D × D ⥤ᵖ D} {x y : A} {p : x ⟶ x} {q : y ⟶ y}
    (h : Anticommutes (G.mapSquare (a := (P.obj x, P.obj y)) (b := (P.obj x, P.obj y))
      (c := (P.obj x, P.obj y)) (d := (P.obj x, P.obj y)) (p := P.map p ×ₘ 𝟙 (P.obj y))
      (x' := 𝟙 (P.obj x) ×ₘ P.map q) (x := 𝟙 (P.obj x) ×ₘ P.map q) (q := P.map p ×ₘ 𝟙 (P.obj y))
      (Iso.prod (idNat (P.map p)) (idNat (P.map q)).symm))) :
    Anticommutes (((P.prod P).comp G).mapSquare (a := (x, y)) (b := (x, y)) (c := (x, y))
      (d := (x, y)) (p := p ×ₘ 𝟙 y) (x' := 𝟙 x ×ₘ q) (x := 𝟙 x ×ₘ q) (q := p ×ₘ 𝟙 y)
      (Iso.prod (idNat p) (idNat q).symm)) := by
  have hI {z : A} (r : z ⟶ z) : P.map r ◁ (P.mapId z).hom ≫ (idNat (P.map r)).hom =
      (P.mapSquare (idNat r)).hom ≫ (P.mapId z).hom ▷ P.map r := SquareComm.mapId_hom P r
  rw [Pseudofunctor.mapSquare_comp]
  refine h.mapSquare_of_iso (Iso.prod (Iso.refl (P.map p)) (P.mapId y))
    (Iso.prod (P.mapId x) (Iso.refl (P.map q))) (Prod.ext ?_ ?_)
  · change (P.mapSquare (idNat p)).hom ≫ (P.mapId x).hom ▷ P.map p ≫ 𝟙 (P.obj x) ◁ 𝟙 (P.map p) =
      𝟙 (P.map p) ▷ P.map (𝟙 x) ≫ P.map p ◁ (P.mapId x).hom ≫ (idNat (P.map p)).hom
    simp [hI]
  · change (P.mapSquare (idNat q).symm).hom ≫ 𝟙 (P.map q) ▷ P.map (𝟙 y) ≫
        P.map q ◁ (P.mapId y).hom =
      (P.mapId y).hom ▷ P.map q ≫ 𝟙 (P.obj y) ◁ 𝟙 (P.map q) ≫ (idNat (P.map q)).inv
    rw [← cancel_mono (idNat (P.map q)).hom, Pseudofunctor.mapSquare_symm]
    simp [hI]

end Exchange

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

/-- The fermions of two factors anticommute in the delooping of a fermion. -/
theorem FermionDelooping.anticommutes_tensor (x y : FermionDelooping F c) :
    Anticommutes ((StepDelooping.tensor (F.steps c)).mapSquare (a := (x, y)) (b := (x, y))
      (c := (x, y)) (d := (x, y)) (p := loop F x ×ₘ 𝟙 y) (x' := 𝟙 x ×ₘ loop F y)
      (x := 𝟙 x ×ₘ loop F y) (q := loop F x ×ₘ 𝟙 y)
      (Iso.prod (idNat (loop F x)) (idNat (loop F y)).symm)) :=
  ⟨StepDelooping.homIso (MonoidalCategory.rightUnitor (F.line 1) ≪≫
    (MonoidalCategory.leftUnitor (F.line 1)).symm), tensorμ_eq_neg F.braiding_one⟩

variable [TensorCat.IsFusion ℂ M] {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}

section Fermions

variable {P : FermionDelooping F c ⥤ᵖ D}
  (h : ∀ x y, Nonempty (Bicategory.Equivalence (MD.tensorObj (P.obj x) (P.obj y))
    (P.obj ((StepDelooping.tensor (F.steps c)).obj (x, y)))))
  (h₁ : Nonempty (Bicategory.Equivalence MD.tensorUnit.unit (P.obj ⟨1⟩)))

include h h₁

omit [TensorCat.IsFusion ℂ M] in
/-- The values of the pseudofunctor at inverse objects are inverse. -/
theorem equivalent_unit_of_mul_eq_one {x y : FermionDelooping F c} (e : x.elt * y.elt = 1) :
    Equivalent D MD.tensorUnit.unit (MD.tensorObj (P.obj x) (P.obj y)) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h x y
  rw [show (StepDelooping.tensor (F.steps c)).obj (x, y) = ⟨1⟩ from congrArg _ e] at e₂
  exact ⟨e₁.hom ≫ e₂.inv, .comp ⟨e₁.inv, ⟨e₁.unit⟩, ⟨e₁.counit⟩⟩
    ⟨e₂.hom, ⟨e₂.counit.symm⟩, ⟨e₂.unit.symm⟩⟩⟩

variable [∀ a b : D, Preadditive (a ⟶ b)] [∀ x y, (P.mapFunctor x y).IsEquivalence]
  (hF : F.IsIsing) (hc : c.elt ≠ 1) (x y : FermionDelooping F c)

include hF hc

/-- The fermion of the first factor is one of the tensor product. -/
theorem isFermion_tensorHom_left :
    IsFermion (MD.tensorHom (P.map (loop F x)) (𝟙 (P.obj y))) := by
  have := isEquivalence_tensorRightBy MD
    (equivalent_unit_of_mul_eq_one h h₁ (x := y) (y := ⟨y.elt⁻¹⟩) (mul_inv_cancel _))
    (equivalent_unit_of_mul_eq_one h h₁ (inv_mul_cancel _)) (P.obj x) (P.obj x)
  exact ((isFermion_loop hF hc x).map P).map (tensorRightBy MD.toTensorAssociator (P.obj y))

/-- The fermion of the second factor is one of the tensor product. -/
theorem isFermion_tensorHom_right :
    IsFermion (MD.tensorHom (𝟙 (P.obj x)) (P.map (loop F y))) := by
  have := isEquivalence_tensorLeftBy MD
    (equivalent_unit_of_mul_eq_one h h₁ (x := x) (y := ⟨x.elt⁻¹⟩) (mul_inv_cancel _))
    (equivalent_unit_of_mul_eq_one h h₁ (inv_mul_cancel _)) (P.obj y) (P.obj y)
  exact ((isFermion_loop hF hc y).map P).map (tensorLeftBy MD.toTensorAssociator (P.obj x))

end Fermions

variable [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  (hD : IsFusionTwoCategory ℂ MD) {Ψ : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} (hΨ : IsFermion Ψ)
  (hs : ∀ θ, (MD.tensorUnit.endSwap θ Ψ Ψ).hom = -𝟙 (Ψ ≫ Ψ)) (hF : F.IsIsing) (hc : c.elt ≠ 1)
  (P : FermionDelooping F c ⥤ᵖ D) [∀ x y, (P.mapFunctor x y).IsEquivalence] [P.LocallyLinear ℂ]
  (h : ∀ x y, Nonempty (Bicategory.Equivalence (MD.tensorObj (P.obj x) (P.obj y))
    (P.obj ((StepDelooping.tensor (F.steps c)).obj (x, y)))))
  (h₁ : Nonempty (Bicategory.Equivalence MD.tensorUnit.unit (P.obj ⟨1⟩)))

include hD hΨ hs hF hc h h₁

/-- The comparison of the tensor products of two objects extends to their endomorphisms. -/
theorem exists_pointTrans_tensor (x y : FermionDelooping F c) :
    ∃ t : PointTrans (x, y) ((P.prod P).comp MD.tensor)
      ((StepDelooping.tensor (F.steps c)).comp P), IsEquivalence t.app := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨e⟩ := h x y
  have hu : IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  have hx := isFermion_tensorHom_left h h₁ hF hc x y
  obtain ⟨v⟩ := hx.nonempty_iso (isFermion_tensorHom_right h h₁ hF hc x y)
  have hz := (isFermion_loop hF hc ((StepDelooping.tensor (F.steps c)).obj (x, y))).map P
  have : Simple (𝟙 (((StepDelooping.tensor (F.steps c)).comp P).obj (x, y))) := hz.simple_id
  obtain ⟨t, ht⟩ := FermionDelooping.exists_pointTrans hF hc hD.isFiniteSemisimpleTwoCategory
    (IsBilinear.prod_comp (isBilinear_tensor hD.isLinear) P)
    (IsBilinear.comp (StepDelooping.isBilinear_tensor _) P)
    (.prod_comp P ⟨v, exchange_eq_neg hD.isLinear hΨ hs ((isFermion_loop hF hc x).map P) v⟩)
    (by
      rw [Pseudofunctor.mapSquare_comp]
      exact (anticommutes_tensor x y).map ℂ P) hu
    (IsFermion.nonempty_square
      (hx.of_iso (MD.tensorHomIso (Iso.refl (P.map (loop F x))) (P.mapId y)))
      (hz.of_iso (P.map₂Iso (fstLoop x y))) hu)
  exact ⟨t, ht ▸ hu⟩

/-- **The pseudofunctor respects the tensor products.** -/
theorem exists_tensorComparison :
    Nonempty (Bicategory.Equivalence ((P.prod P).comp MD.tensor)
      ((StepDelooping.tensor (F.steps c)).comp P)) := by
  have := hD.isLinear.toLocallyLinear
  have hid (a b : D) : IsIdempotentComplete (a ⟶ b) :=
    (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1.toIsIdempotentComplete
  have h0 {G : FermionDelooping F c × FermionDelooping F c ⥤ᵖ D} (hG : IsBilinear ℂ G)
      {X Y : FermionDelooping F c × FermionDelooping F c} (f : X ⟶ Y)
      (hXY : (cls X.1, cls X.2) ≠ (cls Y.1, cls Y.2)) : Limits.IsZero (G.map f) :=
    hG.isZero_map ((not_and_or.1 (mt Prod.ext_iff.2 hXY)).imp (isZero_of_cls_ne f.1)
      (isZero_of_cls_ne f.2))
  choose t ht using exists_pointTrans_tensor hD hΨ hs hF hc P h h₁
  choose r _ _ using exists_pointRetraction (F := F) (c := c) hF
  obtain ⟨θ, e, -⟩ := exists_trans_of_points
    (cls := fun x : FermionDelooping F c × FermionDelooping F c => (cls x.1, cls x.2))
    (R := fun γ => (point F γ.1, point F γ.2))
    (fun γ => Prod.ext (cls_point _) (cls_point _)) (fun X => (r X.1).prod (r X.2)) hid
    (fun f hf _ g => isZero_comp_left ℂ
      (h0 (IsBilinear.prod_comp (isBilinear_tensor hD.isLinear) P) f hf) g)
    (fun f hf _ g => isZero_comp_right ℂ g
      (h0 (IsBilinear.comp (StepDelooping.isBilinear_tensor _) P) f hf))
    fun γ => t (point F γ.1) (point F γ.2)
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app θ fun X =>
    Pseudofunctor.StrongTrans.isEquivalence_app_of_retraction θ ((r X.1).prod (r X.2))
      (.of_iso (e (cls X.1, cls X.2)).symm (ht _ _)) hid
  exact ⟨.mkOfAdjointifyCounit η ε⟩

end FurtherProofs.EmergentFermions
