/-
1-morphisms that commute with all endomorphisms of the unit, at objects equivalent to the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint

/-!
# Natural cells at objects equivalent to the unit

A 1-morphism between half-braided objects that commutes with all endomorphisms of the unit has
cells at the objects equivalent to the unit, and these cells are natural for the endomorphisms of
these objects.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.commutes_of_isEquivalence`: the endomorphisms that
  commute with 2-cells between two transformations, at equivalent objects.
* `FurtherProofs.EmergentFermions.CommutesWith.natural_of_isEquivalence`: the natural cells.
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {x y z : M}

/-- If an equivalence `e` and `e ≫ g` commute with 2-cells, then `g` does. -/
theorem commutes_of_comp {e : x ⟶ y} (he : Bicategory.IsEquivalence e) (g : y ⟶ z)
    {A : θ.app x ⟶ θ'.app x} {B : θ.app y ⟶ θ'.app y} {C : θ.app z ⟶ θ'.app z}
    (h : F.map e ◁ B ≫ (θ'.naturality e).hom = (θ.naturality e).hom ≫ A ▷ F'.map e)
    (h' : F.map (e ≫ g) ◁ C ≫ (θ'.naturality (e ≫ g)).hom =
      (θ.naturality (e ≫ g)).hom ≫ A ▷ F'.map (e ≫ g)) :
    F.map g ◁ C ≫ (θ'.naturality g).hom = (θ.naturality g).hom ≫ B ▷ F'.map g := by
  have h₁ := h' =≫ θ'.app x ◁ (F'.mapComp e g).hom
  rw [commutes_comp_source, commutes_comp_target g h] at h₁
  simp only [← Category.assoc] at h₁
  simp only [cancel_mono] at h₁
  simp only [Category.assoc, cancel_epi] at h₁
  exact (he.map' F).whiskerLeft_injective h₁

/-- If all 2-isomorphisms at `x` commute with the endomorphisms of `x`, then this holds at every
object equivalent to `x`. -/
theorem commutes_of_isEquivalence {e : x ⟶ y} (he : Bicategory.IsEquivalence e)
    (H : ∀ (A : θ.app x ≅ θ'.app x) (p : x ⟶ x),
      F.map p ◁ A.hom ≫ (θ'.naturality p).hom = (θ.naturality p).hom ≫ A.hom ▷ F'.map p)
    (B : θ.app y ≅ θ'.app y) (q : y ⟶ y) :
    F.map q ◁ B.hom ≫ (θ'.naturality q).hom = (θ.naturality q).hom ≫ B.hom ▷ F'.map q := by
  obtain ⟨e', -, ⟨ε⟩⟩ := _root_.id he
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := he.map' F'
  let A : θ.app x ≅ θ'.app x := (whiskerRightIsoEquiv i j _ _).symm
    ((θ.naturality e).symm ≪≫ whiskerLeftIso (F.map e) B ≪≫ θ'.naturality e)
  have hA : A.hom ▷ F'.map e = (θ.naturality e).inv ≫ F.map e ◁ B.hom ≫ (θ'.naturality e).hom :=
    congrArg Iso.hom ((whiskerRightIsoEquiv i j _ _).apply_symm_apply _)
  have h : F.map e ◁ B.hom ≫ (θ'.naturality e).hom =
      (θ.naturality e).hom ≫ A.hom ▷ F'.map e := by
    rw [hA, Iso.hom_inv_id_assoc]
  refine commutes_of_comp he q h (commutes_of_iso ?_ (commutes_comp (e ≫ q ≫ e') e (H A _) h))
  exact α_ _ _ _ ≪≫ whiskerLeftIso e (α_ _ _ _ ≪≫ whiskerLeftIso q ε ≪≫ ρ_ q)

end CategoryTheory.Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

open FarTopology.Fusion

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {a a' : M}

/-- **The cells** of a 1-morphism that commutes with all endomorphisms of the unit **are natural at
all objects equivalent to the unit**. -/
theorem CommutesWith.natural_of_isEquivalence {h : TwoHalfBraiding MC a}
    {h' : TwoHalfBraiding MC a'} {f : a ⟶ a'} (hf : CommutesWith ⊤ h.squares h'.squares f) {x : M}
    {e : MC.tensorUnit.unit ⟶ x} (he : IsEquivalence e)
    (γ : MC.tensorHom f (𝟙 x) ≫ h'.app x ≅ h.app x ≫ MC.tensorHom (𝟙 x) f) (q : x ⟶ x) :
    SquareComm (pasteNat (MC.tensorInterchange f q).symm (h'.squares q))
      (pasteNat (h.squares q) (MC.tensorInterchange q f)) γ.hom γ.hom := by
  have H (γ : (tensorEndLeft f ≫ h'.braid).app MC.tensorUnit.unit ≅
      (h.braid ≫ tensorEndRight f).app MC.tensorUnit.unit)
      (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :=
    hf.natural (nonempty_app_lApp_iso h) γ p trivial
  simp only [tensorInterchange_symm_eq] at H ⊢
  exact Pseudofunctor.StrongTrans.commutes_of_isEquivalence (θ := tensorEndLeft f ≫ h'.braid)
    (θ' := h.braid ≫ tensorEndRight f) he H γ q

end FurtherProofs.EmergentFermions
