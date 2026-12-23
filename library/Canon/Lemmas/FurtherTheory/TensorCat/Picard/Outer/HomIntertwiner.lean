/-
Bimodule functors out of `M_F` are given by intertwiners.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Twisted

/-!
# The intertwiner of a bimodule functor out of `M_F`

* `FurtherTheory.OuterTwist.slide`: the isomorphism `Ψ a ≅ a ⊙ₗ Ψ 𝟙` of a left linear functor.
* `FurtherTheory.OuterTwist.TwistedLinear F Ψ`: isomorphisms `Ψ a ⊙ᵣ d ≅ Ψ (a ⊗ F d)` that make a
  left linear functor `Ψ` out of `A` a bimodule functor out of `M_F`.
* `FurtherTheory.OuterTwist.TwistedLinear.intertwiner`: the object `Ψ 𝟙` then carries an
  intertwiner for `F`.
* `FurtherTheory.OuterTwist.twistedLinear Ψ`: those isomorphisms for a bimodule functor `Ψ` out of
  `M_F`.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe w v u

section Unbundled

variable {A D M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction D M]

section Slide

variable (Ψ : A ⥤ M) [Ψ.LeftLinear A]

/-- The isomorphism `Ψ a ≅ a ⊙ₗ Ψ 𝟙` of a left linear functor out of `A`. -/
def slide (a : A) : Ψ.obj a ≅ a ⊙ₗ Ψ.obj (𝟙_ A) :=
  Ψ.mapIso (ρ_ a).symm ≪≫ (Functor.LeftLinear.μₗIso Ψ a (𝟙_ A)).symm

/-- The two steps of the isomorphism. -/
theorem slide_hom (a : A) : (slide Ψ a).hom = Ψ.map (ρ_ a).inv ≫ δₗ Ψ a (𝟙_ A) := rfl

/-- It is natural. -/
theorem slide_naturality {a b : A} (f : a ⟶ b) :
    Ψ.map f ≫ (slide Ψ b).hom = (slide Ψ a).hom ≫ f ⊵ₗ Ψ.obj (𝟙_ A) := by
  have h := δₗ_naturality_left Ψ f (𝟙_ A)
  rw [slide_hom, slide_hom, Category.assoc, ← h, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  congr 2
  exact rightUnitor_inv_naturality f

/-- It is compatible with the tensor product. -/
theorem slide_tensor (a b : A) :
    (slide Ψ (a ⊗ b)).hom ≫ (αₗ a b (Ψ.obj (𝟙_ A))).hom =
      δₗ Ψ a b ≫ a ⊴ₗ (slide Ψ b).hom := by
  have h := δₗ_associativity Ψ a b (𝟙_ A)
  have h' := δₗ_naturality_right Ψ a (ρ_ b).inv
  have e : (ρ_ (a ⊗ b)).inv ≫ (αₗ a b (𝟙_ A)).hom = a ⊴ₗ (ρ_ b).inv :=
    (rightUnitor_tensor_inv a b).symm ▸ by simp
  rw [slide_hom, slide_hom, Category.assoc, h, ← Functor.map_comp_assoc, e,
    MonoidalLeftAction.actionHomRight_comp]
  exact (reassoc_of% h') _

/-- It is compatible with the unit. -/
theorem slide_unit : (slide Ψ (𝟙_ A)).hom ≫ (λₗ (Ψ.obj (𝟙_ A))).hom = 𝟙 _ := by
  have h := δₗ_unitality_hom (C := A) Ψ (𝟙_ A)
  have e : (ρ_ (𝟙_ A)).inv ≫ (λₗ[A] (𝟙_ A)).hom = 𝟙 _ := by
    rw [Iso.inv_comp_eq, Category.comp_id]
    exact unitors_equal
  rw [slide_hom, Category.assoc, h, ← Functor.map_comp, e,
    CategoryTheory.Functor.map_id]

end Slide

variable [BimoduleCategory A D M]

/-- Isomorphisms `Ψ a ⊙ᵣ d ≅ Ψ (a ⊗ F d)` that make a left linear functor `Ψ` out of `A` a bimodule
functor when `D` acts on `A` through `F`. -/
structure TwistedLinear (F : D ⥤ A) [F.Monoidal] (Ψ : A ⥤ M) [Ψ.LeftLinear A] where
  /-- The isomorphisms. -/
  iso (a : A) (d : D) : Ψ.obj a ⊙ᵣ d ≅ Ψ.obj (a ⊗ F.obj d)
  /-- They are natural in the object of `A`. -/
  naturality_left {a b : A} (g : a ⟶ b) (d : D) :
    Ψ.map g ⊵ᵣ d ≫ (iso b d).hom = (iso a d).hom ≫ Ψ.map (g ▷ F.obj d)
  /-- They are natural in the object of `D`. -/
  naturality_right (a : A) {d e : D} (f : d ⟶ e) :
    Ψ.obj a ⊴ᵣ f ≫ (iso a e).hom = (iso a d).hom ≫ Ψ.map (a ◁ F.map f)
  /-- They are compatible with the tensor product. -/
  tensor (a : A) (d e : D) :
    (iso a (d ⊗ e)).hom ≫ Ψ.map (a ◁ δ F d e ≫ (α_ a (F.obj d) (F.obj e)).inv) =
      (αᵣ (Ψ.obj a) d e).hom ≫ (iso a d).hom ⊵ᵣ e ≫ (iso (a ⊗ F.obj d) e).hom
  /-- They are compatible with the unit. -/
  unit (a : A) : (ρᵣ (Ψ.obj a)).hom = (iso a (𝟙_ D)).hom ≫ Ψ.map (a ◁ η F ≫ (ρ_ a).hom)
  /-- They are compatible with the left action. -/
  middle (a b : A) (d : D) :
    δₗ Ψ a b ⊵ᵣ d ≫ (middleAssocIso a (Ψ.obj b) d).hom ≫ a ⊴ₗ (iso b d).hom =
      (iso (a ⊗ b) d).hom ≫ Ψ.map (α_ a b (F.obj d)).hom ≫ δₗ Ψ a (b ⊗ F.obj d)

namespace TwistedLinear

variable {F : D ⥤ A} [F.Monoidal] {Ψ : A ⥤ M} [Ψ.LeftLinear A] (ν : TwistedLinear F Ψ)

/-- The isomorphisms `Ψ 𝟙 ⊙ᵣ d ≅ F d ⊙ₗ Ψ 𝟙`. -/
def exchange : Exchange F (Ψ.obj (𝟙_ A)) where
  iso d := ν.iso (𝟙_ A) d ≪≫ Ψ.mapIso (λ_ (F.obj d)) ≪≫ slide Ψ (F.obj d)
  naturality {d d'} f := by
    have h := ν.naturality_right (𝟙_ A) f
    have h' := slide_naturality Ψ (F.map f)
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% h, ← h', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      leftUnitor_naturality]

/-- The lineators of the exchange, seen through the functor. -/
theorem slide_lineator (a : A) (d : D) :
    (slide Ψ a).hom ⊵ᵣ d ≫ (ν.exchange.lineator a d).hom =
      (ν.iso a d).hom ≫ (slide Ψ (a ⊗ F.obj d)).hom := by
  have h₁ := ν.middle a (𝟙_ A) d
  have h₂ := ν.naturality_left (ρ_ a).inv d
  have h₃ := δₗ_naturality_right Ψ a (λ_ (F.obj d)).hom
  have h₄ := slide_tensor Ψ a (F.obj d)
  have e : (ρ_ a).inv ▷ F.obj d ≫ (α_ a (𝟙_ A) (F.obj d)).hom ≫ a ⊴ₗ (λ_ (F.obj d)).hom = 𝟙 _ := by
    change _ ≫ _ ≫ a ◁ (λ_ (F.obj d)).hom = _
    monoidal
  rw [← cancel_mono (αₗ a (F.obj d) (Ψ.obj (𝟙_ A))).hom, Category.assoc, Category.assoc, h₄,
    Exchange.lineator_hom, slide_hom]
  simp only [exchange, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h₃, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc, e, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The image of the unit object carries an intertwiner. -/
def intertwiner : Intertwiner F (Ψ.obj (𝟙_ A)) where
  toExchange := ν.exchange
  tensor d d' := by
    have h₁ := ν.slide_lineator (F.obj d) d'
    have h₂ := ν.tensor (𝟙_ A) d d'
    have h₃ := ν.naturality_left (λ_ (F.obj d)).hom d'
    have h₄ := slide_naturality Ψ (δ F d d')
    simp only [Exchange.IsTensor, exchange, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft] at h₁ ⊢
    rw [h₁, reassoc_of% h₃, ← reassoc_of% h₂, ← h₄, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    congr 3
    monoidal
  unit := by
    have h₁ := ν.unit (𝟙_ A)
    have h₄ := slide_naturality Ψ (η F)
    simp only [Exchange.IsUnit, exchange, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [h₁, ← reassoc_of% h₄, slide_unit, Category.comp_id, ← Functor.map_comp]
    congr 2
    rw [← unitors_equal]
    simp

end TwistedLinear

end Unbundled

variable {k : Type w} [Field k] {A D : FinTensorCat.{w, v, u} k}
  {F : D.carrier ⥤ A.carrier} [F.Monoidal] {hF : IsRightExactLinear k F} {M : FinBimodCat k A D}

section Bundled

variable (Ψ : twisted F hF ⟶ M)

/-- The functor underlying a bimodule functor out of `M_F`, seen as a functor out of `A`. -/
def underlying : A.carrier ⥤ M.carrier := Ψ.toFunctor

/-- It is left linear. -/
instance : (underlying Ψ).LeftLinear A.carrier := Ψ.leftLinear

/-- The isomorphisms `Ψ a ⊙ᵣ d ≅ Ψ (a ⊗ F d)` of a bimodule functor out of `M_F`. -/
def twistedIso (a : A.carrier) (d : D.carrier) :
    (underlying Ψ).obj a ⊙ᵣ d ≅ (underlying Ψ).obj (a ⊗ F.obj d) :=
  letI := restrictRightAction F A.carrier
  letI : (underlying Ψ).RightLinear D.carrier := Ψ.rightLinear
  Functor.RightLinear.μᵣIso (underlying Ψ) a d

/-- The right linear structure of a bimodule functor out of `M_F`. -/
def twistedLinear : TwistedLinear F (underlying Ψ) :=
  letI := restrictRightAction F A.carrier
  letI : (underlying Ψ).RightLinear D.carrier := Ψ.rightLinear
  { iso := twistedIso Ψ
    naturality_left := fun g d => μᵣ_naturality_left (underlying Ψ) g d
    naturality_right := fun a _ _ f => μᵣ_naturality_right (underlying Ψ) a f
    tensor := fun a d e => μᵣ_associativity (underlying Ψ) a d e
    unit := fun a => μᵣ_unitality (underlying Ψ) a
    middle := fun a b d => by
      have h : (underlying Ψ).map (α_ a b (F.obj d)).hom ≫ δₗ (underlying Ψ) a (b ⊗ F.obj d) ≫
            a ⊴ₗ (twistedIso Ψ b d).inv =
          (twistedIso Ψ (a ⊗ b) d).inv ≫ δₗ (underlying Ψ) a b ⊵ᵣ d ≫
            (middleAssocIso a ((underlying Ψ).obj b) d).hom := Ψ.middle a b d
      rw [← cancel_epi (twistedIso Ψ (a ⊗ b) d).inv, ← reassoc_of% h, Iso.inv_hom_id_assoc,
        MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id] }

end Bundled

end FurtherTheory.OuterTwist
