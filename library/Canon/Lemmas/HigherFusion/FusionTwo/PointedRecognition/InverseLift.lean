/-
Inverses of lifts of equivalences.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Gauge
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Lifts

/-!
# Inverses of lifts

If a lift has an adjoint inverse in each of its two parts, then the inverse has a lift for which
the unit and the counit are cells.

## Main results

* `HigherFusion.Chart.exists_liftOver_inverse`: the lift of the inverse.
-/

universe z w v u

open CategoryTheory CategoryTheory.Limits Bicategory
open scoped Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {k : Type z} [Field k] {G : Type} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {X : G → D}

namespace Chart

/-- An adjoint inverse of both parts of a lift has a lift whose unit and counit are cells. -/
theorem exists_liftOver_inverse (hX : IsSimpleFamily k X) {A B : Chart k X} (p : A ⟶ B)
    (g : B.obj ⟶ A.obj) (g₀ : B.shape ⟶ A.shape)
    (η : 𝟙 A.obj ≅ p.hom ≫ g) (ε : g ≫ p.hom ≅ 𝟙 B.obj)
    (η₀ : 𝟙 A.shape ≅ p.shape ≫ g₀) (ε₀ : g₀ ≫ p.shape ≅ 𝟙 B.shape)
    (h : leftZigzag η.hom ε.hom = (λ_ p.hom).hom ≫ (ρ_ p.hom).inv)
    (h₀ : leftZigzag η₀.hom ε₀.hom = (λ_ p.shape).hom ≫ (ρ_ p.shape).inv) :
    ∃ r : LiftOver g g₀, IsOver (r.lift ≫ p) (𝟙 B) ε.hom ε₀.hom ∧
      IsOver (𝟙 A) (p ≫ r.lift) η.hom η₀.hom := by
  obtain ⟨q, rfl⟩ := exists_lift (A := B) (B := A) g hX
  obtain ⟨e, he⟩ := exists_iso_of_hom hX (p := q ≫ p) (q := 𝟙 B) ε
  let σ : q.shape ≫ p.shape ≅ 𝟙 B.shape :=
    ⟨Cell.shape e.hom, Cell.shape e.inv, congrArg Cell.shape e.hom_inv_id,
      congrArg Cell.shape e.inv_hom_id⟩
  let E := whiskerRightIsoEquiv η₀ ε₀ q.shape g₀
  let ζ := E.symm (σ ≪≫ ε₀.symm)
  have hζ : ζ.hom ▷ p.shape = σ.hom ≫ ε₀.inv :=
    congrArg Iso.hom (E.apply_symm_apply (σ ≪≫ ε₀.symm))
  let r := (liftOver q).twist ζ
  let κ : r.lift ≫ p ⟶ 𝟙 B := ((liftOver q).twistIso ζ).inv ▷ p ≫ e.hom
  have hκ : Cell.hom κ = ε.hom := by
    change 𝟙 q.hom ▷ p.hom ≫ Cell.hom e.hom = ε.hom
    rw [id_whiskerRight, Category.id_comp, he]
  have hκ₀ : Cell.shape κ = ε₀.hom := by
    change ζ.inv ▷ p.shape ≫ σ.hom = ε₀.hom
    rw [← cancel_epi (ζ.hom ▷ p.shape), hom_inv_whiskerRight_assoc, hζ, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  obtain ⟨θ, hθ⟩ := Cell.exists_of_hom hX (𝟙 A) (p ≫ r.lift) η.hom
  have hz : leftZigzag θ κ = (λ_ p).hom ≫ (ρ_ p).inv := Cell.ext_hom hX (by
    change leftZigzag (Cell.hom θ) (Cell.hom κ) = (λ_ p.hom).hom ≫ (ρ_ p.hom).inv
    rw [hθ, hκ]
    exact h)
  have hz₀ : leftZigzag (Cell.shape θ) ε₀.hom = leftZigzag η₀.hom ε₀.hom := by
    have h' := congrArg Cell.shape hz
    change leftZigzag (Cell.shape θ) (Cell.shape κ) = (λ_ p.shape).hom ≫ (ρ_ p.shape).inv at h'
    rw [hκ₀] at h'
    exact h'.trans h₀.symm
  have hθ₀ : Cell.shape θ = η₀.hom := by
    refine (postcompEquivalenceOfIso η₀ ε₀ A.shape).functor.map_injective ?_
    change Cell.shape θ ▷ p.shape = η₀.hom ▷ p.shape
    refine (cancel_mono ((α_ p.shape g₀ p.shape).hom ≫ p.shape ◁ ε₀.hom)).1 ?_
    simp [leftZigzag, bicategoricalComp] at hz₀
    exact hz₀
  refine ⟨r, fun g u => ?_, fun g u => ?_⟩
  · rw [← hκ, ← hκ₀]
    exact κ.over g u
  · rw [← hθ, ← hθ₀]
    exact θ.over g u

end Chart

end HigherFusion

end
