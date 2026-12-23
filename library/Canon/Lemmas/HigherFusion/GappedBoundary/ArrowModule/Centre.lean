/-
Endomorphisms of the action on an arrow module.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.Bimodule
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.Rigidity

/-!
# Endomorphisms of the action on arrow modules

Let `X` generate by sums of retracts.  A natural endomorphism of `n ↦ n ⊙ᵣ z` on the arrow module
of `X` is, on the triples `(0, x, 0)`, the action of one endomorphism `θ` of `z`: the free triple
`(𝟙, X, ρ)` ties its value at `X` to its value at `𝟙`.

* `HigherFusion.ArrowModule.incl`: the functor `x ↦ (0, x, 0)`.
* `HigherFusion.ArrowModule.exists_endo_incl`: the endomorphism.
* `HigherFusion.ArrowModule.exists_iso_incl`: its version for automorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open FusionFieldTheory.Coherence (Pairs)
open scoped MonoidalRightAction

noncomputable section

namespace HigherFusion.ArrowModule

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

instance hasZeroObject_carrier : HasZeroObject C.carrier := by
  obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
  infer_instance

variable (X : C.carrier)

open scoped ZeroObject in
/-- The triples `(0, x, 0)`. -/
def incl : C.carrier ⥤ Pairs C.carrier X where
  obj x := Comma.mk 0 x 0
  map f := ⟨0, f, by simp⟩
  map_id x := CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl
  map_comp f g := CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) rfl

attribute [local instance] rightAction

variable {X} (hX : GeneratesByRetracts X)

include hX in
/-- A natural endomorphism of the action of `z` is the action of an endomorphism of `z` on the
triples `(0, x, 0)`. -/
theorem exists_endo_incl {z : C.carrier} (e : ∀ n : Pairs C.carrier X, n ⊙ᵣ z ⟶ n ⊙ᵣ z)
    (he : ∀ {n n' : Pairs C.carrier X} (f : n ⟶ n'), f ⊵ᵣ z ≫ e n' = e n ≫ f ⊵ᵣ z) :
    ∃ θ : z ⟶ z, ∀ x, e ((incl X).obj x) = (incl X).obj x ⊴ᵣ θ := by
  let n₀ : Pairs C.carrier X := Comma.mk (𝟙_ C.carrier) X (ρ_ X).hom
  let θ : z ⟶ z := (λ_ z).inv ≫ (e n₀).left ≫ (λ_ z).hom
  let η : ∀ x, x ⊗ z ⟶ x ⊗ z := fun x => (e ((incl X).obj x)).right
  have harrow : η X = X ◁ θ := by
    let ι : (incl X).obj X ⟶ n₀ := ⟨0, 𝟙 X, by
      change X ◁ (0 : _ ⟶ 𝟙_ C.carrier) ≫ (ρ_ X).hom = 0 ≫ 𝟙 X
      simp⟩
    have h : (𝟙 X) ▷ z ≫ (e n₀).right = η X ≫ (𝟙 X) ▷ z := congrArg CommaMorphism.right (he ι)
    simp only [id_whiskerRight] at h
    replace h := ((Category.id_comp _).symm.trans h).trans (Category.comp_id _)
    have hw : X ◁ (e n₀).left ≫ (α_ X (𝟙_ C.carrier) z).inv ≫ (ρ_ X).hom ▷ z =
        ((α_ X (𝟙_ C.carrier) z).inv ≫ (ρ_ X).hom ▷ z) ≫ (e n₀).right :=
      (e n₀).w
    rw [← h]
    refine (cancel_epi ((α_ X (𝟙_ C.carrier) z).inv ≫ (ρ_ X).hom ▷ z)).1 (hw.symm.trans ?_)
    simp only [θ]
    monoidal
  refine ⟨θ, fun x => CommaMorphism.ext ?_ ?_⟩
  · exact ((tensorRight z).map_isZero (isZero_zero C.carrier)).eq_of_src _ _
  · refine eq_of_retracts hX (fun f => f ▷ z) (fun f => f ▷ z) (fun s r hsr => ?_) η
      (fun x => x ◁ θ) (fun f => ?_) (fun f => (whisker_exchange f θ).symm) harrow x
    · simp only [← comp_whiskerRight, ← sum_whiskerRight, hsr, id_whiskerRight]
    · exact congrArg CommaMorphism.right (he ((incl X).map f))

include hX in
/-- A natural automorphism of the action of `z` is the action of an automorphism of `z` on the
triples `(0, x, 0)`. -/
theorem exists_iso_incl {z : C.carrier} (e : ∀ n : Pairs C.carrier X, n ⊙ᵣ z ≅ n ⊙ᵣ z)
    (he : ∀ {n n' : Pairs C.carrier X} (f : n ⟶ n'),
      f ⊵ᵣ z ≫ (e n').hom = (e n).hom ≫ f ⊵ᵣ z) :
    ∃ θ : z ≅ z, ∀ x, (e ((incl X).obj x)).hom = (incl X).obj x ⊴ᵣ θ.hom := by
  obtain ⟨θ, hθ⟩ := exists_endo_incl hX (fun n => (e n).hom) he
  obtain ⟨θ', hθ'⟩ := exists_endo_incl hX (fun n => (e n).inv) fun {n n'} f => by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (he f).symm
  have hinv : ∀ f g : z ⟶ z, 𝟙_ C.carrier ◁ (f ≫ g) = 𝟙 _ → f ≫ g = 𝟙 z := fun f g h => by
    have h' := congrArg (fun t => (λ_ z).inv ≫ t ≫ (λ_ z).hom) h
    simpa using h'
  refine ⟨⟨θ, θ', hinv _ _ ?_, hinv _ _ ?_⟩, hθ⟩
  · have h := congrArg CommaMorphism.right (e ((incl X).obj (𝟙_ C.carrier))).hom_inv_id
    rw [hθ, hθ'] at h
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).trans h
  · have h := congrArg CommaMorphism.right (e ((incl X).obj (𝟙_ C.carrier))).inv_hom_id
    rw [hθ, hθ'] at h
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).trans h

end HigherFusion.ArrowModule
