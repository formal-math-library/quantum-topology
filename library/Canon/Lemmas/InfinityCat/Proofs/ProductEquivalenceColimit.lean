import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SiftedTransports
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase

/-!
# Colimits along equivalences onto products

Let `X` and `Y` be quasicategories.  In a quasicategory with a categorical
equivalence onto `X ⊗ Y` a cocone is a colimit cocone as soon as its two components are, and
diagrams lift the colimit cocones of their components
(Lurie, *Higher topos theory*, Proposition 5.5.3.5).

## Main results

* `InfinityCat.isColimitCocone_comp_iff_of_areEquivalentMaps`
* `InfinityCat.IsColimitCocone.of_components`
* `InfinityCat.exists_cocone_of_components`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {K X Y Z W : SSet.{u}}

/-- Equivalent maps carry a cocone to colimit cocones together. -/
theorem isColimitCocone_comp_iff_of_areEquivalentMaps [Quasicategory Y] {f g : X ⟶ Y}
    (h : AreEquivalentMaps f g) {c : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x) :
    IsColimitCocone (c ≫ f) (f.app _ x) ↔ IsColimitCocone (c ≫ g) (g.app _ x) := by
  rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder]
  exact IsColimitCylinder.comp_iff_of_equivalent hx h

/-- A categorical equivalence preserves and reflects colimit cocones. -/
theorem isColimitCocone_comp_iff_of_isCategoricalEquivalence [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : IsCategoricalEquivalence_o f) {c : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x) :
    IsColimitCocone (c ≫ f) (f.app _ x) ↔ IsColimitCocone c x := by
  rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder]
  exact isColimitCylinder_comp_iff_of_isCategoricalEquivalence hf hx

section Product

/-- The two factors, as a family. -/
abbrev pairFamily (X Y : SSet.{u}) (b : Bool) : SSet.{u} := cond b X Y

instance quasicategory_pairFamily [Quasicategory X] [Quasicategory Y] :
    ∀ b, Quasicategory (pairFamily X Y b) :=
  fun b => Bool.rec (inferInstanceAs (Quasicategory Y)) (inferInstanceAs (Quasicategory X)) b

/-- The product of two simplicial sets as a product of their family. -/
noncomputable abbrev pairFan (X Y : SSet.{u}) : Fan (pairFamily X Y) :=
  Fan.mk (X ⊗ Y) fun b => Bool.rec (snd X Y) (fst X Y) b

/-- It is a product. -/
noncomputable def isLimitPairFan (X Y : SSet.{u}) : IsLimit (pairFan X Y) :=
  Fan.IsLimit.mk _ (fun s => lift (s.proj true) (s.proj false))
    (fun s b => by cases b <;> simp [pairFan])
    (fun s m hm => CartesianMonoidalCategory.hom_ext _ _
      (by simpa [pairFan] using hm true) (by simpa [pairFan] using hm false))

variable [Quasicategory X] [Quasicategory Y] [Quasicategory Z] {e : Z ⟶ X ⊗ Y}
  (he : IsCategoricalEquivalence_o e)

include he

/-- A cocone in a quasicategory equivalent to a product of two is a colimit cocone when its two
components are. -/
theorem IsColimitCocone.of_components {c : K ⊗ Δ[1] ⟶ Z} {x : Z _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x)
    (h₁ : IsColimitCocone (c ≫ e ≫ fst X Y) ((e ≫ fst X Y).app _ x))
    (h₂ : IsColimitCocone (c ≫ e ≫ snd X Y) ((e ≫ snd X Y).app _ x)) : IsColimitCocone c x := by
  refine (isColimitCocone_comp_iff_of_isCategoricalEquivalence he hx).1 ?_
  refine IsColimitCocone.of_isLimit_fan (isLimitPairFan X Y)
    (by rw [← Category.assoc, hx, SSet.const_comp]) fun b => ?_
  cases b
  · simp only [← Category.assoc] at h₂
    exact h₂
  · simp only [← Category.assoc] at h₁
    exact h₁

/-- A diagram whose image is a constant diagram and a diagram with a colimit cocone is under a
cocone whose components are equivalent to the constant cocone and a colimit cocone. -/
theorem exists_cocone_of_components (d : K ⟶ Z) {b : X _⦋0⦌}
    (hb : d ≫ e ≫ fst X Y = SSet.const b) {k : K ⊗ Δ[1] ⟶ Y} {y : Y _⦋0⦌}
    (hk₀ : ι₀ ≫ k = d ≫ e ≫ snd X Y) (hk : IsColimitCocone k y) :
    ∃ (c : K ⊗ Δ[1] ⟶ Z) (x : Z _⦋0⦌), ι₀ ≫ c = d ∧ ι₁ ≫ c = SSet.const x ∧
      AreEquivalentMaps (SSet.const b) (c ≫ e ≫ fst X Y) ∧
      IsColimitCocone (c ≫ e ≫ snd X Y) ((e ≫ snd X Y).app _ x) := by
  let k' : K ⊗ Δ[1] ⟶ X ⊗ Y := lift (SSet.const b) k
  have hk' : ι₁ ≫ k' = SSet.const ((b, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, SSet.comp_const]
      exact (SSet.const_comp ((b, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) (fst X Y)).symm
    · rw [Category.assoc, lift_snd, hk.1]
      exact (SSet.const_comp ((b, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) (snd X Y)).symm
  have hd : d ≫ e = ι₀ ≫ k' := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, hb, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, lift_snd, hk₀]
  obtain ⟨c, x, hc₀, hc₁, H, ε, hH, hε, hHε⟩ := exists_cylinder_of_homotopy he.hasHomotopyLifts d
    hk' (Homotopy.ofCylinder (Homotopy.constant (d ≫ e)).h (Homotopy.constant _).h₀
      ((Homotopy.constant _).h₁.trans hd))
    fun v => isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (d ≫ e)).track v) rfl
      (Homotopy.isInvertible_constant (d ≫ e) v)
  refine ⟨c, x, hc₀, hc₁, ?_, ?_⟩
  · have h := (AreEquivalentMaps.of_homotopy H hH).postcomp (fst X Y)
    rw [Category.assoc, lift_fst] at h
    exact h.symm
  · let H' : Homotopy (c ≫ e ≫ snd X Y) k := Homotopy.ofCylinder (H.h ≫ snd X Y)
      (by rw [← Category.assoc, H.h₀, Category.assoc])
      (by rw [← Category.assoc, H.h₁, lift_snd])
    refine isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.iff_of_homotopy H'
      (fun v => isEquivalenceEdge_of_edge_eq (e := (H.track v).map (snd X Y)) rfl
        ((hH v).map fun I => I.map _))
      ((ε.map (snd X Y)).ofEq rfl rfl) ⟨(hε.some.map _).ofEq rfl⟩ ?_).2
      (isColimitCocone_iff_isColimitCylinder.1 hk))
    change ι₁ ▷ Δ[1] ≫ H.h ≫ snd X Y = _
    rw [← Category.assoc, hHε, Category.assoc, yonedaEquiv_symm_comp]
    rfl

end Product

end InfinityCat
