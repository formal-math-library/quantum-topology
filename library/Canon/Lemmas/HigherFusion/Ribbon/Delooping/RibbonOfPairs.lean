import Canon.Lemmas.HigherFusion.Ribbon.Delooping.PairsDoubling
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.RibbonOfUnwinds

/-!
# Automorphisms of the identity that compare with all ribbon pairs

A natural automorphism `φ` of the identity of a braided category with duals is a ribbon structure
as soon as, along every morphism from an object to a ribbon pair of the enlargement, its square
goes to the square of the automorphism of the pair and its failure to be multiplicative to the
inverse of the double braiding.

## Main results

* `HigherFusion.isRibbon_of_pairs`: the criterion.
-/

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

noncomputable section

universe v u

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **The criterion.** -/
theorem isRibbon_of_pairs (φ : 𝟭 C ≅ 𝟭 C)
    (hsq : ∀ (x : C) (a : RibbonPair (Enlargement C)) (i : (Enlargement.incl C).obj x ⟶ a.obj),
      (Enlargement.incl C).map (φ.hom.app x ≫ φ.hom.app x) ≫ i =
        i ≫ a.twist.hom ≫ a.twist.hom)
    (hmul : ∀ (x y : C) (a b : RibbonPair (Enlargement C))
      (i : (Enlargement.incl C).obj x ⟶ a.obj) (j : (Enlargement.incl C).obj y ⟶ b.obj),
      (Enlargement.incl C).map (φ.inv.app (x ⊗ y) ≫ (φ.hom.app x ⊗ₘ φ.hom.app y)) ≫
          δ (Enlargement.incl C) x y ≫ (i ⊗ₘ j) =
        δ (Enlargement.incl C) x y ≫ (i ⊗ₘ j) ≫
          (RibbonPair.tensor a b).twist.inv ≫ (a.twist.hom ⊗ₘ b.twist.hom)) :
    TensorCat.IsRibbon φ := by
  refine isRibbon_of_unwinds (fun x y => ?_) fun x => ?_
  · obtain ⟨a, i, p, hi⟩ := Enlargement.exists_ribbonPair_retract x
    obtain ⟨b, j, q, hj⟩ := Enlargement.exists_ribbonPair_retract y
    have hS : (RibbonPair.tensor a b).twist.inv ≫ (a.twist.hom ⊗ₘ b.twist.hom) =
        (β_ b.obj a.obj).inv ≫ (β_ a.obj b.obj).inv := by
      simp [RibbonPair.tensor, BraidedCategory.braiding_inv_naturality]
    have h := (hmul x y a b i j).trans
      (congrArg (fun g => δ (Enlargement.incl C) x y ≫ (i ⊗ₘ j) ≫ g) hS)
    rw [BraidedCategory.braiding_inv_naturality_assoc,
      BraidedCategory.braiding_inv_naturality] at h
    have e : δ (Enlargement.incl C) x y ≫
        (β_ ((Enlargement.incl C).obj y) ((Enlargement.incl C).obj x)).inv ≫
          (β_ ((Enlargement.incl C).obj x) ((Enlargement.incl C).obj y)).inv =
        (Enlargement.incl C).map ((β_ y x).inv ≫ (β_ x y).inv) ≫
          δ (Enlargement.incl C) x y := by
      have e₀ : ∀ u v : C, δ (Enlargement.incl C) u v ≫
          (β_ ((Enlargement.incl C).obj v) ((Enlargement.incl C).obj u)).inv =
            (Enlargement.incl C).map (β_ v u).inv ≫ δ (Enlargement.incl C) v u := fun u v => by
        rw [← cancel_epi ((Enlargement.incl C).map (β_ v u).hom), ← Functor.map_comp_assoc,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_braiding]
        simp
      rw [reassoc_of% e₀ x y, e₀ y x, Functor.map_comp, Category.assoc]
    rw [reassoc_of% e] at h
    have hc : δ (Enlargement.incl C) x y ≫ (i ⊗ₘ j) ≫ (p ⊗ₘ q) =
        δ (Enlargement.incl C) x y := by
      rw [tensorHom_comp_tensorHom, hi, hj, id_tensorHom_id, Category.comp_id]
    have h' := congrArg (· ≫ (p ⊗ₘ q)) h
    simp only [Category.assoc, hc] at h'
    have key : φ.inv.app (x ⊗ y) ≫ (φ.hom.app x ⊗ₘ φ.hom.app y) =
        (β_ y x).inv ≫ (β_ x y).inv :=
      (Enlargement.incl C).map_injective ((cancel_mono _).1 h')
    have n₁ : (φ.hom.app x ⊗ₘ φ.hom.app y) ≫ (β_ x y).hom ≫ (β_ y x).hom =
        (β_ x y).hom ≫ (β_ y x).hom ≫ (φ.hom.app x ⊗ₘ φ.hom.app y) := by
      simp
    rw [← n₁]
    have key' := congrArg (fun g => φ.hom.app (x ⊗ y) ≫ g ≫ (β_ x y).hom ≫ (β_ y x).hom) key
    simp at key'
    simpa using key'.symm
  · obtain ⟨a, i, p, hi⟩ := Enlargement.exists_ribbonPair_retract x
    exact Enlargement.unwinds_of_retract hi (hsq x a i)

end HigherFusion

end
