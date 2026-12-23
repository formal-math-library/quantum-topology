/-
Morphisms to tensor powers with named factors, side by side.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Merge

/-!
# Morphisms to tensor powers with named factors, side by side

Two morphisms `a` and `b` to tensor powers whose factors are named by lists `x` and `y` give one to
the tensor power named by `x ++ y`. The rearrangements of the factors become symmetries of the
sources.

## Main definitions

* `FurtherProofs.KuperbergFramed.join H a b`: two morphisms side by side.

## Main results

* `FurtherProofs.KuperbergFramed.join_assoc`, `FurtherProofs.KuperbergFramed.join_block`,
  `FurtherProofs.KuperbergFramed.join_exchange`: rearrangements of two, three and four blocks.
-/

open CategoryTheory MonoidalCategory Kuperberg
open scoped MonObj ComonObj HopfObj

universe w v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type w} (H : C)
  {Z W V Y : C} {x y z t : List X}

/-- Two morphisms to tensor powers with factors named by `x` and by `y`, side by side. -/
def join (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length) :
    Z ⊗ W ⟶ tensorPow H (x ++ y).length :=
  (a ⊗ₘ b) ≫ (tensorPowAppend H x y).hom

/-- Morphisms before two morphisms side by side. -/
@[reassoc]
theorem comp_join {Z' W' : C} (f : Z' ⟶ Z) (g : W' ⟶ W) (a : Z ⟶ tensorPow H x.length)
    (b : W ⟶ tensorPow H y.length) : (f ⊗ₘ g) ≫ join H a b = join H (f ≫ a) (g ≫ b) := by
  rw [join, join, tensorHom_comp_tensorHom_assoc]

/-- Two morphisms side by side, split again. -/
@[reassoc (attr := simp)]
theorem join_inv (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length) :
    join H a b ≫ (tensorPowAppend H x y).inv = (a ⊗ₘ b) := by
  rw [join, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A morphism of the first factors. -/
@[reassoc]
theorem join_onFront (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length)
    (φ : tensorPow H x.length ⟶ tensorPow H z.length) :
    join H a b ≫ onFront H φ y = join H (a ≫ φ) b := by
  rw [join, join, onFront, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A morphism of the later factors. -/
@[reassoc]
theorem join_behind (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length)
    (φ : tensorPow H y.length ⟶ tensorPow H z.length) :
    join H a b ≫ behind H x φ = join H a (b ≫ φ) := by
  rw [join, join, behind, Category.assoc, Iso.hom_inv_id_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- Endomorphisms of all factors. -/
@[reassoc]
theorem join_tensorMap (f : X → (H ⟶ H)) (a : Z ⟶ tensorPow H x.length)
    (b : W ⟶ tensorPow H y.length) :
    join H a b ≫ tensorMap H f (x ++ y) = join H (a ≫ tensorMap H f x) (b ≫ tensorMap H f y) := by
  rw [tensorMap_append, join_onFront_assoc, join_behind]

/-- A morphism beside a single factor. -/
theorem join_single (a : X) (b : W ⟶ tensorPow H y.length) :
    join H (x := [a]) (single H a).inv b = H ◁ b := by
  change ((ρ_ H).inv ⊗ₘ b) ≫ (α_ H (𝟙_ C) (tensorPow H y.length)).hom ≫ H ◁ (λ_ _).hom = H ◁ b
  rw [tensorHom_def']
  simp

variable [SymmetricCategory C] [DecidableEq X]

/-- Three morphisms side by side, with other brackets. -/
@[reassoc]
theorem join_assoc (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length)
    (c : V ⟶ tensorPow H z.length) (h : ((x ++ y) ++ z).Perm (x ++ (y ++ z)))
    (hx : ((x ++ y) ++ z).Nodup) :
    join H (join H a b) c ≫ reorder H h = (α_ Z W V).hom ≫ join H a (join H b c) := by
  have e : reorder H h = eqToHom (congrArg (fun l : List X => tensorPow H l.length)
      (List.append_assoc x y z)) := by
    rw [← reorder_of_eq H (List.append_assoc x y z) hx]
  have h₁ := tensorPowAppend_assoc H x y z
  have h₂ : join H (join H a b) c = ((a ⊗ₘ b) ⊗ₘ c) ≫ (tensorPowAppend H x y).hom ▷
      tensorPow H z.length ≫ (tensorPowAppend H (x ++ y) z).hom := by
    rw [join, join, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [e, h₂, Category.assoc, h₁]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [associator_naturality_assoc, join, join, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

/-- Three morphisms side by side, with other brackets. -/
@[reassoc]
theorem join_assoc_inv (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length)
    (c : V ⟶ tensorPow H z.length) (h : (x ++ (y ++ z)).Perm ((x ++ y) ++ z))
    (hx : (x ++ (y ++ z)).Nodup) :
    join H a (join H b c) ≫ reorder H h = (α_ Z W V).inv ≫ join H (join H a b) c := by
  have e := join_assoc H a b c h.symm (h.nodup_iff.1 hx)
  rw [← cancel_epi (α_ Z W V).hom, ← reassoc_of% e, Iso.hom_inv_id_assoc,
    reorder_symm H h.symm h (h.nodup_iff.1 hx), Category.comp_id]

/-- The second of three morphisms side by side brought to the front. -/
@[reassoc]
theorem join_block (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length)
    (c : V ⟶ tensorPow H z.length) (h : (x ++ (y ++ z)).Perm (y ++ (x ++ z)))
    (hx : (x ++ (y ++ z)).Nodup) :
    join H a (join H b c) ≫ reorder H h =
      (α_ Z W V).inv ≫ (β_ Z W).hom ▷ V ≫ (α_ W Z V).hom ≫ join H b (join H a c) := by
  have h₁ : join H a (join H b c) = (a ⊗ₘ (b ⊗ₘ c)) ≫ tensorPow H x.length ◁
      (tensorPowAppend H y z).hom ≫ (tensorPowAppend H x (y ++ z)).hom := by
    rw [join, join, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₂ : join H b (join H a c) = (b ⊗ₘ (a ⊗ₘ c)) ≫ tensorPow H y.length ◁
      (tensorPowAppend H x z).hom ≫ (tensorPowAppend H y (x ++ z)).hom := by
    rw [join, join, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [reorder_block H x y z h hx, blockHom, h₁, h₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    tensorHom_braiding_aux_assoc]

/-- Two pairs of morphisms side by side, of which the second and the third change places. -/
@[reassoc]
theorem join_exchange (a : Z ⟶ tensorPow H x.length) (b : W ⟶ tensorPow H y.length)
    (c : V ⟶ tensorPow H z.length) (d : Y ⟶ tensorPow H t.length)
    (h : ((x ++ y) ++ (z ++ t)).Perm ((x ++ z) ++ (y ++ t)))
    (hx : ((x ++ y) ++ (z ++ t)).Nodup) :
    join H (join H a b) (join H c d) ≫ reorder H h =
      tensorμ Z W V Y ≫ join H (join H a c) (join H b d) := by
  have p₁ : ((x ++ y) ++ (z ++ t)).Perm (x ++ (y ++ (z ++ t))) := .of_eq (List.append_assoc _ _ _)
  have p₂ : (y ++ (z ++ t)).Perm (z ++ (y ++ t)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right t
  have p₃ : ((x ++ z) ++ (y ++ t)).Perm (x ++ (z ++ (y ++ t))) := .of_eq (List.append_assoc _ _ _)
  have hx₁ := p₁.nodup_iff.1 hx
  have hx₂ := (p₂.append_left x).nodup_iff.1 hx₁
  have e : reorder H h = reorder H p₁ ≫ behind H x (reorder H p₂) ≫ reorder H p₃.symm := by
    rw [behind_reorder H x p₂ hx₁, reorder_trans H _ _ hx₁, reorder_trans H _ _ hx]
  have e' := join_assoc_inv H a c (join H b d) p₃.symm hx₂
  rw [e, join_assoc_assoc H a b (join H c d) p₁ hx, join_behind_assoc,
    join_block H b c d p₂ hx₁.of_append_right]
  have e₃ : ∀ {A B : C} (g : A ⟶ B) (w : B ⟶ tensorPow H (z ++ (y ++ t)).length),
      join H a (g ≫ w) = Z ◁ g ≫ join H a w := fun g w => by
    rw [← id_tensorHom, comp_join, Category.id_comp]
  simp only [tensorμ, e₃, Category.assoc, e']

end FurtherProofs.KuperbergFramed
