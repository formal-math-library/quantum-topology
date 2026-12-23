/-
Factors of a network of coproducts and products joined to one.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Act

/-!
# Factors of a network joined to one

The contraction of a diagram with a Hopf object is the value of a network: vectors with one factor
for each crossing, in the order of the lower circles, an endomorphism for each factor, the
rearrangement to the order of the upper circles, and a form. Some factors may be replaced by
others, both in the vector and in the form. If what lies between the two replacements is an
endomorphism for each of the old factors, then the new network has the value of the old one with
these endomorphisms.

## Main results

* `comulPow_append`, `mulPow_append`: the coproducts and the products with the factors of two lists.
* `value_act_act`: the value of a network some of whose factors are replaced.
-/

open CategoryTheory MonoidalCategory Kuperberg
open scoped MonObj ComonObj HopfObj

universe w v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : Type w} (H : C)

/-- The tensor power with one factor is the object itself. -/
def single (a : X) : tensorPow H [a].length ≅ H :=
  ρ_ H

section Coproducts

variable [ComonObj H]

/-- The coproduct of the second factor of a coproduct, before two morphisms. -/
theorem comul_append_aux {A R S : C} (f : H ⟶ A) (g : H ⟶ R) (p : A ⊗ R ⟶ S) :
    Δ ≫ H ◁ (Δ ≫ (f ⊗ₘ g) ≫ p) = Δ ≫ ((Δ ≫ H ◁ f) ⊗ₘ g) ≫ (α_ H A R).hom ≫ H ◁ p := by
  have h : ((Δ ≫ H ◁ f) ⊗ₘ g) = Δ ▷ H ≫ ((𝟙 H ⊗ₘ f) ⊗ₘ g) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom]
  rw [h, Category.assoc, associator_naturality_assoc, ← ComonObj.comul_assoc_assoc]
  simp

/-- The coproduct with one factor for each entry of two lists. -/
theorem comulPow_append (y r : List X) :
    comulPow H (y ++ r).length =
      Δ ≫ (comulPow H y.length ⊗ₘ comulPow H r.length) ≫ (tensorPowAppend H y r).hom := by
  induction y with
  | nil =>
    change comulPow H r.length = Δ ≫ (ε ⊗ₘ comulPow H r.length) ≫ (λ_ _).hom
    rw [tensorHom_def, Category.assoc, ComonObj.counit_comul_assoc, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  | cons a y ih =>
    change Δ ≫ H ◁ comulPow H (y ++ r).length = _
    rw [ih]
    exact comul_append_aux H _ _ _

/-- Replacing the later factors of a coproduct. -/
@[reassoc]
theorem comulPow_behind (l : List X) {r s : List X}
    {φ : tensorPow H r.length ⟶ tensorPow H s.length}
    (h : comulPow H r.length ≫ φ = comulPow H s.length) :
    comulPow H (l ++ r).length ≫ behind H l φ = comulPow H (l ++ s).length := by
  rw [comulPow_append, comulPow_append, behind]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, h]

/-- Replacing the first factors of a coproduct. -/
@[reassoc]
theorem comulPow_onFront {x y : List X} {φ : tensorPow H x.length ⟶ tensorPow H y.length}
    (h : comulPow H x.length ≫ φ = comulPow H y.length) (r : List X) :
    comulPow H (x ++ r).length ≫ onFront H φ r = comulPow H (y ++ r).length := by
  rw [comulPow_append, comulPow_append, onFront]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, h]

/-- The coproduct with one factor. -/
theorem comulPow_singleton (a : X) : comulPow H [a].length = (single H a).inv :=
  ComonObj.comul_counit H

/-- The coproduct of a single factor, in the place of the factor. -/
theorem comulPow_singleton_comp (a : X) (y : List X) :
    comulPow H [a].length ≫ (single H a).hom ≫ comulPow H y.length = comulPow H y.length := by
  rw [comulPow_singleton, Iso.inv_hom_id_assoc]

end Coproducts

section Products

variable [MonObj H]

/-- The product of the second factor of a product, after two morphisms. -/
theorem mul_append_aux {A R S : C} (f : A ⟶ H) (g : R ⟶ H) (p : S ⟶ A ⊗ R) :
    H ◁ (p ≫ (f ⊗ₘ g) ≫ μ) ≫ μ = (H ◁ p ≫ (α_ H A R).inv) ≫ ((H ◁ f ≫ μ) ⊗ₘ g) ≫ μ := by
  have h : ((H ◁ f ≫ μ) ⊗ₘ g) = ((𝟙 H ⊗ₘ f) ⊗ₘ g) ≫ μ ▷ H := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
  rw [h, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc,
    MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  simp

/-- The product of the factors of two lists. -/
theorem mulPow_append (y r : List X) :
    mulPow H (y ++ r).length =
      (tensorPowAppend H y r).inv ≫ (mulPow H y.length ⊗ₘ mulPow H r.length) ≫ μ := by
  induction y with
  | nil =>
    change mulPow H r.length = (λ_ _).inv ≫ (η ⊗ₘ mulPow H r.length) ≫ μ
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  | cons a y ih =>
    change H ◁ mulPow H (y ++ r).length ≫ μ = _
    rw [ih]
    exact mul_append_aux H _ _ _

/-- Replacing the later factors of a product. -/
@[reassoc]
theorem behind_mulPow (l : List X) {r s : List X}
    {φ : tensorPow H r.length ⟶ tensorPow H s.length}
    (h : φ ≫ mulPow H s.length = mulPow H r.length) :
    behind H l φ ≫ mulPow H (l ++ s).length = mulPow H (l ++ r).length := by
  rw [mulPow_append, mulPow_append, behind]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, h]

/-- Replacing the first factors of a product. -/
@[reassoc]
theorem onFront_mulPow {x y : List X} {φ : tensorPow H x.length ⟶ tensorPow H y.length}
    (h : φ ≫ mulPow H y.length = mulPow H x.length) (r : List X) :
    onFront H φ r ≫ mulPow H (y ++ r).length = mulPow H (x ++ r).length := by
  rw [mulPow_append, mulPow_append, onFront]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, h]

/-- The product with one factor. -/
theorem mulPow_singleton (a : X) : mulPow H [a].length = (single H a).hom :=
  MonObj.mul_one H

/-- The product of some factors, in the place of a single factor. -/
theorem comp_mulPow_singleton (a : X) (y : List X) :
    (mulPow H y.length ≫ (single H a).inv) ≫ mulPow H [a].length = mulPow H y.length := by
  rw [mulPow_singleton, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Products

section Networks

variable [SymmetricCategory C] [DecidableEq X] {L L' U U' x y y' S S' : List X}

/-- The value of a network: a morphism to a tensor power, an endomorphism for each factor, the
symmetry to another order of the factors, and a morphism from the tensor power. -/
def value {Z W : C} (f : X → (H ⟶ H)) (A : Z ⟶ tensorPow H L.length)
    (B : tensorPow H U.length ⟶ W) (h : L.Perm U) : Z ⟶ W :=
  A ≫ tensorMap H f L ≫ reorder H h ≫ B

omit [SymmetricCategory C] [DecidableEq X] in
/-- The endomorphisms of the factors depend on the values at the names of the factors only. -/
theorem tensorMap_congr {f g : X → (H ⟶ H)} {l : List X} (h : ∀ a ∈ l, f a = g a) :
    tensorMap H f l = tensorMap H g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a ⊗ₘ tensorMap H f l = g a ⊗ₘ tensorMap H g l
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

omit [SymmetricCategory C] [DecidableEq X] in
/-- The identity at every factor. -/
theorem tensorMap_id (l : List X) : tensorMap H (fun _ => 𝟙 H) l = 𝟙 _ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change 𝟙 H ⊗ₘ tensorMap H _ l = 𝟙 (H ⊗ tensorPow H l.length)
    rw [ih, id_tensorHom_id]

/-- The value of a network in which the factors `x` are replaced by factors `y`, rearranged to `y'`,
and then joined to the factors `x` again. -/
theorem value_act_act {Z W : C} {f g : X → (H ⟶ H)} {A : Z ⟶ tensorPow H L.length}
    {B : tensorPow H U.length ⟶ W} (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (ψ : tensorPow H y'.length ⟶ tensorPow H x.length) (h : L.Perm (x ++ S))
    (h' : (y ++ S).Perm L') (k : U'.Perm (y' ++ S')) (k' : (x ++ S').Perm U) (e : L.Perm U)
    (e' : L'.Perm U') (hy : y.Perm y') (hL : L.Nodup) (hL' : L'.Nodup)
    (hfg : ∀ a ∈ S, f a = g a)
    (hx : φ ≫ tensorMap H f y ≫ reorder H hy ≫ ψ = tensorMap H g x) :
    value H f (A ≫ act H φ h h') (act H ψ k k' ≫ B) e' = value H g A B e := by
  have hS : S.Perm S' := (List.perm_append_left_iff x).1 (h.symm.trans (e.trans k'.symm))
  have hyS := h'.nodup_iff.2 hL'
  have hxS := h.nodup_iff.1 hL
  have hy'S : (y' ++ S).Nodup := (hy.append_right S).nodup_iff.1 hyS
  have e₁ : reorder H ((h'.trans e').trans k) =
      onFront H (reorder H hy) S ≫ behind H y' (reorder H hS) := by
    rw [onFront_reorder H hy S hyS, behind_reorder H y' hS hy'S, reorder_trans H _ _ hyS]
  have e₂ : reorder H (h.symm.trans (e.trans k'.symm)) = behind H x (reorder H hS) := by
    rw [behind_reorder H x hS hxS]
  have e₃ : tensorMap H g L ≫ reorder H e =
      reorder H h ≫ tensorMap H g (x ++ S) ≫ reorder H (h.symm.trans (e.trans k'.symm)) ≫
        reorder H k' := by
    rw [← tensorMap_reorder_assoc H g h hL, reorder_trans H _ k' hxS, reorder_trans H h _ hL]
  rw [value, value, reassoc_of% e₃, e₂, tensorMap_append, ← tensorMap_congr H hfg, ← hx]
  simp only [act, Category.assoc]
  rw [← tensorMap_reorder_assoc H f h' hyS, reorder_trans_assoc H h' e' hyS,
    reorder_trans_assoc H _ k hyS, e₁, tensorMap_append]
  simp only [Category.assoc, ← onFront_comp]
  rw [← onFront_behind_assoc H (reorder H hy), ← onFront_behind_assoc H ψ,
    ← onFront_behind_assoc H ψ]

end Networks

end FurtherProofs.KuperbergFramed
