/-
Products of formal finite sums.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Matrix
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Places

/-!
# Products of formal sums

A biadditive functor of two variables extends to formal sums: the summands of a product are the
products of the summands, in lexicographic order, so that products are strictly associative if
those of the summands are.

## Main definitions

* `Biadditive C C' C''`: biadditive functors of two variables;
* `Biadditive.prod`, `Biadditive.prodMap`: their values on formal sums and matrices.
-/

universe v u v' u' v'' u''

noncomputable section

open CategoryTheory

namespace FurtherProofs.GrayCategories

/-- A biadditive functor of two variables. -/
structure Biadditive (C : Type u) (C' : Type u') (C'' : Type u'') [Category.{v} C] [Preadditive C]
    [Category.{v'} C'] [Preadditive C'] [Category.{v''} C''] [Preadditive C''] where
  /-- The values. -/
  obj : C → C' → C''
  /-- The morphisms between them. -/
  map {X X' : C} {Y Y' : C'} (f : X ⟶ X') (g : Y ⟶ Y') : obj X Y ⟶ obj X' Y'
  /-- Identities are preserved. -/
  map_id (X : C) (Y : C') : map (𝟙 X) (𝟙 Y) = 𝟙 (obj X Y)
  /-- Composites are preserved. -/
  map_comp {X X' X'' : C} {Y Y' Y'' : C'} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') : map (f ≫ f') (g ≫ g') = map f g ≫ map f' g'
  /-- It is additive on the left. -/
  map_add_left {X X' : C} {Y Y' : C'} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    map (f + f') g = map f g + map f' g
  /-- It is additive on the right. -/
  map_add_right {X X' : C} {Y Y' : C'} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    map f (g + g') = map f g + map f g'

namespace Biadditive

variable {C : Type u} {C' : Type u'} {C'' : Type u''} [Category.{v} C] [Preadditive C]
  [Category.{v'} C'] [Preadditive C'] [Category.{v''} C''] [Preadditive C'']
  (T : Biadditive C C' C'')

section

variable {X X' : C} {Y Y' : C'}

/-- Sums are preserved on the left. -/
theorem map_sum_left {I : Type*} (s : Finset I) (f : I → (X ⟶ X')) (g : Y ⟶ Y') :
    T.map (∑ i ∈ s, f i) g = ∑ i ∈ s, T.map (f i) g :=
  map_sum (AddMonoidHom.mk' (fun f => T.map f g) fun f f' => T.map_add_left f f' g) f s

/-- Sums are preserved on the right. -/
theorem map_sum_right {I : Type*} (s : Finset I) (f : X ⟶ X') (g : I → (Y ⟶ Y')) :
    T.map f (∑ i ∈ s, g i) = ∑ i ∈ s, T.map f (g i) :=
  map_sum (AddMonoidHom.mk' (T.map f) (T.map_add_right f)) g s

/-- Zero is preserved on the left. -/
theorem map_zero_left (g : Y ⟶ Y') : T.map (0 : X ⟶ X') g = 0 :=
  (AddMonoidHom.mk' (fun f => T.map f g) fun f f' => T.map_add_left f f' g).map_zero

/-- Zero is preserved on the right. -/
theorem map_zero_right (f : X ⟶ X') : T.map f (0 : Y ⟶ Y') = 0 :=
  (AddMonoidHom.mk' (T.map f) (T.map_add_right f)).map_zero

end

variable {X X' X'' : FormalSum C} {Y Y' Y'' : FormalSum C'}

/-- The product of two formal sums. -/
abbrev prod (X : FormalSum C) (Y : FormalSum C') : FormalSum C'' :=
  ⟨X.size * Y.size, fun i => T.obj (X.term i.divNat) (Y.term i.modNat)⟩

/-- The product of two matrices. -/
def prodMap (θ : X ⟶ X') (κ : Y ⟶ Y') : T.prod X Y ⟶ T.prod X' Y' :=
  fun i j => T.map (θ i.divNat j.divNat) (κ i.modNat j.modNat)

/-- The product of identities is an identity. -/
theorem prodMap_id (X : FormalSum C) (Y : FormalSum C') : T.prodMap (𝟙 X) (𝟙 Y) = 𝟙 (T.prod X Y) :=
  FormalSum.hom_ext fun i j => by
    by_cases h : i.divNat = j.divNat
    · by_cases h' : i.modNat = j.modNat
      · obtain rfl := index_ext h h'
        rw [FormalSum.id_apply_self, prodMap, FormalSum.id_apply_self, FormalSum.id_apply_self,
          T.map_id]
      · rw [prodMap, FormalSum.id_apply_of_ne h', T.map_zero_right,
          FormalSum.id_apply_of_ne (X := T.prod X Y) fun e => h' (congrArg Fin.modNat e)]
    · rw [prodMap, FormalSum.id_apply_of_ne h, T.map_zero_left,
        FormalSum.id_apply_of_ne (X := T.prod X Y) fun e => h (congrArg Fin.divNat e)]

/-- Products respect composition. -/
theorem prodMap_comp (θ : X ⟶ X') (θ' : X' ⟶ X'') (κ : Y ⟶ Y') (κ' : Y' ⟶ Y'') :
    T.prodMap (θ ≫ θ') (κ ≫ κ') = T.prodMap θ κ ≫ T.prodMap θ' κ' :=
  FormalSum.hom_ext fun i l => by
    refine Eq.trans ?_ (Fintype.sum_equiv finProdFinEquiv.symm
      (fun j => T.prodMap θ κ i j ≫ T.prodMap θ' κ' j l)
      (fun p : Fin X'.size × Fin Y'.size => T.map (θ i.divNat p.1) (κ i.modNat p.2) ≫
        T.map (θ' p.1 l.divNat) (κ' p.2 l.modNat)) fun j => rfl).symm
    rw [Fintype.sum_prod_type]
    change T.map (∑ j : Fin X'.size, θ i.divNat j ≫ θ' j l.divNat)
      (∑ j : Fin Y'.size, κ i.modNat j ≫ κ' j l.modNat) = _
    simp only [T.map_sum_left, T.map_sum_right, T.map_comp]

/-- Products of matrices are additive on the left. -/
theorem prodMap_add_left (θ θ' : X ⟶ X') (κ : Y ⟶ Y') :
    T.prodMap (θ + θ') κ = T.prodMap θ κ + T.prodMap θ' κ :=
  FormalSum.hom_ext fun _ _ => T.map_add_left _ _ _

/-- Products of matrices are additive on the right. -/
theorem prodMap_add_right (θ : X ⟶ X') (κ κ' : Y ⟶ Y') :
    T.prodMap θ (κ + κ') = T.prodMap θ κ + T.prodMap θ κ' :=
  FormalSum.hom_ext fun _ _ => T.map_add_right _ _ _

end Biadditive

namespace FormalSum

variable {C : Type u} {C' : Type u'} {C'' : Type u''} [Category.{v} C] [Preadditive C]
  [Category.{v'} C'] [Preadditive C'] [Category.{v''} C''] [Preadditive C'']
  (T : Biadditive C C' C'')

/-- The summands of a product. -/
theorem prod_term_pair (X : FormalSum C) (Y : FormalSum C') (s : Fin X.size) (t : Fin Y.size) :
    (T.prod X Y).term (pair s t) = T.obj (X.term s) (Y.term t) := by
  dsimp only
  rw [pair_divNat, pair_modNat]

/-- A product of monomial matrices is monomial. -/
theorem IsMonomial.prodMap {X X' : FormalSum C} {Y Y' : FormalSum C'} {θ : X ⟶ X'} {κ : Y ⟶ Y'}
    {e : Fin X.size → Fin X'.size} {e' : Fin Y.size → Fin Y'.size} (h : IsMonomial θ e)
    (h' : IsMonomial κ e') :
    IsMonomial (T.prodMap θ κ) fun c => pair (e c.divNat) (e' c.modNat) := fun c d hd => by
  by_cases h₁ : e c.divNat = d.divNat
  · rw [Biadditive.prodMap, h' fun h₂ => hd (index_ext ((pair_divNat _ _).trans h₁)
      ((pair_modNat _ _).trans h₂)), T.map_zero_right]
  · rw [Biadditive.prodMap, h h₁, T.map_zero_left]

end FormalSum

end FurtherProofs.GrayCategories
