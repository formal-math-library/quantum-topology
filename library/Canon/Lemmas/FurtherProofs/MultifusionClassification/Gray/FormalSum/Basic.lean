/-
The 2-category of formal finite sums of 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FormalSum.Pairing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# Formal finite sums of 1-morphisms

The formal finite sums of the 1-morphisms of a linear strict 2-category are again the 1-morphisms of
a linear strict 2-category, with matrices of 2-morphisms.

* `FurtherProofs.GrayCategories.FormalSum.core B`: the 2-category.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

namespace FormalSum

section

variable {B : LinearTwoCat.{w, u} k} {x y z t : B}

/-- Horizontal composition of 2-morphisms. -/
abbrev horiz (x y z : B) : Biadditive (x ⟶ y) (y ⟶ z) (x ⟶ z) where
  obj f g := f ≫ g
  map {_ f' g _} θ κ := θ ▷ g ≫ f' ◁ κ
  map_id f g := by rw [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  map_comp θ θ' κ κ' := by simp [whisker_exchange_assoc]
  map_add_left θ θ' κ := by
    rw [LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp]
  map_add_right θ κ κ' := by
    rw [LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]

/-- Matrices between equal formal sums are equal if their entries are. -/
theorem heq_of_entry {F G F' G' : FormalSum (x ⟶ y)} {θ : F ⟶ G} {θ' : F' ⟶ G'} (hF : F = F')
    (hG : G = G') (h : ∀ (i : Fin F.size) (i' : Fin F'.size) (j : Fin G.size) (j' : Fin G'.size),
      (i : ℕ) = i' → (j : ℕ) = j' → cell (θ i j) = cell (θ' i' j')) : θ ≍ θ' := by
  subst hF hG
  exact heq_of_eq (hom_ext fun i j => cell_injective (h i i j j rfl rfl))

/-- The entries of a matrix at equal places. -/
theorem cell_congr {F G : FormalSum (x ⟶ y)} (θ : F ⟶ G) {i i' : Fin F.size} {j j' : Fin G.size}
    (hi : i = i') (hj : j = j') : cell (θ i j) = cell (θ i' j') := by
  rw [hi, hj]

/-- Identities are left units for products of formal sums. -/
theorem one_prod (F : FormalSum (x ⟶ y)) : (horiz x x y).prod ⟨1, fun _ => 𝟙 x⟩ F = F :=
  ext_term (Nat.one_mul _) fun _ _ h => by
    rw [← index_one_mul h]
    exact Strict.id_comp _

/-- Identities are right units for products of formal sums. -/
theorem prod_one (F : FormalSum (x ⟶ y)) : (horiz x y y).prod F ⟨1, fun _ => 𝟙 y⟩ = F :=
  ext_term (Nat.mul_one _) fun _ _ h => by
    rw [← index_mul_one h]
    exact Strict.comp_id _

/-- Products of formal sums are associative. -/
theorem prod_assoc (F : FormalSum (x ⟶ y)) (G : FormalSum (y ⟶ z)) (H : FormalSum (z ⟶ t)) :
    (horiz x z t).prod ((horiz x y z).prod F G) H =
      (horiz x y t).prod F ((horiz y z t).prod G H) :=
  ext_term (Nat.mul_assoc _ _ _) fun _ _ h => by
    obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
    dsimp only
    rw [h₁, h₂, h₃]
    exact Strict.assoc _ _ _

variable {F F' : FormalSum (x ⟶ y)} {G G' : FormalSum (y ⟶ z)} {H H' : FormalSum (z ⟶ t)}

/-- Products of matrices are associative. -/
theorem prodMap_assoc (θ : F ⟶ F') (κ : G ⟶ G') (ρ : H ⟶ H') :
    (horiz x z t).prodMap ((horiz x y z).prodMap θ κ) ρ ≍
      (horiz x y t).prodMap θ ((horiz y z t).prodMap κ ρ) :=
  heq_of_entry (prod_assoc F G H) (prod_assoc F' G' H') fun i i' j j' h h' => by
    obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
    obtain ⟨h₁', h₂', h₃'⟩ := index_assoc h'
    refine (cell_horiz _ _).symm.trans (Eq.trans ?_ (cell_horiz _ _))
    refine (congrArg (· * _) (cell_horiz _ _).symm).trans (Eq.trans ?_
      (congrArg (_ * ·) (cell_horiz _ _)))
    rw [horiz_assoc, cell_congr θ h₁ h₁', cell_congr κ h₂ h₂', cell_congr ρ h₃ h₃']

/-- Whiskering with an identity on the left changes nothing. -/
theorem one_prodMap (θ : F ⟶ F') : (horiz x x y).prodMap (𝟙 ⟨1, fun _ => 𝟙 x⟩) θ ≍ θ :=
  heq_of_entry (one_prod F) (one_prod F') fun i i' j j' h h' => by
    refine (cell_horiz _ _).symm.trans ?_
    rw [cell_congr θ (index_one_mul h) (index_one_mul h'), Subsingleton.elim j.divNat i.divNat,
      id_apply_self]
    exact arr_id_horiz _

/-- Whiskering with an identity on the right changes nothing. -/
theorem prodMap_one (θ : F ⟶ F') : (horiz x y y).prodMap θ (𝟙 ⟨1, fun _ => 𝟙 y⟩) ≍ θ :=
  heq_of_entry (prod_one F) (prod_one F') fun i i' j j' h h' => by
    refine (cell_horiz _ _).symm.trans ?_
    rw [cell_congr θ (index_mul_one h) (index_mul_one h'), Subsingleton.elim j.modNat i.modNat,
      id_apply_self]
    exact horiz_arr_id _

end

/-- The 2-category of formal sums of 1-morphisms. -/
def core (B : LinearTwoCat.{w, u} k) : TwoCatCore.{w, u} k where
  Obj := B
  Hom x y := FormalSum (x ⟶ y)
  homFinite x y := homFinite (LocallyLinear.homFinite x y)
  one x := ⟨1, fun _ => 𝟙 x⟩
  mul := (horiz _ _ _).prod
  one_mul := one_prod
  mul_one := prod_one
  mul_assoc := prod_assoc
  left F _ _ κ := (horiz _ _ _).prodMap (𝟙 F) κ
  right θ G := (horiz _ _ _).prodMap θ (𝟙 G)
  left_id := (horiz _ _ _).prodMap_id
  left_comp F _ _ _ κ κ' := by rw [← Biadditive.prodMap_comp, Category.comp_id]
  right_id := (horiz _ _ _).prodMap_id
  right_comp θ θ' G := by rw [← Biadditive.prodMap_comp, Category.comp_id]
  left_add F _ _ := (horiz _ _ _).prodMap_add_right (𝟙 F)
  left_smul F _ _ c κ := hom_ext fun _ _ =>
    (congrArg (_ ≫ ·) (LocallyLinear.whiskerLeft_smul _ c _)).trans (Linear.comp_smul _ _ _ _ c _)
  right_add θ θ' G := (horiz _ _ _).prodMap_add_left θ θ' (𝟙 G)
  right_smul c θ G := hom_ext fun _ _ =>
    (congrArg (· ≫ _) (LocallyLinear.smul_whiskerRight c _ _)).trans (Linear.smul_comp _ _ _ c _ _)
  exchange θ κ := by
    rw [← Biadditive.prodMap_comp, ← Biadditive.prodMap_comp, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]
  one_left := one_prodMap
  right_one := prodMap_one
  mul_left F G _ _ κ := by
    rw [← Biadditive.prodMap_id]
    exact prodMap_assoc (𝟙 F) (𝟙 G) κ
  right_mul θ G H := by
    rw [← Biadditive.prodMap_id]
    exact (prodMap_assoc θ (𝟙 G) (𝟙 H)).symm
  left_right F _ _ κ H := prodMap_assoc (𝟙 F) κ (𝟙 H)

section

variable {B : LinearTwoCat.{w, u} k} {x y z x' y' z' : B}

/-- Formal sums are equal, up to an equality of the objects, if their summands are. -/
theorem heq_of_term {F : FormalSum (x ⟶ y)} {F' : FormalSum (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : F.size = F'.size) (h' : ∀ (i : Fin F.size) (i' : Fin F'.size), (i : ℕ) = i' →
      arr (F.term i) = arr (F'.term i')) : F ≍ F' := by
  subst hx hy
  exact heq_of_eq (ext_term h fun i i' e => dom_eq (h' i i' e))

/-- A matrix of 2-morphisms together with its ends. -/
abbrev total {F G : FormalSum (x ⟶ y)} (θ : F ⟶ G) : (core B).Total := ⟨x, y, F, G, θ⟩

/-- Matrices are equal, with their ends, if their entries are. -/
theorem total_eq {F G : FormalSum (x ⟶ y)} {F' G' : FormalSum (x' ⟶ y')} {θ : F ⟶ G}
    {θ' : F' ⟶ G'} (hx : x = x') (hy : y = y') (hF : F ≍ F') (hG : G ≍ G')
    (h : ∀ (i : Fin F.size) (i' : Fin F'.size) (j : Fin G.size) (j' : Fin G'.size),
      (i : ℕ) = i' → (j : ℕ) = j' → cell (θ i j) = cell (θ' i' j')) :
    total θ = total θ' := by
  subst hx hy
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  rw [eq_of_heq (heq_of_entry rfl rfl h)]

/-- Monomial matrices are equal, with their ends, if their entries are. -/
theorem IsMonomial.total_eq {F G : FormalSum (x ⟶ y)} {F' G' : FormalSum (x' ⟶ y')} {θ : F ⟶ G}
    {θ' : F' ⟶ G'} {e : Fin F.size → Fin G.size} {e' : Fin F'.size → Fin G'.size}
    (H : IsMonomial θ e) (H' : IsMonomial θ' e') (hx : x = x') (hy : y = y') (hF : F ≍ F')
    (hG : G ≍ G') (h : ∀ (i : Fin F.size) (i' : Fin F'.size), (i : ℕ) = i' →
      (e i : ℕ) = e' i' ∧ cell (θ i (e i)) = cell (θ' i' (e' i'))) :
    total θ = total θ' := by
  subst hx hy
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  refine congrArg total (hom_ext fun i j => ?_)
  by_cases h' : e i = j
  · subst h'
    have h₁ := Fin.ext (h i i rfl).1
    exact cell_injective ((h i i rfl).2.trans (by rw [← h₁]))
  · rw [H h', H' fun h₁ => h' ((Fin.ext (h i i rfl).1).trans h₁)]

/-- The entries of two matrices of 2-morphisms side by side. -/
theorem cell_horiz_apply {F F' : FormalSum (x ⟶ y)} {G G' : FormalSum (y ⟶ z)} (θ : F ⟶ F')
    (κ : G ⟶ G') (c : Fin (F.size * G.size)) (s : Fin F'.size) (t : Fin G'.size) :
    cell ((horiz x y z).prodMap θ κ c (pair s t)) = cell (θ c.divNat s) * cell (κ c.modNat t) :=
  (cell_horiz _ _).symm.trans (congrArg₂ (· * ·) (cell_congr θ rfl (pair_divNat _ _))
    (cell_congr κ rfl (pair_modNat _ _)))

/-- Two matrices of 2-morphisms side by side. -/
theorem horiz_eq {F F' : FormalSum (x ⟶ y)} {G G' : FormalSum (y ⟶ z)} (θ : F ⟶ F') (κ : G ⟶ G') :
    (horiz x y z).prodMap θ (𝟙 G) ≫ (horiz x y z).prodMap (𝟙 F') κ = (horiz x y z).prodMap θ κ := by
  rw [← Biadditive.prodMap_comp, Category.comp_id, Category.id_comp]

/-- Composites of formal sums are equal, up to equalities of the objects, if the factors are. -/
theorem prod_heq {F : FormalSum (x ⟶ y)}
    {G : FormalSum (y ⟶ z)} {F' : FormalSum (x' ⟶ y')} {G' : FormalSum (y' ⟶ z')} (hx : x = x')
    (hy : y = y') (hz : z = z') (hF : F ≍ F') (hG : G ≍ G') :
    (horiz _ _ _).prod F G ≍ (horiz _ _ _).prod F' G' := by
  subst hx hy hz
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  rfl

end

end FormalSum

end FurtherProofs.GrayCategories
