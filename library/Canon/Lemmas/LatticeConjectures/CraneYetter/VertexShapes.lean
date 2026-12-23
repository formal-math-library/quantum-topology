import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.OpenShape
import Canon.Lemmas.LatticeConjectures.Modular.PointCorner
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Turn
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.WordFamily

/-!
# The shapes of the words at the vertices of a dual cellulation

An open vertex of words whose first and last corners are empty, capped at the root, is the cups
of its chords capped against the root sheet by sheet, beside the two objects, and one exchange:
the second leg passes under the first object, and a point on the corner between the legs passes
over it in the top sheet before it is folded. The chords that leave the root go straight through.

## Main definitions

* `LatticeConjectures.Modular.underExchange`, `LatticeConjectures.Modular.cornerExchange`.
* `LatticeConjectures.Modular.below`, `pairBundle`, `noneBundle`: the bundles of the shapes.

## Main results

* `LatticeConjectures.Modular.map_capBend`: capping sheet by sheet.
* `LatticeConjectures.Modular.capBend_arch_one`, `capBend_arch_two`: the chords at the root.
* `LatticeConjectures.Modular.wordFamily_flat`, `wordFamily_corner`: the two kinds of vertices.
* `LatticeConjectures.Modular.wordFamily_threeArc`, `wordFamily_keepLeft`, `wordFamily_fuseRight`:
  the three shapes below are the local models.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v w u

namespace LatticeConjectures.Modular

section Generic

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

/-- What follows the partners commutes with capping. -/
theorem capBend_comp {Z R Q Q' : C} (κ : Z ⊗ R ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ R ⊗ Q) (G : Q ⟶ Q') :
    Skein.capBend κ (n ≫ R ◁ G) = Skein.capBend κ n ≫ G := by
  simp only [Skein.capBend, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- A creation capped against a word is capped before or after a monoidal functor. -/
theorem map_capBend {D : Type u} [Category.{v} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]
    {Z R Q Q' : D} (κ : Z ⊗ R ⟶ 𝟙_ D) (n : 𝟙_ D ⟶ R ⊗ Q) (G : Q ⟶ Q') :
    Skein.capBend (μ F Z R ≫ F.map κ ≫ η F)
        (ε F ≫ F.map n ≫ δ F R Q ≫ F.obj R ◁ F.map G) =
      F.map (Skein.capBend κ n ≫ G) := by
  rw [← capBend_comp, Skein.capBend, Skein.capBend]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor_inv, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]

variable {X X' Y X₁ X₁' Y₁ Q₁ Q : C}

/-- A cup against the cap of a bundle of one point, with what follows the partner. -/
theorem capBend_one (k : X ⊗ X' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ X' ⊗ Y) (G : Y ⟶ Q) :
    Skein.capBend ((α_ X (𝟙_ C) _).hom ≫ X ◁ (λ_ (X' ⊗ 𝟙_ C)).hom ≫ (α_ X X' (𝟙_ C)).inv ≫
        k ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)
      ((c ≫ X' ◁ G) ≫ X' ◁ (λ_ Q).inv ≫ (α_ X' (𝟙_ C) Q).inv) =
      (ρ_ X).hom ≫ Skein.capBend k c ≫ G := by
  simp only [Skein.capBend, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ c ⊗≫ ((X ⊗ X') ◁ G ≫ k ▷ Q) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Two nested cups against the cap of a bundle of two points, with what follows the partner of
the first and stands in front of the partner of the second. -/
theorem capBend_two (k : X ⊗ X' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ X' ⊗ Y) (k₁ : X₁ ⊗ X₁' ⟶ 𝟙_ C)
    (c₁ : 𝟙_ C ⟶ X₁' ⊗ Y₁) (G : Y₁ ⟶ Q₁) (H : Q₁ ⊗ (Y ⊗ 𝟙_ C) ⟶ Q) :
    Skein.capBend ((α_ X₁ _ _).hom ≫ X₁ ◁ ((α_ X (𝟙_ C) _).hom ≫
        X ◁ (λ_ (X' ⊗ (X₁' ⊗ 𝟙_ C))).hom ≫ (α_ X X' _).inv ≫ k ▷ _ ≫ (λ_ _).hom) ≫
          (α_ X₁ X₁' (𝟙_ C)).inv ≫ k₁ ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)
      ((c ≫ X' ◁ ((ρ_ Y).inv ≫ (λ_ _).inv ≫ (c₁ ≫ X₁' ◁ G) ▷ _ ≫ (α_ X₁' Q₁ _).hom ≫
          X₁' ◁ H)) ≫
        X' ◁ (X₁' ◁ (λ_ Q).inv ≫ (α_ X₁' (𝟙_ C) Q).inv) ≫ (α_ X' _ Q).inv) =
      X₁ ◁ ((ρ_ X).hom ≫ Skein.capBend k c ≫ (ρ_ Y).inv) ≫ (Skein.capBend k₁ c₁ ≫ G) ▷ _ ≫ H := by
  simp only [Skein.capBend, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ X₁ ◁ X ◁ c ⊗≫ X₁ ◁ ((X ⊗ X') ◁
        ((λ_ _).inv ≫ (c₁ ≫ X₁' ◁ G) ▷ (Y ⊗ 𝟙_ C) ≫ (α_ X₁' Q₁ _).hom ≫ X₁' ◁ H) ≫
          k ▷ (X₁' ⊗ Q)) ⊗≫ k₁ ▷ Q ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X₁ ◁ (X ◁ c ⊗≫ k ▷ Y) ⊗≫ X₁ ◁ c₁ ▷ Y ⊗≫
        ((X₁ ⊗ X₁') ◁ (G ▷ (Y ⊗ 𝟙_ C) ≫ H) ≫ k₁ ▷ Q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable [BraidedCategory C]

/-- A word of the bottom sheet passes under the first of two objects. -/
def underExchange (F S a b : C) : (F ⊗ S) ⊗ (a ⊗ b) ⟶ (F ⊗ a) ⊗ (S ⊗ b) :=
  (α_ F S _).hom ≫ F ◁ ((α_ S a b).inv ≫ (β_ a S).inv ▷ b ≫ (α_ a S b).hom) ≫ (α_ F a _).inv

/-- The corner and the second leg pass the first object, the top of the corner over and the
bottom and the leg under, and the corner is capped. -/
def cornerExchange {K K' : C} (κ : K ⊗ K' ⟶ 𝟙_ C) (F S a b : C) :
    ((F ⊗ (K ⊗ S)) ⊗ K') ⊗ (a ⊗ b) ⟶ (F ⊗ a) ⊗ (S ⊗ b) :=
  (α_ F (K ⊗ S) K').hom ▷ _ ≫ (α_ F _ _).hom ≫
    F ◁ ((α_ _ a b).inv ≫ ((α_ (K ⊗ S) K' a).hom ≫ (K ⊗ S) ◁ (β_ K' a).hom ≫
      (α_ (K ⊗ S) a K').inv ≫ (β_ a (K ⊗ S)).inv ▷ K' ≫ (α_ a _ _).hom) ▷ b ≫ (α_ a _ b).hom) ≫
    (α_ F a _).inv ≫ (F ⊗ a) ◁
      (((α_ K S K').hom ≫ K ◁ (β_ K' S).inv ≫ (α_ K K' S).inv ≫ κ ▷ S ≫ (λ_ S).hom) ▷ b)

/-- With all its points below, the word of a vertex passes under. -/
theorem passFirst_bottom (F S a b : C) :
    passFirst ((F, 𝟙_ C) : C × C) (𝟙_ (C × C) ⊗ (S, 𝟙_ C)) a b ≫
        _ ◁ capFirst (η (tensor C)) (S, 𝟙_ C) b =
      ((F ◁ (λ_ S).hom) ⊗ₘ (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom) ▷ (a ⊗ b) ≫
        (ρ_ (F ⊗ S)).hom ▷ _ ≫ underExchange F S a b ≫
          (((ρ_ F).inv ▷ a) ⊗ₘ ((ρ_ S).inv ▷ b)) := by
  have hl : ∀ X : C × C, (λ_ X).hom = ((λ_ X.1).hom, (λ_ X.2).hom) := fun _ => rfl
  rw [capFirst_η]
  simp only [passFirst, split, half, underExchange, tensor_obj, tensor_map, tensor_δ,
    tensorδ, prodMonoidal_tensorUnit, prodMonoidal_tensorObj, hl, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, braiding_tensorUnit_left, braiding_inv_tensorUnit_right,
    braiding_inv_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- With a corner in both sheets, the word of a vertex passes and the corner is capped. -/
theorem passFirst_corner {K K' : C} (κ : K ⊗ K' ⟶ 𝟙_ C) (F S a b : C) :
    passFirst ((F, 𝟙_ C) : C × C) ((K, K') ⊗ (S, 𝟙_ C)) a b ≫
        _ ◁ capFirst (k := (K, K')) κ (S, 𝟙_ C) b =
      ((F ⊗ (K ⊗ S)) ◁ ((λ_ _).hom ≫ (ρ_ K').hom)) ▷ (a ⊗ b) ≫
        cornerExchange κ F S a b ≫ (((ρ_ F).inv ▷ a) ⊗ₘ ((ρ_ S).inv ▷ b)) := by
  simp only [passFirst, capFirst, split, half, cornerExchange, tensor_obj, tensor_δ,
    tensorδ, prodMonoidal_tensorObj, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, braiding_tensorUnit_left, braiding_inv_tensorUnit_left,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- The corner may be read through changes of its two parts. -/
theorem cornerExchange_map {K K' L L' : C} (g : K ⟶ L) (g' : K' ⟶ L') (κ : L ⊗ L' ⟶ 𝟙_ C)
    (F S a b : C) :
    cornerExchange ((g ⊗ₘ g') ≫ κ) F S a b =
      (F ◁ g ▷ S ⊗ₘ g') ▷ (a ⊗ b) ≫ cornerExchange κ F S a b := by
  simp only [cornerExchange, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ F ◁ (K ⊗ S) ◁ (β_ K' a).hom ▷ b ⊗≫ F ◁ (β_ a (K ⊗ S)).inv ▷ K' ▷ b ⊗≫
        (F ⊗ a) ◁ (K ◁ (β_ K' S).inv ⊗≫ g ▷ K' ▷ S ⊗≫ L ◁ g' ▷ S) ▷ b ⊗≫
        (F ⊗ a) ◁ (κ ▷ S ▷ b) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ F ◁ (K ⊗ S) ◁ (β_ K' a).hom ▷ b ⊗≫
        F ◁ ((β_ a (K ⊗ S)).inv ▷ K' ⊗≫ a ◁ (g ▷ S ▷ K' ≫ (L ⊗ S) ◁ g')) ▷ b ⊗≫
        (F ⊗ a) ◁ (L ◁ (β_ L' S).inv ⊗≫ κ ▷ S) ▷ b ⊗≫ 𝟙 _ := by
      have h : K ◁ (β_ K' S).inv ⊗≫ g ▷ K' ▷ S ⊗≫ L ◁ g' ▷ S =
          𝟙 _ ⊗≫ g ▷ S ▷ K' ⊗≫ L ◁ S ◁ g' ⊗≫ L ◁ (β_ L' S).inv ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ (K ◁ (β_ K' S).inv ≫ g ▷ (K' ⊗ S)) ⊗≫ L ◁ g' ▷ S ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ g ▷ S ▷ K' ⊗≫ L ◁ ((β_ K' S).inv ≫ g' ▷ S) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
          _ = _ := by rw [← BraidedCategory.braiding_inv_naturality_right]; monoidal
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ F ◁ ((K ⊗ S) ◁ (β_ K' a).hom ≫ (g ▷ S) ▷ (a ⊗ K')) ▷ b ⊗≫
        F ◁ (((L ⊗ S) ⊗ a) ◁ g' ≫ (β_ a (L ⊗ S)).inv ▷ L') ▷ b ⊗≫
        (F ⊗ a) ◁ (L ◁ (β_ L' S).inv ⊗≫ κ ▷ S) ▷ b ⊗≫ 𝟙 _ := by
      have h : (β_ a (K ⊗ S)).inv ▷ K' ⊗≫ a ◁ (g ▷ S ▷ K' ≫ (L ⊗ S) ◁ g') =
          𝟙 _ ⊗≫ (g ▷ S) ▷ a ▷ K' ⊗≫
            (((L ⊗ S) ⊗ a) ◁ g' ≫ (β_ a (L ⊗ S)).inv ▷ L') ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ ((β_ a (K ⊗ S)).inv ≫ a ◁ (g ▷ S)) ▷ K' ⊗≫ (a ⊗ (L ⊗ S)) ◁ g' ⊗≫ 𝟙 _ := by
            monoidal
          _ = 𝟙 _ ⊗≫ (g ▷ S) ▷ a ▷ K' ⊗≫
              ((β_ a (L ⊗ S)).inv ▷ K' ≫ (a ⊗ (L ⊗ S)) ◁ g') ⊗≫ 𝟙 _ := by
            rw [← BraidedCategory.braiding_inv_naturality_left]; monoidal
          _ = _ := by rw [← whisker_exchange]
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ F ◁ (g ▷ S) ▷ (K' ⊗ (a ⊗ b)) ⊗≫
        F ◁ (L ⊗ S) ◁ ((β_ K' a).hom ≫ a ◁ g') ▷ b ⊗≫
        F ◁ (β_ a (L ⊗ S)).inv ▷ L' ▷ b ⊗≫
        (F ⊗ a) ◁ (L ◁ (β_ L' S).inv ⊗≫ κ ▷ S) ▷ b ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← BraidedCategory.braiding_naturality_left]; monoidal

/-- The passage below is natural in the two words. -/
theorem underExchange_naturality {F F' S S' : C} (f : F ⟶ F') (g : S ⟶ S') (a b : C) :
    (f ⊗ₘ g) ▷ (a ⊗ b) ≫ underExchange F' S' a b =
      underExchange F S a b ≫ ((f ▷ a) ⊗ₘ (g ▷ b)) := by
  simp only [underExchange, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (S ⊗ a ⊗ b) ⊗≫ F' ◁ ((g ▷ a ≫ (β_ a S').inv) ▷ b) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (S ⊗ a ⊗ b) ≫ F' ◁ (α_ S a b).inv ≫ F' ◁ (β_ a S).inv ▷ b) ⊗≫
        (F' ⊗ a) ◁ g ▷ b ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_left]; monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc, ← whisker_exchange]; monoidal

/-- A flat vertex with its three bundles read through changes of the words. -/
theorem flat_transfer {R F S Z P Q : C} (k : R ⟶ Z) (m : R ⟶ F ⊗ S) (i : F ≅ P) (j : S ≅ Q)
    (m₀ : Z ⟶ P ⊗ Q) (h : m ≫ (i.hom ⊗ₘ j.hom) = k ≫ m₀) (a b : C) :
    ((ρ_ R).hom ▷ (a ⊗ b) ≫ m ▷ (a ⊗ b) ≫ underExchange F S a b ≫
        (((ρ_ F).inv ▷ a) ⊗ₘ ((ρ_ S).inv ▷ b))) ≫
          ((((ρ_ F).hom ≫ i.hom) ▷ a) ⊗ₘ (((ρ_ S).hom ≫ j.hom) ▷ b)) =
      ((ρ_ R).hom ≫ k) ▷ (a ⊗ b) ≫ m₀ ▷ (a ⊗ b) ≫ underExchange P Q a b := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight,
    Iso.inv_hom_id_assoc]
  rw [← underExchange_naturality, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  simp only [Category.assoc, h]

/-- Strands from the root edge to the first leg alone stay in front of it. -/
theorem keepLeft_eq (Z a b : C) :
    (ρ_ Z).inv ▷ (a ⊗ b) ≫ underExchange Z (𝟙_ C) a b = LocalModel.keepLeft Z a b := by
  simp only [underExchange, LocalModel.keepLeft, braiding_inv_tensorUnit_right]
  monoidal

/-- An arc between the legs and the two strands beside it pass as a whole. -/
theorem threeArc_eq {Y Y' : C} [ExactPairing Y Y'] (P S a b : C) :
    (P ◁ ((λ_ S).inv ≫ η_ Y Y' ▷ S ≫ (α_ Y Y' S).hom) ≫ (α_ P Y (Y' ⊗ S)).inv) ▷ (a ⊗ b) ≫
        underExchange (P ⊗ Y) (Y' ⊗ S) a b = LocalModel.threeArc P S a b (Y := Y) (Y' := Y') := by
  simp only [underExchange, LocalModel.threeArc]
  monoidal

/-- An open vertex with all its points below, capped at the root: the creation capped against
the root, beside the two objects, and the exchange below. -/
theorem openVertex_flat {z r F S : C} (κ : ((z, 𝟙_ C) : C × C) ⊗ (r, 𝟙_ C) ⟶ 𝟙_ (C × C))
    (n : 𝟙_ (C × C) ⟶ ((r, 𝟙_ C) : C × C) ⊗
      (𝟙_ (C × C) ⊗ ((F, 𝟙_ C) ⊗ (𝟙_ (C × C) ⊗ ((S, 𝟙_ C) ⊗ 𝟙_ (C × C))))))
    (m : z ⟶ F ⊗ S)
    (hm : Skein.capBend κ.1 n.1 ≫ (λ_ _).hom ≫ F ◁ ((λ_ _).hom ≫ (ρ_ S).hom) = m)
    (ht : Skein.capBend κ.2 n.2 ≫ (λ_ _).hom ≫ (λ_ _).hom ≫ (λ_ _).hom ≫ (λ_ _).hom = 𝟙 (𝟙_ C))
    (a b : C) :
    (tensor C).obj (z, 𝟙_ C) ◁
        openVertex n (η (tensor C)) (η (tensor C)) (η (tensor C)) a b ≫ (α_ _ _ _).inv ≫
          (μ (tensor C) (z, 𝟙_ C) (r, 𝟙_ C) ≫ (tensor C).map κ ≫ η (tensor C)) ▷ _ ≫
            (λ_ _).hom =
      (ρ_ z).hom ▷ (a ⊗ b) ≫ m ▷ _ ≫ underExchange F S a b ≫
        (((ρ_ F).inv ▷ a) ⊗ₘ ((ρ_ S).inv ▷ b)) := by
  have e₁ : Skein.capBend κ.1 n.1 ≫ ((λ_ _).hom ≫ F ◁ 𝟙_ C ◁ (ρ_ S).hom) ≫ F ◁ (λ_ S).hom = m := by
    rw [← hm]
    monoidal
  have e₂ : Skein.capBend κ.2 n.2 ≫ ((λ_ _).hom ≫ 𝟙_ C ◁ 𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫
      (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
    rw [← ht]
    monoidal
  refine (openVertex_capRoot _ n (η (tensor C)) a b).trans ?_
  refine (congrArg (fun f => f ▷ (a ⊗ b) ≫ _) (map_capBend (tensor C) κ n _)).trans ?_
  rw [passFirst_bottom, tensor_map, ← comp_whiskerRight_assoc]
  refine (congrArg (fun f => f ▷ (a ⊗ b) ≫ _) ((tensorHom_comp_tensorHom _ _ _ _).trans
    (congrArg₂ (· ⊗ₘ ·) ((Category.assoc _ _ _).trans e₁) ((Category.assoc _ _ _).trans e₂)))).trans
      ?_
  rw [tensorHom_id, ← comp_whiskerRight_assoc, rightUnitor_naturality, comp_whiskerRight_assoc]

/-- An open vertex with a corner in both sheets, capped at the root: the two creations capped
against the root, beside the two objects, and the exchange at the corner. -/
theorem openVertex_corner {z z' r r' K K' F S : C}
    (κ : ((z, z') : C × C) ⊗ (r, r') ⟶ 𝟙_ (C × C)) (κ₁ : K ⊗ K' ⟶ 𝟙_ C)
    (n : 𝟙_ (C × C) ⟶ ((r, r') : C × C) ⊗
      (𝟙_ (C × C) ⊗ ((F, 𝟙_ C) ⊗ ((K, K') ⊗ ((S, 𝟙_ C) ⊗ 𝟙_ (C × C))))))
    (m : z ⟶ F ⊗ (K ⊗ S)) (u : z' ⟶ K')
    (hm : Skein.capBend κ.1 n.1 ≫ (λ_ _).hom ≫ F ◁ K ◁ (ρ_ S).hom = m)
    (hu : Skein.capBend κ.2 n.2 ≫ (λ_ _).hom ≫ (λ_ _).hom ≫ K' ◁ (λ_ _).hom ≫ (ρ_ K').hom = u)
    (a b : C) :
    (tensor C).obj (z, z') ◁
        openVertex n (η (tensor C)) κ₁ (η (tensor C)) a b ≫ (α_ _ _ _).inv ≫
          (μ (tensor C) (z, z') (r, r') ≫ (tensor C).map κ ≫ η (tensor C)) ▷ _ ≫
            (λ_ _).hom =
      (m ⊗ₘ u) ▷ (a ⊗ b) ≫ cornerExchange κ₁ F S a b ≫
        (((ρ_ F).inv ▷ a) ⊗ₘ ((ρ_ S).inv ▷ b)) := by
  have e₂ : Skein.capBend κ.2 n.2 ≫ ((λ_ _).hom ≫ 𝟙_ C ◁ K' ◁ (ρ_ (𝟙_ C)).hom) ≫
      (λ_ (K' ⊗ 𝟙_ C)).hom ≫ (ρ_ K').hom = u := by
    rw [← hu]
    monoidal
  refine (openVertex_capRoot _ n κ₁ a b).trans ?_
  refine (congrArg (fun f => f ▷ (a ⊗ b) ≫ _) (map_capBend (tensor C) κ n _)).trans ?_
  rw [passFirst_corner, tensor_map, ← comp_whiskerRight_assoc]
  refine congrArg (fun f => f ▷ (a ⊗ b) ≫ _) ((congrArg (_ ≫ ·) (id_tensorHom _ _).symm).trans
    ((tensorHom_comp_tensorHom _ _ _ _).trans ?_))
  exact congrArg₂ (· ⊗ₘ ·) ((Category.comp_id _).trans hm) ((Category.assoc _ _ _).trans e₂)

end Generic

/-- A word in the bottom sheet alone. -/
def below {α : Type*} (l : List α) (top : Bool) : List α :=
  bif top then [] else l

section Fusion

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}
  {pt : α → M × Bool} {σ τ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))
  (hτ : ∀ a, pt (τ a) = opposite (pt a))

include hσ hτ in
omit [Fintype M] [DecidableEq M] in
/-- A point and the chord partner of its other side have one label and direction. -/
theorem pt_partner (x : α) : pt x = pt (τ (σ x)) := by
  rw [hτ, hσ]
  rcases pt x with ⟨s, _ | _⟩ <;> rfl

/-- A point and the chord partner of its other side. -/
noncomputable abbrev partnerIso (x : α) : pointObj T (pt x) ≅ pointObj T (pt (τ (σ x))) :=
  pointEq (pt_partner hσ hτ x)

/-- **A point straight through**: its cap against the cup of its other side. -/
theorem capBend_capAt_cupAt (x : α) :
    Skein.capBend (capAt hσ x) (cupAt hτ (σ x)) = (partnerIso (T := T) hσ hτ x).hom := by
  have key : ∀ (p q q' : M × Bool) (e : opposite p = q) (e' : opposite q = q') (h : p = q'),
      Skein.capBend (adjointHom (cup (T := T) p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e)))
          (cup q ≫ pointObj T q ◁ eqToHom (congrArg (pointObj T) e')) =
        eqToHom (congrArg (pointObj T) h) := by
    rintro ⟨s, b⟩ _ _ rfl rfl h
    have hb := congrArg adjointHom (cup_endCap_zigzag (T := T) (s, b))
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_leftUnitor, adjointHom_rightUnitor_inv, adjointHom_associator_hom,
      Category.assoc] at hb
    rw [eqToHom_refl, eqToHom_refl, whiskerLeft_id, Category.comp_id, whiskerLeft_id,
      Category.comp_id, Skein.capBend]
    cases b
    · rw [show adjointHom (endCap T (s, false)) = cup (s, true) from adjointHom_adjointHom _] at hb
      exact (congrArg ((ρ_ _).inv ≫ ·) ((reassoc_of% hb) (λ_ _).hom)).trans
        (by rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id]; rfl)
    · rw [show adjointHom (endCap T (s, true)) = cup (s, false) from rfl] at hb
      exact (congrArg ((ρ_ _).inv ≫ ·) ((reassoc_of% hb) (λ_ _).hom)).trans
        (by rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id]; rfl)
  exact key _ _ _ (hσ x).symm (hτ (σ x)).symm (pt_partner hσ hτ x)


/-- The cups of a word whose first chord leaves a root of one point, capped against it. -/
theorem capBend_arch_one (x : α) {l₁ l₂ : List α} (f : 𝟙_ T.Obj ⟶ pointsObj T pt l₁)
    (g : 𝟙_ T.Obj ⟶ pointsObj T pt l₂) :
    Skein.capBend (nestedCap hσ [x] []) (archHom τ (cupAt hτ) (σ x) f g ≫
        (appendIso (fun a => pointObj T (pt a)) [σ x] (l₁ ++ τ (σ x) :: l₂)).hom) =
      (ρ_ _).hom ≫ (partnerIso hσ hτ x).hom ≫
        (ρ_ _).inv ≫ pointObj T (pt (τ (σ x))) ◁ g ≫ prefixWith f (τ (σ x) :: l₂) := by
  refine (capBend_one _ _ _).trans ?_
  rw [capBend_capAt_cupAt]

/-- The cups of a word whose first two chords leave a root of two points, capped against it. -/
theorem capBend_arch_two (x₁ x₂ : α) {l₁ l₂ : List α} (f : 𝟙_ T.Obj ⟶ pointsObj T pt l₁)
    (g : 𝟙_ T.Obj ⟶ pointsObj T pt l₂) :
    Skein.capBend (nestedCap hσ [x₁, x₂] [])
        (archHom τ (cupAt hτ) (σ x₂) (archHom τ (cupAt hτ) (σ x₁) f g) (l₂ := []) (𝟙 _) ≫
          (appendIso (fun a => pointObj T (pt a)) [σ x₂, σ x₁] ((l₁ ++ τ (σ x₁) ::
            l₂) ++ [τ (σ x₂)])).hom) =
      pointObj T (pt x₁) ◁ ((ρ_ _).hom ≫ (partnerIso hσ hτ x₂).hom ≫ (ρ_ _).inv) ≫
        ((partnerIso hσ hτ x₁).hom ≫ (ρ_ _).inv ≫ pointObj T (pt (τ (σ x₁))) ◁ g ≫
            prefixWith f (τ (σ x₁) :: l₂)) ▷ _ ≫
          (appendIso (fun a => pointObj T (pt a)) (l₁ ++ τ (σ x₁) :: l₂) [τ (σ x₂)]).inv := by
  have h := capBend_two (capAt hσ x₂) (cupAt hτ (σ x₂)) (capAt hσ x₁) (cupAt hτ (σ x₁))
    ((ρ_ (pointObj T (pt (τ (σ x₁))))).inv ≫ pointObj T (pt (τ (σ x₁))) ◁ g ≫
      prefixWith f (τ (σ x₁) :: l₂))
    (appendIso (fun a => pointObj T (pt a)) (l₁ ++ τ (σ x₁) :: l₂) [τ (σ x₂)]).inv
  rw [capBend_capAt_cupAt, capBend_capAt_cupAt] at h
  refine (congrArg (Skein.capBend _) (congrArg₂ (· ≫ ·) ?_ rfl)).trans h
  refine congrArg (fun u => cupAt hτ (σ x₂) ≫ pointObj T (pt (σ x₂)) ◁ ((ρ_ _).inv ≫ u)) ?_
  exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans (Category.id_comp _)

variable (B : T.Braiding)

/-- **An open vertex with its points below**: the cups capped against the root, beside the two
objects, and the second leg passing under the first object. -/
theorem wordFamily_flat (R F S : List α)
    (f : 𝟙_ T.Obj ⟶ pointsObj T pt ((R.map σ).reverse ++ (F ++ (S ++ []))))
    (hl : ((R.map σ).reverse ++ (F ++ (S ++ []))).Nodup)
    (hf : IsCups (obj :=
      fun a => pointObj T (pt a)) τ (cupAt hτ) ((R.map σ).reverse ++ (F ++ (S ++ []))) f)
    (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨fun t => bif t then [] else R, fun t => bif t then [] else F,
        fun t => bif t then [] else S, fun _ => []⟩).app a b =
      (ρ_ (pointsObj T pt R)).hom ▷ (a ⊗ b) ≫
        (Skein.capBend (nestedCap hσ R []) (f ≫
          (appendIso (fun a => pointObj T (pt a)) _ (F ++ (S ++ []))).hom) ≫
          (appendIso (fun a => pointObj T (pt a)) F (S ++ [])).hom ≫
            pointsObj T pt F ◁ ((appendIso (fun a => pointObj T (pt a)) S []).hom ≫
              (ρ_ _).hom)) ▷ (a ⊗ b) ≫
        underExchange (pointsObj T pt F) (pointsObj T pt S) a b ≫
          (((ρ_ (pointsObj T pt F)).inv ▷ a) ⊗ₘ ((ρ_ (pointsObj T pt S)).inv ▷ b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  refine openVertex_flat (z := pointsObj T pt R) (F := pointsObj T pt F) (S := pointsObj T pt S)
    (nestedCap hσ R [], (λ_ (𝟙_ T.Obj)).hom) (_, _) _ ?_ ?_ a b
  · have e : wordCups hτ ((R.map σ).reverse ++ (F ++ (S ++ []))) = f :=
      IsCups.unique hl hf (isCups_wordCups hτ ⟨f, hf⟩)
    refine (congrArg (fun u => Skein.capBend (nestedCap hσ R [])
      (u ≫ sixSplit (fun a => pointObj T (pt a)) (R.map σ).reverse [] F [] S []) ≫ (λ_ _).hom ≫
        pointsObj T pt F ◁ ((λ_ _).hom ≫ (ρ_ _).hom)) e).trans ?_
    refine (congrArg (· ≫ _) ((congrArg (Skein.capBend _) (Category.assoc f _ _).symm).trans
      (capBend_comp _ _ _))).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (Skein.capBend _ _ ≫ ·) ?_
    change ((λ_ _).inv ≫ 𝟙_ T.Obj ◁ ((appendIso (fun a => pointObj T (pt a)) F (S ++ [])).hom ≫
      pointsObj T pt F ◁
      ((λ_ _).inv ≫ 𝟙_ T.Obj ◁ (appendIso (fun a => pointObj T (pt a)) S []).hom))) ≫ _ = _
    monoidal
  · refine (congrArg (fun u => Skein.capBend (C := T.Obj) (λ_ (𝟙_ T.Obj)).hom
      (u ≫ sixSplit (fun a => pointObj T (pt a)) [] [] [] [] [] []) ≫ (λ_ _).hom ≫ (λ_ _).hom ≫
        (λ_ _).hom ≫
        (λ_ (𝟙_ T.Obj)).hom) (wordCups_nil hτ)).trans ?_
    simp only [Skein.capBend, sixSplit, appendIso_nil_hom]
    monoidal

/-- The fold of a corner of one point. -/
theorem rimCap_singleton (c : α) :
    letI := B.braidedCategory
    rimCap hσ B [c] = ((ρ_ (pointObj T (pt c))).hom ⊗ₘ (ρ_ (pointObj T (pt (σ c)))).hom) ≫
      foldCap hσ B c := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  change δ (tensor T.Obj) (pointObj T (pt c), pointObj T (pt (σ c))) (𝟙_ (T.Obj × T.Obj)) ≫
      (foldCap hσ B c ⊗ₘ (λ_ (𝟙_ T.Obj)).hom) ≫ (λ_ (𝟙_ T.Obj)).hom = _
  simp only [tensor_δ, tensorδ, prodMonoidal_tensorUnit, braiding_inv_tensorUnit_right]
  monoidal

/-- **An open vertex with a point on the corner in both sheets**: below, the cups capped against
the root; above, the root goes straight to the corner. -/
theorem wordFamily_corner (x xt c : α) (hc : τ (σ xt) = σ c) (F S : List α)
    (f : 𝟙_ T.Obj ⟶ pointsObj T pt (σ x :: (F ++ (c :: (S ++ [])))))
    (hl : (σ x :: (F ++ (c :: (S ++ [])))).Nodup) (hlt : [σ xt, σ c].Nodup)
    (hf : IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) (σ x :: (F ++ (c ::
      (S ++ [])))) f) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨fun t => bif t then [xt] else [x], fun t => bif t then [] else F,
        fun t => bif t then [] else S, ![[], [c], []]⟩).app a b =
      ((Skein.capBend (nestedCap hσ [x] []) (f ≫
        (appendIso (fun a => pointObj T (pt a)) [σ x] (F ++ (c :: (S ++ [])))).hom) ≫
          (appendIso (fun a => pointObj T (pt a)) F (c :: (S ++ []))).hom ≫
            pointsObj T pt F ◁
              (pointObj T (pt c) ◁ ((appendIso (fun a => pointObj T (pt a)) S []).hom ≫
              (ρ_ _).hom))) ⊗ₘ
        ((ρ_ _).hom ≫ (partnerIso hσ hτ xt).hom ≫
          eqToHom (congrArg (fun z => pointObj T (pt z)) hc))) ▷ (a ⊗ b) ≫
        cornerExchange (foldCap hσ B c) (pointsObj T pt F) (pointsObj T pt S) a b ≫
          (((ρ_ (pointsObj T pt F)).inv ▷ a) ⊗ₘ ((ρ_ (pointsObj T pt S)).inv ▷ b)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have e : wordCups hτ (σ x :: (F ++ (c :: (S ++ [])))) = f :=
    IsCups.unique hl hf (isCups_wordCups hτ ⟨f, hf⟩)
  have et : wordCups hτ [σ xt, σ c] = archHom τ (cupAt hτ) (σ xt) (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _)
      ≫ eqToHom (congrArg (fun z => pointsObj T pt [σ xt, z]) hc) := by
    have hu : ∀ (y : α) (h : τ (σ xt) = y), [σ xt, y].Nodup →
        wordCups hτ [σ xt, y] = archHom τ (cupAt hτ) (σ xt) (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _) ≫
          eqToHom (congrArg (fun z => pointsObj T pt [σ xt, z]) h) := by
      rintro _ rfl hy
      rw [eqToHom_refl, Category.comp_id]
      exact IsCups.unique hy (.arch _ .nil .nil) (isCups_wordCups hτ ⟨_, .arch _ .nil .nil⟩)
    exact hu _ hc hlt
  have hcorner := cornerExchange_map (g := (ρ_ (pointObj T (pt c))).hom)
    (g' := (ρ_ (pointObj T (pt (σ c)))).hom) (foldCap hσ B c) (pointsObj T pt F) (pointsObj T pt S)
      a b
  refine (openVertex_corner (z := pointsObj T pt [x]) (z' := pointsObj T pt [xt])
    (F := pointsObj T pt F) (S := pointsObj T pt S)
    (nestedCap hσ [x] [], nestedCap hσ [xt] []) (rimCap hσ B [c]) (_, _)
    (Skein.capBend (nestedCap hσ [x] []) (f ≫
      (appendIso (fun a => pointObj T (pt a)) [σ x] (F ++ (c :: (S ++ [])))).hom) ≫
      (appendIso (fun a => pointObj T (pt a)) F (c :: (S ++ []))).hom ≫
        pointsObj T pt F ◁
          (pointObj T (pt c) ◁ ((appendIso (fun a => pointObj T (pt a)) S []).hom ≫ (ρ_ _).hom) ≫
          (ρ_ (pointObj T (pt c))).inv ▷ _))
    ((ρ_ _).hom ≫ (partnerIso hσ hτ xt).hom ≫
      eqToHom (congrArg (fun z => pointObj T (pt z)) hc) ≫ (ρ_ _).inv) ?_ ?_ a b).trans ?_
  · refine (congrArg (fun u => Skein.capBend (nestedCap hσ [x] [])
      (u ≫ sixSplit (fun a => pointObj T (pt a)) [σ x] [] F [c] S []) ≫ (λ_ _).hom ≫
        pointsObj T pt F ◁ pointsObj T pt [c] ◁ (ρ_ (pointsObj T pt S)).hom) e).trans ?_
    refine (congrArg (· ≫ _) ((congrArg (Skein.capBend _) (Category.assoc f _ _).symm).trans
      (capBend_comp _ _ _))).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (Skein.capBend _ _ ≫ ·) ?_
    change ((λ_ _).inv ≫ 𝟙_ T.Obj ◁ ((appendIso (fun a => pointObj T (pt a)) F (c ::
      (S ++ []))).hom ≫ pointsObj T pt F ◁
      (((pointObj T (pt c) ◁ (λ_ _).inv) ≫ (α_ _ _ _).inv) ≫
        (pointObj T (pt c) ⊗ 𝟙_ T.Obj) ◁ (appendIso (fun a => pointObj T (pt a)) S []).hom))) ≫ _ =
          _
    monoidal
  · refine (congrArg (fun u => Skein.capBend (nestedCap hσ [xt] [])
      (u ≫ sixSplit (fun a => pointObj T (pt a)) [σ xt] [] [] [σ c] [] []) ≫ (λ_ _).hom ≫
        (λ_ _).hom ≫
        (pointObj T (pt (σ c)) ⊗ 𝟙_ T.Obj) ◁ (λ_ _).hom ≫ (ρ_ _).hom) et).trans ?_
    have key : ∀ (y : α) (h : τ (σ xt) = y),
        Skein.capBend (nestedCap hσ [xt] [])
            ((archHom τ (cupAt hτ) (σ xt) (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _) ≫
                eqToHom (congrArg (fun z => pointsObj T pt [σ xt, z]) h)) ≫
              sixSplit (fun a => pointObj T (pt a)) [σ xt] [] [] [y] [] []) ≫ (λ_ _).hom ≫
                (λ_ _).hom ≫
            (pointObj T (pt y) ⊗ 𝟙_ T.Obj) ◁ (λ_ _).hom ≫ (ρ_ _).hom =
          (ρ_ _).hom ≫ (partnerIso hσ hτ xt).hom ≫
            eqToHom (congrArg (fun z => pointObj T (pt z)) h) ≫ (ρ_ _).inv := by
      rintro _ rfl
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      refine (congrArg (· ≫ _) ((congrArg (Skein.capBend _) (Category.assoc _ _ _).symm).trans
        ((capBend_comp _ _ _).trans (congrArg (· ≫ _)
          (capBend_arch_one hσ hτ xt (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _)))))).trans ?_
      simp only [prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom, wordObj,
        List.nil_append]
      monoidal
    exact key _ hc
  · rw [rimCap_singleton, hcorner, Category.assoc, ← comp_whiskerRight_assoc]
    refine congrArg (fun f => f ▷ (a ⊗ b) ≫ _) ((tensorHom_comp_tensorHom _ _ _ _).trans ?_)
    refine congrArg₂ (· ⊗ₘ ·) ?_ ?_
    · simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
        Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
    · simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The strands of the last leg pass under the first into the inner edge, seen from above. -/
theorem adjointHom_fuseRight (Z a b : T.Obj) :
    letI := B.braidedCategory
    adjointHom (LocalModel.fuseRight Z a b) =
      (λ_ Z).inv ▷ (a ⊗ b) ≫ underExchange (𝟙_ T.Obj) Z a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : LocalModel.fuseRight Z a b =
      ((λ_ a).hom ▷ (Z ⊗ b)) ≫ (α_ a Z b).inv ≫ (β_ a Z).hom ▷ b ≫ (α_ Z a b).hom := by
    simp only [LocalModel.fuseRight]
    monoidal
  rw [h, adjointHom_comp, adjointHom_comp, adjointHom_comp, adjointHom_whiskerRight,
    adjointHom_whiskerRight, adjointHom_associator_inv, adjointHom_associator_hom,
    adjointHom_braiding_hom B, adjointHom_leftUnitor, underExchange]
  monoidal

/-- The bundle of two points below. -/
noncomputable def pairBundle {x y : α} {p q : M × Bool} (hx : pt x = p) (hy : pt y = q) :
    wordBundle T pt (below [x, y]) ≅ pointObj T p ⊗ pointObj T q :=
  ρ_ _ ≪≫ (pointEq hx ⊗ᵢ (ρ_ _ ≪≫ pointEq hy))

variable (T pt) in
/-- The empty bundle. -/
noncomputable def noneBundle : wordBundle T pt (below []) ≅ 𝟙_ T.Obj :=
  λ_ (𝟙_ T.Obj)

variable {x₁ x₂ f₁ f₂ s₁ s₂ : α} {p q r : M × Bool}

/-- **Shape A.** Two strands from the root edge, one to each leg, and an arc between the legs. -/
theorem wordFamily_threeArc (hp : pt x₁ = p) (hq : pt x₂ = q) (hr : pt f₂ = r)
    (h₁ : τ (σ x₁) = f₁) (h₂ : τ (σ x₂) = s₂) (h : τ f₂ = s₁)
    (hf₁ : pt f₁ = p) (hs₁ : pt s₁ = opposite r) (hs₂ : pt s₂ = q)
    (hl : [σ x₂, σ x₁, f₁, f₂, s₁, s₂].Nodup)
    [ExactPairing (pointObj T r) (pointObj T (opposite r))]
    (hη : η_ (pointObj T r) (pointObj T (opposite r)) = cup r) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨below [x₁, x₂], below [f₁, f₂], below [s₁, s₂], fun _ => []⟩).app a b ≫
        (((pairBundle hf₁ hr).hom ▷ a) ⊗ₘ ((pairBundle hs₁ hs₂).hom ▷ b)) =
      (pairBundle hp hq).hom ▷ (a ⊗ b) ≫
        LocalModel.threeArc (pointObj T p) (pointObj T q) a b
          (Y := pointObj T r) (Y' := pointObj T (opposite r)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst h₁ h₂ h
  refine (congrArg (· ≫ _) (wordFamily_flat hσ hτ B [x₁, x₂] [τ (σ x₁), f₂] [τ f₂, τ (σ x₂)]
    (archHom τ (cupAt hτ) (σ x₂) (archHom τ (cupAt hτ) (σ x₁) (l₁ := [])
      (l₂ := [f₂, τ f₂]) (𝟙 _) (archHom τ (cupAt hτ) f₂ (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _)))
      (l₂ := []) (𝟙 _)) hl
    (.arch _ (.arch _ .nil (.arch _ .nil .nil)) .nil) a b)).trans ?_
  rw [← threeArc_eq]
  refine flat_transfer (pointEq hp ⊗ᵢ (ρ_ _ ≪≫ pointEq hq)).hom _
    (pointEq hf₁ ⊗ᵢ (ρ_ _ ≪≫ pointEq hr)) (pointEq hs₁ ⊗ᵢ (ρ_ _ ≪≫ pointEq hs₂)) _ ?_ a b
  refine (congrArg (fun u => (u ≫ _) ≫ _) (capBend_arch_two hσ hτ x₁ x₂ _ _)).trans ?_
  simp only [archHom, prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
    appendIso_cons_inv, List.nil_append, List.cons_append, cupAt, partnerIso, wordObj, hη,
    pointEq, eqToIso.hom, Iso.trans_hom, tensorIso_hom]
  generalize_proofs
  generalize pt (τ (σ x₁)) = p₁ at *
  generalize pt (τ (σ x₂)) = q₁ at *
  generalize pt (τ f₂) = r₁ at *
  generalize pt x₁ = p₀ at *
  generalize pt x₂ = q₀ at *
  generalize pt f₂ = r₀ at *
  subst_vars
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  monoidal

/-- **Shape B.** Two strands from the root edge to the first leg. -/
theorem wordFamily_keepLeft (hp : pt x₁ = p) (hq : pt x₂ = q) (h₁ : τ (σ x₁) = f₁)
    (h₂ : τ (σ x₂) = f₂) (hf₁ : pt f₁ = p) (hf₂ : pt f₂ = q)
    (hl : [σ x₂, σ x₁, f₁, f₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨below [x₁, x₂], below [f₁, f₂], below [], fun _ => []⟩).app a b ≫
        (((pairBundle hf₁ hf₂).hom ▷ a) ⊗ₘ ((noneBundle T pt).hom ▷ b)) =
      (pairBundle hp hq).hom ▷ (a ⊗ b) ≫
        LocalModel.keepLeft (pointObj T p ⊗ pointObj T q) a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst h₁ h₂
  refine (congrArg₂ (· ≫ ·) (wordFamily_flat hσ hτ B [x₁, x₂] [τ (σ x₁), τ (σ x₂)] []
    (archHom τ (cupAt hτ) (σ x₂) (archHom τ (cupAt hτ) (σ x₁) (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _))
      (l₂ := []) (𝟙 _)) hl (.arch _ (.arch _ .nil .nil) .nil) a b)
    (congrArg (fun u => ((pairBundle hf₁ hf₂).hom ▷ a) ⊗ₘ (u ▷ b))
      ((unitors_equal (C := T.Obj)).trans (Category.comp_id _).symm))).trans ?_
  rw [← keepLeft_eq]
  refine flat_transfer (pointEq hp ⊗ᵢ (ρ_ _ ≪≫ pointEq hq)).hom _
    (pointEq hf₁ ⊗ᵢ (ρ_ _ ≪≫ pointEq hf₂)) (Iso.refl _) _ ?_ a b
  refine (congrArg (fun u => (u ≫ _) ≫ _) (capBend_arch_two hσ hτ x₁ x₂ _ _)).trans ?_
  simp only [prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
    appendIso_cons_inv, List.nil_append, List.cons_append, partnerIso, wordObj,
    pointEq, eqToIso.hom, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  generalize_proofs
  generalize pt (τ (σ x₁)) = p₁ at *
  generalize pt (τ (σ x₂)) = q₁ at *
  generalize pt x₁ = p₀ at *
  generalize pt x₂ = q₀ at *
  subst_vars
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  monoidal

/-- **Shape C.** Two strands from the root edge to the second leg, passing under the first. -/
theorem wordFamily_fuseRight (hp : pt x₁ = p) (hq : pt x₂ = q) (h₁ : τ (σ x₁) = s₁)
    (h₂ : τ (σ x₂) = s₂) (hs₁ : pt s₁ = p) (hs₂ : pt s₂ = q)
    (hl : [σ x₂, σ x₁, s₁, s₂].Nodup) (a b : T.Obj) :
    letI := B.braidedCategory
    (wordFamily hσ hτ B ⟨below [x₁, x₂], below [], below [s₁, s₂], fun _ => []⟩).app a b ≫
        (((noneBundle T pt).hom ▷ a) ⊗ₘ ((pairBundle hs₁ hs₂).hom ▷ b)) =
      (pairBundle hp hq).hom ▷ (a ⊗ b) ≫
        adjointHom (LocalModel.fuseRight (pointObj T p ⊗ pointObj T q) a b) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  subst h₁ h₂
  refine (congrArg₂ (· ≫ ·) (wordFamily_flat hσ hτ B [x₁, x₂] [] [τ (σ x₁), τ (σ x₂)]
    (archHom τ (cupAt hτ) (σ x₂) (archHom τ (cupAt hτ) (σ x₁) (l₁ := []) (l₂ := []) (𝟙 _) (𝟙 _))
      (l₂ := []) (𝟙 _)) hl (.arch _ (.arch _ .nil .nil) .nil) a b)
    (congrArg (fun u => (u ▷ a) ⊗ₘ ((pairBundle hs₁ hs₂).hom ▷ b))
      ((unitors_equal (C := T.Obj)).trans (Category.comp_id _).symm))).trans ?_
  rw [adjointHom_fuseRight]
  refine flat_transfer (pointEq hp ⊗ᵢ (ρ_ _ ≪≫ pointEq hq)).hom _ (Iso.refl _)
    (pointEq hs₁ ⊗ᵢ (ρ_ _ ≪≫ pointEq hs₂)) _ ?_ a b
  refine (congrArg (fun u => (u ≫ _) ≫ _) (capBend_arch_two hσ hτ x₁ x₂ _ _)).trans ?_
  simp only [prefixWith, appendIso_nil_hom, appendIso_nil_inv, appendIso_cons_hom,
    appendIso_cons_inv, List.nil_append, List.cons_append, partnerIso, wordObj,
    pointEq, eqToIso.hom, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
  generalize_proofs
  generalize pt (τ (σ x₁)) = p₁ at *
  generalize pt (τ (σ x₂)) = q₁ at *
  generalize pt x₁ = p₀ at *
  generalize pt x₂ = q₀ at *
  subst_vars
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  monoidal

end Fusion

end LatticeConjectures.Modular
