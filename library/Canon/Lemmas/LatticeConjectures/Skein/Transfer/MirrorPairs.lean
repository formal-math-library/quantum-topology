import Canon.Lemmas.LatticeConjectures.Modular.CupsTranspose
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.MirrorNet
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Rotate
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Word

/-!
# Nested pairs of appended words

The nested pairs of a concatenation are those of the two words nested, the mirrors in the other
order, and a monoidal functor carries nested pairs to nested pairs. Unlike the uniqueness of cups
this also holds for words that repeat a point, as the word of a vertex with a loop does.

## Main definitions

* `LatticeConjectures.Modular.fiveIso`: a word of five parts read as the product of the parts.

## Main results

* `LatticeConjectures.Modular.nestCups_nestedPairs`: nested pairs of a concatenation.
* `LatticeConjectures.Modular.nestCups_nestedPairs_five`: nested pairs of five words.
* `LatticeConjectures.Modular.map_nestedPairs`: their image under a monoidal functor.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace LatticeConjectures.Skein

section Cup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Nested cups may be read through morphisms on all four legs. -/
theorem nestCups_tensorHom {X X' Z Z' Y Y' W W' : C} (cY : 𝟙_ C ⟶ Y' ⊗ Y) (cX : 𝟙_ C ⟶ X' ⊗ X)
    (q' : Y' ⟶ W') (q : Y ⟶ W) (p' : X' ⟶ Z') (p : X ⟶ Z) :
    nestCups (cY ≫ (q' ⊗ₘ q)) (cX ≫ (p' ⊗ₘ p)) =
      nestCups cY cX ≫ ((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) := by
  rw [tensorHom_def' q' q, tensorHom_def' p' p, ← Category.assoc, ← Category.assoc, nestCups_map,
    nestCups_comp, Category.assoc, ← tensorHom_def']

/-- Nested cups whose right legs are capped: the outer cup and the cap bend the inner one. -/
theorem nestCups_comp_cap {X X' Y Y' V W : C} (cX : 𝟙_ C ⟶ X' ⊗ X) (cY : 𝟙_ C ⟶ Y' ⊗ Y)
    (p : Y' ⊗ X' ⟶ W) (q : X ⊗ Y ⟶ V) (m : V ⟶ 𝟙_ C) :
    nestCups cY cX ≫ (p ⊗ₘ q) ≫ W ◁ m ≫ (ρ_ W).hom =
      cY ≫ Y' ◁ ((λ_ Y).inv ≫ cX ▷ Y ≫ (α_ X' X Y).hom ≫ X' ◁ (q ≫ m) ≫ (ρ_ X').hom) ≫ p := by
  rw [tensorHom_def', Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    nestCups, Category.assoc]
  monoidal

/-- Nesting cups is associative. -/
theorem nestCups_nestCups {X X' Y Y' Z Z' : C} (cX : 𝟙_ C ⟶ X' ⊗ X) (cY : 𝟙_ C ⟶ Y' ⊗ Y)
    (cZ : 𝟙_ C ⟶ Z' ⊗ Z) :
    nestCups (nestCups cZ cY) cX =
      nestCups cZ (nestCups cY cX) ≫ ((α_ _ _ _).inv ⊗ₘ (α_ _ _ _).hom) := by
  simp only [nestCups, tensorHom_def]
  monoidal

/-- A first pair nested round nested cups: the step of an induction on the first word. -/
theorem nestCups_step {X X' Y Y' Z Z' Y'Z' YZ X₁ X₂ W : C} (cX : 𝟙_ C ⟶ X' ⊗ X)
    (cY : 𝟙_ C ⟶ Y' ⊗ Y) (cZ : 𝟙_ C ⟶ Z' ⊗ Z) (p : Z' ⊗ Y' ⟶ Y'Z') (q : Y ⊗ Z ⟶ YZ)
    (s : Y'Z' ⊗ X' ⟶ W) (t : Y' ⊗ X' ⟶ X₁) (r : Z' ⊗ X₁ ⟶ X₂) (k : X₂ ⟶ W)
    (h : (α_ Z' Y' X').inv ≫ p ▷ X' ≫ s = Z' ◁ t ≫ r ≫ k) :
    nestCups (nestCups cZ cY ≫ (p ⊗ₘ q)) cX ≫ s ▷ (X ⊗ YZ) =
      nestCups cZ (nestCups cY cX ≫ t ▷ (X ⊗ Y)) ≫
        ((r ≫ k) ⊗ₘ ((α_ X Y Z).hom ≫ X ◁ q)) := by
  conv_lhs => rw [← Category.comp_id cX, ← id_tensorHom_id, nestCups_tensorHom, nestCups_nestCups,
    ← tensorHom_id, Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id, h]
  conv_rhs => rw [← tensorHom_id, ← Category.comp_id cZ, ← id_tensorHom_id X Y,
    ← id_tensorHom_id Z' Z, nestCups_tensorHom, Category.assoc, tensorHom_comp_tensorHom]
  simp [id_tensorHom]

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries nested cups to nested cups. -/
theorem map_nestCups {X X' Y Y' : C} (cX : 𝟙_ C ⟶ X' ⊗ X) (cY : 𝟙_ C ⟶ Y' ⊗ Y) :
    ε F ≫ F.map (nestCups cY cX) ≫ δ F _ _ =
      nestCups (ε F ≫ F.map cY ≫ δ F _ _) (ε F ≫ F.map cX ≫ δ F _ _) ≫
        (μ F _ _ ⊗ₘ μ F _ _) := by
  simp only [nestCups, F.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, tensorHom_def']
  simp

/-- The image of nested cups with their left legs joined, read through morphisms on the legs. -/
theorem map_nestCups_step {X X' Y Y' W : C} (cX : 𝟙_ C ⟶ X' ⊗ X) (cY : 𝟙_ C ⟶ Y' ⊗ Y)
    (s : Y' ⊗ X' ⟶ W) {X₁ X₁' Y₁ Y₁' W₁ : D} {cX₁ : 𝟙_ D ⟶ X₁' ⊗ X₁} {cY₁ : 𝟙_ D ⟶ Y₁' ⊗ Y₁}
    {s₁ : Y₁' ⊗ X₁' ⟶ W₁} (p' : F.obj X' ⟶ X₁') (p : F.obj X ⟶ X₁) (q' : F.obj Y' ⟶ Y₁')
    (q : F.obj Y ⟶ Y₁) (w : F.obj W ⟶ W₁)
    (hX : ε F ≫ F.map cX ≫ δ F _ _ ≫ (p' ⊗ₘ p) = cX₁)
    (hY : ε F ≫ F.map cY ≫ δ F _ _ ≫ (q' ⊗ₘ q) = cY₁)
    (hs : F.map s ≫ w = δ F _ _ ≫ (q' ⊗ₘ p') ≫ s₁) :
    ε F ≫ F.map (nestCups cY cX ≫ s ▷ (X ⊗ Y)) ≫ δ F _ _ ≫
        (w ⊗ₘ (δ F X Y ≫ (p ⊗ₘ q))) =
      nestCups cY₁ cX₁ ≫ s₁ ▷ (X₁ ⊗ Y₁) := by
  rw [F.map_comp, Category.assoc, ← δ_natural_left_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, hs, reassoc_of% map_nestCups F,
    tensorHom_comp_tensorHom, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ_assoc, ← hX, ← hY]
  simp only [← Category.assoc]
  rw [nestCups_tensorHom]
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end Cup

end LatticeConjectures.Skein

namespace LatticeConjectures.Modular

open LatticeConjectures.Skein (nestCups nestCups_tensorHom nestCups_step map_nestCups_step)

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {obj : α → C}

/-- The mirrored word is the reversed word of the partners. -/
theorem mirrorWord_eq (j : α → α) : ∀ l : List α, mirrorWord j l = (l.map j).reverse
  | [] => rfl
  | a :: l => by simp [mirrorWord, mirrorWord_eq j l]

/-- A word without repetitions and without partners in itself, after its mirror, repeats no
point. -/
theorem nodup_mirror_append {σ : α → α} (hσ : Function.Injective σ) {w : List α} (hw : w.Nodup)
    (hd : ∀ x ∈ w, σ x ∉ w) : ((w.map σ).reverse ++ w).Nodup := by
  refine List.nodup_append.2 ⟨List.nodup_reverse.2 (hw.map hσ), hw, fun x hx y hy h => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  exact hd z hz (h ▸ hy)

/-- The mirror of a concatenation is the mirrors in the other order. -/
theorem mirrorWord_append (j : α → α) (l m : List α) :
    mirrorWord j (l ++ m) = mirrorWord j m ++ mirrorWord j l := by
  simp [mirrorWord_eq]

/-- An empty last word is split off by the right unitor. -/
theorem appendIso_nil_right_inv : ∀ l : List α,
    (appendIso obj l []).inv =
      (ρ_ _).hom ≫ eqToHom (congrArg (wordObj obj) (List.append_nil l).symm)
  | [] => by
    rw [appendIso_nil_inv]
    exact ((Category.comp_id _).trans unitors_equal.symm).symm
  | a :: l => by
    rw [appendIso_cons_inv, appendIso_nil_right_inv l, whiskerLeft_comp,
      whiskerLeft_wordObj_eqToHom a (List.append_nil l).symm]
    change (α_ (obj a) (wordObj obj l) (𝟙_ C)).hom ≫ obj a ◁ (ρ_ _).hom ≫ _ =
      (ρ_ (obj a ⊗ wordObj obj l)).hom ≫ _
    rw [rightUnitor_tensor_hom, Category.assoc]

/-- A last point stays behind when a word is split. -/
theorem snocIso_append_inv (u : α) : ∀ A B : List α,
    (α_ _ _ _).inv ≫ (appendIso obj A B).inv ▷ obj u ≫ (snocIso obj (A ++ B) u).inv =
      wordObj obj A ◁ (snocIso obj B u).inv ≫ (appendIso obj A (B ++ [u])).inv ≫
        eqToHom (congrArg (wordObj obj) (List.append_assoc A B [u]).symm)
  | [], B => by
    change (α_ (𝟙_ C) _ _).inv ≫ (λ_ _).hom ▷ obj u ≫ (snocIso obj B u).inv =
      𝟙_ C ◁ (snocIso obj B u).inv ≫ (λ_ _).hom ≫ 𝟙 _
    rw [Category.comp_id, leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc]
  | a :: A, B => by
    have e : eqToHom (congrArg (wordObj obj) (List.append_assoc (a :: A) B [u]).symm) =
        obj a ◁ eqToHom (congrArg (wordObj obj) (List.append_assoc A B [u]).symm) :=
      (whiskerLeft_wordObj_eqToHom a (List.append_assoc A B [u]).symm).symm
    rw [e]
    change (α_ (obj a ⊗ wordObj obj A) _ _).inv ≫
        ((α_ _ _ _).hom ≫ obj a ◁ (appendIso obj A B).inv) ▷ obj u ≫
          (snocIso obj (a :: (A ++ B)) u).inv =
      (obj a ⊗ wordObj obj A) ◁ (snocIso obj B u).inv ≫
        ((α_ _ _ _).hom ≫ obj a ◁ (appendIso obj A (B ++ [u])).inv) ≫ obj a ◁ _
    rw [snocIso_cons_inv, Category.assoc, ← whiskerLeft_comp, associator_naturality_right_assoc,
      ← whiskerLeft_comp, ← snocIso_append_inv u A B]
    monoidal

section Pairs

variable {j : α → α} (hj : Function.Involutive j) (e : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (j a))

/-- The nested pairs of a longer word: one pair nested round those of the word. -/
theorem nestedPairs_cons (x : α) (m : List α) :
    nestedPairs hj e (x :: m) =
      nestCups (nestedPairs hj e m) (e (j x) ≫ obj (j x) ◁ eqToHom (congrArg obj (hj x))) ≫
        (snocIso obj (mirrorWord j m) (j x)).inv ▷ wordObj obj (x :: m) := by
  simp only [nestedPairs, nestCups, Category.assoc]
  rfl

/-- **The nested pairs of a concatenation**: those of the two words nested. -/
theorem nestedPairs_append : ∀ l m : List α,
    nestedPairs hj e (l ++ m) =
      nestCups (nestedPairs hj e m) (nestedPairs hj e l) ≫
        (((appendIso obj (mirrorWord j m) (mirrorWord j l)).inv ≫
          eqToHom (congrArg (wordObj obj) (mirrorWord_append j l m).symm)) ⊗ₘ
            (appendIso obj l m).inv)
  | [], m => by
    have h : (appendIso obj (mirrorWord j m) (mirrorWord j [])).inv ≫
        eqToHom (congrArg (wordObj obj) (mirrorWord_append j [] m).symm) =
          (ρ_ (wordObj obj (mirrorWord j m))).hom := by
      change (appendIso obj (mirrorWord j m) []).inv ≫ _ = _
      rw [appendIso_nil_right_inv]
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).trans
        (Category.comp_id _)
    rw [h]
    change nestedPairs hj e m = nestCups _ (λ_ (𝟙_ C)).inv ≫ ((ρ_ _).hom ⊗ₘ (λ_ _).hom)
    simp only [nestCups, tensorHom_def]
    monoidal
  | x :: l, m => by
    have hs : ∀ (Lm : List α) (h : mirrorWord j m ++ mirrorWord j l = Lm)
        (h' : mirrorWord j m ++ (mirrorWord j l ++ [j x]) = Lm ++ [j x]),
        (α_ _ _ _).inv ≫ ((appendIso obj (mirrorWord j m) (mirrorWord j l)).inv ≫
            eqToHom (congrArg (wordObj obj) h)) ▷ obj (j x) ≫ (snocIso obj Lm (j x)).inv =
          wordObj obj (mirrorWord j m) ◁ (snocIso obj (mirrorWord j l) (j x)).inv ≫
            (appendIso obj (mirrorWord j m) (mirrorWord j l ++ [j x])).inv ≫
              eqToHom (congrArg (wordObj obj) h') := by
      rintro _ rfl h'
      rw [eqToHom_refl, Category.comp_id]
      exact snocIso_append_inv (j x) _ _
    have h' : mirrorWord j m ++ (mirrorWord j l ++ [j x]) = mirrorWord j (l ++ m) ++ [j x] := by
      rw [mirrorWord_append, List.append_assoc]
    change nestedPairs hj e (x :: (l ++ m)) = _
    rw [nestedPairs_cons, nestedPairs_cons, nestedPairs_append l m]
    exact nestCups_step _ _ _ _ (appendIso obj l m).inv _
      (snocIso obj (mirrorWord j l) (j x)).inv _ _ (hs _ (mirrorWord_append j l m).symm h')

/-- **Nested pairs of two words, nested**: those of the concatenation. -/
theorem nestCups_nestedPairs (l m : List α) {X X' Y Y' : C}
    (p' : wordObj obj (mirrorWord j l) ⟶ X') (p : wordObj obj l ⟶ X)
    (q' : wordObj obj (mirrorWord j m) ⟶ Y') (q : wordObj obj m ⟶ Y) :
    nestCups (nestedPairs hj e m ≫ (q' ⊗ₘ q)) (nestedPairs hj e l ≫ (p' ⊗ₘ p)) =
      nestedPairs hj e (l ++ m) ≫
        ((eqToHom (congrArg (wordObj obj) (mirrorWord_append j l m)) ≫
            (appendIso obj (mirrorWord j m) (mirrorWord j l)).hom ≫ (q' ⊗ₘ p')) ⊗ₘ
          ((appendIso obj l m).hom ≫ (p ⊗ₘ q))) := by
  rw [nestCups_tensorHom, nestedPairs_append, Category.assoc, tensorHom_comp_tensorHom]
  simp

end Pairs

variable (obj) in
/-- A word of five parts read as the product of the parts. -/
def fiveIso (a b c d f : List α) : wordObj obj (a ++ (b ++ (c ++ (d ++ f)))) ≅
    wordObj obj a ⊗ (wordObj obj b ⊗ (wordObj obj c ⊗ (wordObj obj d ⊗ wordObj obj f))) :=
  appendIso obj a _ ≪≫ whiskerLeftIso _ (appendIso obj b _ ≪≫ whiskerLeftIso _
    (appendIso obj c _ ≪≫ whiskerLeftIso _ (appendIso obj d f)))

/-- Splitting a word in front of a word of two parts, in two ways. -/
theorem appendIso_assoc_map (u v w : List α) {X Y : C} (P : wordObj obj u ⟶ X)
    (Q : wordObj obj v ⊗ wordObj obj w ⟶ Y) :
    (appendIso obj (u ++ v) w).hom ≫ ((appendIso obj u v).hom ≫ P ▷ _) ▷ _ ≫
        (α_ _ _ _).hom ≫ X ◁ Q =
      eqToHom (congrArg (wordObj obj) (List.append_assoc u v w)) ≫
        (appendIso obj u (v ++ w)).hom ≫ (P ⊗ₘ ((appendIso obj v w).hom ≫ Q)) := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
    ← reassoc_of% appendIso_assoc u v w, tensorHom_def', whiskerLeft_comp, Category.assoc]

/-- Five parts split from the right, regrouped. -/
theorem fiveIso_eq {a b c d f m₁ m₂ m₃ m : List α} (e₁ : m₁ = a ++ b) (e₂ : m₂ = m₁ ++ c)
    (e₃ : m₃ = m₂ ++ d) (e₄ : m = m₃ ++ f) (h : m = a ++ (b ++ (c ++ (d ++ f)))) :
    (eqToHom (congrArg (wordObj obj) e₄) ≫ (appendIso obj m₃ f).hom ≫
        (eqToHom (congrArg (wordObj obj) e₃) ≫ (appendIso obj m₂ d).hom ≫
          (eqToHom (congrArg (wordObj obj) e₂) ≫ (appendIso obj m₁ c).hom ≫
            (eqToHom (congrArg (wordObj obj) e₁) ≫ (appendIso obj a b).hom) ▷ _) ▷ _) ▷ _) ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom =
      eqToHom (congrArg (wordObj obj) h) ≫ (fiveIso obj a b c d f).hom := by
  subst e₁ e₂ e₃ e₄
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  set P := (appendIso obj (a ++ b) c).hom ≫ (appendIso obj a b).hom ▷ wordObj obj c
  have s₁ := appendIso_assoc_map (obj := obj) (a ++ b ++ c) d f P (𝟙 _)
  rw [whiskerLeft_id, Category.comp_id, Category.comp_id] at s₁
  rw [reassoc_of% s₁, tensorHom_def, Category.assoc, associator_naturality_right_assoc]
  have hP : ∀ {X Y : C} (Q : wordObj obj c ⊗ X ⟶ Y),
      P ▷ X ≫ (α_ _ _ _).hom ≫ (wordObj obj a ⊗ wordObj obj b) ◁ Q =
        ((appendIso obj (a ++ b) c).hom ▷ X ≫ (α_ _ _ _).hom) ≫
          ((appendIso obj a b).hom ⊗ₘ Q) := fun Q => by
    simp only [P, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      tensorHom_def]
  have t : (appendIso obj (a ++ b ++ c) (d ++ f)).hom ≫ P ▷ _ ≫ (α_ _ _ _).hom ≫
      (wordObj obj a ⊗ wordObj obj b) ◁ (wordObj obj c ◁ (appendIso obj d f).hom) ≫
        (α_ _ _ _).hom =
      eqToHom (congrArg (wordObj obj) (show a ++ b ++ c ++ (d ++ f) =
          a ++ (b ++ (c ++ (d ++ f))) by simp)) ≫ (fiveIso obj a b c d f).hom := by
    rw [← Category.assoc (P ▷ _), ← Category.assoc _ (_ ◁ _), Category.assoc (P ▷ _),
      hP]
    simp only [Category.assoc]
    rw [← reassoc_of% appendIso_assoc (a ++ b) c (d ++ f),
      tensorHom_def', Category.assoc, whisker_exchange_assoc, associator_naturality_right,
      whisker_exchange_assoc, associator_naturality_right_assoc]
    have := appendIso_assoc_map (obj := obj) a b (c ++ (d ++ f)) (𝟙 _) (wordObj obj b ◁
      ((appendIso obj c (d ++ f)).hom ≫ wordObj obj c ◁ (appendIso obj d f).hom))
    simp only [id_whiskerRight, Category.comp_id, id_tensorHom] at this
    rw [whiskerLeft_comp, whiskerLeft_comp] at this
    rw [this]
    simp [fiveIso]
  rw [t, eqToHom_trans_assoc]

section Pairs

variable {j : α → α} (hj : Function.Involutive j) (e : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (j a))

/-- On a word that repeats no point, the cups of the pairs with the mirror are the nested pairs. -/
theorem eq_nestedPairs_of_isCups {W l : List α} (hW : mirrorWord j l = W) (hl : (W ++ l).Nodup)
    {g : 𝟙_ C ⟶ wordObj obj W ⊗ wordObj obj l}
    (hg : IsCups j e (W ++ l) (g ≫ (appendIso obj W l).inv)) :
    g = nestedPairs hj e l ≫ eqToHom (congrArg (wordObj obj) hW) ▷ _ := by
  subst hW
  rw [eqToHom_refl, id_whiskerRight, Category.comp_id]
  exact (cancel_mono (appendIso obj (mirrorWord j l) l).inv).1
    (IsCups.unique hl (isCups_nestedPairs hj l) hg)

/-- **Nested pairs of five words, nested**, with the mirrors grouped to the right. -/
theorem nestCups_nestedPairs_five (a b c d f : List α) {Xa Xb Xc Xd Xf : C}
    (pa : wordObj obj a ⟶ Xa) (pb : wordObj obj b ⟶ Xb) (pc : wordObj obj c ⟶ Xc)
    (pd : wordObj obj d ⟶ Xd) (pf : wordObj obj f ⟶ Xf) :
    nestCups (nestCups (nestCups (nestCups (nestedPairs hj e f ≫ _ ◁ pf)
            (nestedPairs hj e d ≫ _ ◁ pd)) (nestedPairs hj e c ≫ _ ◁ pc))
          (nestedPairs hj e b ≫ _ ◁ pb)) (nestedPairs hj e a ≫ _ ◁ pa) ≫
      ((α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ▷ _ =
    nestedPairs hj e (a ++ (b ++ (c ++ (d ++ f)))) ≫
      ((eqToHom (congrArg (wordObj obj)
          (show mirrorWord j (a ++ (b ++ (c ++ (d ++ f)))) = mirrorWord j f ++ (mirrorWord j d ++
            (mirrorWord j c ++ (mirrorWord j b ++ mirrorWord j a))) by simp [mirrorWord_eq])) ≫
        (fiveIso obj _ _ _ _ _).hom) ⊗ₘ
          ((fiveIso obj a b c d f).hom ≫ (pa ⊗ₘ (pb ⊗ₘ (pc ⊗ₘ (pd ⊗ₘ pf)))))) := by
  simp only [← id_tensorHom, nestCups_nestedPairs, ← tensorHom_id]
  rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  refine congrArg (fun k => _ ≫ k) (congrArg₂ (· ⊗ₘ ·) ?_ ?_)
  · simp only [tensorHom_id, id_whiskerRight, Category.comp_id]
    exact fiveIso_eq (obj := obj) (mirrorWord_append j d f) (mirrorWord_append j c (d ++ f))
      (mirrorWord_append j b (c ++ (d ++ f))) (mirrorWord_append j a (b ++ (c ++ (d ++ f))))
      (by simp [mirrorWord_eq])
  · simp [fiveIso, ← id_tensorHom]

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  {obj' : α → D} (i : ∀ a, F.obj (obj a) ≅ obj' a) {e' : ∀ a, 𝟙_ D ⟶ obj' a ⊗ obj' (j a)}

/-- A last point is read last. -/
theorem map_snocIso_inv (A : List α) (u : α) :
    F.map (snocIso obj A u).inv ≫ (mapWordIso F i (A ++ [u])).hom =
      δ F _ _ ≫ ((mapWordIso F i A).hom ⊗ₘ (i u).hom) ≫ (snocIso obj' A u).inv := by
  simp only [snocIso, Iso.trans_inv, whiskerLeftIso_inv, F.map_comp, Category.assoc]
  rw [mapWordIso_append, ← δ_natural_right_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]
  congr 3
  change F.map (ρ_ _).inv ≫ δ F _ _ ≫ ((i u).hom ⊗ₘ η F) = _
  rw [Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Functor.Monoidal.ε_η, tensorHom_id, rightUnitor_inv_naturality]

/-- **The image of nested pairs** is the nested pairs of the images. -/
theorem map_nestedPairs (he : ∀ a, ε F ≫ F.map (e a) ≫ δ F (obj a) (obj (j a)) ≫
      ((i a).hom ⊗ₘ (i (j a)).hom) = e' a) : ∀ l : List α,
    ε F ≫ F.map (nestedPairs hj e l) ≫ δ F _ _ ≫
        ((mapWordIso F i (mirrorWord j l)).hom ⊗ₘ (mapWordIso F i l).hom) =
      nestedPairs hj e' l
  | [] => by
    change ε F ≫ F.map (λ_ _).inv ≫ δ F _ _ ≫ (η F ⊗ₘ η F) = (λ_ _).inv
    rw [Functor.Monoidal.map_leftUnitor_inv]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def]
    simp
  | x :: m => by
    have hi : ∀ {a b : α} (h : a = b), (i a).hom ≫ eqToHom (congrArg obj' h) =
        F.map (eqToHom (congrArg obj h)) ≫ (i b).hom := by
      rintro a _ rfl
      simp
    rw [nestedPairs_cons, nestedPairs_cons]
    refine map_nestCups_step F _ _ _ (i (j x)).hom (i x).hom (mapWordIso F i (mirrorWord j m)).hom
      (mapWordIso F i m).hom (mapWordIso F i (mirrorWord j (x :: m))).hom ?_ (map_nestedPairs he m)
      (map_snocIso_inv F i _ _)
    rw [← he (j x)]
    simp only [Category.assoc, F.map_comp, ← δ_natural_right_assoc]
    rw [← id_tensorHom (F.obj (obj (j x))), tensorHom_comp_tensorHom, Category.id_comp,
      ← id_tensorHom (obj' (j x)), tensorHom_comp_tensorHom, Category.comp_id, hi (hj x)]

end Pairs

end LatticeConjectures.Modular
