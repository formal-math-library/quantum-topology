/-
The linear Gray category of finite families of objects.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Family.Basic
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.GrayCore
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Index

/-!
# The linear Gray category of finite families

The finite families of objects of a linear Gray category form a linear Gray category.  The product
of two families consists of the products of their members.

* `FurtherProofs.GrayCategories.Family.grayCore D`: its products.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} {D : GrayBox.{w, u} k ι} {i j l m : ι}

namespace GrayBox

variable (D)

/-- The comparison depends on the cells of the 1-morphisms only. -/
theorem comp_congr {x x' x'' x₁ x₁' x₁'' : D.hom i j} {y y' y'' y₁ y₁' y₁'' : D.hom j l}
    {f : x ⟶ x'} {g : y ⟶ y'} {f' : x' ⟶ x''} {g' : y' ⟶ y''} {f₁ : x₁ ⟶ x₁'} {g₁ : y₁ ⟶ y₁'}
    {f₁' : x₁' ⟶ x₁''} {g₁' : y₁' ⟶ y₁''} (hf : arr f = arr f₁) (hg : arr g = arr g₁)
    (hf' : arr f' = arr f₁') (hg' : arr g' = arr g₁') :
    cell (D.comp f g f' g').hom = cell (D.comp f₁ g₁ f₁' g₁').hom := by
  obtain ⟨rfl, rfl, h₁, -, -⟩ := cell_eq_iff.1 hf
  obtain rfl := eq_of_heq h₁
  obtain ⟨-, rfl, h₂, -, -⟩ := cell_eq_iff.1 hf'
  obtain rfl := eq_of_heq h₂
  obtain ⟨rfl, rfl, h₃, -, -⟩ := cell_eq_iff.1 hg
  obtain rfl := eq_of_heq h₃
  obtain ⟨-, rfl, h₄, -, -⟩ := cell_eq_iff.1 hg'
  obtain rfl := eq_of_heq h₄
  rfl

/-- The comparison when the second factor on the left is the identity of equal objects. -/
theorem comp_eqToHom_left {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} (e : x' = x'') (f : x ⟶ x')
    (g : y ⟶ y') (g' : y' ⟶ y'') :
    cell (D.comp f g (eqToHom e) g').hom = arr (D.box (f ≫ eqToHom e) (g ≫ g')) := by
  subst e
  rw [eqToHom_refl, D.comp_id_left, Strict.comp_id]

/-- The comparison when the first factor on the right is the identity of equal objects. -/
theorem comp_eqToHom_right {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} (e : y = y') (f : x ⟶ x')
    (f' : x' ⟶ x'') (g : y' ⟶ y'') :
    cell (D.comp f (eqToHom e) f' g).hom = arr (D.box (f ≫ f') (eqToHom e ≫ g)) := by
  subst e
  rw [eqToHom_refl, D.comp_id_right, Strict.id_comp]

end GrayBox

namespace Family

section

variable {B : LinearTwoCat.{w, u} k} {X Y X' Y' : Family B}

/-- A family with one member. -/
abbrev single (x : B) : Family B := ⟨1, fun _ => x⟩

/-- Families are equal if their members are. -/
theorem ext_obj (h : X.card = X'.card)
    (h' : ∀ (s : Fin X.card) (s' : Fin X'.card), (s : ℕ) = s' → X.obj s = X'.obj s') : X = X' := by
  obtain ⟨n, x⟩ := X
  obtain ⟨n', x'⟩ := X'
  obtain rfl : n = n' := h
  obtain rfl : x = x' := funext fun s => h' s s rfl
  rfl

namespace Hom

/-- Matrices between equal families are equal if their entries are. -/
theorem heq_of_entry {F : Hom X Y} {F' : Hom X' Y'} (hX : X = X') (hY : Y = Y')
    (h : ∀ (s : Fin X.card) (t : Fin Y.card) (s' : Fin X'.card) (t' : Fin Y'.card),
      (s : ℕ) = s' → (t : ℕ) = t' → (F.place s t ↔ F'.place s' t'))
    (h' : ∀ s t s' t' (p : F.place s t) (q : F'.place s' t'), (s : ℕ) = s' → (t : ℕ) = t' →
      arr (F.entry p) = arr (F'.entry q)) : F ≍ F' := by
  subst hX hY
  exact heq_of_eq (ext_entry (fun s t => h s t s t rfl rfl)
    fun s t p q => dom_eq (h' s t s t p q rfl rfl))

section

variable {F F' : Hom X Y} {s s' : Fin X.card} {t t' : Fin Y.card}

/-- The components of a 2-morphism at equal places. -/
theorem cell_apply_congr (θ : F ⟶ F') (hs : s = s') (ht : t = t') {p : F.place s t}
    {q : F'.place s t} {p' : F.place s' t'} {q' : F'.place s' t'} :
    cell (θ ⟨s, t, p, q⟩) = cell (θ ⟨s', t', p', q'⟩) := by
  subst hs ht
  rfl

/-- An entry in terms of an equal column. -/
theorem entry_comp_eqToHom (h : F.place s t) (e : t = t') (p : F.place s t') :
    F.entry h ≫ eqToHom (congrArg Y.obj e) = F.entry p := by
  subst e
  exact Strict.comp_id _

/-- An entry in terms of an equal row. -/
theorem eqToHom_comp_entry (h : F.place s t) (e : s' = s) (p : F.place s' t) :
    eqToHom (congrArg X.obj e) ≫ F.entry h = F.entry p := by
  subst e
  exact Strict.id_comp _

end

/-- The components of a composite. -/
theorem cell_comp_apply {F F' F'' : Hom X Y} (θ : F ⟶ F') (κ : F' ⟶ F'') {s : Fin X.card}
    {t : Fin Y.card} (h : F.place s t) (h' : F'.place s t) (h'' : F''.place s t) :
    cell ((θ ≫ κ) ⟨s, t, h, h''⟩) = cell (θ ⟨s, t, h, h'⟩) ++ cell (κ ⟨s, t, h', h''⟩) := by
  rw [comp_apply θ κ h h' h'', cell_comp]

section

variable {Z : Family B} {F F' : Hom X Y} {G G' : Hom Y Z} {s : Fin X.card} {t t' : Fin Y.card}
  {u : Fin Z.card} (θ : F ⟶ F') (κ : G ⟶ G')

/-- The components of two 2-morphisms side by side. -/
theorem cell_horiz_apply (h : F.place s t) (h' : F'.place s t) (q : G.place t u)
    (q' : G'.place t u) (p : (F.mul G).place s u) (p' : (F'.mul G').place s u) :
    cell ((right θ G ≫ left F' κ) ⟨s, u, p, p'⟩) =
      cell (θ ⟨s, t, h, h'⟩) * cell (κ ⟨t, u, q, q'⟩) := by
  rw [cell_comp_apply _ _ p (place_mul h' q) p', cell_right θ h h' q, cell_left κ h' q q',
    ← cell_whiskerRight, ← cell_whiskerLeft, ← cell_comp, cell_horiz]

/-- Two 2-morphisms side by side vanish at the places where their sources and targets pass through
different members. -/
theorem horiz_apply_of_ne (e : t ≠ t') (q : G.place t u) (h : F'.place s t')
    (p : (F.mul G).place s u) (p' : (F'.mul G').place s u) :
    (right θ G ≫ left F' κ) ⟨s, u, p, p'⟩ = 0 := by
  refine comp_apply_of_not _ _ ?_
  rintro ⟨t₁, h₁, q₁⟩
  exact e ((G.column q q₁).trans (F'.row h₁ h))

end

/-- Composites of equal matrices are equal. -/
theorem mul_heq {Z Z' : Family B} {F : Hom X Y} {F' : Hom X' Y'} {G : Hom Y Z} {G' : Hom Y' Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hF : F ≍ F') (hG : G ≍ G') :
    F.mul G ≍ F'.mul G' := by
  subst hX hY hZ hF hG
  rfl

/-- Matrices with isomorphic entries are isomorphic. -/
noncomputable def isoMk {F F' : Hom X Y} (h : ∀ s t, F.place s t ↔ F'.place s t)
    (e : ∀ p : Place F F', F.entry p.left ≅ F'.entry p.right) : F ≅ F' where
  hom p := (e p).hom
  inv p := (e ⟨p.src, p.tgt, p.right, p.left⟩).inv
  hom_inv_id := funext fun p => (comp_apply _ _ p.left ((h _ _).1 p.left) p.right).trans
    (e ⟨p.src, p.tgt, p.left, (h _ _).1 p.left⟩).hom_inv_id
  inv_hom_id := funext fun p => (comp_apply _ _ p.left ((h _ _).2 p.left) p.right).trans
    (e ⟨p.src, p.tgt, (h _ _).2 p.left, p.left⟩).inv_hom_id

end Hom

/-- Two 2-morphisms of families are equal, with their ends, if their components are. -/
theorem total_eq {F G : Hom X Y} {F' G' : Hom X' Y'} {θ : F ⟶ G} {θ' : F' ⟶ G'} (hX : X = X')
    (hY : Y = Y') (hF : F ≍ F') (hG : G ≍ G')
    (h : ∀ s t s' t' (p : F.place s t) (q : G.place s t) (p' : F'.place s' t')
      (q' : G'.place s' t'), (s : ℕ) = s' → (t : ℕ) = t' →
        cell (θ ⟨s, t, p, q⟩) = cell (θ' ⟨s', t', p', q'⟩)) :
    (core B).total θ = (core B).total θ' := by
  subst hX hY hF hG
  rw [show θ = θ' from funext fun p =>
    cell_injective (h _ _ _ _ p.left p.right p.left p.right rfl rfl)]

/-- Two 2-morphisms between matrices with entries at the same places are equal, with their ends, if
their components are. -/
theorem total_eq_of_place {F G F' G' : Hom X Y} {θ : F ⟶ G} {θ' : F' ⟶ G'}
    (h : ∀ s t, F.place s t ↔ G.place s t) (h₁ : ∀ s t, F.place s t ↔ F'.place s t)
    (h₂ : ∀ s t, G.place s t ↔ G'.place s t)
    (h' : ∀ s t (p : F.place s t) (q : G.place s t) (p' : F'.place s t) (q' : G'.place s t),
      cell (θ ⟨s, t, p, q⟩) = cell (θ' ⟨s, t, p', q'⟩)) :
    (core B).total θ = (core B).total θ' := by
  have e (s t) (p : F.place s t) (p' : F'.place s t) := h' s t p ((h s t).1 p) p'
    ((h₂ s t).1 ((h s t).1 p))
  obtain rfl := Hom.ext_entry h₁ fun s t p p' => eq_of_heq (cell_eq_iff.1 (e s t p p')).2.2.1
  obtain rfl := Hom.ext_entry h₂ fun s t q q' =>
    eq_of_heq (cell_eq_iff.1 (e s t ((h s t).2 q) ((h s t).2 q))).2.2.2.1
  rw [show θ = θ' from funext fun p => cell_injective (h' _ _ p.left p.right p.left p.right)]

end

/-- The product of two families. -/
abbrev tensor (X : Family (D.hom i j)) (Y : Family (D.hom j l)) : Family (D.hom i l) where
  card := X.card * Y.card
  obj c := D.tensor (X.obj c.divNat) (Y.obj c.modNat)

namespace Hom

variable {X X' X'' X''' : Family (D.hom i j)} {Y Y' Y'' Y''' : Family (D.hom j l)}
  {Z Z' Z'' : Family (D.hom l m)}

/-- The product of two matrices. -/
abbrev box (F : Hom X X') (G : Hom Y Y') : Hom (tensor X Y) (tensor X' Y') where
  place c c' := F.place c.divNat c'.divNat ∧ G.place c.modNat c'.modNat
  entry h := D.box (F.entry h.1) (G.entry h.2)
  row h h' := index_ext (F.row h.1 h'.1) (G.row h.2 h'.2)
  column h h' := index_ext (F.column h.1 h'.1) (G.column h.2 h'.2)

/-- The places of the entries of a product. -/
theorem place_box {F : Hom X X'} {G : Hom Y Y'} {c : Fin (X.card * Y.card)}
    {c' : Fin (X'.card * Y'.card)} (h : F.place c.divNat c'.divNat)
    (h' : G.place c.modNat c'.modNat) : (box F G).place c c' := ⟨h, h'⟩

/-- The product of two 2-morphisms. -/
def boxMap {F F' : Hom X X'} {G G' : Hom Y Y'} (α : F ⟶ F') (β : G ⟶ G') :
    box F G ⟶ box F' G' := fun p =>
  D.map (α ⟨_, _, p.left.1, p.right.1⟩) (β ⟨_, _, p.left.2, p.right.2⟩)

/-- The product of two 2-morphisms vanishes at a place where the first one does. -/
theorem boxMap_apply_zero_left {F F' : Hom X X'} {G G' : Hom Y Y'} (α : F ⟶ F') (β : G ⟶ G')
    (p : Place (box F G) (box F' G')) (h : α ⟨_, _, p.left.1, p.right.1⟩ = 0) :
    boxMap α β p = 0 := by
  have h₀ := D.map_smul_left (0 : k) (0 : F.entry p.left.1 ⟶ F'.entry p.right.1)
    (β ⟨_, _, p.left.2, p.right.2⟩)
  rw [zero_smul, zero_smul] at h₀
  rw [boxMap, h, h₀]

/-- The product of two 2-morphisms vanishes at a place where the second one does. -/
theorem boxMap_apply_zero_right {F F' : Hom X X'} {G G' : Hom Y Y'} (α : F ⟶ F') (β : G ⟶ G')
    (p : Place (box F G) (box F' G')) (h : β ⟨_, _, p.left.2, p.right.2⟩ = 0) :
    boxMap α β p = 0 := by
  have h₀ := D.map_smul_right (0 : k) (α ⟨_, _, p.left.1, p.right.1⟩)
    (0 : G.entry p.left.2 ⟶ G'.entry p.right.2)
  rw [zero_smul, zero_smul] at h₀
  rw [boxMap, h, h₀]

/-- Products respect composition of 2-morphisms. -/
theorem boxMap_comp {F F' F'' : Hom X X'} {G G' G'' : Hom Y Y'} (α : F ⟶ F') (α' : F' ⟶ F'')
    (β : G ⟶ G') (β' : G' ⟶ G'') :
    boxMap (α ≫ α') (β ≫ β') = boxMap α β ≫ boxMap α' β' := by
  funext p
  by_cases h : F'.place p.src.divNat p.tgt.divNat
  · by_cases h' : G'.place p.src.modNat p.tgt.modNat
    · rw [comp_apply (boxMap α β) (boxMap α' β') p.left ⟨h, h'⟩ p.right, boxMap,
        comp_apply α α' p.left.1 h p.right.1, comp_apply β β' p.left.2 h' p.right.2, D.map_comp]
      rfl
    · rw [comp_apply_of_not (boxMap α β) (boxMap α' β') fun q => h' q.2]
      exact boxMap_apply_zero_right _ _ p (comp_apply_of_not β β' h')
  · rw [comp_apply_of_not (boxMap α β) (boxMap α' β') fun q => h q.1]
    exact boxMap_apply_zero_left _ _ p (comp_apply_of_not α α' h)

/-- Products of identities are identities. -/
theorem box_one (X : Family (D.hom i j)) (Y : Family (D.hom j l)) :
    box (one X) (one Y) = one (tensor X Y) := by
  refine ext_entry (fun c c' => ⟨fun h => index_ext h.1 h.2, ?_⟩) ?_
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro c _ _ rfl
    exact D.box_id _ _

section

variable (F : Hom X X') (G : Hom Y Y') (F' : Hom X' X'') (G' : Hom Y' Y'')

/-- The places of the entries of a composite of products. -/
theorem place_boxComp (c : Fin (X.card * Y.card)) (c' : Fin (X''.card * Y''.card)) :
    ((box F G).mul (box F' G')).place c c' ↔ (box (F.mul F') (G.mul G')).place c c' := by
  constructor
  · rintro ⟨c₁, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨_, h₁, h₃⟩, _, h₂, h₄⟩
  · rintro ⟨⟨s, h₁, h₃⟩, t, h₂, h₄⟩
    obtain ⟨c₁, rfl, rfl⟩ := exists_index s t
    exact ⟨c₁, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩

/-- The comparison of products with composition. -/
noncomputable def boxComp : (box F G).mul (box F' G') ≅ box (F.mul F') (G.mul G') :=
  isoMk (place_boxComp F G F' G') fun p => D.comp _ _ _ _ ≪≫
    eqToIso (congrArg₂ D.box (entry_mul _ _ p.right.1).symm (entry_mul _ _ p.right.2).symm)

variable {F G F' G'}

/-- The components of the comparison. -/
theorem cell_boxComp {c : Fin (X.card * Y.card)} {c₁ : Fin (X'.card * Y'.card)}
    {c₂ : Fin (X''.card * Y''.card)} (h : F.place c.divNat c₁.divNat)
    (h' : G.place c.modNat c₁.modNat) (q : F'.place c₁.divNat c₂.divNat)
    (q' : G'.place c₁.modNat c₂.modNat) (p : ((box F G).mul (box F' G')).place c c₂)
    (p' : (box (F.mul F') (G.mul G')).place c c₂) :
    cell ((boxComp F G F' G').hom ⟨c, c₂, p, p'⟩) =
      cell (D.comp (F.entry h) (G.entry h') (F'.entry q) (G'.entry q')).hom := by
  obtain rfl : p.choose = c₁ := (box F G).row p.choose_spec.1 ⟨h, h'⟩
  exact cell_comp_eqToHom (D.comp (F.entry h) (G.entry h') (F'.entry q) (G'.entry q')).hom
    (congrArg₂ D.box (entry_mul h q p'.1).symm (entry_mul h' q' p'.2).symm)

end

/-- The comparison is natural. -/
theorem boxComp_natural {F₁ F₂ : Hom X X'} {G₁ G₂ : Hom Y Y'} {F₁' F₂' : Hom X' X''}
    {G₁' G₂' : Hom Y' Y''} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) (α' : F₁' ⟶ F₂') (β' : G₁' ⟶ G₂') :
    (right (boxMap α β) (box F₁' G₁') ≫ left (box F₂ G₂) (boxMap α' β')) ≫
        (boxComp F₂ G₂ F₂' G₂').hom =
      (boxComp F₁ G₁ F₁' G₁').hom ≫
        boxMap (right α F₁' ≫ left F₂ α') (right β G₁' ≫ left G₂ β') := by
  funext ⟨c, c₂, ⟨c₁, ⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩, ⟨⟨s, q₁, q₂⟩, ⟨t, q₁', q₂'⟩⟩⟩
  obtain ⟨c₃, rfl, rfl⟩ := exists_index s t
  have p₁ := place_mul (place_box h₁ h₁') (place_box h₂ h₂')
  have p₂ := place_mul (place_box q₁ q₁') (place_box q₂ q₂')
  have p₃ := place_box (place_mul h₁ h₂) (place_mul h₁' h₂')
  have p₄ := place_box (place_mul q₁ q₂) (place_mul q₁' q₂')
  rw [comp_apply _ _ p₁ p₂ p₄, comp_apply _ _ p₁ p₃ p₄]
  by_cases e : c₁ = c₃
  · subst e
    refine cell_injective ?_
    rw [cell_comp, cell_comp, cell_horiz_apply _ _ (place_box h₁ h₁') (place_box q₁ q₁')
      (place_box h₂ h₂') (place_box q₂ q₂'), cell_boxComp q₁ q₁' q₂ q₂', cell_boxComp h₁ h₁' h₂ h₂']
    refine (D.map_horiz _ _ _ _).trans (congrArg (_ ++ ·) (D.map_congr ?_ ?_))
    · rw [← cell_horiz, cell_horiz_apply α α' h₁ q₁ h₂ q₂]
    · rw [← cell_horiz, cell_horiz_apply β β' h₁' q₁' h₂' q₂']
  · rw [horiz_apply_of_ne _ _ e (place_box h₂ h₂') (place_box q₁ q₁'), Limits.zero_comp]
    refine (Limits.comp_zero.symm.trans (congrArg (_ ≫ ·) ?_))
    by_cases e' : c₁.divNat = c₃.divNat
    · exact (boxMap_apply_zero_right (right α F₁' ≫ left F₂ α') (right β G₁' ≫ left G₂ β')
        ⟨c, c₂, p₃, p₄⟩ (horiz_apply_of_ne _ _ (fun e'' => e (index_ext e' e'')) h₂' q₁' _ _)).symm
    · exact (boxMap_apply_zero_left (right α F₁' ≫ left F₂ α') (right β G₁' ≫ left G₂ β')
        ⟨c, c₂, p₃, p₄⟩ (horiz_apply_of_ne _ _ e' h₂ q₁ _ _)).symm

/-- The comparison is associative. -/
theorem total_boxComp_assoc (F : Hom X X') (G : Hom Y Y') (F' : Hom X' X'') (G' : Hom Y' Y'')
    (F'' : Hom X'' X''') (G'' : Hom Y'' Y''') :
    (core (D.hom i l)).total (right (boxComp F G F' G').hom (box F'' G'') ≫
        (boxComp (F.mul F') (G.mul G') F'' G'').hom :
          ((box F G).mul (box F' G')).mul (box F'' G'') ⟶
            box ((F.mul F').mul F'') ((G.mul G').mul G'')) =
      (core (D.hom i l)).total (left (box F G) (boxComp F' G' F'' G'').hom ≫
        (boxComp F G (F'.mul F'') (G'.mul G'')).hom :
          (box F G).mul ((box F' G').mul (box F'' G'')) ⟶
            box (F.mul (F'.mul F'')) (G.mul (G'.mul G''))) := by
  refine total_eq rfl rfl (heq_of_eq (mul_assoc _ _ _))
    (heq_of_eq (congrArg₂ box (mul_assoc _ _ _) (mul_assoc _ _ _))) ?_
  rintro c c₃ s s₃ ⟨c₂, ⟨c₁, ⟨h, q⟩, ⟨h', q'⟩⟩, ⟨h'', q''⟩⟩ p p' p'' e e'
  obtain rfl := Fin.ext e
  obtain rfl := Fin.ext e'
  rw [cell_comp_apply _ _ _ (place_mul (place_box (place_mul h h') (place_mul q q'))
      (place_box h'' q'')), cell_comp_apply _ _ _ (place_mul (place_box h q)
      (place_box (place_mul h' h'') (place_mul q' q''))),
    cell_right _ (place_mul (place_box h q) (place_box h' q'))
      (place_box (place_mul h h') (place_mul q q')) (place_box h'' q''),
    cell_left _ (place_box h q) (place_mul (place_box h' q') (place_box h'' q''))
      (place_box (place_mul h' h'') (place_mul q' q'')), cell_boxComp h q h' q',
    cell_boxComp h' q' h'' q'', cell_boxComp (place_mul h h') (place_mul q q') h'' q'',
    cell_boxComp h q (place_mul h' h'') (place_mul q' q''), entry_mul h h', entry_mul q q',
    entry_mul h' h'', entry_mul q' q'']
  exact D.comp_assoc _ _ _ _ _ _

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem total_boxComp_one_left (F : Hom X X') (G : Hom Y Y') (G' : Hom Y' Y'') :
    (core (D.hom i l)).total (boxComp F G (one X') G').hom =
      (core (D.hom i l)).total (𝟙 (box F (G.mul G'))) := by
  refine total_eq_of_place (place_boxComp _ _ _ _)
    (fun c c₂ => (place_boxComp _ _ _ _ c c₂).trans ?_) (fun c c₂ => ?_) ?_
  · rw [mul_one]
  · rw [mul_one]
  · rintro c c₂ ⟨c₁, ⟨h, q⟩, ⟨h', q'⟩⟩ p p' p''
    rw [cell_boxComp h q h' q', D.comp_eqToHom_left (congrArg X'.obj h'),
      entry_comp_eqToHom h h' p'.1, ← entry_mul q q' p'.2]
    rfl

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem total_boxComp_one_right (F : Hom X X') (F' : Hom X' X'') (G : Hom Y Y') :
    (core (D.hom i l)).total (boxComp F (one Y) F' G).hom =
      (core (D.hom i l)).total (𝟙 (box (F.mul F') G)) := by
  refine total_eq_of_place (place_boxComp _ _ _ _)
    (fun c c₂ => (place_boxComp _ _ _ _ c c₂).trans ?_) (fun c c₂ => ?_) ?_
  · rw [one_mul]
  · rw [one_mul]
  · rintro c c₂ ⟨c₁, ⟨h, q⟩, ⟨h', q'⟩⟩ p p' p''
    rw [cell_boxComp h q h' q', D.comp_eqToHom_right (congrArg Y.obj q),
      eqToHom_comp_entry q' q p'.2, ← entry_mul h h' p'.1]
    rfl

end Hom

/-- The unit is a left unit for products of families. -/
theorem unit_tensor (X : Family (D.hom i j)) : tensor (single (D.unit i)) X = X :=
  ext_obj (Nat.one_mul _) fun _ _ h => by
    rw [← index_one_mul h]
    exact (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 _)))).1

/-- The unit is a right unit for products of families. -/
theorem tensor_unit (X : Family (D.hom i j)) : tensor X (single (D.unit j)) = X :=
  ext_obj (Nat.mul_one _) fun _ _ h => by
    rw [← index_mul_one h]
    exact (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 _)))).1

/-- Products of families are associative. -/
theorem tensor_assoc (X : Family (D.hom i j)) (Y : Family (D.hom j l)) (Z : Family (D.hom l m)) :
    tensor (tensor X Y) Z = tensor X (tensor Y Z) :=
  ext_obj (Nat.mul_assoc _ _ _) fun _ _ h => by
    obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
    dsimp only
    rw [h₁, h₂, h₃, D.tensor_assoc]

open Hom

/-- The unit is a left unit for products of matrices. -/
theorem unit_box {X X' : Family (D.hom i j)} (F : Hom X X') :
    box (one (single (D.unit i))) F ≍ F := by
  refine heq_of_entry (unit_tensor X) (unit_tensor X') ?_ ?_
  · intro c c' s s' h h'
    obtain rfl := index_one_mul h
    obtain rfl := index_one_mul h'
    exact and_iff_right (Subsingleton.elim _ _)
  · intro c c' s s' p q h h'
    obtain rfl := index_one_mul h
    obtain rfl := index_one_mul h'
    exact (D.arr_box _ _).trans (D.unit_map _)

/-- The unit is a right unit for products of matrices. -/
theorem box_unit {X X' : Family (D.hom i j)} (F : Hom X X') :
    box F (one (single (D.unit j))) ≍ F := by
  refine heq_of_entry (tensor_unit X) (tensor_unit X') ?_ ?_
  · intro c c' s s' h h'
    obtain rfl := index_mul_one h
    obtain rfl := index_mul_one h'
    exact and_iff_left (Subsingleton.elim _ _)
  · intro c c' s s' p q h h'
    obtain rfl := index_mul_one h
    obtain rfl := index_mul_one h'
    exact (D.arr_box _ _).trans (D.map_unit _)

section

variable {X X' X'' : Family (D.hom i j)} {Y Y' Y'' : Family (D.hom j l)}
  {Z Z' Z'' : Family (D.hom l m)}

/-- Products of 2-morphisms are associative. -/
theorem cell_boxMap_assoc {F F' : Hom X X'} {G G' : Hom Y Y'} {H H' : Hom Z Z'} (α : F ⟶ F')
    (β : G ⟶ G') (γ : H ⟶ H') {c : Fin (X.card * Y.card * Z.card)}
    {c' : Fin (X'.card * Y'.card * Z'.card)} {s : Fin (X.card * (Y.card * Z.card))}
    {s' : Fin (X'.card * (Y'.card * Z'.card))} (h : (c : ℕ) = s) (h' : (c' : ℕ) = s')
    (p : (box (box F G) H).place c c') (q : (box (box F' G') H').place c c')
    (p' : (box F (box G H)).place s s') (q' : (box F' (box G' H')).place s s') :
    cell (boxMap (boxMap α β) γ ⟨c, c', p, q⟩) =
      cell (boxMap α (boxMap β γ) ⟨s, s', p', q'⟩) := by
  obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
  obtain ⟨h₁', h₂', h₃'⟩ := index_assoc h'
  exact (D.map_assoc _ _ _).trans (D.map_congr (cell_apply_congr α h₁ h₁')
    (D.map_congr (cell_apply_congr β h₂ h₂') (cell_apply_congr γ h₃ h₃')))

/-- The places of the entries of a product of three matrices. -/
theorem place_box_assoc (F : Hom X X') (G : Hom Y Y') (H : Hom Z Z')
    {c : Fin (X.card * Y.card * Z.card)} {c' : Fin (X'.card * Y'.card * Z'.card)}
    {s : Fin (X.card * (Y.card * Z.card))} {s' : Fin (X'.card * (Y'.card * Z'.card))}
    (h : (c : ℕ) = s) (h' : (c' : ℕ) = s') :
    (box (box F G) H).place c c' ↔ (box F (box G H)).place s s' := by
  obtain ⟨h₁, h₂, h₃⟩ := index_assoc h
  obtain ⟨h₁', h₂', h₃'⟩ := index_assoc h'
  dsimp only
  rw [h₁, h₂, h₃, h₁', h₂', h₃', and_assoc]

/-- Products of matrices are associative. -/
theorem box_assoc (F : Hom X X') (G : Hom Y Y') (H : Hom Z Z') :
    box (box F G) H ≍ box F (box G H) := by
  refine heq_of_entry (tensor_assoc X Y Z) (tensor_assoc X' Y' Z')
    (fun _ _ _ _ h h' => place_box_assoc F G H h h') ?_
  · intro c c' s s' p q h h'
    have e := cell_boxMap_assoc (𝟙 F) (𝟙 G) (𝟙 H) h h' p p q q
    have e₁ := D.map_id (F.entry p.1.1) (G.entry p.1.2)
    have e₂ := D.map_id (G.entry q.2.1) (H.entry q.2.2)
    rw [D.arr_box, D.arr_box, ← e₁, ← e₂]
    exact e

end

/-- The unit is a left unit for products of 2-morphisms. -/
theorem total_unit_map {X X' : Family (D.hom i j)} {F F' : Hom X X'} (α : F ⟶ F') :
    (core (D.hom i j)).total (boxMap (𝟙 (one (single (D.unit i)))) α) =
      (core (D.hom i j)).total α := by
  refine total_eq (unit_tensor X) (unit_tensor X') (unit_box F) (unit_box F') ?_
  intro c c' s s' p q p' q' h h'
  obtain rfl := index_one_mul h
  obtain rfl := index_one_mul h'
  exact D.unit_map _

/-- The unit is a right unit for products of 2-morphisms. -/
theorem total_map_unit {X X' : Family (D.hom i j)} {F F' : Hom X X'} (α : F ⟶ F') :
    (core (D.hom i j)).total (boxMap α (𝟙 (one (single (D.unit j))))) =
      (core (D.hom i j)).total α := by
  refine total_eq (tensor_unit X) (tensor_unit X') (box_unit F) (box_unit F') ?_
  intro c c' s s' p q p' q' h h'
  obtain rfl := index_mul_one h
  obtain rfl := index_mul_one h'
  exact D.map_unit _

section

variable {X X' X'' : Family (D.hom i j)} {Y Y' Y'' : Family (D.hom j l)}
  {Z Z' Z'' : Family (D.hom l m)}

/-- Products of 2-morphisms are associative, with their ends. -/
theorem total_map_assoc {F F' : Hom X X'} {G G' : Hom Y Y'} {H H' : Hom Z Z'} (α : F ⟶ F')
    (β : G ⟶ G') (γ : H ⟶ H') : (core (D.hom i m)).total (boxMap (boxMap α β) γ) =
      (core (D.hom i m)).total (boxMap α (boxMap β γ)) :=
  total_eq (tensor_assoc X Y Z) (tensor_assoc X' Y' Z') (box_assoc F G H) (box_assoc F' G' H')
    fun _ _ _ _ p q p' q' h h' => cell_boxMap_assoc α β γ h h' p q p' q'

/-- The comparison is compatible with products of three factors. -/
theorem total_comp_tensor (F : Hom X X') (G : Hom Y Y') (H : Hom Z Z') (F' : Hom X' X'')
    (G' : Hom Y' Y'') (H' : Hom Z' Z'') :
    (core (D.hom i m)).total ((boxComp (box F G) H (box F' G') H').hom ≫
        boxMap (boxComp F G F' G').hom (𝟙 (H.mul H')) :
          (box (box F G) H).mul (box (box F' G') H') ⟶
            box (box (F.mul F') (G.mul G')) (H.mul H')) =
      (core (D.hom i m)).total ((boxComp F (box G H) F' (box G' H')).hom ≫
        boxMap (𝟙 (F.mul F')) (boxComp G H G' H').hom :
          (box F (box G H)).mul (box F' (box G' H')) ⟶
            box (F.mul F') (box (G.mul G') (H.mul H'))) := by
  refine total_eq (tensor_assoc X Y Z) (tensor_assoc X'' Y'' Z'') (mul_heq (tensor_assoc X Y Z)
    (tensor_assoc X' Y' Z') (tensor_assoc X'' Y'' Z'') (box_assoc F G H) (box_assoc F' G' H'))
    (box_assoc (F.mul F') (G.mul G') (H.mul H')) ?_
  rintro c c₂ s s₂ ⟨c₁, ⟨⟨h, g⟩, q⟩, ⟨⟨h', g'⟩, q'⟩⟩ p p' p'' e e₂
  have e₁ : (c₁ : ℕ) = (Fin.cast (Nat.mul_assoc _ _ _) c₁ : Fin (X'.card * (Y'.card * Z'.card))) :=
    rfl
  obtain ⟨h₁, g₁, q₁⟩ := (place_box_assoc F G H e e₁).1 ⟨⟨h, g⟩, q⟩
  obtain ⟨h₁', g₁', q₁'⟩ := (place_box_assoc F' G' H' e₁ e₂).1 ⟨⟨h', g'⟩, q'⟩
  obtain ⟨a, b, d⟩ := index_assoc e
  obtain ⟨a₁, b₁, d₁⟩ := index_assoc e₁
  obtain ⟨a₂, b₂, d₂⟩ := index_assoc e₂
  rw [cell_comp_apply _ _ _ (place_box (place_mul (place_box h g) (place_box h' g'))
      (place_mul q q')), cell_comp_apply _ _ _ (place_box (place_mul h₁ h₁')
      (place_mul (place_box g₁ q₁) (place_box g₁' q₁'))),
    cell_boxComp (place_box h g) q (place_box h' g') q',
    cell_boxComp h₁ (place_box g₁ q₁) h₁' (place_box g₁' q₁')]
  have k₁ := cell_apply_congr (𝟙 F) a a₁ (p := h) (q := h) (p' := h₁) (q' := h₁)
  have k₂ := cell_apply_congr (𝟙 G) b b₁ (p := g) (q := g) (p' := g₁) (q' := g₁)
  have k₃ := cell_apply_congr (𝟙 H) d d₁ (p := q) (q := q) (p' := q₁) (q' := q₁)
  have k₁' := cell_apply_congr (𝟙 F') a₁ a₂ (p := h') (q := h') (p' := h₁') (q' := h₁')
  have k₂' := cell_apply_congr (𝟙 G') b₁ b₂ (p := g') (q := g') (p' := g₁') (q' := g₁')
  have k₃' := cell_apply_congr (𝟙 H') d₁ d₂ (p := q') (q := q') (p' := q₁') (q' := q₁')
  refine (congrArg (_ ++ ·) (D.map_congr (cell_boxComp h g h' g' _ _)
    (congrArg (fun t => arr t) (entry_mul q q' _)))).trans
      ((D.comp_tensor (F.entry h) (G.entry g) (H.entry q) (F'.entry h') (G'.entry g')
        (H'.entry q')).trans (congrArg₂ (· ++ ·) ?_ (D.map_congr ?_ ?_)))
  · exact D.comp_congr k₁ (by rw [D.arr_box, D.arr_box]; exact D.map_congr k₂ k₃) k₁'
      (by rw [D.arr_box, D.arr_box]; exact D.map_congr k₂' k₃')
  · exact (arr_comp _ _).trans ((congrArg₂ (· * ·) k₁ k₁').trans (arr_entry_mul h₁ h₁' _).symm)
  · exact (D.comp_congr k₂ k₃ k₂' k₃').trans (cell_boxComp g₁ q₁ g₁' q₁' _ _).symm

end

variable (D) in
/-- The linear Gray category of finite families of objects. -/
noncomputable def grayCore : GrayCore.{w, u} k ι where
  hom i j := core (D.hom i j)
  unit i := single (D.unit i)
  tensor := tensor
  box := box
  map := boxMap
  map_id _ _ := funext fun _ => D.map_id _ _
  map_comp := boxMap_comp
  map_add_left _ _ _ := funext fun _ => D.map_add_left _ _ _
  map_add_right _ _ _ := funext fun _ => D.map_add_right _ _ _
  map_smul_left _ _ _ := funext fun _ => D.map_smul_left _ _ _
  map_smul_right _ _ _ := funext fun _ => D.map_smul_right _ _ _
  box_one := box_one
  comp := boxComp
  comp_natural := boxComp_natural
  comp_assoc := total_boxComp_assoc
  comp_one_left := total_boxComp_one_left
  comp_one_right := total_boxComp_one_right
  unit_map := total_unit_map
  map_unit := total_map_unit
  map_assoc := total_map_assoc
  comp_tensor := total_comp_tensor

end Family

end FurtherProofs.GrayCategories
