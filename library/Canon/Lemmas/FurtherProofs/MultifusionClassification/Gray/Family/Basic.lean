/-
Finite families of objects of a linear 2-category and monomial matrices of 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# Finite families of objects

The finite families of objects of a linear strict 2-category form a linear strict 2-category.  A
1-morphism between families is a matrix of 1-morphisms with at most one entry in each row and in
each column, and a 2-morphism is a family of 2-morphisms between the entries at the same places.  A
family is the direct sum of its members.

* `FurtherProofs.GrayCategories.Family B`: the finite families of objects.
* `FurtherProofs.GrayCategories.Family.Hom X Y`: the 1-morphisms.
* `FurtherProofs.GrayCategories.Family.core B`: the 2-category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

/-- A finite family of objects. -/
structure Family (B : LinearTwoCat.{w, u} k) where
  /-- The number of members. -/
  card : ℕ
  /-- The members. -/
  obj : Fin card → B

namespace Family

variable {B : LinearTwoCat.{w, u} k} {X Y Z W : Family B}

/-- A matrix of 1-morphisms with at most one entry in each row and in each column. -/
structure Hom (X Y : Family B) where
  /-- The places of the entries. -/
  place : Fin X.card → Fin Y.card → Prop
  /-- The entries. -/
  entry {s : Fin X.card} {t : Fin Y.card} (h : place s t) : X.obj s ⟶ Y.obj t
  /-- There is at most one entry in each row. -/
  row {s : Fin X.card} {t t' : Fin Y.card} : place s t → place s t' → t = t'
  /-- There is at most one entry in each column. -/
  column {s s' : Fin X.card} {t : Fin Y.card} : place s t → place s' t → s = s'

namespace Hom

variable {F F' F'' F''' : Hom X Y} {G G' G'' : Hom Y Z} {H H' : Hom Z W}

/-- Matrices are equal if their entries are. -/
theorem ext_entry (h : ∀ s t, F.place s t ↔ F'.place s t)
    (h' : ∀ s t (p : F.place s t) (q : F'.place s t), F.entry p = F'.entry q) : F = F' := by
  obtain ⟨P, f, h₁, h₂⟩ := F
  obtain ⟨Q, g, h₃, h₄⟩ := F'
  obtain rfl : P = Q := funext fun s => funext fun t => propext (h s t)
  obtain rfl : @f = @g := funext fun s => funext fun t => funext fun p => h' s t p p
  rfl

/-- The places at which two matrices have an entry. -/
structure Place (F F' : Hom X Y) where
  /-- The row. -/
  src : Fin X.card
  /-- The column. -/
  tgt : Fin Y.card
  /-- The first matrix has an entry. -/
  left : F.place src tgt
  /-- The second matrix has an entry. -/
  right : F'.place src tgt

instance : Finite (Place F F') :=
  Finite.of_injective (fun p => (p.src, p.tgt)) fun p q h => by
    obtain ⟨s, t, _, _⟩ := p
    obtain ⟨s', t', _, _⟩ := q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

open Classical in
noncomputable instance : Category.{u} (Hom X Y) where
  Hom F F' := ∀ p : Place F F', F.entry p.left ⟶ F'.entry p.right
  id F p := 𝟙 (F.entry p.left)
  comp {F F' F''} θ κ p := if h : F'.place p.src p.tgt then
    θ ⟨p.src, p.tgt, p.left, h⟩ ≫ κ ⟨p.src, p.tgt, h, p.right⟩ else 0
  id_comp {F F'} θ := funext fun p => (dif_pos p.left).trans (Category.id_comp _)
  comp_id {F F'} θ := funext fun p => (dif_pos p.right).trans (Category.comp_id _)
  assoc {F F' F'' F'''} θ κ ρ := funext fun p => by
    by_cases h : F'.place p.src p.tgt <;> by_cases h' : F''.place p.src p.tgt <;> simp [h, h']

/-- The components of a composite. -/
theorem comp_apply (θ : F ⟶ F') (κ : F' ⟶ F'') {s : Fin X.card} {t : Fin Y.card}
    (h : F.place s t) (h' : F'.place s t) (h'' : F''.place s t) :
    (θ ≫ κ) ⟨s, t, h, h''⟩ = θ ⟨s, t, h, h'⟩ ≫ κ ⟨s, t, h', h''⟩ :=
  dif_pos h'

/-- The components of a composite at the places that the matrix in the middle does not have. -/
theorem comp_apply_of_not (θ : F ⟶ F') (κ : F' ⟶ F'') {p : Place F F''}
    (h : ¬F'.place p.src p.tgt) : (θ ≫ κ) p = 0 :=
  dif_neg h

noncomputable instance : Preadditive (Hom X Y) where
  homGroup F F' := inferInstanceAs
    (AddCommGroup (∀ p : Place F F', F.entry p.left ⟶ F'.entry p.right))
  add_comp F F' F'' θ θ' κ := funext fun p => by
    change (_ ≫ κ) p = (θ ≫ κ) p + (θ' ≫ κ) p
    by_cases h : F'.place p.src p.tgt
    · simp only [comp_apply _ _ p.left h p.right]
      exact Preadditive.add_comp _ _ _ _ _ _
    · simp only [comp_apply_of_not _ _ h, add_zero]
  comp_add F F' F'' θ κ κ' := funext fun p => by
    change (θ ≫ _) p = (θ ≫ κ) p + (θ ≫ κ') p
    by_cases h : F'.place p.src p.tgt
    · simp only [comp_apply _ _ p.left h p.right]
      exact Preadditive.comp_add _ _ _ _ _ _
    · simp only [comp_apply_of_not _ _ h, add_zero]

noncomputable instance : Linear k (Hom X Y) where
  homModule F F' := inferInstanceAs
    (Module k (∀ p : Place F F', F.entry p.left ⟶ F'.entry p.right))
  smul_comp F F' F'' c θ κ := funext fun p => by
    change (_ ≫ κ) p = c • (θ ≫ κ) p
    by_cases h : F'.place p.src p.tgt
    · simp only [comp_apply _ _ p.left h p.right]
      exact Linear.smul_comp _ _ _ _ _ _
    · simp only [comp_apply_of_not _ _ h, smul_zero]
  comp_smul F F' F'' θ c κ := funext fun p => by
    change (θ ≫ _) p = c • (θ ≫ κ) p
    by_cases h : F'.place p.src p.tgt
    · simp only [comp_apply _ _ p.left h p.right]
      exact Linear.comp_smul _ _ _ _ _ _
    · simp only [comp_apply_of_not _ _ h, smul_zero]

/-- 2-morphisms between equal 1-morphisms are equal if their components are. -/
theorem heq_of_cell {E E' : Hom X Y} {θ : F ⟶ F'} {κ : E ⟶ E'} (hF : F = E) (hF' : F' = E')
    (h : ∀ (s : Fin X.card) (t : Fin Y.card) (p : F.place s t) (p' : F'.place s t)
      (q : E.place s t) (q' : E'.place s t),
        cell (θ ⟨s, t, p, p'⟩) = cell (κ ⟨s, t, q, q'⟩)) : θ ≍ κ := by
  subst hF hF'
  exact heq_of_eq (funext fun p => cell_injective (h _ _ p.left p.right p.left p.right))

/-- The identity of a family. -/
abbrev one (X : Family B) : Hom X X where
  place s t := s = t
  entry h := eqToHom (congrArg X.obj h)
  row h h' := h.symm.trans h'
  column h h' := h.trans h'.symm

/-- The composite of two matrices. -/
noncomputable abbrev mul (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  place s u := ∃ t, F.place s t ∧ G.place t u
  entry h := F.entry h.choose_spec.1 ≫ G.entry h.choose_spec.2
  row := by
    rintro s u u' ⟨t, h₁, h₂⟩ ⟨t', h₁', h₂'⟩
    obtain rfl := F.row h₁ h₁'
    exact G.row h₂ h₂'
  column := by
    rintro s s' u ⟨t, h₁, h₂⟩ ⟨t', h₁', h₂'⟩
    obtain rfl := G.column h₂ h₂'
    exact F.column h₁ h₁'

section

variable {s : Fin X.card} {t : Fin Y.card} {u : Fin Z.card}

/-- The places of the entries of a composite. -/
theorem place_mul (h : F.place s t) (h' : G.place t u) : (F.mul G).place s u := ⟨t, h, h'⟩

/-- The entries of a composite. -/
theorem entry_mul (h : F.place s t) (h' : G.place t u) (p : (F.mul G).place s u) :
    (F.mul G).entry p = F.entry h ≫ G.entry h' := by
  obtain rfl : p.choose = t := F.row p.choose_spec.1 h
  rfl

/-- Composition is associative. -/
theorem mul_assoc (F : Hom X Y) (G : Hom Y Z) (H : Hom Z W) :
    (F.mul G).mul H = F.mul (G.mul H) := by
  refine ext_entry (fun s v => ⟨?_, ?_⟩) ?_
  · rintro ⟨u, ⟨t, h₁, h₂⟩, h₃⟩
    exact ⟨t, h₁, u, h₂, h₃⟩
  · rintro ⟨t, h₁, u, h₂, h₃⟩
    exact ⟨u, ⟨t, h₁, h₂⟩, h₃⟩
  · rintro s v ⟨u, ⟨t, h₁, h₂⟩, h₃⟩ q
    rw [entry_mul (F := F.mul G) ⟨t, h₁, h₂⟩ h₃, entry_mul h₁ h₂,
      entry_mul (G := G.mul H) h₁ ⟨u, h₂, h₃⟩, entry_mul h₂ h₃, Strict.assoc]

/-- The identity is a left unit. -/
theorem one_mul (F : Hom X Y) : (one X).mul F = F := by
  refine ext_entry (fun s t => ⟨?_, fun h => ⟨s, rfl, h⟩⟩) ?_
  · rintro ⟨_, rfl, h⟩
    exact h
  · intro s t p q
    rw [entry_mul (F := one X) rfl q]
    exact Strict.id_comp _

/-- The identity is a right unit. -/
theorem mul_one (F : Hom X Y) : F.mul (one Y) = F := by
  refine ext_entry (fun s t => ⟨?_, fun h => ⟨t, h, rfl⟩⟩) ?_
  · rintro ⟨_, h, rfl⟩
    exact h
  · intro s t p q
    rw [entry_mul (G := one Y) q rfl]
    exact Strict.comp_id _

end

/-- The whiskering on the left. -/
noncomputable def left (F : Hom X Y) (κ : G ⟶ G') : F.mul G ⟶ F.mul G' := fun p =>
  F.entry p.left.choose_spec.1 ◁ κ ⟨_, _, p.left.choose_spec.2, by
    rw [F.row p.left.choose_spec.1 p.right.choose_spec.1]
    exact p.right.choose_spec.2⟩ ≫ eqToHom (entry_mul _ _ p.right).symm

/-- The whiskering on the right. -/
noncomputable def right (θ : F ⟶ F') (G : Hom Y Z) : F.mul G ⟶ F'.mul G := fun p =>
  θ ⟨_, _, p.left.choose_spec.1, by
    rw [G.column p.left.choose_spec.2 p.right.choose_spec.2]
    exact p.right.choose_spec.1⟩ ▷ G.entry p.left.choose_spec.2 ≫
      eqToHom (entry_mul _ _ p.right).symm

section

variable {s : Fin X.card} {t : Fin Y.card} {u : Fin Z.card}

/-- The components of a whiskering on the left. -/
theorem cell_left (κ : G ⟶ G') (h : F.place s t) (q : G.place t u) (q' : G'.place t u)
    (p : (F.mul G).place s u) (p' : (F.mul G').place s u) :
    cell (left F κ ⟨s, u, p, p'⟩) = arr (F.entry h) * cell (κ ⟨t, u, q, q'⟩) := by
  obtain rfl : p.choose = t := F.row p.choose_spec.1 h
  rw [left, cell_comp_eqToHom, cell_whiskerLeft]

/-- The components of a whiskering on the right. -/
theorem cell_right (θ : F ⟶ F') (q : F.place s t) (q' : F'.place s t) (h : G.place t u)
    (p : (F.mul G).place s u) (p' : (F'.mul G).place s u) :
    cell (right θ G ⟨s, u, p, p'⟩) = cell (θ ⟨s, t, q, q'⟩) * arr (G.entry h) := by
  obtain rfl : p.choose = t := F.row p.choose_spec.1 q
  rw [right, cell_comp_eqToHom, cell_whiskerRight]

/-- The identity of an entry of a composite. -/
theorem arr_entry_mul (h : F.place s t) (h' : G.place t u) (p : (F.mul G).place s u) :
    arr ((F.mul G).entry p) = arr (F.entry h) * arr (G.entry h') := by
  rw [entry_mul h h', arr_comp]

/-- The components of a whiskering on the left at a place where the 2-morphism vanishes. -/
theorem left_apply_zero (κ : G ⟶ G') (h : F.place s t) (q : G.place t u) (q' : G'.place t u)
    (e : κ ⟨t, u, q, q'⟩ = 0) (p : (F.mul G).place s u) (p' : (F.mul G').place s u) :
    left F κ ⟨s, u, p, p'⟩ = 0 := by
  obtain rfl : p.choose = t := F.row p.choose_spec.1 h
  have h₀ := LocallyLinear.whiskerLeft_smul (k := k) (F.entry h) 0 (0 : G.entry q ⟶ G'.entry q')
  rw [zero_smul, zero_smul] at h₀
  rw [left, e, h₀, Limits.zero_comp]

/-- The components of a whiskering on the right at a place where the 2-morphism vanishes. -/
theorem right_apply_zero (θ : F ⟶ F') (q : F.place s t) (q' : F'.place s t) (h : G.place t u)
    (e : θ ⟨s, t, q, q'⟩ = 0) (p : (F.mul G).place s u) (p' : (F'.mul G).place s u) :
    right θ G ⟨s, u, p, p'⟩ = 0 := by
  obtain rfl : p.choose = t := F.row p.choose_spec.1 q
  have h₀ := LocallyLinear.smul_whiskerRight (k := k) 0 (0 : F.entry q ⟶ F'.entry q') (G.entry h)
  rw [zero_smul, zero_smul] at h₀
  rw [right, e, h₀, Limits.zero_comp]

end

/-- Whiskering on the left preserves identities. -/
theorem left_id (F : Hom X Y) (G : Hom Y Z) : left F (𝟙 G) = 𝟙 (F.mul G) := by
  funext ⟨s, u, ⟨t, h, q⟩, p'⟩
  refine cell_injective ((cell_left _ h q q _ _).trans ?_)
  exact (arr_entry_mul h q _).symm

/-- Whiskering on the right preserves identities. -/
theorem right_id (F : Hom X Y) (G : Hom Y Z) : right (𝟙 F) G = 𝟙 (F.mul G) := by
  funext ⟨s, u, ⟨t, h, q⟩, p'⟩
  refine cell_injective ((cell_right _ h h q _ _).trans ?_)
  exact (arr_entry_mul h q _).symm

/-- Whiskering on the left preserves composition. -/
theorem left_comp (F : Hom X Y) (κ : G ⟶ G') (κ' : G' ⟶ G'') :
    left F (κ ≫ κ') = left F κ ≫ left F κ' := by
  funext ⟨s, u, ⟨t, h, q⟩, ⟨t', h', q''⟩⟩
  obtain rfl := F.row h h'
  by_cases q' : G'.place t u
  · refine cell_injective ?_
    rw [comp_apply _ _ (place_mul h q) (place_mul h q') (place_mul h q''), cell_comp,
      cell_left _ h q q'', cell_left _ h q q', cell_left _ h q' q'', comp_apply _ _ q q' q'',
      cell_comp, arr_horiz_vert_of _ _ rfl]
  · rw [left_apply_zero _ h q q'' (comp_apply_of_not _ _ q')]
    refine (comp_apply_of_not _ _ ?_).symm
    rintro ⟨t', h', q₁⟩
    exact q' (F.row h h' ▸ q₁)

/-- Whiskering on the right preserves composition. -/
theorem right_comp (θ : F ⟶ F') (θ' : F' ⟶ F'') (G : Hom Y Z) :
    right (θ ≫ θ') G = right θ G ≫ right θ' G := by
  funext ⟨s, u, ⟨t, q, h⟩, ⟨t', q'', h'⟩⟩
  obtain rfl := G.column h h'
  by_cases q' : F'.place s t
  · refine cell_injective ?_
    rw [comp_apply _ _ (place_mul q h) (place_mul q' h) (place_mul q'' h), cell_comp,
      cell_right _ q q'' h, cell_right _ q q' h, cell_right _ q' q'' h, comp_apply _ _ q q' q'',
      cell_comp, vert_horiz_arr_of _ rfl]
  · rw [right_apply_zero _ q q'' h (comp_apply_of_not _ _ q')]
    refine (comp_apply_of_not _ _ ?_).symm
    rintro ⟨t', q₁, h'⟩
    exact q' (G.column h h' ▸ q₁)

/-- Two 2-morphisms side by side may be composed in either order. -/
theorem exchange (θ : F ⟶ F') (κ : G ⟶ G') :
    left F κ ≫ right θ G' = right θ G ≫ left F' κ := by
  funext ⟨s, u, ⟨t, p, q⟩, ⟨t', p', q'⟩⟩
  by_cases e : t = t'
  · subst e
    refine cell_injective ?_
    rw [comp_apply _ _ (place_mul p q) (place_mul p q') (place_mul p' q'),
      comp_apply _ _ (place_mul p q) (place_mul p' q) (place_mul p' q'), cell_comp, cell_comp,
      cell_left _ p q q', cell_right _ p p' q', cell_left _ p' q q', cell_right _ p p' q,
      ← cell_whiskerLeft, ← cell_whiskerLeft, ← cell_whiskerRight, ← cell_whiskerRight, ← cell_comp,
      ← cell_comp, whisker_exchange]
  · rw [comp_apply_of_not, comp_apply_of_not]
    · rintro ⟨t₁, h, h'⟩
      exact e ((G.column q h').trans (F'.row h p'))
    · rintro ⟨t₁, h, h'⟩
      exact e ((F.row p h).trans (G'.column h' q'))

/-- Whiskering with an identity on the left changes nothing. -/
theorem one_left (θ : F ⟶ F') : left (one X) θ ≍ θ :=
  heq_of_cell (one_mul F) (one_mul F') fun _ _ p p' q q' =>
    (cell_left (F := one X) θ rfl q q' p p').trans (arr_id_horiz _)

/-- Whiskering with an identity on the right changes nothing. -/
theorem right_one (θ : F ⟶ F') : right θ (one Y) ≍ θ :=
  heq_of_cell (mul_one F) (mul_one F') fun _ _ p p' q q' =>
    (cell_right (G := one Y) θ q q' rfl p p').trans (horiz_arr_id _)

/-- Whiskering on the left with a composite. -/
theorem mul_left (F : Hom X Y) (G : Hom Y Z) (κ : H ⟶ H') :
    left (F.mul G) κ ≍ left F (left G κ) := by
  refine heq_of_cell (mul_assoc F G H) (mul_assoc F G H') ?_
  rintro s v ⟨u, ⟨t, h, h'⟩, q⟩ ⟨u', ⟨t', h₁, h₁'⟩, q'⟩ p p'
  obtain rfl := F.row h h₁
  obtain rfl := G.row h' h₁'
  rw [cell_left _ (place_mul h h') q q', cell_left _ h (place_mul h' q) (place_mul h' q'),
    cell_left _ h' q q', arr_entry_mul h h', horiz_assoc]

/-- Whiskering on the right with a composite. -/
theorem right_mul (θ : F ⟶ F') (G : Hom Y Z) (H : Hom Z W) :
    right θ (G.mul H) ≍ right (right θ G) H := by
  refine heq_of_cell (mul_assoc F G H).symm (mul_assoc F' G H).symm ?_
  rintro s v ⟨t, q, u, h, h'⟩ ⟨t', q', u', h₁, h₁'⟩ p p'
  obtain rfl := H.column h' h₁'
  obtain rfl := G.column h h₁
  rw [cell_right _ q q' (place_mul h h'), cell_right _ (place_mul q h) (place_mul q' h) h',
    cell_right _ q q' h, arr_entry_mul h h', horiz_assoc]

/-- The two whiskerings commute. -/
theorem left_right (F : Hom X Y) (κ : G ⟶ G') (H : Hom Z W) :
    right (left F κ) H ≍ left F (right κ H) := by
  refine heq_of_cell (mul_assoc F G H) (mul_assoc F G' H) ?_
  rintro s v ⟨u, ⟨t, h, q⟩, h'⟩ ⟨u', ⟨t', h₁, q'⟩, h₁'⟩ p p'
  obtain rfl := F.row h h₁
  obtain rfl := H.column h' h₁'
  rw [cell_right _ (place_mul h q) (place_mul h q') h', cell_left _ h q q',
    cell_left _ h (place_mul q h') (place_mul q' h'), cell_right _ q q' h', horiz_assoc]

end Hom

open Hom

variable (B) in
/-- The 2-category of finite families of objects. -/
noncomputable def core : TwoCatCore.{w, u} k where
  Obj := Family B
  Hom := Hom
  homFinite X Y := ⟨fun F F' => by
    have (p : Place F F') : FiniteDimensional k (F.entry p.left ⟶ F'.entry p.right) :=
      (LocallyLinear.homFinite (k := k) _ _).finiteDimensional_hom _ _
    exact inferInstanceAs
      (FiniteDimensional k (∀ p : Place F F', F.entry p.left ⟶ F'.entry p.right))⟩
  one := one
  mul := mul
  one_mul := one_mul
  mul_one := mul_one
  mul_assoc := mul_assoc
  left F _ _ κ := left F κ
  right θ G := right θ G
  left_id := left_id
  left_comp F _ _ _ κ κ' := left_comp F κ κ'
  right_id := right_id
  right_comp := right_comp
  left_add F _ _ κ κ' := funext fun p =>
    (congrArg (· ≫ _) (LocallyLinear.whiskerLeft_add (k := k) _ _ _)).trans
      (Preadditive.add_comp _ _ _ _ _ _)
  left_smul F _ _ c κ := funext fun p =>
    (congrArg (· ≫ _) (LocallyLinear.whiskerLeft_smul _ _ _)).trans (Linear.smul_comp _ _ _ _ _ _)
  right_add θ θ' G := funext fun p =>
    (congrArg (· ≫ _) (LocallyLinear.add_whiskerRight (k := k) _ _ _)).trans
      (Preadditive.add_comp _ _ _ _ _ _)
  right_smul c θ G := funext fun p =>
    (congrArg (· ≫ _) (LocallyLinear.smul_whiskerRight _ _ _)).trans (Linear.smul_comp _ _ _ _ _ _)
  exchange := exchange
  one_left := one_left
  right_one := right_one
  mul_left F G _ _ κ := mul_left F G κ
  right_mul := right_mul
  left_right F _ _ κ H := left_right F κ H

end Family

end FurtherProofs.GrayCategories
