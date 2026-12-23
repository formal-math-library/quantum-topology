/-
The 2-category of summands of objects and of 1-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# Summands of objects and of 1-morphisms

The idempotent completion of a linear strict 2-category along idempotent 2-morphisms is again
strict.  An object is an object `x` with an idempotent of its identity, and a 1-morphism is a
1-morphism with an idempotent that lies in the summands of its ends.

* `FurtherProofs.GrayCategories.Summand B`: objects with an idempotent of their identity.
* `FurtherProofs.GrayCategories.Summand.Hom P Q`: 1-morphisms with an idempotent.
* `FurtherProofs.GrayCategories.Summand.core B`: the 2-category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

/-- A summand of an object: an object with an idempotent of its identity. -/
structure Summand (B : LinearTwoCat.{w, u} k) where
  /-- The object. -/
  obj : B
  /-- Its identity. -/
  one : obj ⟶ obj
  /-- It is the identity. -/
  one_eq : one = 𝟙 obj
  /-- The idempotent. -/
  idem : one ⟶ one
  /-- It is idempotent. -/
  idem_comp : idem ≫ idem = idem

namespace Summand

variable {B : LinearTwoCat.{w, u} k} {P Q R S : Summand B}

/-- An object as a summand of itself. -/
abbrev whole (x : B) : Summand B := ⟨x, 𝟙 x, rfl, 𝟙 _, Category.comp_id _⟩

/-- A summand of an object is determined by the cell of its idempotent. -/
theorem ext_cell (h : cell P.idem = cell Q.idem) : P = Q := by
  obtain ⟨x, i, hi, e, he⟩ := P
  obtain ⟨y, j, hj, f, hf⟩ := Q
  obtain ⟨h₁, -, h₂, -, h₃⟩ := cell_eq_iff.1 h
  dsimp only at h₁ h₂ h₃
  subst h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  rfl

/-- The cell of an idempotent is idempotent also for horizontal composition. -/
theorem idem_horiz (P : Summand B) : cell P.idem * cell P.idem = cell P.idem := by
  obtain ⟨x, i, rfl, e, he⟩ := P
  have h := horiz_vert e (𝟙 _) (𝟙 _) e
  rwa [cell_id, horiz_arr_id, arr_id_horiz, vert_arr, arr_vert, ← cell_comp, he, eq_comm] at h

/-- The cell of the identity of the object. -/
theorem arr_one (P : Summand B) : arr P.one = arr (𝟙 P.obj) := by rw [P.one_eq]

/-- A summand of a 1-morphism between summands of objects. -/
structure Hom (P Q : Summand B) where
  /-- The 1-morphism. -/
  obj : P.obj ⟶ Q.obj
  /-- The idempotent. -/
  idem : obj ⟶ obj
  /-- It is idempotent. -/
  idem_comp : idem ≫ idem = idem
  /-- It lies in the summand of the source. -/
  left : cell P.idem * cell idem = cell idem
  /-- It lies in the summand of the target. -/
  right : cell idem * cell Q.idem = cell idem

namespace Hom

variable {F F' F'' : Hom P Q} {G G' G'' : Hom Q R} {H H' : Hom R S}

/-- A summand of a 1-morphism is determined by the cell of its idempotent. -/
theorem ext_cell (h : cell F.idem = cell F'.idem) : F = F' := by
  obtain ⟨x, e, he⟩ := F
  obtain ⟨y, f, hf⟩ := F'
  obtain ⟨-, -, h₁, -, h₂⟩ := cell_eq_iff.1 h
  dsimp only at h₁ h₂
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rfl

/-- The 2-morphisms between two summands. -/
def homs (F F' : Hom P Q) : Submodule k (F.obj ⟶ F'.obj) where
  carrier := {θ | F.idem ≫ θ = θ ∧ θ ≫ F'.idem = θ}
  zero_mem' := by simp
  add_mem' h h' := by simp [h.1, h.2, h'.1, h'.2]
  smul_mem' c θ h := by simp [h.1, h.2]

instance : Category.{u} (Hom P Q) where
  Hom F F' := homs F F'
  id F := ⟨F.idem, F.idem_comp, F.idem_comp⟩
  comp θ κ := ⟨θ.1 ≫ κ.1, by rw [← Category.assoc, θ.2.1], by rw [Category.assoc, κ.2.2]⟩
  id_comp θ := Subtype.ext θ.2.1
  comp_id θ := Subtype.ext θ.2.2
  assoc θ κ ρ := Subtype.ext (Category.assoc _ _ _)

instance : Preadditive (Hom P Q) where
  homGroup F F' := inferInstanceAs (AddCommGroup (homs F F'))
  add_comp _ _ _ θ θ' κ := Subtype.ext (Preadditive.add_comp _ _ _ θ.1 θ'.1 κ.1)
  comp_add _ _ _ θ κ κ' := Subtype.ext (Preadditive.comp_add _ _ _ θ.1 κ.1 κ'.1)

instance : Linear k (Hom P Q) where
  homModule F F' := inferInstanceAs (Module k (homs F F'))
  smul_comp _ _ _ c θ κ := Subtype.ext (Linear.smul_comp _ _ _ c θ.1 κ.1)
  comp_smul _ _ _ θ c κ := Subtype.ext (Linear.comp_smul _ _ _ θ.1 c κ.1)

/-- 2-morphisms between equal 1-morphisms are equal if their cells are. -/
theorem heq_of_cell {G G' : Hom P Q} {θ : F ⟶ F'} {κ : G ⟶ G'} (hF : F = G) (hG : F' = G')
    (h : cell θ.1 = cell κ.1) : θ ≍ κ := by
  subst hF hG
  exact heq_of_eq (Subtype.ext (cell_injective h))

/-- The cell of an idempotent is idempotent. -/
theorem cell_idem (F : Hom P Q) : cell F.idem ++ cell F.idem = cell F.idem := by
  rw [← cell_comp, F.idem_comp]

/-- 2-morphisms lie in the summand of the first 1-morphism. -/
theorem idem_vert (θ : F ⟶ F') : cell F.idem ++ cell θ.1 = cell θ.1 := by
  rw [← cell_comp, θ.2.1]

/-- 2-morphisms lie in the summand of the second 1-morphism. -/
theorem vert_idem (θ : F ⟶ F') : cell θ.1 ++ cell F'.idem = cell θ.1 := by
  rw [← cell_comp, θ.2.2]

/-- 2-morphisms lie in the summand of the source. -/
theorem left_val (θ : F ⟶ F') : cell P.idem * cell θ.1 = cell θ.1 := by
  have h := horiz_vert P.idem (𝟙 _) F.idem θ.1
  rwa [F.left, cell_id, vert_arr, P.arr_one, arr_id_horiz, idem_vert, eq_comm] at h

/-- 2-morphisms lie in the summand of the target. -/
theorem right_val (θ : F ⟶ F') : cell θ.1 * cell Q.idem = cell θ.1 := by
  have h := horiz_vert F.idem θ.1 Q.idem (𝟙 _)
  rwa [F.right, cell_id, vert_arr, Q.arr_one, horiz_arr_id, idem_vert, eq_comm] at h

/-- The identity of a summand of an object. -/
abbrev one (P : Summand B) : Hom P P := ⟨P.one, P.idem, P.idem_comp, P.idem_horiz, P.idem_horiz⟩

/-- The composite of two summands of 1-morphisms. -/
abbrev comp (F : Hom P Q) (G : Hom Q R) : Hom P R where
  obj := F.obj ≫ G.obj
  idem := F.idem ▷ G.obj ≫ F.obj ◁ G.idem
  idem_comp := cell_injective (by
    rw [cell_comp, ← cell_horiz, horiz_vert, F.cell_idem, G.cell_idem])
  left := by rw [← cell_horiz, ← horiz_assoc, F.left]
  right := by rw [← cell_horiz, horiz_assoc, G.right]

/-- The cell of the idempotent of a composite. -/
theorem cell_comp_idem (F : Hom P Q) (G : Hom Q R) :
    cell (F.comp G).idem = cell F.idem * cell G.idem :=
  (cell_horiz _ _).symm

/-- Composition is associative. -/
theorem comp_assoc (F : Hom P Q) (G : Hom Q R) (H : Hom R S) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext_cell (by simp only [← cell_horiz, horiz_assoc])

/-- The identity is a left unit. -/
theorem one_comp (F : Hom P Q) : (one P).comp F = F :=
  ext_cell ((cell_comp_idem _ _).trans F.left)

/-- The identity is a right unit. -/
theorem comp_one (F : Hom P Q) : F.comp (one Q) = F :=
  ext_cell ((cell_comp_idem _ _).trans F.right)

/-- The horizontal composite of two 2-morphisms. -/
def horiz (θ : F ⟶ F') (κ : G ⟶ G') : F.comp G ⟶ F'.comp G' :=
  ⟨θ.1 ▷ G.obj ≫ F'.obj ◁ κ.1, cell_injective (by
    rw [cell_comp, cell_comp_idem, ← cell_horiz, horiz_vert, idem_vert, idem_vert]),
    cell_injective (by
    rw [cell_comp, cell_comp_idem, ← cell_horiz, horiz_vert, vert_idem, vert_idem])⟩

/-- The cell of a horizontal composite. -/
theorem cell_horiz_val (θ : F ⟶ F') (κ : G ⟶ G') :
    cell (horiz θ κ).1 = cell θ.1 * cell κ.1 :=
  (cell_horiz _ _).symm

/-- The cell of a composite. -/
theorem cell_comp_val (θ : F ⟶ F') (θ' : F' ⟶ F'') : cell (θ ≫ θ').1 = cell θ.1 ++ cell θ'.1 :=
  cell_comp _ _

/-- The cell of an identity. -/
theorem cell_id_val (F : Hom P Q) : cell (𝟙 F : F ⟶ F).1 = cell F.idem := rfl

/-- Horizontal composition respects vertical composition. -/
theorem horiz_comp (θ : F ⟶ F') (θ' : F' ⟶ F'') (κ : G ⟶ G') (κ' : G' ⟶ G'') :
    horiz (θ ≫ θ') (κ ≫ κ') = horiz θ κ ≫ horiz θ' κ' :=
  Subtype.ext (cell_injective (by
    rw [cell_horiz_val, cell_comp_val, cell_comp_val, cell_comp_val, cell_horiz_val,
      cell_horiz_val, horiz_vert]))

/-- The horizontal composite in two steps. -/
theorem horiz_eq (θ : F ⟶ F') (κ : G ⟶ G') :
    horiz θ (𝟙 G) ≫ horiz (𝟙 F') κ = horiz θ κ := by
  rw [← horiz_comp, Category.comp_id, Category.id_comp]

/-- Horizontal composition is associative. -/
theorem cell_horiz_assoc (θ : F ⟶ F') (κ : G ⟶ G') (ρ : H ⟶ H') :
    cell (horiz (horiz θ κ) ρ).1 = cell (horiz θ (horiz κ ρ)).1 := by
  simp only [cell_horiz_val, horiz_assoc]

end Hom

variable (B) in
/-- The 2-category of summands. -/
def core : TwoCatCore.{w, u} k where
  Obj := Summand B
  Hom := Hom
  homFinite P Q := ⟨fun F G => by
    have := (LocallyLinear.homFinite (k := k) P.obj Q.obj).finiteDimensional_hom F.obj G.obj
    exact inferInstanceAs (FiniteDimensional k (Hom.homs F G))⟩
  one := Hom.one
  mul := Hom.comp
  one_mul := Hom.one_comp
  mul_one := Hom.comp_one
  mul_assoc := Hom.comp_assoc
  left F _ _ κ := Hom.horiz (𝟙 F) κ
  right θ G := Hom.horiz θ (𝟙 G)
  left_id _ _ := rfl
  left_comp F _ _ _ κ κ' := by rw [← Hom.horiz_comp, Category.comp_id]
  right_id _ _ := rfl
  right_comp θ θ' G := by rw [← Hom.horiz_comp, Category.comp_id]
  left_add F _ _ κ κ' := Subtype.ext (by
    change F.idem ▷ _ ≫ F.obj ◁ (κ.1 + κ'.1) = F.idem ▷ _ ≫ F.obj ◁ κ.1 + F.idem ▷ _ ≫ F.obj ◁ κ'.1
    rw [LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add])
  left_smul F _ _ c κ := Subtype.ext (by
    change F.idem ▷ _ ≫ F.obj ◁ (c • κ.1) = c • (F.idem ▷ _ ≫ F.obj ◁ κ.1)
    rw [LocallyLinear.whiskerLeft_smul, Linear.comp_smul])
  right_add θ θ' G := Subtype.ext (by
    change (θ.1 + θ'.1) ▷ _ ≫ _ ◁ G.idem = θ.1 ▷ _ ≫ _ ◁ G.idem + θ'.1 ▷ _ ≫ _ ◁ G.idem
    rw [LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp])
  right_smul c θ G := Subtype.ext (by
    change (c • θ.1) ▷ _ ≫ _ ◁ G.idem = c • (θ.1 ▷ _ ≫ _ ◁ G.idem)
    rw [LocallyLinear.smul_whiskerRight, Linear.smul_comp])
  exchange θ κ := by
    rw [← Hom.horiz_comp, Hom.horiz_eq, Category.comp_id, Category.id_comp]
  one_left θ := Hom.heq_of_cell (Hom.one_comp _) (Hom.one_comp _)
    ((Hom.cell_horiz_val _ _).trans (Hom.left_val θ))
  right_one θ := Hom.heq_of_cell (Hom.comp_one _) (Hom.comp_one _)
    ((Hom.cell_horiz_val _ _).trans (Hom.right_val θ))
  mul_left F G H H' κ := Hom.heq_of_cell (Hom.comp_assoc F G H) (Hom.comp_assoc F G H')
    (Hom.cell_horiz_assoc (𝟙 F) (𝟙 G) κ)
  right_mul {_ _ _ _ F F'} θ G H := Hom.heq_of_cell (Hom.comp_assoc F G H).symm
    (Hom.comp_assoc F' G H).symm (Hom.cell_horiz_assoc θ (𝟙 G) (𝟙 H)).symm
  left_right F G G' κ H := Hom.heq_of_cell (Hom.comp_assoc F G H) (Hom.comp_assoc F G' H)
    (Hom.cell_horiz_assoc (𝟙 F) κ (𝟙 H))

/-- Two 2-morphisms of summands are equal, with their ends, if their cells are. -/
theorem total_eq {P' Q' : Summand B} {F G : Hom P Q} {F' G' : Hom P' Q'} {θ : F ⟶ G}
    {θ' : F' ⟶ G'} (hP : cell P.idem = cell P'.idem) (hQ : cell Q.idem = cell Q'.idem)
    (hF : cell F.idem = cell F'.idem) (hG : cell G.idem = cell G'.idem)
    (h : cell θ.1 = cell θ'.1) : (core B).total θ = (core B).total θ' := by
  obtain rfl := ext_cell hP
  obtain rfl := ext_cell hQ
  obtain rfl := Hom.ext_cell hF
  obtain rfl := Hom.ext_cell hG
  rw [Subtype.ext (cell_injective h)]

end Summand

end FurtherProofs.GrayCategories
