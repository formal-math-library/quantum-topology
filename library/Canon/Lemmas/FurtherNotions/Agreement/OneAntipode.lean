/-
A bimonad on an autonomous category with a left antipode and no right antipode.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Mathlib.Data.Int.LeastGreatest

/-!
# A bimonad with one antipode

The monotone maps of the integers that are unbounded above and below form an ordered monoid under
composition. Each has an adjoint on the left and one on the right among them, and these are its
duals. With a zero object and zero morphisms added, this is an autonomous category. The maps that
fix all integers `m ≤ 0` are closed under products and under adjoints on the left, but not under
adjoints on the right. Replacing a map by the least one of these above it, or by zero if there is
none, is a bimonad that has a left antipode and no right antipode. Its opposite has a right
antipode and no left antipode.

## Main statements

* `FurtherNotions.OneAntipode.nonempty_leftAntipode`, `FurtherNotions.OneAntipode.isEmpty_rightAntipode`:
  the bimonad `fixing` has a left antipode alone.
* `FurtherNotions.OneAntipode.nonempty_rightAntipode_mop`,
  `FurtherNotions.OneAntipode.isEmpty_leftAntipode_mop`: its opposite has a right antipode alone.
-/

namespace FurtherNotions.OneAntipode

open CategoryTheory MonoidalCategory

/-- A monotone map of the integers that is unbounded above and below. -/
structure UnboundedMap where
  /-- The map. -/
  toFun : ℤ → ℤ
  /-- It is monotone. -/
  monotone : Monotone toFun
  /-- It is unbounded below. -/
  exists_le : ∀ m, ∃ n, toFun n ≤ m
  /-- It is unbounded above. -/
  exists_ge : ∀ m, ∃ n, m ≤ toFun n

namespace UnboundedMap

instance : CoeFun UnboundedMap fun _ => ℤ → ℤ := ⟨toFun⟩

/-- The identity. -/
def one : UnboundedMap := ⟨id, monotone_id, fun m => ⟨m, le_rfl⟩, fun m => ⟨m, le_rfl⟩⟩

/-- The composite of two maps. -/
def comp (f g : UnboundedMap) : UnboundedMap where
  toFun := f ∘ g
  monotone := f.monotone.comp g.monotone
  exists_le m := by
    obtain ⟨n, hn⟩ := f.exists_le m
    obtain ⟨l, hl⟩ := g.exists_le n
    exact ⟨l, (f.monotone hl).trans hn⟩
  exists_ge m := by
    obtain ⟨n, hn⟩ := f.exists_ge m
    obtain ⟨l, hl⟩ := g.exists_ge n
    exact ⟨l, hn.trans (f.monotone hl)⟩

/-- There is an adjoint on the left. -/
theorem exists_lower (f : UnboundedMap) : ∃ g : UnboundedMap, ∀ m n, g m ≤ n ↔ m ≤ f n := by
  have key : ∀ m, ∃ k, ∀ n, k ≤ n ↔ m ≤ f n := fun m => by
    obtain ⟨b, hb⟩ := f.exists_le (m - 1)
    obtain ⟨k, hk, hk'⟩ := Int.exists_least_of_bdd (P := fun n => m ≤ f n)
      ⟨b, fun n hn => by
        by_contra h
        have := f.monotone (not_le.1 h).le
        omega⟩ (f.exists_ge m)
    exact ⟨k, fun n => ⟨fun h => hk.trans (f.monotone h), hk' n⟩⟩
  choose g hg using key
  exact ⟨⟨g, fun m m' h => (hg m _).2 (h.trans ((hg m' _).1 le_rfl)),
    fun m => ⟨f m, (hg _ _).2 le_rfl⟩, fun m => ⟨f (m - 1) + 1, by
      by_contra h
      have := (hg (f (m - 1) + 1) (m - 1)).1 (by omega)
      omega⟩⟩, hg⟩

/-- There is an adjoint on the right. -/
theorem exists_upper (f : UnboundedMap) : ∃ g : UnboundedMap, ∀ m n, n ≤ g m ↔ f n ≤ m := by
  have key : ∀ m, ∃ k, ∀ n, n ≤ k ↔ f n ≤ m := fun m => by
    obtain ⟨b, hb⟩ := f.exists_ge (m + 1)
    obtain ⟨k, hk, hk'⟩ := Int.exists_greatest_of_bdd (P := fun n => f n ≤ m)
      ⟨b, fun n hn => by
        by_contra h
        have := f.monotone (not_le.1 h).le
        omega⟩ (f.exists_le m)
    exact ⟨k, fun n => ⟨fun h => (f.monotone h).trans hk, hk' n⟩⟩
  choose g hg using key
  exact ⟨⟨g, fun m m' h => (hg m' _).2 (((hg m _).1 le_rfl).trans h),
    fun m => ⟨f (m + 1) - 1, by
      by_contra h
      have := (hg (f (m + 1) - 1) (m + 1)).1 (by omega)
      omega⟩, fun m => ⟨f m, (hg _ _).2 le_rfl⟩⟩, hg⟩

/-- The adjoint on the left. -/
noncomputable def lower (f : UnboundedMap) : UnboundedMap := f.exists_lower.choose

/-- The adjoint on the right. -/
noncomputable def upper (f : UnboundedMap) : UnboundedMap := f.exists_upper.choose

/-- The adjunction on the left. -/
theorem lower_le (f : UnboundedMap) (m n : ℤ) : f.lower m ≤ n ↔ m ≤ f n :=
  f.exists_lower.choose_spec m n

/-- The adjunction on the right. -/
theorem le_upper (f : UnboundedMap) (m n : ℤ) : n ≤ f.upper m ↔ f n ≤ m :=
  f.exists_upper.choose_spec m n

/-- The map is below one that fixes the integers `m ≤ 0`. -/
def Bounded (f : UnboundedMap) : Prop := ∀ m ≤ 0, f m ≤ m

/-- The least map above `f` that fixes the integers `m ≤ 0`, if there is any. -/
def fix (f : UnboundedMap) : UnboundedMap where
  toFun m := if m ≤ 0 then m else max (f m) 0
  monotone m n h := by
    dsimp only
    have := f.monotone h
    split_ifs <;> omega
  exists_le m := ⟨min m 0, by simp⟩
  exists_ge m := by
    obtain ⟨n, hn⟩ := f.exists_ge (max m 1)
    refine ⟨max n 1, ?_⟩
    have := f.monotone (le_max_left n 1)
    rw [if_neg (by omega)]
    omega

/-- The values of `fix f`. -/
theorem fix_apply (f : UnboundedMap) (m : ℤ) : f.fix m = if m ≤ 0 then m else max (f m) 0 := rfl

/-- A map below a bounded one is bounded. -/
theorem Bounded.of_le {f g : UnboundedMap} (hg : g.Bounded) (h : ∀ n, f n ≤ g n) : f.Bounded :=
  fun m hm => (h m).trans (hg m hm)

/-- `fix f` is bounded. -/
theorem bounded_fix (f : UnboundedMap) : f.fix.Bounded := fun m hm => by rw [fix_apply, if_pos hm]

/-- `fix` respects the order. -/
theorem fix_mono {f g : UnboundedMap} (h : ∀ n, f n ≤ g n) (n : ℤ) : f.fix n ≤ g.fix n := by
  have := h n
  rw [fix_apply, fix_apply]
  split_ifs <;> omega

/-- A bounded map is below `fix f`. -/
theorem Bounded.le_fix {f : UnboundedMap} (h : f.Bounded) (n : ℤ) : f n ≤ f.fix n := by
  rw [fix_apply]
  split_ifs with hn
  · exact h n hn
  · exact le_max_left _ _

/-- `fix` is idempotent. -/
theorem fix_fix (f : UnboundedMap) (n : ℤ) : f.fix.fix n = f.fix n := by
  rw [fix_apply, fix_apply]
  split_ifs <;> omega

/-- The composite of bounded maps is bounded. -/
theorem Bounded.comp {f g : UnboundedMap} (hf : f.Bounded) (hg : g.Bounded) : (f.comp g).Bounded :=
  fun m hm => (hf _ ((hg m hm).trans hm)).trans (hg m hm)

/-- For bounded `f` the composite of `fix f` and `fix g` is above `fix (f g)`. -/
theorem Bounded.fix_comp {f g : UnboundedMap} (hf : f.Bounded) (n : ℤ) :
    (f.comp g).fix n ≤ f.fix (g.fix n) := by
  have h : (f.comp g) n = f (g n) := rfl
  rw [fix_apply, fix_apply g, h]
  split_ifs with hn
  · rw [fix_apply, if_pos hn]
  · rw [fix_apply]
    rcases le_or_gt (g n) 0 with h₀ | h₀
    · have := hf _ h₀
      split_ifs <;> omega
    · rw [max_eq_left h₀.le, if_neg (by omega)]

/-- The composite of `fix f` and `fix g` is below `fix (f (fix g))`. -/
theorem fix_fix_le (f g : UnboundedMap) (n : ℤ) : f.fix (g.fix n) ≤ (f.comp g.fix).fix n := by
  have h : (f.comp g.fix) n = f (g.fix n) := rfl
  rw [fix_apply (f.comp g.fix), h, fix_apply f, fix_apply g]
  split_ifs <;> grind

/-- If `f (fix g)` is bounded, so is `f`. -/
theorem Bounded.of_comp_fix {f g : UnboundedMap} (h : (f.comp g.fix).Bounded) : f.Bounded :=
  fun m hm => by
    have h' : f (g.fix m) ≤ m := h m hm
    rwa [fix_apply, if_pos hm] at h'

/-- The identity is bounded. -/
theorem bounded_one : one.Bounded := fun _ _ => le_rfl

/-- `fix` keeps the identity. -/
theorem fix_one (n : ℤ) : one.fix n = n := by
  rw [fix_apply]
  change (if n ≤ 0 then n else max n 0) = n
  split_ifs <;> omega

/-- The map that sends `1` to `0` and fixes the other integers. -/
def down : UnboundedMap where
  toFun m := if m = 1 then 0 else m
  monotone m n h := by dsimp only; split_ifs <;> omega
  exists_le m := ⟨min m 0, by split_ifs <;> omega⟩
  exists_ge m := ⟨max m 2, by split_ifs <;> omega⟩

/-- The map that sends `0` to `1` and fixes the other integers. -/
def up : UnboundedMap where
  toFun m := if m = 0 then 1 else m
  monotone m n h := by dsimp only; split_ifs <;> omega
  exists_le m := ⟨min m (-1), by split_ifs <;> omega⟩
  exists_ge m := ⟨max m 0, by split_ifs <;> omega⟩

end UnboundedMap

open UnboundedMap

/-- An object: a map of the integers, and whether the object is nonzero. -/
structure Obj where
  /-- The map. -/
  deg : UnboundedMap
  /-- The object is nonzero. -/
  live : Prop

/-- A morphism: zero, or the one nonzero morphism between nonzero objects in increasing order. -/
structure Mor (X Y : Obj) where
  /-- The morphism is nonzero. -/
  holds : Prop
  /-- The source of a nonzero morphism is nonzero. -/
  source : holds → X.live
  /-- The target of a nonzero morphism is nonzero. -/
  target : holds → Y.live
  /-- The source of a nonzero morphism is below its target. -/
  deg_le : holds → ∀ n, X.deg n ≤ Y.deg n

instance : Category.{0} Obj where
  Hom := Mor
  id X := ⟨X.live, id, id, fun _ _ => le_rfl⟩
  comp f g := ⟨f.holds ∧ g.holds, fun h => f.source h.1, fun h => g.target h.2,
    fun h n => (f.deg_le h.1 n).trans (g.deg_le h.2 n)⟩
  id_comp f := by cases f; simp; tauto
  comp_id f := by cases f; simp; tauto
  assoc f g h := by simp [and_assoc]

/-- Morphisms are equal if both are zero or neither is. -/
theorem hom_ext {X Y : Obj} {f g : X ⟶ Y} (h : f.holds ↔ g.holds) : f = g := by
  cases f; cases g; cases propext h; rfl

/-- A composite is nonzero exactly when both morphisms are. -/
theorem comp_holds {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).holds ↔ f.holds ∧ g.holds := Iff.rfl

/-- The identity is nonzero exactly when the object is. -/
theorem id_holds (X : Obj) : (𝟙 X : X ⟶ X).holds ↔ X.live := Iff.rfl

/-- Two objects with the same map are isomorphic if both are zero or neither is. -/
def isoOfEq {X Y : Obj} (h : X.live ↔ Y.live) (h' : ∀ n, X.deg n = Y.deg n) : X ≅ Y where
  hom := ⟨X.live, id, h.1, fun _ n => (h' n).le⟩
  inv := ⟨X.live, h.1, id, fun _ n => (h' n).ge⟩
  hom_inv_id := hom_ext (by simp [comp_holds, id_holds])
  inv_hom_id := hom_ext (by simp [comp_holds, id_holds, h])

instance : MonoidalCategoryStruct Obj where
  tensorObj X Y := ⟨X.deg.comp Y.deg, X.live ∧ Y.live⟩
  whiskerLeft X _ _ f := ⟨X.live ∧ f.holds, fun h => ⟨h.1, f.source h.2⟩,
    fun h => ⟨h.1, f.target h.2⟩, fun h n => X.deg.monotone (f.deg_le h.2 n)⟩
  whiskerRight f Y := ⟨f.holds ∧ Y.live, fun h => ⟨f.source h.1, h.2⟩,
    fun h => ⟨f.target h.1, h.2⟩, fun h _ => f.deg_le h.1 _⟩
  tensorHom f g := ⟨f.holds ∧ g.holds, fun h => ⟨f.source h.1, g.source h.2⟩,
    fun h => ⟨f.target h.1, g.target h.2⟩, fun h n =>
      (f.deg_le h.1 _).trans (UnboundedMap.monotone _ (g.deg_le h.2 n))⟩
  tensorUnit := ⟨one, True⟩
  associator _ _ _ := isoOfEq and_assoc fun _ => rfl
  leftUnitor _ := isoOfEq (Iff.of_eq (true_and _)) fun _ => rfl
  rightUnitor _ := isoOfEq (Iff.of_eq (and_true _)) fun _ => rfl

/-- A tensor product is nonzero exactly when both factors are. -/
theorem tensor_live (X Y : Obj) : (X ⊗ Y).live ↔ X.live ∧ Y.live := Iff.rfl

/-- The unit object is nonzero. -/
theorem unit_live : (𝟙_ Obj).live ↔ True := Iff.rfl

/-- A whiskered morphism is nonzero exactly when both parts are. -/
theorem whiskerLeft_holds (X : Obj) {Y Y' : Obj} (f : Y ⟶ Y') :
    (X ◁ f).holds ↔ X.live ∧ f.holds := Iff.rfl

/-- A whiskered morphism is nonzero exactly when both parts are. -/
theorem whiskerRight_holds {X X' : Obj} (f : X ⟶ X') (Y : Obj) :
    (f ▷ Y).holds ↔ f.holds ∧ Y.live := Iff.rfl

/-- A tensor product of morphisms is nonzero exactly when both are. -/
theorem tensorHom_holds {X X' Y Y' : Obj} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g).holds ↔ f.holds ∧ g.holds := Iff.rfl

/-- The associator of nonzero objects is nonzero. -/
theorem associator_hom_holds (X Y Z : Obj) :
    (α_ X Y Z).hom.holds ↔ (X.live ∧ Y.live) ∧ Z.live := Iff.rfl

/-- The inverse associator of nonzero objects is nonzero. -/
theorem associator_inv_holds (X Y Z : Obj) :
    (α_ X Y Z).inv.holds ↔ (X.live ∧ Y.live) ∧ Z.live := Iff.rfl

/-- The left unitor of a nonzero object is nonzero. -/
theorem leftUnitor_hom_holds (X : Obj) : (λ_ X).hom.holds ↔ True ∧ X.live := Iff.rfl

/-- The inverse left unitor of a nonzero object is nonzero. -/
theorem leftUnitor_inv_holds (X : Obj) : (λ_ X).inv.holds ↔ True ∧ X.live := Iff.rfl

/-- The right unitor of a nonzero object is nonzero. -/
theorem rightUnitor_hom_holds (X : Obj) : (ρ_ X).hom.holds ↔ X.live ∧ True := Iff.rfl

/-- The inverse right unitor of a nonzero object is nonzero. -/
theorem rightUnitor_inv_holds (X : Obj) : (ρ_ X).inv.holds ↔ X.live ∧ True := Iff.rfl

instance : MonoidalCategory Obj where
  tensorHom_def f g := hom_ext (by
    have := f.source; have := f.target; have := g.source; have := g.target
    simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, tensorHom_holds]; tauto)
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext and_and_and_comm
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := hom_ext (by
    have := f₁.source; have := f₁.target; have := f₂.source; have := f₂.target
    have := f₃.source; have := f₃.target
    simp only [comp_holds, tensorHom_holds, associator_hom_holds]; tauto)
  leftUnitor_naturality f := hom_ext (by
    have := f.source; have := f.target
    simp only [comp_holds, whiskerLeft_holds, leftUnitor_hom_holds, unit_live]; tauto)
  rightUnitor_naturality f := hom_ext (by
    have := f.source; have := f.target
    simp only [comp_holds, whiskerRight_holds, rightUnitor_hom_holds, unit_live]; tauto)
  pentagon W X Y Z := hom_ext (by
    simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_hom_holds,
      tensor_live]; tauto)
  triangle X Y := hom_ext (by
    simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_hom_holds,
      leftUnitor_hom_holds, rightUnitor_hom_holds, unit_live]; tauto)

/-- The duals are the adjoints. -/
noncomputable instance : RigidCategory Obj where
  rightDual X :=
    { rightDual := ⟨X.deg.lower, X.live⟩
      exact :=
        { coevaluation' := ⟨X.live, fun _ => trivial, fun h => ⟨h, h⟩, fun _ n =>
            (X.deg.lower_le _ _).1 le_rfl⟩
          evaluation' := ⟨X.live, fun h => ⟨h, h⟩, fun _ => trivial, fun _ n =>
            (X.deg.lower_le _ _).2 le_rfl⟩
          coevaluation_evaluation' := hom_ext (by
            simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_inv_holds,
              leftUnitor_inv_holds, rightUnitor_hom_holds]; tauto)
          evaluation_coevaluation' := hom_ext (by
            simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_hom_holds,
              rightUnitor_inv_holds, leftUnitor_hom_holds]; tauto) } }
  leftDual X :=
    { leftDual := ⟨X.deg.upper, X.live⟩
      exact :=
        { coevaluation' := ⟨X.live, fun _ => trivial, fun h => ⟨h, h⟩, fun _ n =>
            (X.deg.le_upper _ _).2 le_rfl⟩
          evaluation' := ⟨X.live, fun h => ⟨h, h⟩, fun _ => trivial, fun _ n =>
            (X.deg.le_upper _ _).1 le_rfl⟩
          coevaluation_evaluation' := hom_ext (by
            simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_inv_holds,
              leftUnitor_inv_holds, rightUnitor_hom_holds]; tauto)
          evaluation_coevaluation' := hom_ext (by
            simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_hom_holds,
              rightUnitor_inv_holds, leftUnitor_hom_holds]; tauto) } }

/-- The monad that replaces a map by the least one above it that fixes the integers `m ≤ 0`, and
by zero where there is none. -/
def fixing : Monad Obj where
  obj X := ⟨X.deg.fix, X.live ∧ X.deg.Bounded⟩
  map {X Y} f := ⟨f.holds ∧ Y.deg.Bounded, fun h => ⟨f.source h.1, h.2.of_le (f.deg_le h.1)⟩,
    fun h => ⟨f.target h.1, h.2⟩, fun h => fix_mono (f.deg_le h.1)⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := hom_ext (by
    have : g.holds → Z.deg.Bounded → Y.deg.Bounded := fun h h' => h'.of_le (g.deg_le h)
    simp only [comp_holds]; tauto)
  η :=
    { app := fun X => ⟨X.live ∧ X.deg.Bounded, fun h => h.1, id, fun h => h.2.le_fix⟩
      naturality := fun X Y f => hom_ext (by
        have : f.holds → Y.deg.Bounded → X.deg.Bounded := fun h h' => h'.of_le (f.deg_le h)
        have := f.source; have := f.target
        simp only [comp_holds, Functor.id_map]; tauto) }
  μ :=
    { app := fun X => ⟨X.live ∧ X.deg.Bounded, fun h => ⟨h, bounded_fix _⟩, id,
        fun _ n => (fix_fix _ n).le⟩
      naturality := fun X Y f => hom_ext (by
        have : f.holds → Y.deg.Bounded → X.deg.Bounded := fun h h' => h'.of_le (f.deg_le h)
        have := f.source; have := f.target; have := bounded_fix Y.deg
        simp only [comp_holds, Functor.comp_map]; tauto) }
  assoc X := hom_ext (by simp only [comp_holds])
  left_unit X := hom_ext (by
    have := bounded_fix X.deg
    simp only [comp_holds, id_holds, Functor.id_obj]; tauto)
  right_unit X := hom_ext (by
    have := bounded_fix X.deg
    simp only [comp_holds, id_holds, Functor.id_obj]; tauto)

/-- The monad keeps the nonzero objects with bounded maps. -/
theorem fixing_live (X : Obj) : (fixing.obj X).live ↔ X.live ∧ X.deg.Bounded := Iff.rfl

/-- The map of `fixing X`. -/
theorem fixing_deg (X : Obj) : (fixing.obj X).deg = X.deg.fix := rfl

/-- The monad keeps the nonzero morphisms into objects with bounded maps. -/
theorem fixing_map_holds {X Y : Obj} (f : X ⟶ Y) :
    (fixing.map f).holds ↔ f.holds ∧ Y.deg.Bounded := Iff.rfl

/-- The comultiplication and the counit are nonzero where they can be. -/
instance fixingOplax : fixing.toFunctor.OplaxMonoidal where
  η := ⟨True, fun _ => ⟨trivial, bounded_one⟩, id, fun _ n => (fix_one n).le⟩
  δ X Y := ⟨(X.live ∧ X.deg.Bounded) ∧ Y.live ∧ Y.deg.Bounded,
    fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.comp h.2.2⟩, id, fun h => h.1.2.fix_comp⟩
  δ_natural_left {X Y} f Z := hom_ext (by
    have : f.holds → Y.deg.Bounded → X.deg.Bounded := fun h h' => h'.of_le (f.deg_le h)
    have := f.source; have := f.target
    have : Y.deg.Bounded → Z.deg.Bounded → (Y ⊗ Z).deg.Bounded := Bounded.comp
    simp only [comp_holds, whiskerRight_holds, fixing_map_holds, fixing_live]; tauto)
  δ_natural_right {X Y} Z f := hom_ext (by
    have : f.holds → Y.deg.Bounded → X.deg.Bounded := fun h h' => h'.of_le (f.deg_le h)
    have := f.source; have := f.target
    have : Z.deg.Bounded → Y.deg.Bounded → (Z ⊗ Y).deg.Bounded := Bounded.comp
    simp only [comp_holds, whiskerLeft_holds, fixing_map_holds, fixing_live]; tauto)
  oplax_associativity X Y Z := hom_ext (by
    have : X.deg.Bounded → Y.deg.Bounded → (X ⊗ Y).deg.Bounded := Bounded.comp
    have : Y.deg.Bounded → Z.deg.Bounded → (Y ⊗ Z).deg.Bounded := Bounded.comp
    have : X.deg.Bounded → (Y ⊗ Z).deg.Bounded → (X ⊗ Y ⊗ Z).deg.Bounded := Bounded.comp
    simp only [comp_holds, whiskerLeft_holds, whiskerRight_holds, associator_hom_holds,
      fixing_map_holds, fixing_live, tensor_live]; tauto)
  oplax_left_unitality X := hom_ext (by
    have : (𝟙_ Obj).deg.Bounded := bounded_one
    have : (𝟙_ Obj).deg.Bounded → X.deg.Bounded → (𝟙_ Obj ⊗ X).deg.Bounded := Bounded.comp
    simp only [comp_holds, whiskerRight_holds, leftUnitor_inv_holds, fixing_map_holds,
      fixing_live, unit_live]; tauto)
  oplax_right_unitality X := hom_ext (by
    have : (𝟙_ Obj).deg.Bounded := bounded_one
    have : X.deg.Bounded → (𝟙_ Obj).deg.Bounded → (X ⊗ 𝟙_ Obj).deg.Bounded := Bounded.comp
    simp only [comp_holds, whiskerLeft_holds, rightUnitor_inv_holds, fixing_map_holds,
      fixing_live, unit_live]; tauto)

open Functor.OplaxMonoidal (δ)

/-- The comultiplication is nonzero on nonzero objects with bounded maps. -/
theorem fixing_δ_holds (X Y : Obj) : (δ fixing.toFunctor X Y).holds ↔
    (X.live ∧ X.deg.Bounded) ∧ Y.live ∧ Y.deg.Bounded := Iff.rfl

/-- The unit is nonzero on nonzero objects with bounded maps. -/
theorem fixing_unit_holds (X : Obj) : (fixing.η.app X).holds ↔ X.live ∧ X.deg.Bounded := Iff.rfl

/-- The multiplication is nonzero on nonzero objects with bounded maps. -/
theorem fixing_mul_holds (X : Obj) : (fixing.μ.app X).holds ↔ X.live ∧ X.deg.Bounded := Iff.rfl

/-- The monad is a bimonad. -/
instance fixing_isBimonad : fixing.IsBimonad where
  unit_δ X Y := hom_ext (by
    have : X.deg.Bounded → Y.deg.Bounded → (X ⊗ Y).deg.Bounded := Bounded.comp
    simp only [comp_holds, tensorHom_holds, fixing_δ_holds, fixing_unit_holds, tensor_live]
    tauto)
  unit_counit := hom_ext ⟨fun _ => trivial, fun _ => ⟨⟨trivial, bounded_one⟩, trivial⟩⟩
  mul_δ X Y := hom_ext (by
    have : X.deg.Bounded → Y.deg.Bounded → (X ⊗ Y).deg.Bounded := Bounded.comp
    have := bounded_fix X.deg; have := bounded_fix Y.deg
    have : (fixing.obj X ⊗ fixing.obj Y).deg.Bounded := (bounded_fix _).comp (bounded_fix _)
    simp only [comp_holds, tensorHom_holds, fixing_δ_holds, fixing_mul_holds, fixing_map_holds,
      tensor_live, fixing_live, fixing_deg]
    tauto)
  mul_counit := hom_ext ⟨fun _ => ⟨⟨trivial, bounded_one⟩, trivial⟩,
    fun _ => ⟨⟨trivial, bounded_one⟩, trivial⟩⟩

/-- The left fusion operators are invertible. -/
theorem isIso_leftFusion (X Y : Obj) : IsIso (fixing.leftFusion X Y) := by
  let g : fixing.obj X ⊗ fixing.obj Y ⟶ fixing.obj (X ⊗ fixing.obj Y) :=
    ⟨(X.live ∧ X.deg.Bounded) ∧ Y.live ∧ Y.deg.Bounded, id,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.comp (bounded_fix _)⟩, fun _ => fix_fix_le _ _⟩
  have : (X ⊗ fixing.obj Y).deg.Bounded → X.deg.Bounded := Bounded.of_comp_fix
  have : X.deg.Bounded → (fixing.obj Y).deg.Bounded → (X ⊗ fixing.obj Y).deg.Bounded :=
    Bounded.comp
  have : (fixing.obj Y).deg.Bounded := bounded_fix _
  have hg : g.holds ↔ (X.live ∧ X.deg.Bounded) ∧ Y.live ∧ Y.deg.Bounded := Iff.rfl
  refine ⟨g, hom_ext ?_, hom_ext ?_⟩ <;>
  · simp only [Monad.leftFusion, comp_holds, id_holds, whiskerLeft_holds, fixing_δ_holds,
      fixing_mul_holds, fixing_live, tensor_live, hg]
    tauto

/-- A right fusion operator that is not invertible: its source is nonzero and its target is
zero. -/
theorem not_isIso_rightFusion : ¬ IsIso (fixing.rightFusion ⟨down, True⟩ ⟨up, True⟩) := fun h => by
  obtain ⟨g, hg, -⟩ := h.out
  have hdown : down.Bounded := fun m hm => by
    change (if m = 1 then 0 else m) ≤ m
    split_ifs <;> omega
  have hcomp : (down.fix.comp up).Bounded := fun m hm => by
    change (if (if m = 0 then 1 else m) ≤ 0 then (if m = 0 then 1 else m) else
      max (if (if m = 0 then 1 else m) = 1 then 0 else (if m = 0 then 1 else m)) 0) ≤ m
    split_ifs <;> omega
  have h₁ := (congrArg Mor.holds hg).mpr ⟨⟨⟨trivial, hdown⟩, trivial⟩, hcomp⟩
  have h₂ : up 0 ≤ 0 := (Mor.target _ h₁.1).2.2 0 le_rfl
  exact absurd h₂ (by decide)

/-- The bimonad has a left antipode. -/
theorem nonempty_leftAntipode : Nonempty fixing.LeftAntipode :=
  fixing.nonempty_leftAntipode isIso_leftFusion

/-- The bimonad has no right antipode. -/
theorem isEmpty_rightAntipode : IsEmpty fixing.RightAntipode :=
  ⟨fun s => not_isIso_rightFusion (s.isIso_rightFusion _ _)⟩

section Opposite

open MonoidalOpposite

/-- The duals of the monoidal opposite are those of the category on the other side. -/
noncomputable instance : RigidCategory Objᴹᵒᵖ where
  toRightRigidCategory := MonoidalOpposite.rightRigidCategory Obj
  toLeftRigidCategory := TensorCat.leftRigidCategoryMop Obj

/-- The opposite of the bimonad is a bimonad. -/
instance fixing_mop_isBimonad : fixing.mop.IsBimonad where
  unit_δ X Y := Quiver.Hom.unmop_inj (fixing_isBimonad.unit_δ Y.unmop X.unmop)
  unit_counit := Quiver.Hom.unmop_inj fixing_isBimonad.unit_counit
  mul_δ X Y := Quiver.Hom.unmop_inj (fixing_isBimonad.mul_δ Y.unmop X.unmop)
  mul_counit := Quiver.Hom.unmop_inj fixing_isBimonad.mul_counit

/-- The opposite bimonad has a right antipode. -/
theorem nonempty_rightAntipode_mop : Nonempty fixing.mop.RightAntipode :=
  fixing.mop.nonempty_rightAntipode fun X Y =>
    have := isIso_leftFusion Y.unmop X.unmop
    inferInstanceAs (IsIso ((mopFunctor Obj).map (fixing.leftFusion Y.unmop X.unmop)))

/-- The opposite bimonad has no left antipode. -/
theorem isEmpty_leftAntipode_mop : IsEmpty fixing.mop.LeftAntipode :=
  ⟨fun s => not_isIso_rightFusion <|
    have := s.isIso_leftFusion (mop ⟨up, True⟩) (mop ⟨down, True⟩)
    inferInstanceAs (IsIso ((unmopFunctor Obj).map
      (fixing.mop.leftFusion (mop ⟨up, True⟩) (mop ⟨down, True⟩))))⟩

end Opposite

end FurtherNotions.OneAntipode
