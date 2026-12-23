import Canon.Lemmas.InfinityCat.NullSplittingExtension
import Canon.Lemmas.InfinityCat.SectionKan.Steps
import Mathlib.CategoryTheory.Join.Basic

/-!
# The cospan in the low part of a pointed stage

The part of the pointed stage over an object `o` and a zero object `z` has three objects: `o` at
time `0`, and `o` and `z` at time `1`.  When the arrows of `W` among `o` and `z` are those of a
pointed set with one point, null arrows split through `z`, and the chains of free type whose zero
objects come first are the chains of the cospan of `o` at time `0` and `z` over `o` at time `1`
(compare Lurie, *Higher algebra*, Section 3.1.3).

## Main definitions and results

* `InfinityCat.SectionKan.IsPointedPair`: the hypotheses on `o` and `z`.
* `InfinityCat.SectionKan.LowEnd`, `InfinityCat.SectionKan.cospan`: the cospan.
* `InfinityCat.SectionKan.IsPointedPair.splits`: null arrows split.
* `InfinityCat.SectionKan.IsPointedPair.range_cospan`: the chains of the cospan.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] (W : MorphismProperty B) [W.IsMultiplicative]

/-- The arrows in `W` among an object `o` and a zero object `z` are those of one point and the
empty set: only the identity and null ones from `o` to itself, one from `z` to anything. -/
structure IsPointedPair (o z : B) : Prop where
  ne : z ≠ o
  eq_id : ∀ f : z ⟶ z, W f → f = 𝟙 z
  existsUnique : ∃! f : z ⟶ o, W f
  cancel : ∀ (g g' : o ⟶ z) (h : z ⟶ o), W g → W g' → W h → g ≫ h = g' ≫ h → g = g'
  comp_ne_id : ∀ (g : o ⟶ z) (h : z ⟶ o), W g → W h → g ≫ h ≠ 𝟙 o
  id_or_null : ∀ f : o ⟶ o, W f → f = 𝟙 o ∨ ∃ g h, W g ∧ W h ∧ (g : o ⟶ z) ≫ h = f

/-- The part of the pointed stage over `o` and `z`. -/
abbrev Low (o z : B) : Type u := (isLow W o z).FullSubcategory

/-- The object of the base under an object of the low part. -/
abbrev lowProj (o z : B) : Low W o z ⥤ B := (isLow W o z).ι ⋙ Stage.proj _ _ ⋙ subIncl W

/-- The zero objects of the low part. -/
abbrev IsLowZero {o z : B} (a : Low W o z) : Prop := (lowProj W o z).obj a = z

/-- An object of the subcategory. -/
abbrev toSub (b : B) : Sub W := ⟨⟨b, 0, fun _ ↦ trivial⟩, rfl⟩

/-- The inclusion of the object at time `0` into the low part. -/
abbrev lowBottom (o z : B) :
    Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W)) ⥤ Low W o z :=
  ObjectProperty.lift _ (Stage.bottom _ _) fun a ↦ Or.inl (a.obj.mem a.property)

/-- An object of the subcategory is determined by the object under it. -/
theorem sub_ext {b b' : Sub W} (h : (subIncl W).obj b = (subIncl W).obj b') : b = b' :=
  ObjectProperty.FullSubcategory.ext (Stage.ext h (b.property.trans b'.property.symm))

variable {W} {o z : B}

/-- An arrow of the low part is determined by the arrow under it. -/
theorem lowHom_ext {a b : Low W o z} {f g : a ⟶ b}
    (h : (lowProj W o z).map f = (lowProj W o z).map g) : f = g :=
  ObjectProperty.hom_ext _ (Stage.hom_ext (ObjectProperty.hom_ext _ (Stage.hom_ext h)))

/-- An arrow of the low part lies in `W`. -/
theorem lowHom_mem {a b : Low W o z} (f : a ⟶ b) : W ((lowProj W o z).map f) :=
  f.hom.1.hom.2.2 b.obj.obj.property

/-- Arrows of equalities lie in `W`. -/
theorem mem_eqToHom {a b : B} (h : a = b) : W (eqToHom h) := by
  subst h
  exact W.id_mem a

omit [W.IsMultiplicative] in
/-- A composite of conjugates by equalities. -/
theorem conj_comp {a b c a' b' c' : B} (p : a' = a) (q : b = b') (r : c = c') (x : a ⟶ b)
    (y : b ⟶ c) :
    (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom q.symm ≫ y ≫ eqToHom r =
      eqToHom p ≫ (x ≫ y) ≫ eqToHom r := by
  subst p q r
  simp

/-- An arrow of the low part to an object at time `1`. -/
def lowHomMk {a b : Low W o z} (hb : b.obj.time = 1)
    (f : (lowProj W o z).obj a ⟶ (lowProj W o z).obj b) (hf : W f) : a ⟶ b :=
  ObjectProperty.homMk (⟨ObjectProperty.homMk ⟨f, (a.obj.obj.property.trans_le (Fin.zero_le _)),
    fun _ ↦ hf⟩, hb ▸ Fin.le_last a.obj.time, fun h ↦ absurd (hb.symm.trans h) (by decide)⟩)

/-- The ends of the cospan: the point and the unit. -/
inductive LowEnd : Type u
  /-- The object at time `0`. -/
  | atZero
  /-- The zero object. -/
  | unit

instance : Category.{0} LowEnd.{u} where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

/-- The index category of the cospan is thin. -/
instance subsingleton_cospanHom (k k' : Join LowEnd.{u} (Fin 1)) : Subsingleton (k ⟶ k') := by
  refine ⟨fun f g ↦ ?_⟩
  rcases k with a | a <;> rcases k' with b | b
  · exact ULift.down_injective (PLift.down_injective (Subsingleton.elim _ _))
  · exact Subsingleton.elim (α := PUnit) _ _
  · exact (Join.false_of_right_to_left f).elim
  · exact ULift.down_injective (Subsingleton.elim _ _)

variable (W o z) in
/-- The objects of the cospan. -/
def cospanObj (k : Join LowEnd.{u} (Fin 1)) : Low W o z :=
  match k with
  | .left .atZero => ⟨⟨toSub W o, 0, fun _ ↦ rfl⟩, Or.inl rfl⟩
  | .left .unit => ⟨(Stage.top _ _).obj (toSub W z), Or.inr rfl⟩
  | .right _ => ⟨(Stage.top _ _).obj (toSub W o), Or.inl rfl⟩

namespace IsPointedPair

variable (hP : IsPointedPair W o z)
include hP

/-- The edge of the cospan out of an end. -/
noncomputable def edge (a : LowEnd.{u}) (i : Fin 1) :
    cospanObj W o z (.left a) ⟶ cospanObj W o z (.right i) :=
  match a with
  | .atZero => lowHomMk rfl (𝟙 o) (W.id_mem o)
  | .unit => lowHomMk rfl hP.existsUnique.choose hP.existsUnique.choose_spec.1

/-- The cospan. -/
noncomputable def cospan : Join LowEnd.{u} (Fin 1) ⥤ Low W o z where
  obj := cospanObj W o z
  map {k k'} f :=
    match k, k', f with
    | .left _, .left _, f => eqToHom (congrArg (fun a ↦ cospanObj W o z (.left a)) f.down.down)
    | .left a, .right i, _ => hP.edge a i
    | .right _, .left _, f => (Join.false_of_right_to_left f).elim
    | .right _, .right _, _ => 𝟙 _
  map_id k := by rcases k with a | a <;> rfl
  map_comp {k k' k''} f g := by
    rcases k with a | a <;> rcases k' with b | b <;> rcases k'' with c | c
    all_goals first
      | exact (Join.false_of_right_to_left f).elim
      | exact (Join.false_of_right_to_left g).elim
      | skip
    · obtain rfl : a = b := f.down.down
      obtain rfl : a = c := g.down.down
      exact (Category.id_comp _).symm
    · obtain rfl : a = b := f.down.down
      exact (Category.id_comp _).symm
    · obtain rfl : b = c := Subsingleton.elim (α := Fin 1) _ _
      exact (Category.comp_id _).symm
    · exact (Category.id_comp _).symm

/-- Every object of the low part is on the cospan. -/
theorem exists_obj_eq (a : Low W o z) : ∃ k, hP.cospan.obj k = a := by
  obtain ⟨⟨b, t, hm⟩, hb⟩ := a
  have hb' : (subIncl W).obj b = o ∨ (subIncl W).obj b = z := hb
  match t, hm with
  | 0, hm =>
    exact ⟨.left .atZero, ObjectProperty.FullSubcategory.ext
      (Stage.ext (sub_ext W (hm rfl).symm) rfl)⟩
  | 1, hm =>
    rcases hb' with hb | hb
    · exact ⟨.right 0, ObjectProperty.FullSubcategory.ext (Stage.ext (sub_ext W hb.symm) rfl)⟩
    · exact ⟨.left .unit, ObjectProperty.FullSubcategory.ext (Stage.ext (sub_ext W hb.symm) rfl)⟩

/-- The zero object of the cospan is its unit. -/
theorem isLowZero_iff (k : Join LowEnd.{u} (Fin 1)) :
    IsLowZero W (hP.cospan.obj k) ↔ k = .left .unit := by
  rcases k with (_ | _) | i
  · exact iff_of_false hP.ne.symm nofun
  · exact iff_of_true rfl rfl
  · exact iff_of_false hP.ne.symm nofun

/-- A zero object is the unit of the cospan. -/
theorem eq_unit {a : Low W o z} (ha : IsLowZero W a) : a = hP.cospan.obj (.left .unit) := by
  obtain ⟨k, rfl⟩ := hP.exists_obj_eq a
  rw [(hP.isLowZero_iff k).1 ha]

omit hP in
/-- An object which is not zero lies over `o`. -/
theorem obj_eq {a : Low W o z} (ha : ¬ IsLowZero W a) : (lowProj W o z).obj a = o :=
  a.property.resolve_right ha

omit [W.IsMultiplicative] in
/-- Arrows between objects equal to `z` are equalities. -/
theorem eq_eqToHom {a b : B} (ha : a = z) (hb : b = z) (f : a ⟶ b) (hf : W f) :
    f = eqToHom (ha.trans hb.symm) := by
  subst ha hb
  exact hP.eq_id f hf

/-- An arrow between objects which are not zero is null or lies over an identity. -/
theorem map_eq_of_not_isNull {a b : Low W o z} (f : a ⟶ b) (ha : ¬ IsLowZero W a)
    (hb : ¬ IsLowZero W b) (hf : ¬ NullSplit.IsNull (IsLowZero W) (Arrow.mk f)) :
    (lowProj W o z).map f = eqToHom ((obj_eq ha).trans (obj_eq hb).symm) := by
  have ea := obj_eq ha
  have eb := obj_eq hb
  rcases hP.id_or_null (eqToHom ea.symm ≫ (lowProj W o z).map f ≫ eqToHom eb)
    (W.comp_mem _ _ (mem_eqToHom _) (W.comp_mem _ _ (lowHom_mem f) (mem_eqToHom _))) with
    e | ⟨g, h, hg, hh, e⟩
  · rw [← cancel_epi (eqToHom ea.symm), ← cancel_mono (eqToHom eb), Category.assoc, e]
    exact (by simp : ∀ {a b : B} (p : o = a) (q : a = b) (r : b = o),
      (𝟙 o : o ⟶ o) = (eqToHom p ≫ eqToHom q) ≫ eqToHom r) _ _ _
  · have ht : b.obj.time = 1 := by
      rcases Fin.exists_fin_two.1 ⟨b.obj.time, rfl⟩ with h0 | h1
      · obtain ⟨e', h2⟩ := f.hom.2.2 h0
        refine absurd ?_ (hP.comp_ne_id g h hg hh)
        rw [e, show (lowProj W o z).map f = eqToHom (congrArg (subIncl W).obj e') by
          rw [← eqToHom_map (subIncl W) e', ← h2]; rfl]
        exact (by simp : ∀ {a b : B} (p : o = a) (q : a = b) (r : b = o),
          eqToHom p ≫ eqToHom q ≫ eqToHom r = (𝟙 o : o ⟶ o)) _ _ _
      · exact h1
    refine absurd ⟨hP.cospan.obj (.left .unit), lowHomMk rfl (eqToHom ea ≫ g)
      (W.comp_mem _ _ (mem_eqToHom _) hg), lowHomMk ht (h ≫ eqToHom eb.symm)
      (W.comp_mem _ _ hh (mem_eqToHom _)), rfl, lowHom_ext ?_⟩ hf
    change (eqToHom ea ≫ g) ≫ h ≫ eqToHom eb.symm = (lowProj W o z).map f
    rw [Category.assoc, reassoc_of% e]
    simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Category.comp_id _

/-- An arrow over an identity between objects which are not zero is not null. -/
theorem not_isNull_of_map_eq {a b : Low W o z} (f : a ⟶ b) (ha : ¬ IsLowZero W a)
    (hb : ¬ IsLowZero W b)
    (hf : (lowProj W o z).map f = eqToHom ((obj_eq ha).trans (obj_eq hb).symm)) :
    ¬ NullSplit.IsNull (IsLowZero W) (Arrow.mk f) := by
  rintro ⟨c, g, h, hc, e⟩
  refine hP.comp_ne_id (eqToHom (obj_eq ha).symm ≫ (lowProj W o z).map g ≫ eqToHom hc)
    (eqToHom hc.symm ≫ (lowProj W o z).map h ≫ eqToHom (obj_eq hb))
    (W.comp_mem _ _ (mem_eqToHom _) (W.comp_mem _ _ (lowHom_mem g) (mem_eqToHom _)))
    (W.comp_mem _ _ (mem_eqToHom _) (W.comp_mem _ _ (lowHom_mem h) (mem_eqToHom _))) ?_
  have := congrArg (lowProj W o z).map e
  simp only [Functor.map_comp, Arrow.mk_hom, hf] at this
  refine (conj_comp _ _ _ _ _).trans
    ((congrArg (fun x ↦ eqToHom (obj_eq ha).symm ≫ x ≫ eqToHom (obj_eq hb)) this).trans ?_)
  exact (by simp : ∀ {a b : B} (p : o = a) (q : a = b) (r : b = o),
    eqToHom p ≫ eqToHom q ≫ eqToHom r = (𝟙 o : o ⟶ o)) _ _ _

/-- Null arrows of the low part split. -/
theorem splits : NullSplit.Splits (IsLowZero W (o := o) (z := z)) where
  eq_id {a b} f ha hb := by
    obtain rfl : a = b := (hP.eq_unit ha).trans (hP.eq_unit hb).symm
    exact congrArg Arrow.mk (lowHom_ext ((hP.eq_eqToHom ha hb _ (lowHom_mem f)).trans
      ((eqToHom_refl _ _).trans (CategoryTheory.Functor.map_id _ _).symm)))
  eq_of_comp_eq {a b c c'} g h g' h' ha hb hc hc' e := by
    obtain rfl : c = c' := (hP.eq_unit hc).trans (hP.eq_unit hc').symm
    have eb := obj_eq hb
    have ea := obj_eq ha
    obtain rfl : h = h' := lowHom_ext ((cancel_epi (eqToHom hc.symm)).1
      ((cancel_mono (eqToHom eb)).1 (hP.existsUnique.unique
        (W.comp_mem _ _ (W.comp_mem _ _ (mem_eqToHom hc.symm) (lowHom_mem h)) (mem_eqToHom eb))
        (W.comp_mem _ _ (W.comp_mem _ _ (mem_eqToHom hc.symm) (lowHom_mem h'))
          (mem_eqToHom eb)))))
    refine ⟨congrArg Arrow.mk (lowHom_ext ((cancel_epi (eqToHom ea.symm)).1
      ((cancel_mono (eqToHom hc)).1 (hP.cancel _ _
        (eqToHom hc.symm ≫ (lowProj W o z).map h ≫ eqToHom eb)
        (W.comp_mem _ _ (W.comp_mem _ _ (mem_eqToHom _) (lowHom_mem g)) (mem_eqToHom _))
        (W.comp_mem _ _ (W.comp_mem _ _ (mem_eqToHom _) (lowHom_mem g')) (mem_eqToHom _))
        (W.comp_mem _ _ (mem_eqToHom _) (W.comp_mem _ _ (lowHom_mem h) (mem_eqToHom _))) ?_)))),
      rfl⟩
    have := congrArg (lowProj W o z).map e
    simp only [Functor.map_comp] at this
    rw [Category.assoc (eqToHom ea.symm) ((lowProj W o z).map g),
      Category.assoc (eqToHom ea.symm) ((lowProj W o z).map g')]
    exact (conj_comp _ _ _ _ _).trans ((congrArg
      (fun x ↦ eqToHom ea.symm ≫ x ≫ eqToHom eb) this).trans (conj_comp _ _ _ _ _).symm)
  not_isNull_id {a} ha := hP.not_isNull_of_map_eq _ ha ha
    ((CategoryTheory.Functor.map_id _ _).trans (eqToHom_refl _ _).symm)
  not_isNull_comp {a b c} f g ha hb hc hf hg := hP.not_isNull_of_map_eq _ ha hc (by
    rw [Functor.map_comp, hP.map_eq_of_not_isNull f ha hb hf,
      hP.map_eq_of_not_isNull g hb hc hg]
    exact eqToHom_trans _ _)

/-- An arrow of the cospan between objects which are not zero lies over the identity. -/
theorem lowProj_map_cospan {k k' : Join LowEnd.{u} (Fin 1)} (g : k ⟶ k')
    (hk : ¬ IsLowZero W (hP.cospan.obj k)) (hk' : ¬ IsLowZero W (hP.cospan.obj k')) :
    (lowProj W o z).map (hP.cospan.map g) = eqToHom ((obj_eq hk).trans (obj_eq hk').symm) := by
  rcases k with (_ | _) | i <;> rcases k' with (_ | _) | i'
  all_goals first
    | exact absurd rfl hk
    | exact absurd rfl hk'
    | exact (Join.false_of_right_to_left g).elim
    | rfl

/-- The arrows of the cospan are those allowed in leading chains. -/
theorem exists_map_eq {k k' : Join LowEnd.{u} (Fin 1)}
    (f : hP.cospan.obj k ⟶ hP.cospan.obj k')
    (hz : IsLowZero W (hP.cospan.obj k') → IsLowZero W (hP.cospan.obj k))
    (hn : ¬ IsLowZero W (hP.cospan.obj k) → ¬ IsLowZero W (hP.cospan.obj k') →
      ¬ NullSplit.IsNull (IsLowZero W) (Arrow.mk f)) :
    ∃ g, hP.cospan.map g = f := by
  by_cases hk : IsLowZero W (hP.cospan.obj k)
  · obtain rfl := (hP.isLowZero_iff k).1 hk
    by_cases hk' : IsLowZero W (hP.cospan.obj k')
    · obtain rfl := (hP.isLowZero_iff k').1 hk'
      exact ⟨𝟙 _, lowHom_ext (hP.eq_id _ (lowHom_mem f)).symm⟩
    · rcases k' with (_ | _) | i
      · exact absurd (show (1 : Fin 2) ≤ 0 from f.hom.2.1) (by decide)
      · exact absurd rfl hk'
      · exact ⟨Join.edge _ i, lowHom_ext (hP.existsUnique.unique
          (lowHom_mem (hP.cospan.map _)) (lowHom_mem f))⟩
  · have hk' : ¬ IsLowZero W (hP.cospan.obj k') := fun h ↦ hk (hz h)
    obtain ⟨g⟩ : Nonempty (k ⟶ k') := by
      rcases k with (_ | _) | i <;> rcases k' with (_ | _) | i'
      all_goals first
        | exact absurd rfl hk
        | exact absurd rfl hk'
        | exact absurd (show (1 : Fin 2) ≤ 0 from f.hom.2.1) (by decide)
        | exact ⟨Join.edge _ _⟩
        | exact ⟨𝟙 _⟩
        | exact ⟨eqToHom (congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _))⟩
    exact ⟨g, lowHom_ext ((hP.lowProj_map_cospan g hk hk').trans
      (hP.map_eq_of_not_isNull f hk hk' (hn hk hk')).symm)⟩

/-- Different objects of the cospan stay different in the low part. -/
theorem cospan_obj_injective : Function.Injective hP.cospan.obj := by
  intro k k' e
  have ht := congrArg (fun a : Low W o z ↦ a.obj.time) e
  have hb := congrArg (fun a : Low W o z ↦ (lowProj W o z).obj a) e
  rcases k with (_ | _) | i <;> rcases k' with (_ | _) | i'
  all_goals first
    | rfl
    | exact congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
    | exact absurd (show (0 : Fin 2) = 1 from ht) (by decide)
    | exact absurd (show (1 : Fin 2) = 0 from ht) (by decide)
    | exact absurd hb hP.ne
    | exact absurd hb hP.ne.symm

/-- **The leading chains are those of the cospan.** -/
theorem range_cospan :
    Subcomplex.range (nerveMap hP.cospan) = NullSplit.leading (IsLowZero W) := by
  refine le_antisymm ?_ ?_
  · rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩
    let y' : ComposableArrows (Join LowEnd.{u} (Fin 1)) m := y
    refine ⟨fun a b h ha hb ↦ hP.not_isNull_of_map_eq _ ha hb
      (hP.lowProj_map_cospan (y'.map (homOfLE h)) ha hb), fun i i' h hi' ↦ ?_⟩
    have hu := (hP.isLowZero_iff (y'.obj i')).1 hi'
    refine (hP.isLowZero_iff (y'.obj i)).2 ?_
    have g : y'.obj i ⟶ y'.obj i' := y'.map (homOfLE h)
    rcases hi : y'.obj i with a | a
    · rw [hi, hu] at g
      exact congrArg Join.left g.down.down
    · rw [hi, hu] at g
      exact (Join.false_of_right_to_left g).elim
  · rintro ⟨⟨m⟩⟩ x ⟨hfree, hlead⟩
    let x' : ComposableArrows (Low W o z) m := x
    choose k hk using fun i ↦ hP.exists_obj_eq (x'.obj i)
    have hg : ∀ (i i' : Fin (m + 1)) (h : i ⟶ i'),
        ∃ g, hP.cospan.map g = eqToHom (hk i) ≫ x'.map h ≫ eqToHom (hk i').symm := by
      intro i i' h
      refine hP.exists_map_eq _ (fun h' ↦ ?_) fun hi hi' hnull ↦ ?_
      · rw [hk] at h' ⊢
        exact hlead i i' (leOfHom h) h'
      · obtain ⟨c, g₁, g₂, hc, e⟩ := hnull
        refine hfree i i' (leOfHom h) (hk i ▸ hi) (hk i' ▸ hi')
          ⟨c, eqToHom (hk i).symm ≫ g₁, g₂ ≫ eqToHom (hk i'), hc, ?_⟩
        change (eqToHom (hk i).symm ≫ g₁) ≫ g₂ ≫ eqToHom (hk i') = x'.map h
        rw [Category.assoc, reassoc_of% e]
        simp
    choose g hg using hg
    refine ⟨({ obj := k, map := fun {a b} h ↦ g a b h
               map_id := fun _ ↦ Subsingleton.elim _ _
               map_comp := fun _ _ ↦ Subsingleton.elim _ _ } : ComposableArrows _ m), ?_⟩
    refine CategoryTheory.Functor.ext hk fun i i' h ↦ ?_
    exact hg i i' h

end IsPointedPair

end InfinityCat.SectionKan
