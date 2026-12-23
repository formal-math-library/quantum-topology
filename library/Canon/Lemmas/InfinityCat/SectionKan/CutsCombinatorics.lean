import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.SectionKan.ActiveParts
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Active parts in the opposite of the simplex category

A map of the opposite of `Δ` is written as a monotone map between intervals of natural numbers.
Every such map factors as the inclusion of an interval followed by a map fixing the endpoints,
universally among the cellular maps.  So the objects over `[b]`, with cellular maps as arrows,
have the active ones as a reflective part, and the active ones are the families of `b` active
ones over `[1]`: the finite ordinals and surjections fixing the endpoints, a category with an
initial object (Lurie, *Higher algebra*, 3.1.3 and 4.1.3.19).

## Main definitions and results

* `InfinityCat.Cuts.factor`: the factorisation into an inert and an active map.
* `InfinityCat.Cuts.isEquivalence_split`: active objects over `b` are families over `[1]`.
* `InfinityCat.Cuts.nonempty_isInitial_active_zero`: `[0]` is initial over `[1]`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat.Cuts

/-- The length of an object. -/
abbrev len (a : (DeltaN.{u} 1)ᵒᵖ) : ℕ := (a.unop.shape 0).len

/-- The object of length `L`. -/
abbrev obj (L : ℕ) : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ ↦ ⦋L⦌)

/-- The object of length `L` has length `L`. -/
theorem len_obj (L : ℕ) : len (obj.{u} L) = L :=
  rfl

section Hom

variable {a b c : (DeltaN.{u} 1)ᵒᵖ}

/-- The value of an arrow `a ⟶ b` at a natural number, as the monotone map from `[len b]` to
`[len a]` continued by its last value. -/
def app (f : a ⟶ b) (i : ℕ) : ℕ :=
  (f.unop 0).toOrderHom ⟨min i (len b), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem app_le (f : a ⟶ b) (i : ℕ) : app f i ≤ len a :=
  Nat.le_of_lt_succ (Fin.is_lt _)

theorem app_monotone (f : a ⟶ b) : Monotone (app f) := fun _ _ h ↦
  (f.unop 0).toOrderHom.monotone (Fin.le_def.2 (min_le_min_right _ h))

theorem app_of_le (f : a ⟶ b) {i : ℕ} (h : len b ≤ i) : app f i = app f (len b) := by
  simp [app, min_eq_right h]

theorem app_val (f : a ⟶ b) (i : Fin (len b + 1)) :
    app f i = ((f.unop 0).toOrderHom i : ℕ) := by
  simp [app, min_eq_left (Nat.le_of_lt_succ i.is_lt)]

@[simp]
theorem app_id (a : (DeltaN.{u} 1)ᵒᵖ) {i : ℕ} (h : i ≤ len a) : app (𝟙 a) i = i :=
  (min_eq_left h : min i (len a) = i)

theorem app_comp (f : a ⟶ b) (g : b ⟶ c) (i : ℕ) : app (f ≫ g) i = app f (app g i) :=
  (app_val f ((g.unop 0).toOrderHom ⟨min i (len c), _⟩)).symm

theorem hom_ext {f g : a ⟶ b} (h : ∀ i ≤ len b, app f i = app g i) : f = g := by
  refine Quiver.Hom.unop_inj (funext fun k ↦ ?_)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  rw [← app_val, ← app_val]
  exact h i (Nat.le_of_lt_succ i.is_lt)

/-- The arrow given by a monotone map of natural numbers. -/
def homMk (f : ℕ → ℕ) (hf : Monotone f) (hle : f (len b) ≤ len a) : a ⟶ b :=
  Quiver.Hom.op (Fin.cases (SimplexCategory.mkHom
    ⟨fun i ↦ ⟨f i, Nat.lt_succ_of_le ((hf (Nat.le_of_lt_succ i.is_lt)).trans hle)⟩,
      fun _ _ h ↦ hf (Fin.le_def.1 h)⟩) fun i ↦ i.elim0 :
    ∀ k, b.unop.shape k ⟶ a.unop.shape k)

theorem app_homMk {f : ℕ → ℕ} {hf : Monotone f} {hle : f (len b) ≤ len a} {i : ℕ}
    (hi : i ≤ len b) : app (homMk (a := a) (b := b) f hf hle) i = f i :=
  congrArg f (min_eq_left hi : min i (len b) = i)

/-- The values less a constant are monotone. -/
theorem monotone_app_sub (f : a ⟶ b) (k : ℕ) : Monotone fun i ↦ app f i - k :=
  fun _ _ h ↦ Nat.sub_le_sub_right (app_monotone f h) _

/-- The inclusion of an interval is monotone. -/
theorem monotone_add (k : ℕ) : Monotone fun i : ℕ ↦ k + i :=
  fun _ _ h ↦ Nat.add_le_add_left h _

/-- The inclusion of an elementary interval is monotone. -/
theorem monotone_add_min (k : ℕ) : Monotone fun i : ℕ ↦ k + min i 1 :=
  fun _ _ h ↦ Nat.add_le_add_left (min_le_min_right _ h) _

/-- The cellular maps as a class of maps. -/
def cellular : MorphismProperty (DeltaN.{u} 1)ᵒᵖ := fun _ _ f ↦ DeltaN.IsCellular f.unop

/-- The active maps as a class of maps. -/
def active : MorphismProperty (DeltaN.{u} 1)ᵒᵖ := fun _ _ f ↦ DeltaN.IsActive f.unop

theorem cellular_iff {f : a ⟶ b} : cellular f ↔ ∀ i, app f (i + 1) ≤ app f i + 1 := by
  refine ⟨fun h i ↦ ?_, fun h k ↦ ?_⟩
  · rcases lt_or_ge i (len b) with hi | hi
    · have := h 0 ⟨i, hi⟩
      rw [← app_val, ← app_val] at this
      simpa using this
    · rw [app_of_le f hi, app_of_le f (hi.trans i.le_succ)]
      exact Nat.le_succ _
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    intro i
    rw [← app_val, ← app_val]
    simpa using h i

theorem active_iff {f : a ⟶ b} : active f ↔ app f 0 = 0 ∧ app f (len b) = len a := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h k ↦ ?_⟩
  · exact ((app_val f 0).trans (congrArg Fin.val (h 0).1))
  · exact ((app_val f (Fin.last _)).trans (congrArg Fin.val (h 0).2))
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨Fin.ext ((app_val f 0).symm.trans h.1),
      Fin.ext ((app_val f (Fin.last _)).symm.trans h.2)⟩

instance : cellular.{u}.IsMultiplicative where
  id_mem a := cellular_iff.2 fun i ↦ by
    rcases lt_or_ge i (len a) with hi | hi
    · rw [app_id a hi, app_id a hi.le]
    · rw [app_of_le _ hi, app_of_le _ (hi.trans i.le_succ)]
      exact Nat.le_succ _
  comp_mem f g hf hg := cellular_iff.2 fun i ↦ by
    rw [app_comp, app_comp]
    have h₁ := cellular_iff.1 hg i
    have h₂ := app_monotone g i.le_succ
    rcases eq_or_lt_of_le h₁ with h | h
    · rw [h]; exact cellular_iff.1 hf _
    · have h₂ : app g i ≤ app g (i + 1) := h₂
      rw [show app g (i + 1) = app g i by omega]; exact Nat.le_succ _

end Hom

section Factor

variable {a b : (DeltaN.{u} 1)ᵒᵖ} (f : a ⟶ b)

/-- The length of the interval spanned by the values. -/
abbrev span : ℕ := app f (len b) - app f 0

/-- The inclusion of the interval spanned by the values. -/
def toSpan : a ⟶ obj (span f) :=
  homMk (fun i ↦ app f 0 + i) (monotone_add _) (by
    have := app_le f (len b)
    have := app_monotone f (Nat.zero_le (len b))
    change app f 0 + (app f (len b) - app f 0) ≤ len a
    omega)

theorem app_toSpan {i : ℕ} (hi : i ≤ span f) : app (toSpan f) i = app f 0 + i :=
  app_homMk hi

/-- The inclusion of the interval spanned by the values is inert. -/
theorem isInert_toSpan : DeltaN.IsInert (toSpan f).unop := fun k ↦ by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  intro i
  rw [← app_val, ← app_val, app_toSpan f (Nat.le_of_lt_succ i.is_lt)]
  exact congrArg (· + (i : ℕ))
    ((app_toSpan f (Nat.zero_le _)).trans (Nat.add_zero _)).symm

/-- The universal factorisation into the inclusion of an interval and an active map. -/
def factor : ActiveParts.Factor cellular active f where
  mid := obj (span f)
  toMid := toSpan f
  hom := homMk (fun i ↦ app f i - app f 0) (monotone_app_sub f _) (len_obj.{u} (span f)).ge
  mem_toMid := cellular_iff.2 fun i ↦ by
    rcases lt_or_ge i (span f) with hi | hi
    · rw [app_toSpan f (show i + 1 ≤ _ from hi), app_toSpan f hi.le]; omega
    · rw [app_of_le _ (show len (obj (span f)) ≤ i from hi),
        app_of_le _ (show len (obj (span f)) ≤ i + 1 from hi.trans i.le_succ)]
      exact Nat.le_succ _
  mem_hom := active_iff.2 ⟨by rw [app_homMk (Nat.zero_le _), Nat.sub_self],
    app_homMk le_rfl⟩
  fac := hom_ext fun i hi ↦ by
    have h0 := app_monotone f (Nat.zero_le i)
    have h1 := app_monotone f hi
    rw [app_comp, app_homMk hi, app_toSpan f (Nat.sub_le_sub_right h1 _)]
    omega
  existsUnique_lift := by
    intro c g h hg hh hgh
    obtain ⟨hh₀, hh₁⟩ := active_iff.1 hh
    have e₀ : app g 0 = app f 0 := by rw [← hgh, app_comp, hh₀]
    have e₁ : app g (len c) = app f (len b) := by rw [← hgh, app_comp, hh₁]
    have hk : ∀ i, app f 0 + (app g i - app f 0) = app g i := fun i ↦ by
      have := app_monotone g (Nat.zero_le i); omega
    refine ⟨homMk (fun i ↦ app g i - app f 0)
      (monotone_app_sub g _) ((Nat.sub_le_sub_right e₁.le _).trans (len_obj.{u} (span f)).ge), ⟨?_, ?_, ?_⟩, ?_⟩
    · refine cellular_iff.2 fun i ↦ ?_
      rcases lt_or_ge i (len c) with hi | hi
      · rw [app_homMk (show i + 1 ≤ _ from hi), app_homMk hi.le]
        have := cellular_iff.1 hg i
        have := hk i
        omega
      · rw [app_of_le _ hi, app_of_le _ (hi.trans i.le_succ)]
        exact Nat.le_succ _
    · refine hom_ext fun i hi ↦ ?_
      rw [app_comp, app_homMk hi,
        app_toSpan f (Nat.sub_le_sub_right (e₁ ▸ app_monotone g hi) _), hk]
    · refine hom_ext fun i hi ↦ ?_
      rw [app_comp, app_homMk (app_le h i), app_homMk hi, ← hgh, app_comp, app_comp]
    · intro k hk'
      refine hom_ext fun i hi ↦ ?_
      have e := congrArg (fun t ↦ app t i) hk'.2.1
      change app (toSpan f ≫ k) i = app g i at e
      rw [app_comp, app_toSpan f (app_le k i)] at e
      rw [app_homMk hi]
      omega

end Factor

/-- The arrow to `[1]` which picks out the cell `j`. -/
abbrev cell (b : (DeltaN.{u} 1)ᵒᵖ) (j : Fin (len b)) : b ⟶ obj 1 :=
  homMk (fun i ↦ j + min i 1) (monotone_add_min _) (Nat.succ_le_of_lt j.is_lt)

/-- The arrow which picks out a cell is the one of the Segal condition. -/
theorem cellHom_op (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I) :
    (DeltaN.cellHom.{u} I c).op = cell (op (DeltaN.of I)) (c 0) :=
  hom_ext fun i hi ↦ by
    have e : app (cell.{u} (op (DeltaN.of I)) (c 0)) i = (c 0 : ℕ) + min i 1 := app_homMk hi
    refine Eq.trans ?_ e.symm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl <;> rfl

/-- The splitting of the active objects over `b` into families over `[1]`. -/
noncomputable abbrev split (b : (DeltaN.{u} 1)ᵒᵖ) :
    ActiveParts.Active cellular active b ⥤
      (Fin (len b) → ActiveParts.Active cellular active (obj.{u} 1)) :=
  ActiveParts.split (fun f ↦ factor f) (cell b)

section Parts

variable {b : (DeltaN.{u} 1)ᵒᵖ} (A : ActiveParts.Active cellular active b) (j : Fin (len b))

/-- The length of the part at `j`. -/
theorem len_part :
    len ((split b).obj A j).obj.left.obj = app A.obj.hom (j + 1) - app A.obj.hom j := by
  change span (A.obj.hom ≫ cell b j) = _
  rw [span, app_comp, app_comp, app_homMk le_rfl, app_homMk (Nat.zero_le _)]
  rfl

/-- The map to the part at `j` starts at the value at `j`. -/
theorem app_part {i : ℕ} (hi : i ≤ len ((split b).obj A j).obj.left.obj) :
    app (ActiveParts.part (fun f ↦ factor f) (cell b) A j) i = app A.obj.hom j + i := by
  refine (app_toSpan (A.obj.hom ≫ cell b j) hi).trans ?_
  rw [app_comp, app_homMk (Nat.zero_le _)]
  rfl

/-- An arrow over `[1]` of active objects fixes the endpoints. -/
theorem active_left {c : (DeltaN.{u} 1)ᵒᵖ} {X Y : ActiveParts.Active cellular active c}
    (g : X ⟶ Y) : active g.hom.left.hom := by
  obtain ⟨hx₀, hx₁⟩ := active_iff.1 X.property
  obtain ⟨hy₀, hy₁⟩ := active_iff.1 Y.property
  have h := fun i ↦ congrArg (fun t ↦ app t i) (CostructuredArrow.w g.hom)
  have h₀ : app g.hom.left.hom (app Y.obj.hom 0) = app X.obj.hom 0 :=
    (app_comp _ _ _).symm.trans (h 0)
  have h₁ : app g.hom.left.hom (app Y.obj.hom (len c)) = app X.obj.hom (len c) :=
    (app_comp _ _ _).symm.trans (h (len c))
  rw [hy₀, hx₀] at h₀
  rw [hy₁, hx₁] at h₁
  exact active_iff.2 ⟨h₀, h₁⟩

/-- Every value lies between two consecutive values of an active map, or is one of its values. -/
theorem exists_between {x : ℕ} (hx : x ≤ len A.obj.left.obj) :
    (∃ j : Fin (len b), app A.obj.hom j ≤ x ∧ x ≤ app A.obj.hom (j + 1)) ∨
      x = app A.obj.hom 0 := by
  obtain ⟨h₀, h₁⟩ := active_iff.1 A.property
  suffices ∀ n ≤ len b, x ≤ app A.obj.hom n →
      (∃ j : Fin (len b), app A.obj.hom j ≤ x ∧ x ≤ app A.obj.hom (j + 1)) ∨
        x = app A.obj.hom 0 from this _ le_rfl (hx.trans h₁.ge)
  intro n hn hxn
  induction n with
  | zero => exact .inr (by omega)
  | succ n ih =>
    rcases le_total x (app A.obj.hom n) with h | h
    · exact ih (Nat.le_of_succ_le hn) h
    · exact .inl ⟨⟨n, hn⟩, h, hxn⟩

end Parts

instance faithful_split {b : (DeltaN.{u} 1)ᵒᵖ} : (split b).Faithful :=
  ActiveParts.faithful_split _ _ fun A {a} g g' hh hp ↦ hom_ext fun x hx ↦ by
    rcases exists_between A hx with ⟨j, hj, hj'⟩ | rfl
    · have ht : x - app A.obj.hom j ≤ len ((split b).obj A j).obj.left.obj := by
        rw [len_part]; omega
      have e := congrArg (fun t ↦ app t (x - app A.obj.hom j)) (hp j)
      have hv := (app_part A j ht).trans (Nat.add_sub_cancel' hj)
      exact ((congrArg (app g) hv).symm.trans (app_comp _ _ _).symm).trans
        (e.trans ((app_comp _ _ _).trans (congrArg (app g') hv)))
    · have e := congrArg (fun t ↦ app t 0) hh
      exact (app_comp _ _ _).symm.trans (e.trans (app_comp _ _ _))

/-- Monotone maps on consecutive intervals glue: `P` and `Q` are the ends of the intervals and
`K j` is the map on the `j`-th one, continued as a constant. -/
theorem exists_glue {n : ℕ} (P Q : ℕ → ℕ) (K : ℕ → ℕ → ℕ) (hP : Monotone P) (hQ : Monotone Q)
    (hP₀ : P 0 = 0) (hQ₀ : Q 0 = 0) (hK : ∀ j < n, Monotone (K j)) (hK₀ : ∀ j < n, K j 0 = 0)
    (hK₁ : ∀ j < n, ∀ t, Q (j + 1) - Q j ≤ t → K j t = P (j + 1) - P j)
    (hcell : ∀ j < n, ∀ t, K j (t + 1) ≤ K j t + 1) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ j ≤ n, f (Q j) = P j) ∧ (∀ x, Q n ≤ x → f x = P n) ∧
      (∀ x, f (x + 1) ≤ f x + 1) ∧
        ∀ j < n, ∀ t, Q j + t ≤ Q (j + 1) → f (Q j + t) = P j + K j t := by
  let f := fun x ↦ ∑ m ∈ Finset.range n, K m (x - Q m)
  have hsum : ∀ j ≤ n, ∀ x, Q j ≤ x → ∑ m ∈ Finset.range j, K m (x - Q m) = P j := by
    intro j hj x hx
    induction j with
    | zero => simp [hP₀]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega) ((hQ (Nat.le_add_right j 1)).trans hx),
        hK₁ j hj _ (by omega)]
      have := hP (Nat.le_add_right j 1)
      omega
  have hrest : ∀ j ≤ n, ∀ x, x ≤ Q j → ∀ m ∈ Finset.Ico j n, K m (x - Q m) = 0 := by
    intro j _ x hx m hm
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ico.1 hm
    rw [Nat.sub_eq_zero_of_le (hx.trans (hQ hm₁)), hK₀ m hm₂]
  have heval : ∀ j < n, ∀ t, Q j + t ≤ Q (j + 1) → f (Q j + t) = P j + K j t := by
    intro j hj t ht
    change ∑ m ∈ Finset.range n, K m (Q j + t - Q m) = _
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), Finset.sum_range_succ,
      hsum j hj.le _ (Nat.le_add_right _ _), Finset.sum_eq_zero (hrest (j + 1) hj _ ht),
      Nat.add_sub_cancel_left, add_zero]
  have hlast : ∀ x, Q n ≤ x → f x = P n := hsum n le_rfl
  refine ⟨f, fun x y h ↦ Finset.sum_le_sum fun m hm ↦
      hK m (Finset.mem_range.1 hm) (Nat.sub_le_sub_right h _), fun j hj ↦ ?_, hlast, fun x ↦ ?_,
    heval⟩
  · rcases eq_or_lt_of_le hj with rfl | hj
    · exact hlast _ le_rfl
    · have := heval j hj 0 (by simpa using hQ (Nat.le_add_right j 1))
      rwa [hK₀ j hj, add_zero, add_zero] at this
  · rcases le_or_gt (Q n) x with h | h
    · rw [hlast x h, hlast (x + 1) (h.trans x.le_succ)]
      exact Nat.le_succ _
    · obtain ⟨j, hj, hjx, hxj⟩ : ∃ j < n, Q j ≤ x ∧ x < Q (j + 1) := by
        by_contra! hne
        suffices ∀ j ≤ n, Q j ≤ x from absurd (this n le_rfl) (not_le.2 h)
        intro j hj
        induction j with
        | zero => omega
        | succ j ih => exact hne j hj (ih (Nat.le_of_succ_le hj))
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjx
      rw [Nat.add_assoc, heval j hj (t + 1) (by omega), heval j hj t (by omega)]
      have := hcell j hj t
      omega

instance full_split {b : (DeltaN.{u} 1)ᵒᵖ} : (split b).Full :=
  ActiveParts.full_split _ _ fun A A' k ↦ by
    obtain ⟨hA₀, hA₁⟩ := active_iff.1 A.property
    obtain ⟨hA'₀, hA'₁⟩ := active_iff.1 A'.property
    let K : ℕ → ℕ → ℕ := fun j t ↦ if h : j < len b then app (k ⟨j, h⟩).hom.left.hom t else 0
    have hKeq : ∀ j (h : j < len b) t, K j t = app (k ⟨j, h⟩).hom.left.hom t :=
      fun j h t ↦ dif_pos h
    have hend : ∀ j (h : j < len b) t, app A'.obj.hom (j + 1) - app A'.obj.hom j ≤ t →
        K j t = app A.obj.hom (j + 1) - app A.obj.hom j := fun j h t ht ↦ by
      rw [← len_part A' ⟨j, h⟩] at ht
      rw [hKeq j h, app_of_le _ ht, (active_iff.1 (active_left (k ⟨j, h⟩))).2, len_part A ⟨j, h⟩]
    obtain ⟨f, hf, hfP, hflast, hfcell, hfK⟩ := exists_glue (app A.obj.hom) (app A'.obj.hom) K
      (app_monotone _) (app_monotone _) hA₀ hA'₀
      (fun j h t t' ht ↦ by rw [hKeq j h, hKeq j h]; exact app_monotone _ ht)
      (fun j h ↦ by rw [hKeq j h]; exact (active_iff.1 (active_left (k ⟨j, h⟩))).1) hend
      (fun j h t ↦ by
        rw [hKeq j h, hKeq j h]
        exact cellular_iff.1 (k ⟨j, h⟩).hom.left.property t)
    have hflen : f (len A'.obj.left.obj) = len A.obj.left.obj := by
      exact (hflast _ hA'₁.le).trans hA₁
    refine ⟨homMk f hf hflen.le, cellular_iff.2 fun x ↦ ?_, hom_ext fun i hi ↦ ?_,
      fun j ↦ hom_ext fun i hi ↦ ?_⟩
    · rcases lt_or_ge x (len A'.obj.left.obj) with hx | hx
      · rw [app_homMk (show x + 1 ≤ _ from hx), app_homMk hx.le]
        exact hfcell x
      · rw [app_of_le _ hx, app_of_le _ (hx.trans x.le_succ)]
        exact Nat.le_succ _
    · exact (app_comp _ _ i).trans ((app_homMk (app_le _ i)).trans (hfP i hi))
    · rw [app_comp, app_comp, app_part A' j hi]
      have hi' : i ≤ app A'.obj.hom (j + 1) - app A'.obj.hom j := hi.trans (len_part A' j).le
      have hle : app A'.obj.hom j + i ≤ app A'.obj.hom (j + 1) := by
        have := app_monotone A'.obj.hom (Nat.le_add_right (j : ℕ) 1)
        omega
      refine (app_homMk (hle.trans (app_le _ _))).trans ((hfK j j.is_lt i hle).trans ?_)
      exact (congrArg (app A.obj.hom j + ·) (hKeq j j.is_lt i)).trans
        (app_part A j (app_le _ _)).symm

/-- The active objects over `[1]` of the same length are isomorphic. -/
theorem nonempty_iso_of_len_eq {A A' : ActiveParts.Active cellular active (obj.{u} 1)}
    (e : len A.obj.left.obj = len A'.obj.left.obj) : Nonempty (A ≅ A') := by
  obtain ⟨hA₀, hA₁⟩ := active_iff.1 A.property
  obtain ⟨hA'₀, hA'₁⟩ := active_iff.1 A'.property
  have key : ∀ {a a' : (DeltaN.{u} 1)ᵒᵖ} (h : len a' ≤ len a),
      cellular (homMk (a := a) (b := a') id monotone_id h) := fun {a a'} h ↦
    cellular_iff.2 fun i ↦ by
      rcases lt_or_ge i (len a') with hi | hi
      · rw [app_homMk (show i + 1 ≤ _ from hi), app_homMk hi.le]; rfl
      · rw [app_of_le _ hi, app_of_le _ (hi.trans i.le_succ)]; exact Nat.le_succ _
  have hw : ∀ {X Y : ActiveParts.Active cellular active (obj.{u} 1)}
      (h : len Y.obj.left.obj = len X.obj.left.obj),
      homMk (a := X.obj.left.obj) (b := Y.obj.left.obj) id monotone_id h.le ≫ Y.obj.hom =
        X.obj.hom := fun {X Y} h ↦ hom_ext fun i hi ↦ by
    refine (app_comp _ _ i).trans ((app_homMk (app_le _ i)).trans ?_)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · exact (active_iff.1 Y.property).1.trans (active_iff.1 X.property).1.symm
    · exact (active_iff.1 Y.property).2.trans (h.trans (active_iff.1 X.property).2.symm)
  have hid : ∀ {a a' : (DeltaN.{u} 1)ᵒᵖ} (h : len a' ≤ len a) (h' : len a ≤ len a'),
      homMk (a := a) (b := a') id monotone_id h ≫ homMk (a := a') (b := a) id monotone_id h' =
        𝟙 a := fun {a a'} h h' ↦ hom_ext fun i hi ↦ by
    rw [app_comp, app_homMk hi, app_id a hi]
    exact app_homMk (hi.trans h')
  exact ⟨{
    hom := ObjectProperty.homMk (ActiveParts.Below.homMk _ (key e.ge) (hw e.symm))
    inv := ObjectProperty.homMk (ActiveParts.Below.homMk _ (key e.le) (hw e))
    hom_inv_id := ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext (hid e.ge e.le))
    inv_hom_id := ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext (hid e.le e.ge)) }⟩

instance essSurj_split {b : (DeltaN.{u} 1)ᵒᵖ} : (split b).EssSurj where
  mem_essImage F := by
    let L : ℕ → ℕ := fun j ↦ if h : j < len b then len (F ⟨j, h⟩).obj.left.obj else 0
    let P : ℕ → ℕ := fun i ↦ ∑ m ∈ Finset.range i, L m
    have hP : Monotone P := fun _ _ h ↦
      Finset.sum_le_sum_of_subset (Finset.range_mono h)
    let A : ActiveParts.Active cellular active b :=
      ⟨ActiveParts.Below.mk (homMk (a := obj (P (len b))) (b := b) P hP (len_obj.{u} _).ge),
        active_iff.2 ⟨(app_homMk (hf := hP) (hle := (len_obj.{u} _).ge) (Nat.zero_le _)).trans
            (Finset.sum_range_zero L),
          app_homMk (hf := hP) (hle := (len_obj.{u} _).ge) le_rfl⟩⟩
    have h : ∀ j, Nonempty ((split b).obj A j ≅ F j) := fun j ↦ nonempty_iso_of_len_eq (by
      rw [len_part]
      have e₁ : app A.obj.hom (j + 1) = P (j + 1) := app_homMk (hf := hP)
        (hle := (len_obj.{u} _).ge) (Nat.succ_le_of_lt j.is_lt)
      have e₂ : app A.obj.hom j = P j := app_homMk (hf := hP)
        (hle := (len_obj.{u} _).ge) j.is_lt.le
      rw [e₁, e₂]
      change (∑ m ∈ Finset.range ((j : ℕ) + 1), L m) - ∑ m ∈ Finset.range j, L m = _
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      exact dif_pos j.is_lt)
    exact ⟨A, ⟨Pi.isoMk fun j ↦ (h j).some⟩⟩

/-- The active objects over `b` are the families of active objects over `[1]`. -/
theorem isEquivalence_split (b : (DeltaN.{u} 1)ᵒᵖ) : (split b).IsEquivalence where

/-- `[0]` is initial over `[1]`. -/
theorem nonempty_isInitial_active_zero :
    Nonempty (Limits.IsInitial (⟨ActiveParts.Below.mk
      (homMk (a := obj.{u} 0) (b := obj 1) (fun _ ↦ 0) monotone_const (Nat.zero_le _)),
      active_iff.2 ⟨app_homMk (f := fun _ ↦ 0) (hf := monotone_const) (hle := Nat.zero_le _)
        (Nat.zero_le _), app_homMk (f := fun _ ↦ 0) (hf := monotone_const) (hle := Nat.zero_le _) le_rfl⟩⟩ :
        ActiveParts.Active cellular active (obj.{u} 1))) :=
  ⟨Limits.IsInitial.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk (ActiveParts.Below.homMk
      (homMk (fun _ ↦ 0) monotone_const (Nat.zero_le _))
      (cellular_iff.2 fun _ ↦ (app_le _ _).trans (Nat.zero_le _))
      (hom_ext fun _ _ ↦ le_antisymm ((app_le _ _).trans (Nat.zero_le _))
        ((app_le _ _).trans (Nat.zero_le _)))))
    fun _ _ ↦ ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext (hom_ext fun _ _ ↦
      le_antisymm ((app_le _ _).trans (Nat.zero_le _)) ((app_le _ _).trans (Nat.zero_le _))))⟩

end InfinityCat.Cuts
