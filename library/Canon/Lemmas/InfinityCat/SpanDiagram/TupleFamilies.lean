import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations
import Mathlib.Data.Fin.VecNotation

/-!
# Maps between tuples given by families

A family of maps of entries fixes positions, a family of maps out of one object collapses all
positions to one, an injective family of positions selects entries, and a tuple splits into its
first entry and the others.

## Main definitions and results

* `InfinityCat.PointedTuple.ofFn`, `InfinityCat.PointedTuple.entries`.
* `InfinityCat.PointedTuple.collapse`, `InfinityCat.PointedTuple.select`.
* `InfinityCat.PointedTuple.splitFirst`: the first entry and the others.
-/

universe v w

open CategoryTheory Opposite

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C]

/-- The tuple of a family. -/
abbrev ofFn {n : ℕ} (A : Fin n → C) : PointedTuple C :=
  ⟨FinPtd.of n, A⟩

/-- The map of tuples of a family of maps of entries. -/
def entries {n : ℕ} {A A' : Fin n → C} (b : ∀ i, A' i ⟶ A i) : ofFn A ⟶ ofFn A' :=
  ⟨some, fun i _ h => eqToHom (congrArg A' (Option.some.inj h).symm) ≫ b i⟩

/-- Maps of families compose entrywise. -/
theorem entries_comp {n : ℕ} {A A' A'' : Fin n → C} (b : ∀ i, A' i ⟶ A i)
    (b' : ∀ i, A'' i ⟶ A' i) : entries b ≫ entries b' = entries fun i => b' i ≫ b i :=
  Hom.ext' rfl fun i j h h' => by
    obtain rfl : i = j := Option.some.inj h'
    rw [comp_map (entries b) (entries b') (j := i) rfl h' h]
    simp [entries]

/-- The constant family of a map is the map of constant tuples. -/
theorem constant_map_eq_entries (n : ℕ) {Y' Y : C} (f : Y' ⟶ Y) :
    (constant n).map f.op = entries fun _ : Fin n => f :=
  Hom.ext' rfl fun i j _ _ => by simp [constant, entries]

/-- The map sending all entries of a family to one object. -/
def collapse {n : ℕ} {A : Fin n → C} {W : C} (f : ∀ i, W ⟶ A i) :
    ofFn A ⟶ (constant 1).obj (op W) :=
  ⟨fun _ => some (0 : Fin 1), fun i _ _ => f i⟩

/-- Collapses followed by a map of the one entry. -/
theorem collapse_comp {n : ℕ} {A : Fin n → C} {W' W : C} (f : ∀ i, W ⟶ A i) (q : W' ⟶ W) :
    collapse f ≫ (constant 1).map q.op = collapse fun i => q ≫ f i :=
  Hom.ext' rfl fun i j h h' => by
    rw [comp_map (collapse f) _ (j := (0 : Fin 1)) (k := j) rfl
      (congrArg some (Fin.fin_one_eq_zero j).symm) h]
    rfl

/-- A map of families followed by a collapse. -/
theorem entries_collapse {n : ℕ} {A A' : Fin n → C} {W : C} (b : ∀ i, A' i ⟶ A i)
    (f : ∀ i, W ⟶ A' i) : entries b ≫ collapse f = collapse fun i => f i ≫ b i :=
  Hom.ext' rfl fun i j h h' => by
    rw [comp_map (entries b) (collapse f) (j := i) rfl (show _ = some j from h') h]
    exact congrArg (f i ≫ ·) (Category.id_comp (b i))

/-- An inert map keeps its position. -/
theorem inert_index_self (X : PointedTuple C) (i : Fin X.index.card) (j : Fin 1) :
    (inert X i).index i = some j :=
  (if_pos rfl).trans (congrArg some (Fin.fin_one_eq_zero j).symm)

open Classical in
/-- The map that selects the entries at an injective family of positions. -/
noncomputable def select (X : PointedTuple C) {n : ℕ} (s : Fin n → Fin X.index.card)
    (hs : Function.Injective s) : X ⟶ ofFn fun l => X.obj (s l) where
  index i := if h : ∃ l, s l = i then some h.choose else none
  map i l h := eqToHom (congrArg X.obj (by
    by_cases he : ∃ l, s l = i
    · rw [dif_pos he] at h
      obtain rfl := Option.some.inj h
      exact he.choose_spec
    · simp [dif_neg he] at h))

/-- The positions selected. -/
theorem select_index_iff (X : PointedTuple C) {n : ℕ} {s : Fin n → Fin X.index.card}
    (hs : Function.Injective s) {i : Fin X.index.card} {l : Fin n} :
    (select X s hs).index i = some l ↔ s l = i := by
  classical
  by_cases he : ∃ l, s l = i
  · simp only [select, dif_pos he, Option.some.injEq]
    exact ⟨fun h => h ▸ he.choose_spec, fun h => hs (he.choose_spec.trans h.symm)⟩
  · simp only [select, dif_neg he, reduceCtorEq, false_iff]
    exact fun h => he ⟨l, h⟩

/-- A selected entry is the entry at its position. -/
theorem select_inert (X : PointedTuple C) {n : ℕ} {s : Fin n → Fin X.index.card}
    (hs : Function.Injective s) (l : Fin n) :
    select X s hs ≫ inert (ofFn fun l => X.obj (s l)) l = inert X (s l) := by
  refine Hom.ext' (funext fun i => ?_) fun i j h h' => ?_
  · rw [comp_index]
    rcases hi : (select X s hs).index i with _ | l'
    · have : i ≠ s l := fun he => by
        have h := (select_index_iff X hs).2 he.symm
        rw [hi] at h
        exact absurd h (by simp)
      simp [inert, this]
    · obtain rfl := (select_index_iff X hs).1 hi
      simp [inert, hs.eq_iff]
  · have hil : i = s l := by
      by_contra hne
      simp [inert, hne] at h'
    subst hil
    rw [comp_map (select X s hs) (inert (ofFn fun l => X.obj (s l)) l)
      ((select_index_iff X hs).2 rfl)
      ((if_pos rfl).trans (congrArg some (Fin.fin_one_eq_zero j).symm)) h]
    simp [select, inert]

/-- The entry of a map of families at its position. -/
theorem entries_map {n : ℕ} {A A' : Fin n → C} (b : ∀ i, A' i ⟶ A i) (i : Fin n)
    (h : (entries b).index i = some i) : (entries b).map i i h = b i :=
  Category.id_comp (b i)

/-- Selecting the fibre of a map over a position and collapsing it gives the map to that entry. -/
theorem select_collapse {X Y : PointedTuple C} (f : X ⟶ Y) (j : Fin Y.index.card) {n : ℕ}
    {s : Fin n → Fin X.index.card} (hs : Function.Injective s)
    (hr : ∀ i, f.index i = some j ↔ ∃ l, s l = i) :
    select X s hs ≫ collapse (fun l => f.map (s l) j ((hr _).2 ⟨l, rfl⟩)) = f ≫ inert Y j := by
  refine Hom.ext' (funext fun i => ?_) fun i k h h' => ?_
  · rw [comp_index, comp_index]
    by_cases hi : f.index i = some j
    · obtain ⟨l, hl⟩ := (hr i).1 hi
      simp [(select_index_iff X hs).2 hl, hi, collapse, inert]
    · have hn : (select X s hs).index i = none := Option.eq_none_iff_forall_not_mem.2 fun l hl =>
        hi ((hr i).2 ⟨l, (select_index_iff X hs).1 hl⟩)
      rcases hfi : f.index i with _ | j'
      · simp [hn]
      · have : j' ≠ j := fun e => hi (e ▸ hfi)
        simp [hn, inert, this]
  · obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1 (show ((select X s hs).index i).bind _ = some k
      from h)
    obtain rfl := (select_index_iff X hs).1 hl
    rw [comp_map (select X s hs) (collapse _) hl (congrArg some (Fin.fin_one_eq_zero k).symm) h,
      comp_map f (inert Y j) ((hr _).2 ⟨l, rfl⟩) (inert_index_self Y j k) h']
    simp [select, collapse, inert]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Selections commute with maps of tuples that fix the selected positions. -/
theorem select_natural {X X' : PointedTuple C} (b : X ⟶ X') {n : ℕ}
    {s : Fin n → Fin X.index.card} {s' : Fin n → Fin X'.index.card}
    (hs : Function.Injective s) (hs' : Function.Injective s')
    (hbs : ∀ l, b.index (s l) = some (s' l))
    (hu : ∀ i l, b.index i = some (s' l) → ∃ l₀, s l₀ = i) :
    select X s hs ≫ entries (fun l => b.map (s l) (s' l) (hbs l)) = b ≫ select X' s' hs' := by
  refine Hom.ext' (funext fun i => ?_) fun i l h h' => ?_
  · rw [comp_index, comp_index]
    by_cases he : ∃ l, s l = i
    · obtain ⟨l, rfl⟩ := he
      rw [(select_index_iff X hs).2 rfl, hbs l]
      exact ((select_index_iff X' hs').2 rfl).symm
    · rw [show (select X s hs).index i = none from Option.eq_none_iff_forall_not_mem.2 fun l hl =>
        he ⟨l, (select_index_iff X hs).1 hl⟩]
      rcases hb : b.index i with _ | x
      · rfl
      · exact (Option.eq_none_iff_forall_not_mem.2 fun l (hl : (select X' s' hs').index x = some l) =>
          he (hu i l (hb.trans (congrArg some ((select_index_iff X' hs').1 hl).symm)))).symm
  · obtain ⟨l₀, hl₀, hl₁⟩ := Option.bind_eq_some_iff.1 (show _ = some l from h)
    obtain rfl : l₀ = l := Option.some.inj hl₁
    obtain rfl := (select_index_iff X hs).1 hl₀
    refine (comp_map (select X s hs) (entries fun l => b.map (s l) (s' l) (hbs l))
      (i := s l₀) hl₀ hl₁ h).trans (Eq.trans ?_ (comp_map b (select X' s' hs') (hbs l₀)
        ((select_index_iff X' hs').2 rfl) h').symm)
    simp [select, entries]

/-- The selection of the entries after the first commutes with maps of families. -/
theorem select_entries {n : ℕ} {A A' : Fin (n + 1) → C} (b : ∀ i, A' i ⟶ A i) :
    select (ofFn A) Fin.succ (Fin.succ_injective n) ≫ entries (fun i : Fin n => b i.succ) =
      entries b ≫ select (ofFn A') Fin.succ (Fin.succ_injective n) := by
  refine Eq.trans ?_ (select_natural (entries b) (Fin.succ_injective n) (Fin.succ_injective n)
    (fun _ => rfl) fun i l h => ⟨l, (Option.some.inj h).symm⟩)
  exact congrArg (_ ≫ ·) (congrArg entries (funext fun l => (entries_map b l.succ rfl).symm))

/-- The maps of the first entry and of the others to the two entries of a pair. -/
def splitFirst {n : ℕ} {A : Fin (n + 1) → C} {P : Fin 2 → C} (g₀ : P 0 ⟶ A 0)
    (g : ∀ i : Fin n, P 1 ⟶ A i.succ) : ofFn A ⟶ ofFn P where
  index := Fin.cases (some (0 : Fin 2)) fun _ => some (1 : Fin 2)
  map := fun i => Fin.cases (motive := fun i => ∀ j, (Fin.cases (some (0 : Fin 2))
      (fun _ => some (1 : Fin 2)) i : Option (Fin 2)) = some j → (P j ⟶ A i))
    (fun j h => eqToHom (congrArg P (Option.some.inj h).symm) ≫ g₀)
    (fun i j h => eqToHom (congrArg P (Option.some.inj h).symm) ≫ g i) i

/-- The first entry of a split. -/
theorem splitFirst_inert_zero {n : ℕ} {A : Fin (n + 1) → C} {P : Fin 2 → C} (g₀ : P 0 ⟶ A 0)
    (g : ∀ i : Fin n, P 1 ⟶ A i.succ) :
    splitFirst g₀ g ≫ inert (ofFn P) 0 = inert (ofFn A) 0 ≫ (constant 1).map g₀.op := by
  refine Hom.ext' (funext fun i => ?_) fun i j h h' => ?_
  · refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [comp_index, splitFirst, inert, constant, Fin.succ_ne_zero]
  · revert h h'
    refine Fin.cases (fun h h' => ?_) (fun i h h' => ?_) i
    · rw [comp_map (splitFirst g₀ g) _ (j := (0 : Fin 2)) rfl
          (inert_index_self (ofFn P) 0 j) h,
        comp_map (inert (ofFn A) 0) _ (j := (0 : Fin 1)) (if_pos rfl)
          (congrArg some (Fin.fin_one_eq_zero j).symm) h']
      simp [splitFirst, inert, constant]
      exact Category.id_comp g₀
    · simp [comp_index, inert, Fin.succ_ne_zero] at h'

/-- The other entries of a split. -/
theorem splitFirst_inert_one {n : ℕ} {A : Fin (n + 1) → C} {P : Fin 2 → C} (g₀ : P 0 ⟶ A 0)
    (g : ∀ i : Fin n, P 1 ⟶ A i.succ) :
    splitFirst g₀ g ≫ inert (ofFn P) 1 =
      select (ofFn A) Fin.succ (Fin.succ_injective n) ≫ collapse g := by
  refine Hom.ext' (funext fun i => ?_) fun i j h h' => ?_
  · refine Fin.cases ?_ (fun i => ?_) i
    · have h0 : (select (ofFn A) Fin.succ (Fin.succ_injective n)).index (0 : Fin (n + 1)) =
          none := Option.eq_none_iff_forall_not_mem.2 fun l hl =>
        Fin.succ_ne_zero l ((select_index_iff (ofFn A) (Fin.succ_injective n)).1 hl)
      simp [comp_index, splitFirst, inert, h0]
    · simp [comp_index, splitFirst, inert, collapse,
        (select_index_iff (ofFn A) (Fin.succ_injective n)).2 (rfl : i.succ = i.succ)]
  · revert h h'
    refine Fin.cases (fun h h' => ?_) (fun i h h' => ?_) i
    · simp [comp_index, splitFirst, inert] at h
    · rw [comp_map (splitFirst g₀ g) _ (j := (1 : Fin 2)) rfl
          (inert_index_self (ofFn P) 1 j) h,
        comp_map (select (ofFn A) Fin.succ (Fin.succ_injective n)) (collapse g)
          ((select_index_iff (ofFn A) (Fin.succ_injective n)).2 rfl)
          (congrArg some (Fin.fin_one_eq_zero j).symm) h']
      simp [splitFirst, inert, select, collapse]
      exact (Category.id_comp _).trans ((Category.id_comp (g i)).trans (Category.comp_id (g i)).symm)

/-- A split followed by a collapse. -/
theorem splitFirst_collapse {n : ℕ} {A : Fin (n + 1) → C} {P : Fin 2 → C} {W : C}
    (g₀ : P 0 ⟶ A 0) (g : ∀ i : Fin n, P 1 ⟶ A i.succ) (h : ∀ i, W ⟶ P i)
    (f : ∀ i, W ⟶ A i) (h₀ : h 0 ≫ g₀ = f 0) (h₁ : ∀ i, h 1 ≫ g i = f i.succ) :
    splitFirst g₀ g ≫ collapse h = collapse f := by
  refine Hom.ext' (funext fun i => ?_) fun i j hl hr => ?_
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  · revert hl hr
    refine Fin.cases (fun hl hr => ?_) (fun i hl hr => ?_) i
    · rw [comp_map (splitFirst g₀ g) (collapse h) (j := (0 : Fin 2)) (k := j) rfl hr hl]
      exact (congrArg (h 0 ≫ ·) (Category.id_comp g₀)).trans h₀
    · rw [comp_map (splitFirst g₀ g) (collapse h) (j := (1 : Fin 2)) (k := j) rfl hr hl]
      exact (congrArg (h 1 ≫ ·) (Category.id_comp (g i))).trans (h₁ i)

/-- Splits commute with maps of families. -/
theorem splitFirst_entries {n : ℕ} {A A' : Fin (n + 1) → C} (b : ∀ i, A' i ⟶ A i)
    {P P' : Fin 2 → C} (k : ∀ i, P' i ⟶ P i) {g₀ : P 0 ⟶ A 0} {g₀' : P' 0 ⟶ A' 0}
    {g : ∀ i : Fin n, P 1 ⟶ A i.succ} {g' : ∀ i : Fin n, P' 1 ⟶ A' i.succ}
    (w₀ : g₀' ≫ b 0 = k 0 ≫ g₀) (w₁ : ∀ i, g' i ≫ b i.succ = k 1 ≫ g i) :
    entries b ≫ splitFirst g₀' g' = splitFirst g₀ g ≫ entries k := by
  refine Hom.ext' (funext fun i => ?_) fun i j h h' => ?_
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  · revert h h'
    refine Fin.cases (fun h h' => ?_) (fun i h h' => ?_) i
    · obtain rfl : (0 : Fin 2) = j := Option.some.inj h'
      refine (comp_map (entries b) (splitFirst g₀' g') (j := (0 : Fin (n + 1))) rfl rfl h).trans
        (Eq.trans ?_
          (comp_map (splitFirst g₀ g) (entries k) (j := (0 : Fin 2)) rfl rfl h').symm)
      exact (congr (congrArg _ (Category.id_comp g₀')) (entries_map b 0 rfl)).trans (w₀.trans
        (congr (congrArg _ (entries_map k 0 rfl)) (Category.id_comp g₀)).symm)
    · obtain rfl : (1 : Fin 2) = j := Option.some.inj h'
      refine (comp_map (entries b) (splitFirst g₀' g') (j := i.succ) rfl rfl h).trans
        (Eq.trans ?_
          (comp_map (splitFirst g₀ g) (entries k) (j := (1 : Fin 2)) rfl rfl h').symm)
      exact (congr (congrArg _ (Category.id_comp (g' i))) (entries_map b i.succ rfl)).trans
        ((w₁ i).trans (congr (congrArg _ (entries_map k 1 rfl)) (Category.id_comp (g i))).symm)

/-- A family of maps between two pairs. -/
def pairFamily {P Q : Fin 2 → C} (g₀ : P 0 ⟶ Q 0) (g₁ : P 1 ⟶ Q 1) : ∀ i, P i ⟶ Q i
  | ⟨0, _⟩ => g₀
  | ⟨1, _⟩ => g₁

end InfinityCat.PointedTuple
