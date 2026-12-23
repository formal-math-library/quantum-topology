/-
Lemmas only: paths of coarse squares through the deep subsquares.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout

/-!
# Paths through deep subsquares

In a subdivided square the subsquares at least `w` rows from the four sides are deep.  They are
joined among themselves, and to every side by columns.  So a path of squares crossing at edges
lifts to one of subsquares crossing at the ends of such columns.  It does not care for a rank `T`
of subsquares that is positive in bands of width `w` only and has on every side a column along
which it never grows inwards, such as that of the strips cut off by two parallel rims, as long as
steps to no higher rank are kept and every column by which a square is left begins with rank `0`.

## Main definitions

* `FloerLinks.Lattice.columnAt`, `FloerLinks.Lattice.IsFallingColumn`,
  `FloerLinks.Lattice.IsBandRank`

## Main results

* `FloerLinks.Lattice.reflTransGen_deep`: the deep subsquares of a square are joined.
* `FloerLinks.Lattice.exists_reach_deep`: coarse paths lift through deep subsquares.
-/

open Grid.Cubical Relation

namespace FloerLinks.Lattice

/-- The subsquare in a given row and column of a subdivided square. -/
def subsquareAt (M : ℕ) (s : Square) (i j : ℕ) : Square :=
  ⟨match s.plane with
    | .xy => ⟨M * s.base.x + i, M * s.base.y + j, M * s.base.z⟩
    | .xz => ⟨M * s.base.x + i, M * s.base.y, M * s.base.z + j⟩
    | .yz => ⟨M * s.base.x, M * s.base.y + i, M * s.base.z + j⟩, s.plane⟩

/-- An index at least `w` away from both ends. -/
def IsDeep (M w i : ℕ) : Prop := w ≤ i ∧ i + w < M

/-- A subsquare at least `w` rows away from the four sides of its square. -/
def IsDeepSubsquare (M w : ℕ) (s f : Square) : Prop :=
  ∃ i j, IsDeep M w i ∧ IsDeep M w j ∧ f = subsquareAt M s i j

/-- Two subsquares of a square are next to each other in a row or a column. -/
def IsNextSubsquare (M : ℕ) (s f g : Square) : Prop :=
  ∃ i j i' j', i < M ∧ j < M ∧ i' < M ∧ j' < M ∧ f = subsquareAt M s i j ∧
    g = subsquareAt M s i' j' ∧
      ((i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i)))

/-- The subsquare at depth `d` in the `k`-th column on a side: the first Boolean says whether the
side ends the second index, the other whether it is the far end. -/
def columnAt (M : ℕ) (s : Square) (σ : Bool × Bool) (k d : ℕ) : Square :=
  subsquareAt M s (if σ.1 then k else if σ.2 then M - 1 - d else d)
    (if σ.1 then (if σ.2 then M - 1 - d else d) else k)

/-- The column is deep and a rank of subsquares does not grow along it inwards in a band of width
`w`. -/
def IsFallingColumn (M w : ℕ) (T : Square → ℕ) (s : Square) (σ : Bool × Bool) (k : ℕ) : Prop :=
  IsDeep M w k ∧ ∀ d < w, T (columnAt M s σ k (d + 1)) ≤ T (columnAt M s σ k d)

/-- A rank of subsquares keeps to bands of width `w` along the sides of the squares of `C`: it is
`0` at the deep ones and on every side does not grow along some column inwards. -/
structure IsBandRank (M w : ℕ) (C : Set Square) (T : Square → ℕ) : Prop where
  /-- The deep subsquares have rank `0`. -/
  deep : ∀ s ∈ C, ∀ f, IsDeepSubsquare M w s f → T f = 0
  /-- On every side the rank does not grow along some column inwards. -/
  column : ∀ s ∈ C, ∀ σ, ∃ k, IsFallingColumn M w T s σ k

variable {M w : ℕ} {s : Square}

/-- The subsquares by rows and columns. -/
theorem isSubsquare_iff_exists_subsquareAt (hM : 0 < M) {s' : Square} :
    IsSubsquare M s s' ↔ ∃ i j, i < M ∧ j < M ∧ s' = subsquareAt M s i j := by
  rw [← mem_subsquares hM]
  simp only [subsquares, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
    subsquareAt]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, e⟩ => ⟨i, j, hi, hj, e.symm⟩,
    fun ⟨i, j, hi, hj, e⟩ => ⟨i, j, ⟨hi, hj⟩, e.symm⟩⟩

/-- Neighbours subdivide their square. -/
theorem IsNextSubsquare.isSubsquare {f g : Square} (h : IsNextSubsquare M s f g) :
    IsSubsquare M s f ∧ IsSubsquare M s g := by
  obtain ⟨i, j, i', j', hi, hj, hi', hj', rfl, rfl, -⟩ := h
  exact ⟨(isSubsquare_iff_exists_subsquareAt (by omega)).2 ⟨i, j, hi, hj, rfl⟩,
    (isSubsquare_iff_exists_subsquareAt (by omega)).2 ⟨i', j', hi', hj', rfl⟩⟩

/-- A subsquare of a column subdivides its square. -/
theorem isSubsquare_columnAt (σ : Bool × Bool) {k d : ℕ} (hk : k < M) (hd : d < M) :
    IsSubsquare M s (columnAt M s σ k d) := by
  refine (isSubsquare_iff_exists_subsquareAt (by omega)).2 ⟨_, _, ?_, ?_, rfl⟩ <;>
    split_ifs <;> omega

/-- Steps along a column are steps between neighbours, both ways. -/
theorem isNextSubsquare_columnAt (σ : Bool × Bool) {k d : ℕ} (hk : k < M) (hd : d + 1 < M) :
    IsNextSubsquare M s (columnAt M s σ k d) (columnAt M s σ k (d + 1)) ∧
      IsNextSubsquare M s (columnAt M s σ k (d + 1)) (columnAt M s σ k d) := by
  refine ⟨⟨_, _, _, _, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩,
      ⟨_, _, _, _, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩⟩ <;>
    obtain ⟨_ | _, _ | _⟩ := σ <;> simp <;> omega

/-- Deep in, columns reach the deep subsquares. -/
theorem isDeepSubsquare_columnAt (σ : Bool × Bool) (hw : 2 * w < M) {k : ℕ}
    (hk : IsDeep M w k) : IsDeepSubsquare M w s (columnAt M s σ k w) := by
  unfold IsDeep at hk
  refine ⟨_, _, ?_, ?_, rfl⟩ <;> unfold IsDeep <;> split_ifs <;> omega

/-- **The deep subsquares of a square are joined.** -/
theorem reflTransGen_deep {Q : Square → Square → Prop}
    (hQ : ∀ f g, IsDeepSubsquare M w s f → IsDeepSubsquare M w s g → IsNextSubsquare M s f g →
      Q f g)
    {f g : Square} (hf : IsDeepSubsquare M w s f) (hg : IsDeepSubsquare M w s g) :
    ReflTransGen Q f g := by
  have both : ∀ i j i' j', IsDeep M w i → IsDeep M w j → IsDeep M w i' → IsDeep M w j' →
      ((i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i))) →
        Q (subsquareAt M s i j) (subsquareAt M s i' j') := fun i j i' j' hi hj hi' hj' h =>
    hQ _ _ ⟨i, j, hi, hj, rfl⟩ ⟨i', j', hi', hj', rfl⟩ ⟨i, j, i', j', by have := hi.2; omega,
      by have := hj.2; omega, by have := hi'.2; omega, by have := hj'.2; omega, rfl, rfl, h⟩
  have row : ∀ i, IsDeep M w i → ∀ j, IsDeep M w j →
      ReflTransGen Q (subsquareAt M s i j) (subsquareAt M s i w) ∧
        ReflTransGen Q (subsquareAt M s i w) (subsquareAt M s i j) := by
    intro i hi j hj
    obtain ⟨hwj, hj'⟩ := hj
    induction j, hwj using Nat.le_induction with
    | base => exact ⟨.refl, .refl⟩
    | succ j hwj ih =>
      have hjd : IsDeep M w j := ⟨hwj, by omega⟩
      have hjs : IsDeep M w (j + 1) := ⟨by omega, hj'⟩
      exact ⟨(ih (by omega)).1.head (both i _ i j hi hjs hi hjd (.inl ⟨rfl, .inr rfl⟩)),
        (ih (by omega)).2.tail (both i j i _ hi hjd hi hjs (.inl ⟨rfl, .inl rfl⟩))⟩
  have col : ∀ i, IsDeep M w i →
      ReflTransGen Q (subsquareAt M s i w) (subsquareAt M s w w) ∧
        ReflTransGen Q (subsquareAt M s w w) (subsquareAt M s i w) := by
    intro i hi
    obtain ⟨hwi, hi'⟩ := hi
    induction i, hwi using Nat.le_induction with
    | base => exact ⟨.refl, .refl⟩
    | succ i hwi ih =>
      have hid : IsDeep M w i := ⟨hwi, by omega⟩
      have his : IsDeep M w (i + 1) := ⟨by omega, hi'⟩
      have h₀ : IsDeep M w w := ⟨le_rfl, by omega⟩
      exact ⟨(ih (by omega)).1.head (both _ w i w his h₀ hid h₀ (.inr ⟨rfl, .inr rfl⟩)),
        (ih (by omega)).2.tail (both i w _ w hid h₀ his h₀ (.inr ⟨rfl, .inl rfl⟩))⟩
  obtain ⟨i, j, hi, hj, rfl⟩ := hf
  obtain ⟨i', j', hi', hj', rfl⟩ := hg
  exact (row i hi j hj).1.trans ((col i hi).1.trans ((col i' hi').2.trans (row i' hi' j' hj').2))

/-- A column that begins with rank `0` keeps it. -/
theorem IsFallingColumn.eq_zero {T : Square → ℕ} {σ : Bool × Bool} {k : ℕ}
    (hk : IsFallingColumn M w T s σ k) (h : T (columnAt M s σ k 0) = 0) {d : ℕ}
    (hd : d ≤ w) : T (columnAt M s σ k d) = 0 := by
  induction d with
  | zero => exact h
  | succ d ih =>
    have := hk.2 d (by omega)
    rw [ih (by omega)] at this
    omega

/-- **Paths lift through deep subsquares.**  Let steps between neighbours in a square be kept
if the rank `T` does not grow, let every coarse step have one between ends of falling columns
leaving at rank `0`, and every coarse start one at such an end.  Then the deep subsquares of every
square in coarse reach are in reach. -/
theorem exists_reach_deep (hw : 2 * w < M) {C : Set Square} {T : Square → ℕ}
    {P Q : Square → Square → Prop}
    {start₀ start : Square → Prop} (hP : ∀ s t, P s t → s ∈ C ∧ t ∈ C)
    (hnext : ∀ s ∈ C, ∀ f g, IsNextSubsquare M s f g → T g ≤ T f → Q f g)
    (hT : IsBandRank M w C T)
    (hstep : ∀ s t, P s t → ∃ σ τ k l, IsFallingColumn M w T s σ k ∧ IsFallingColumn M w T t τ l ∧
      T (columnAt M s σ k 0) = 0 ∧ Q (columnAt M s σ k 0) (columnAt M t τ l 0))
    (hstart : ∀ r, start₀ r → r ∈ C ∧ ∃ σ k, IsFallingColumn M w T r σ k ∧
      start (columnAt M r σ k 0))
    {r t : Square} (hr : start₀ r) (hrt : ReflTransGen P r t) {g : Square}
    (hg : IsDeepSubsquare M w t g) : ∃ f, start f ∧ ReflTransGen Q f g := by
  have deep : ∀ x ∈ C, ∀ a b, IsDeepSubsquare M w x a → IsDeepSubsquare M w x b →
      ReflTransGen Q a b := fun x hx a b ha hb =>
    reflTransGen_deep (fun f g _ hg h => hnext x hx f g h (by simp [hT.deep x hx g hg])) ha hb
  have enter : ∀ x ∈ C, ∀ σ k, IsFallingColumn M w T x σ k → ∀ d ≤ w,
      ReflTransGen Q (columnAt M x σ k 0) (columnAt M x σ k d) := fun x hx σ k hk d hd => by
    induction d with
    | zero => exact .refl
    | succ d ih =>
      exact (ih (by omega)).tail (hnext x hx _ _
        (isNextSubsquare_columnAt σ (by have := hk.1.2; omega) (by omega)).1
        (hk.2 d (by omega)))
  have leave : ∀ x ∈ C, ∀ σ k, IsFallingColumn M w T x σ k → T (columnAt M x σ k 0) = 0 →
      ∀ d ≤ w, ReflTransGen Q (columnAt M x σ k d) (columnAt M x σ k 0) :=
    fun x hx σ k hk h d hd => by
    induction d with
    | zero => exact .refl
    | succ d ih =>
      exact (ih (by omega)).head (hnext x hx _ _
        (isNextSubsquare_columnAt σ (by have := hk.1.2; omega) (by omega)).2
        (by simp [hk.eq_zero h (show d ≤ w by omega)]))
  induction hrt generalizing g with
  | refl =>
    obtain ⟨hrC, σ, k, hk, hs⟩ := hstart r hr
    exact ⟨_, hs, (enter r hrC σ k hk w le_rfl).trans
      (deep r hrC _ _ (isDeepSubsquare_columnAt σ hw hk.1) hg)⟩
  | @tail x y _ hxy ih =>
    obtain ⟨hxC, hyC⟩ := hP x y hxy
    obtain ⟨σ, τ, k, l, hk, hl, hkT, hstep'⟩ := hstep x y hxy
    obtain ⟨f, hf, hpath⟩ := ih (isDeepSubsquare_columnAt σ hw hk.1)
    exact ⟨f, hf, (((hpath.trans (leave x hxC σ k hk hkT w le_rfl)).tail hstep').trans
      (enter y hyC τ l hl w le_rfl)).trans (deep y hyC _ _ (isDeepSubsquare_columnAt τ hw hl.1) hg)⟩

end FloerLinks.Lattice
