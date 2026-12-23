import Canon.Lemmas.FurtherTheory.AbsorbingCells
import Canon.Lemmas.FurtherTheory.FdPartExamples

/-!
# Absorbing cells have adjoints

In the symmetric monoidal 3-category of absorbing cells of a commutative monoid with
`x + x = x` every 1-morphism and every 2-morphism has both adjoints: the cell with the same
element in the other direction, with unit and counit of the same element again. The six cells
that present these adjunctions are the images of cells of one model, the tables, in which only
two kinds of values occur.

## Main definitions and results

* `FurtherTheory.AbsorbingCells.Table`: the simplices of the model.
* `FurtherTheory.AbsorbingCells.admitsAdjoints_one_gamma`,
  `FurtherTheory.AbsorbingCells.admitsAdjoints_two_gamma`: the adjoints.
* `FurtherTheory.AbsorbingCells.isFullyDualizableCategory_gamma`: it is fully dualizable.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.AbsorbingCells

/-- A simplex of the model: for every interval in both directions whether it holds a cell that
is not an identity, and for every vertex of the first direction its parity. -/
@[ext]
structure Table (a b : ℕ) where
  /-- Whether the box holds a cell other than an identity. -/
  moves : Fin (a + 1) → Fin (a + 1) → Fin (b + 1) → Fin (b + 1) → Bool
  /-- The parity of a vertex. -/
  par : Fin (a + 1) → Bool
  moves_self : ∀ p u v, moves p p u v = false
  moves_trans : ∀ p q r u v, p ≤ q → q ≤ r → u ≤ v →
    moves p r u v = (moves p q u v || moves q r u v)
  moves_vert : ∀ p q u v w, p ≤ q → u ≤ v → v ≤ w →
    moves p q u w = (moves p q u v || moves p q v w)
  par_eq : ∀ p q u v, p ≤ q → u ≤ v → moves p q u v = false → par p = par q

variable {a b a' b' : ℕ}

/-- Restriction of a table along monotone maps of both directions. -/
def Table.reindex (ψ : Fin (a' + 1) →o Fin (a + 1)) (φ : Fin (b' + 1) →o Fin (b + 1))
    (t : Table a b) : Table a' b' where
  moves p q u v := t.moves (ψ p) (ψ q) (φ u) (φ v)
  par p := t.par (ψ p)
  moves_self _ _ _ := t.moves_self _ _ _
  moves_trans _ _ _ _ _ h h' h'' :=
    t.moves_trans _ _ _ _ _ (ψ.monotone h) (ψ.monotone h') (φ.monotone h'')
  moves_vert _ _ _ _ _ h h' h'' :=
    t.moves_vert _ _ _ _ _ (ψ.monotone h) (φ.monotone h') (φ.monotone h'')
  par_eq _ _ _ _ h h' := t.par_eq _ _ _ _ (ψ.monotone h) (φ.monotone h')

/-- The parity of the vertices of the chain of four. -/
abbrev parity : Fin 5 → Bool := ![false, true, false, true, false]

/-- The table through chains of vertices of `0, …, 4`, all with the same parities. -/
def Table.ofChains (ψ : Fin (b + 1) → Fin (a + 1) → Fin 5) (hψ : ∀ t, Monotone (ψ t))
    (hpar : ∀ t p, parity (ψ t p) = parity (ψ 0 p)) : Table a b where
  moves p q u v := decide (∃ t, u ⊓ v ≤ t ∧ t ≤ u ⊔ v ∧ ψ t p ≠ ψ t q)
  par p := parity (ψ 0 p)
  moves_self p u v := decide_eq_false fun ⟨_, _, _, h⟩ => h rfl
  moves_trans p q r u v hpq hqr _ := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨t, h₁, h₂, h⟩
      by_cases h' : ψ t p = ψ t q
      · exact Or.inr ⟨t, h₁, h₂, fun e => h (h'.trans e)⟩
      · exact Or.inl ⟨t, h₁, h₂, h'⟩
    · rintro (⟨t, h₁, h₂, h⟩ | ⟨t, h₁, h₂, h⟩) <;> refine ⟨t, h₁, h₂, fun e => h ?_⟩
      · exact le_antisymm (hψ t hpq) ((hψ t hqr).trans e.ge)
      · exact le_antisymm (hψ t hqr) (e.ge.trans (hψ t hpq))
  moves_vert p q u v w _ huv hvw := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, inf_eq_left.2 huv, sup_eq_right.2 huv,
      inf_eq_left.2 hvw, sup_eq_right.2 hvw, inf_eq_left.2 (huv.trans hvw),
      sup_eq_right.2 (huv.trans hvw)]
    constructor
    · rintro ⟨t, h₁, h₂, h⟩
      rcases le_total t v with h' | h'
      exacts [Or.inl ⟨t, h₁, h', h⟩, Or.inr ⟨t, h', h₂, h⟩]
    · rintro (⟨t, h₁, h₂, h⟩ | ⟨t, h₁, h₂, h⟩)
      exacts [⟨t, h₁, h₂.trans hvw, h⟩, ⟨t, huv.trans h₁, h₂, h⟩]
  par_eq p q u v _ _ h := by
    have h' : ψ u p = ψ u q := Decidable.byContradiction fun he =>
      of_decide_eq_false h ⟨u, inf_le_left, le_sup_left, he⟩
    rw [← hpar u p, h', hpar u q]

/-- The tables with a fixed number of intervals in the first direction. -/
def tableRow (a : ℕ) : SSet.{0} where
  obj b := Table a b.unop.len
  map φ := ↾Table.reindex OrderHom.id φ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The model: the bisimplicial space of tables. -/
def tableNerve : SimplicialObject (SimplicialObject SSet.{0}) where
  obj a := tableRow a.unop.len ⋙ discrete
  map θ := Functor.whiskerRight
    ({ app := fun _ => ↾Table.reindex θ.unop.toOrderHom OrderHom.id
       naturality := fun _ _ _ => rfl } : tableRow _ ⟶ tableRow _) discrete
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cell of the model through chains of vertices. -/
def cell (ψ : Fin (b + 1) → Fin (a + 1) → Fin 5) (hψ : ∀ t, Monotone (ψ t))
    (hpar : ∀ t p, parity (ψ t p) = parity (ψ 0 p)) :
    ((tableNerve _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  Table.ofChains ψ hψ hpar

/-- The table of a point of the model. -/
def tableOf (c : ((tableNerve _⦋a⦌) _⦋b⦌) _⦋0⦌) : Table a b := c

/-- Two points with the same entries are equal. -/
theorem tableExt {c c' : ((tableNerve _⦋a⦌) _⦋b⦌) _⦋0⦌}
    (h : (∀ p q u v, (tableOf c).moves p q u v = (tableOf c').moves p q u v) ∧
      ∀ p, (tableOf c).par p = (tableOf c').par p) : c = c' :=
  Table.ext (funext fun p => funext fun q => funext fun u => funext fun v => h.1 p q u v)
    (funext h.2)

/-- The chain of four cells between alternating vertices. -/
def fourChain : ((tableNerve _⦋4⦌) _⦋0⦌) _⦋0⦌ :=
  cell (fun _ => id) (fun _ => monotone_id) fun _ _ => rfl

/-- The chain of four presents an adjunction in the model. -/
theorem unitCounitCell_fourChain : UnitCounitCell tableNerve fourChain := by
  refine (unitCounitCell_iff_adjunctionArrows _).2 ?_
  have hT : triangleOf tableNerve fourChain 2 3 4 = triangleOf tableNerve fourChain 0 1 2 :=
    tableExt ⟨by decide, by decide⟩
  rw [hT]
  refine adjunctionArrows_of_edges tableNerve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (cell ![![3, 3, 4], ![1, 3, 4]] (by decide) (by decide))
    (cell ![![1, 2, 4], ![1, 2, 2]] (by decide) (by decide))
    (cell ![![0, 1, 1], ![0, 1, 3]] (by decide) (by decide))
    (cell ![![0, 2, 3], ![2, 2, 3]] (by decide) (by decide))
    (cell ![![3, 4], ![1, 4], ![1, 2]] (by decide) (by decide))
    (cell ![![0, 1], ![0, 3], ![2, 3]] (by decide) (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  exact tableExt ⟨by decide, by decide⟩

section Values

variable {M : Type} [AddCommMonoid M]

/-- The value of a table on a box, for elements given to the cells and to both parities. -/
def Table.value (t : Table a b) (w g g' : M) (p q : Fin (a + 1)) (u v : Fin (b + 1)) : M :=
  if t.moves p q u v then w else if t.par p then g' else g

variable {w g g' : M}

/-- Cutting in the first direction adds values. -/
theorem Table.value_trans (hM : ∀ x : M, x + x = x) (hg : w + g = w) (hg' : w + g' = w)
    (t : Table a b) {p q r : Fin (a + 1)} {u v : Fin (b + 1)} (h : p ≤ q) (h' : q ≤ r)
    (h'' : u ≤ v) :
    t.value w g g' p r u v = t.value w g g' p q u v + t.value w g g' q r u v := by
  simp only [Table.value, t.moves_trans p q r u v h h' h'']
  cases h₁ : t.moves p q u v
  · rw [← t.par_eq p q u v h h'' h₁]
    cases t.moves q r u v <;> cases t.par p <;> simp [hM, add_comm _ w, hg, hg']
  · cases t.moves q r u v <;> cases t.par q <;> simp [hM, hg, hg']

/-- Cutting in the second direction adds values. -/
theorem Table.value_vert (hM : ∀ x : M, x + x = x) (hg : w + g = w) (hg' : w + g' = w)
    (t : Table a b) {p q : Fin (a + 1)} {u v x : Fin (b + 1)} (h : p ≤ q) (h' : u ≤ v)
    (h'' : v ≤ x) :
    t.value w g g' p q u x = t.value w g g' p q u v + t.value w g g' p q v x := by
  simp only [Table.value, t.moves_vert p q u v x h h' h'']
  cases t.moves p q u v <;> cases t.moves p q v x <;> cases t.par p <;>
    simp [hM, add_comm _ w, hg, hg']

omit [AddCommMonoid M] in
/-- A point has the value of its parity. -/
theorem Table.value_self (t : Table a b) (p : Fin (a + 1)) (u v : Fin (b + 1)) :
    t.value w g g' p p u v = if t.par p then g' else g := by
  simp [Table.value, t.moves_self]

end Values

section Maps

/-- The three directions. -/
theorem eq_zero_or_one_or_two : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

variable {M : Type} [AddCommMonoid M] (hM : ∀ x : M, x + x = x)
include hM

/-- The index of 1-morphisms and 2-morphisms. -/
abbrev index (j : ℕ) (A B : SimplexCategory) : Fin 3 → SimplexCategory :=
  (cellIndexFunctor j 3).obj (A, B)

/-- The simplex of 1-morphisms and 2-morphisms of a table: its cells other than identities get
`w`. -/
def tableOne (w : M) {K : Fin 3 → SimplexCategory} (t : Table (K 0).len (K 1).len) :
    absorbing M K :=
  ⟨fun X => t.value w 0 0 (X.lo 0) (X.hi 0) (X.lo 1) (X.hi 1), by
    refine ⟨fun X i h0 hX => ?_, fun i X L R h₁ h₂ h₃ h₄ h₅ => ?_, fun i X X' hX hj => ?_⟩
    · obtain rfl : i = 0 := Fin.ext h0
      rw [hX, t.value_self, ite_self]
    · have hL := congrFun h₂
      have hR := congrFun h₃
      rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
      · rw [hL 0, hR 0, h₄ 1 (by decide), hL 1, h₅ 1 (by decide), hR 1, ← h₁]
        exact t.value_trans hM (add_zero w) (add_zero w) (hL 0 ▸ L.le 0)
          (hR 0 ▸ h₁.le.trans (R.le 0)) (X.le 1)
      · rw [hL 0, hR 0, h₄ 0 (by decide), h₅ 0 (by decide), hL 1, hR 1, ← h₁]
        exact t.value_vert hM (add_zero w) (add_zero w) (X.le 0) (hL 1 ▸ L.le 1)
          (hR 1 ▸ h₁.le.trans (R.le 1))
      · rw [hL 0, hR 0, h₄ 0 (by decide), h₅ 0 (by decide), hL 1, hR 1, h₄ 1 (by decide),
          h₅ 1 (by decide)]
        exact (hM _).symm
    · rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
      · rw [← (hj 0 le_rfl).1, ← (hj 0 le_rfl).2]
        have e : X.lo 0 = X.hi 0 := hX
        rw [← e, t.value_self, t.value_self]
      · rw [(hj 0 (by decide)).1, (hj 0 (by decide)).2, (hj 1 le_rfl).1, (hj 1 le_rfl).2]
      · rw [(hj 0 (by decide)).1, (hj 0 (by decide)).2, (hj 1 (by decide)).1,
          (hj 1 (by decide)).2]⟩

/-- The simplex of 2-morphisms and 3-morphisms of a table: in the one 1-morphism direction it
is zero on points, its cells other than identities get `w`, and its vertices `g` or `g'`. -/
def tableTwo {w g g' : M} (hg : w + g = w) (hg' : w + g' = w) {K : Fin 3 → SimplexCategory}
    (hK : (K 0).len = 1) (t : Table (K 1).len (K 2).len) : absorbing M K :=
  ⟨fun X => if X.lo 0 = X.hi 0 then 0 else
      t.value w g g' (X.lo 1) (X.hi 1) (X.lo 2) (X.hi 2), by
    refine ⟨fun X i h0 hX => ?_, fun i X L R h₁ h₂ h₃ h₄ h₅ => ?_, fun i X X' hX hj => ?_⟩
    · obtain rfl : i = 0 := Fin.ext h0
      exact if_pos hX
    · have hL := congrFun h₂
      have hR := congrFun h₃
      rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
      · rw [hL 1, hL 2, h₄ 1 (by decide), h₄ 2 (by decide), hR 1, hR 2, h₅ 1 (by decide),
          h₅ 2 (by decide), hL 0, hR 0, ← h₁]
        have l₁ : (X.lo 0 : ℕ) ≤ L.hi 0 := hL 0 ▸ L.le 0
        have l₂ : (L.hi 0 : ℕ) ≤ X.hi 0 := hR 0 ▸ h₁.le.trans (R.le 0)
        have l₃ : (X.hi 0 : ℕ) < (K 0).len + 1 := (X.hi 0).2
        by_cases e₁ : X.lo 0 = L.hi 0 <;> by_cases e₂ : L.hi 0 = X.hi 0
        · simp [e₁, e₂]
        · simp [e₁, e₂]
        · simp [← e₂, e₁]
        · exact absurd (Fin.ext (by
            have : (X.lo 0 : ℕ) ≠ L.hi 0 := fun h => e₁ (Fin.ext h)
            have : (L.hi 0 : ℕ) ≠ X.hi 0 := fun h => e₂ (Fin.ext h)
            omega) : X.lo 0 = L.hi 0) e₁
      · rw [hL 0, h₄ 0 (by decide), h₅ 0 (by decide), hR 0, hL 1, hR 1, h₄ 2 (by decide), hL 2,
          h₅ 2 (by decide), hR 2, ← h₁]
        split_ifs
        · exact (add_zero 0).symm
        · exact t.value_trans hM hg hg' (hL 1 ▸ L.le 1) (hR 1 ▸ h₁.le.trans (R.le 1)) (X.le 2)
      · rw [hL 0, h₄ 0 (by decide), h₅ 0 (by decide), hR 0, hL 1, hR 1, h₄ 1 (by decide),
          h₅ 1 (by decide), hL 2, hR 2, ← h₁]
        split_ifs
        · exact (add_zero 0).symm
        · exact t.value_vert hM hg hg' (X.le 1) (hL 2 ▸ L.le 2)
            (hR 2 ▸ h₁.le.trans (R.le 2))
    · rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
      · rw [← (hj 0 le_rfl).1, ← (hj 0 le_rfl).2]
        have e : X.lo 0 = X.hi 0 := hX
        rw [if_pos e, if_pos e]
      · rw [← (hj 0 (by decide)).1, ← (hj 0 (by decide)).2, ← (hj 1 le_rfl).1,
          ← (hj 1 le_rfl).2]
        have e : X.lo 1 = X.hi 1 := hX
        rw [← e, t.value_self, t.value_self]
      · rw [(hj 0 (by decide)).1, (hj 0 (by decide)).2, (hj 1 (by decide)).1,
          (hj 1 (by decide)).2, (hj 2 le_rfl).1, (hj 2 le_rfl).2]⟩

/-- The map of the model to the 1-morphisms and 2-morphisms of absorbing cells. -/
def mapOne (w : M) : tableNerve ⟶ ((gamma 3 M).obj (1 : ℕ)).cells 1 where
  app A :=
    { app := fun B => discrete.map (↾fun t => fun _ : Fin 1 =>
        tableOne hM w (K := index 1 A.unop B.unop) t)
      naturality := fun B B' φ => by
        ext Δ t
        refine funext fun a => Subtype.ext (funext fun X => ?_)
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rfl }
  naturality A A' θ := by
    ext B Δ t
    refine funext fun a => Subtype.ext (funext fun X => ?_)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl

/-- The map of the model to the 2-morphisms and 3-morphisms of absorbing cells. -/
def mapTwo {w g g' : M} (hg : w + g = w) (hg' : w + g' = w) :
    tableNerve ⟶ ((gamma 3 M).obj (1 : ℕ)).cells 2 where
  app A :=
    { app := fun B => discrete.map (↾fun t => fun _ : Fin 1 =>
        tableTwo hM hg hg' (K := index 2 A.unop B.unop) rfl t)
      naturality := fun B B' φ => by
        ext Δ t
        refine funext fun a => Subtype.ext (funext fun X => ?_)
        obtain rfl : a = 0 := Subsingleton.elim _ _
        rfl }
  naturality A A' θ := by
    ext B Δ t
    refine funext fun a => Subtype.ext (funext fun X => ?_)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl

end Maps

section Adjoints

variable {M : Type} [AddCommMonoid M]

/-- The box between two vertices. -/
abbrev boxOf {K : Fin 3 → SimplexCategory} (p q : GridVertex K) (h : ∀ i, p i ≤ q i) :
    GridBox K :=
  ⟨p, q, h⟩

/-- With `x + x = x` every 1-morphism of absorbing cells has both adjoints. -/
theorem admitsAdjoints_one_gamma (hM : ∀ x : M, x + x = x) :
    AdmitsAdjoints 1 ((gamma 3 M).obj (1 : ℕ)) := fun f => by
  let F : absorbing M (index 1 ⦋1⦌ ⦋0⦌) := f (0 : Fin 1)
  let w : M := F.1 (boxOf (fun _ => 0) (fun _ => Fin.last _) fun _ => Fin.zero_le _)
  have hdeg : ∀ (X : GridBox (index 1 ⦋1⦌ ⦋0⦌)) (i : Fin 3), i ≠ 0 → X.lo i = 0 ∧ X.hi i = 0 :=
    fun X i hi => by
      rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
      · exact absurd rfl hi
      all_goals exact ⟨Fin.fin_one_eq_zero _, Fin.fin_one_eq_zero _⟩
  have key : ∀ k : Fin 2,
      (((mapOne hM w).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgeOf tableNerve fourChain (if k = 0 then 1 else 2) (if k = 0 then 2 else 3)) = f :=
    fun k => funext fun a => by
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine Subtype.ext (funext fun (X : GridBox (index 1 ⦋1⦌ ⦋0⦌)) => ?_)
      have h₁ := hdeg X 1 (by decide)
      have h₂ := hdeg X 2 (by decide)
      have two : ∀ x : Fin ((index 1 ⦋1⦌ ⦋0⦌ 0).len + 1), x = 0 ∨ x = Fin.last _ :=
        (by decide : ∀ x : Fin 2, x = 0 ∨ x = Fin.last 1)
      have hle := X.le 0
      by_cases h0 : X.lo 0 = X.hi 0
      · refine Eq.trans ?_ (F.2.eq_zero X 0 rfl h0).symm
        refine Eq.trans (?_ : _ = Table.value
          (tableOf (edgeOf tableNerve fourChain (if k = 0 then 1 else 2) (if k = 0 then 2 else 3)))
          w 0 0 (X.lo 0) (X.lo 0) (X.lo 1) (X.hi 1)) ?_
        · exact congrArg (fun q => Table.value (tableOf (edgeOf tableNerve fourChain
            (if k = 0 then 1 else 2) (if k = 0 then 2 else 3))) w 0 0 (X.lo 0) q (X.lo 1)
              (X.hi 1)) h0.symm
        · exact (Table.value_self _ _ _ _).trans (ite_self _)
      · obtain ⟨hp, hq⟩ : X.lo 0 = 0 ∧ X.hi 0 = Fin.last _ := by
          rcases two (X.lo 0) with hp | hp <;> rcases two (X.hi 0) with hq | hq
          · exact absurd (hp.trans hq.symm) h0
          · exact ⟨hp, hq⟩
          · rw [hp, hq] at hle
            exact absurd hle (by decide : ¬ (Fin.last 1 ≤ (0 : Fin 2)))
          · exact absurd (hp.trans hq.symm) h0
        obtain rfl : X = boxOf (fun _ => 0) (fun _ => Fin.last _) fun _ => Fin.zero_le _ :=
          GridBox.ext (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hp, h₁.1, h₂.1])
            (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hq, h₁.2, h₂.2])
        fin_cases k <;> rfl
  have pair : AdmitsAdjoints.IsAdjointPair tableNerve
      (edgeOf tableNerve fourChain 1 2) (edgeOf tableNerve fourChain 2 3) :=
    ⟨_, unitCounitCell_fourChain, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩
  have h := exists_simplex_edges_map (mapOne hM w) (fun _ hω => UnitCounitCell.map _ hω)
    1 2 2 3 _ _ pair
  exact ⟨⟨_, key 1 ▸ h⟩, ⟨_, key 0 ▸ h⟩⟩

/-- With `x + x = x` every 2-morphism of absorbing cells has both adjoints. -/
theorem admitsAdjoints_two_gamma (hM : ∀ x : M, x + x = x) :
    AdmitsAdjoints 2 ((gamma 3 M).obj (1 : ℕ)) := fun f => by
  let F : absorbing M (index 2 ⦋1⦌ ⦋0⦌) := f (0 : Fin 1)
  let all : GridBox (index 2 ⦋1⦌ ⦋0⦌) :=
    boxOf (fun _ => 0) (fun _ => Fin.last _) fun _ => Fin.zero_le _
  let src : GridBox (index 2 ⦋1⦌ ⦋0⦌) := boxOf (fun _ => 0)
    (fun i => if i = 1 then 0 else Fin.last _) fun i => Fin.zero_le _
  let tgt : GridBox (index 2 ⦋1⦌ ⦋0⦌) := boxOf (fun i => if i = 1 then Fin.last _ else 0)
    (fun _ => Fin.last _) fun i => Fin.le_last _
  have hs : F.1 all + F.1 src = F.1 all := by
    rw [add_comm]
    exact (F.2.split 1 all src all (by rfl) rfl rfl (fun j hj => if_neg hj) fun _ _ => rfl).symm
  have ht : F.1 all + F.1 tgt = F.1 all :=
    (F.2.split 1 all all tgt (by rfl) rfl rfl (fun _ _ => rfl) fun j hj => if_neg hj).symm
  have hg : ∀ k : Fin 2, F.1 all + F.1 (if k = 0 then tgt else src) = F.1 all := fun k => by
    split_ifs
    exacts [ht, hs]
  have hg' : ∀ k : Fin 2, F.1 all + F.1 (if k = 0 then src else tgt) = F.1 all := fun k => by
    split_ifs
    exacts [hs, ht]
  have key : ∀ k : Fin 2,
      (((mapTwo hM (hg k) (hg' k)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (edgeOf tableNerve fourChain (if k = 0 then 1 else 2) (if k = 0 then 2 else 3)) = f :=
    fun k => funext fun a => by
      obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine Subtype.ext (funext fun (X : GridBox (index 2 ⦋1⦌ ⦋0⦌)) => ?_)
      have h₂ : X.lo 2 = 0 ∧ X.hi 2 = 0 :=
        ⟨Fin.fin_one_eq_zero _, Fin.fin_one_eq_zero _⟩
      have two : ∀ i : Fin 3, i ≠ 2 → ∀ x : Fin ((index 2 ⦋1⦌ ⦋0⦌ i).len + 1),
          x = 0 ∨ x = Fin.last _ := fun i hi => by
        rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
        · exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = Fin.last 1)
        · exact (by decide : ∀ x : Fin 2, x = 0 ∨ x = Fin.last 1)
        · exact absurd rfl hi
      by_cases h0 : X.lo 0 = X.hi 0
      · exact (if_pos h0).trans (F.2.eq_zero X 0 rfl h0).symm
      · have hle := X.le 0
        obtain ⟨hp, hq⟩ : X.lo 0 = 0 ∧ X.hi 0 = Fin.last _ := by
          rcases two 0 (by decide) (X.lo 0) with hp | hp <;>
            rcases two 0 (by decide) (X.hi 0) with hq | hq
          · exact absurd (hp.trans hq.symm) h0
          · exact ⟨hp, hq⟩
          · rw [hp, hq] at hle
            exact absurd hle (by decide : ¬ (Fin.last 1 ≤ (0 : Fin 2)))
          · exact absurd (hp.trans hq.symm) h0
        have hle := X.le 1
        rcases two 1 (by decide) (X.lo 1) with hp' | hp' <;>
          rcases two 1 (by decide) (X.hi 1) with hq' | hq'
        · obtain rfl : X = src := GridBox.ext (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hp, hp', h₂.1])
            (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hq, hq', h₂.2])
          obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
          · rfl
          · rfl
        · obtain rfl : X = all := GridBox.ext (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hp, hp', h₂.1])
            (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hq, hq', h₂.2])
          obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
          · rfl
          · rfl
        · rw [hp', hq'] at hle
          exact absurd hle (by decide : ¬ (Fin.last 1 ≤ (0 : Fin 2)))
        · obtain rfl : X = tgt := GridBox.ext (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hp, hp', h₂.1])
            (funext fun i => by
              rcases eq_zero_or_one_or_two i with rfl | rfl | rfl
              exacts [hq, hq', h₂.2])
          obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
          · rfl
          · rfl
  have pair : AdmitsAdjoints.IsAdjointPair tableNerve
      (edgeOf tableNerve fourChain 1 2) (edgeOf tableNerve fourChain 2 3) :=
    ⟨_, unitCounitCell_fourChain, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
      ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩
  exact ⟨⟨_, key 1 ▸ exists_simplex_edges_map (mapTwo hM (hg 1) (hg' 1))
      (fun _ hω => UnitCounitCell.map _ hω) 1 2 2 3 _ _ pair⟩,
    ⟨_, key 0 ▸ exists_simplex_edges_map (mapTwo hM (hg 0) (hg' 0))
      (fun _ hω => UnitCounitCell.map _ hω) 1 2 2 3 _ _ pair⟩⟩

/-- With `x + x = x` absorbing cells form a fully dualizable symmetric monoidal 3-category. -/
theorem isFullyDualizableCategory_gamma (hM : ∀ x : M, x + x = x) :
    IsFullyDualizableCategory (gamma 3 M) := by
  refine ⟨isSymmetricMonoidalComplete_gamma 3 M hM, fun _ => ?_, fun j hj hj' => ?_⟩
  · refine FdPartExamples.admitsAdjoints_of_degenerate fun f => ⟨fun _ => 0, ?_⟩
    exact funext fun a => Subtype.ext (funext fun X =>
      ((f a).2.eq_zero X 0 rfl (Subsingleton.elim (α := Fin 1) _ _)).trans rfl)
  · interval_cases j
    exacts [admitsAdjoints_one_gamma hM, admitsAdjoints_two_gamma hM]

/-- A nonzero element gives a 1-morphism and a 2-morphism with both adjoints that have no
inverse: no composite with one of them is an identity. -/
theorem exists_adjoints_no_inverse (hM : ∀ x : M, x + x = x) {a : M} (ha : a ≠ 0) (j : ℕ)
    (hj : j = 1 ∨ j = 2) :
    ∃ f, ((∃ l, AdmitsAdjoints.IsAdjointPair (((gamma 3 M).obj (1 : ℕ)).cells j) l f) ∧
        ∃ r, AdmitsAdjoints.IsAdjointPair (((gamma 3 M).obj (1 : ℕ)).cells j) f r) ∧
      ∀ (t : ((((((gamma 3 M).obj (1 : ℕ)).cells j) _⦋2⦌) _⦋0⦌) _⦋0⦌)) (x),
        ((((((gamma 3 M).obj (1 : ℕ)).cells j).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)) t = f →
          ((((((gamma 3 M).obj (1 : ℕ)).cells j).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)) t ≠
            degenerateSimplex (((gamma 3 M).obj (1 : ℕ)).cells j) 1 x := by
  have absorb : ∀ {y : M}, a + y = 0 → False := fun {y} e => ha <| by
    calc a = a + (a + y) := by rw [e, add_zero]
      _ = a + y := by rw [← add_assoc, hM]
      _ = 0 := e
  rcases hj with rfl | rfl
  · refine ⟨(((mapOne hM a).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeOf tableNerve fourChain 1 2), admitsAdjoints_one_gamma hM _, fun t x h₂ h₁ => ?_⟩
    let T : absorbing M (index 1 ⦋2⦌ ⦋0⦌) := t (0 : Fin 1)
    let box : ∀ (x : SimplexCategory) (p q : Fin (x.len + 1)), p ≤ q →
        GridBox (index 1 x ⦋0⦌) := fun x p q h =>
      boxOf (fun | ⟨0, _⟩ => p | ⟨1, _⟩ => (0 : Fin 1) | ⟨2, _⟩ => (0 : Fin 1))
        (fun | ⟨0, _⟩ => q | ⟨1, _⟩ => (0 : Fin 1) | ⟨2, _⟩ => (0 : Fin 1))
        (fun | ⟨0, _⟩ => h | ⟨1, _⟩ => le_refl (0 : Fin 1) | ⟨2, _⟩ => le_refl (0 : Fin 1))
    have hmap : ∀ (d : Fin 3) (p q : Fin 2) (h : p ≤ q),
        (box ⦋1⦌ p q h).map ((cellIndexFunctor 1 3).map
          ((SimplexCategory.δ d, 𝟙 ⦋0⦌) : (⦋1⦌, ⦋0⦌) ⟶ (⦋2⦌, ⦋0⦌))) =
          box ⦋2⦌ ((SimplexCategory.δ d).toOrderHom p) ((SimplexCategory.δ d).toOrderHom q)
            ((SimplexCategory.δ d).toOrderHom.monotone h) := fun d p q h =>
      GridBox.ext (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
        (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    have e₂ : T.1 (box ⦋2⦌ 0 1 (by decide)) = a :=
      (congrArg T.1 (hmap 2 0 1 (by decide))).symm.trans
        (congrFun (congrArg Subtype.val (congrFun h₂ (0 : Fin 1))) (box ⦋1⦌ 0 1 (by decide)))
    have e₁ : T.1 (box ⦋2⦌ 0 2 (by decide)) = 0 :=
      (congrArg T.1 (hmap 1 0 1 (by decide))).symm.trans
        ((congrFun (congrArg Subtype.val (congrFun h₁ (0 : Fin 1))) (box ⦋1⦌ 0 1 (by decide))).trans
          ((x (0 : Fin 1)).2.eq_zero _ 0 rfl (Subsingleton.elim (α := Fin 1) _ _)))
    have e := T.2.split 0 (box ⦋2⦌ 0 2 (by decide)) (box ⦋2⦌ 0 1 (by decide))
      (box ⦋2⦌ 1 2 (by decide)) rfl
      (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      (fun i hi => match i with | ⟨0, _⟩ => absurd rfl hi | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      (fun i hi => match i with | ⟨0, _⟩ => absurd rfl hi | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    rw [e₁, e₂] at e
    exact absorb e.symm
  · have hz : a + 0 = a := add_zero a
    refine ⟨(((mapTwo hM hz hz).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeOf tableNerve fourChain 1 2), admitsAdjoints_two_gamma hM _, fun t x h₂ h₁ => ?_⟩
    let T : absorbing M (index 2 ⦋2⦌ ⦋0⦌) := t (0 : Fin 1)
    let box : ∀ (x : SimplexCategory) (p q : Fin (x.len + 1)), p ≤ q →
        GridBox (index 2 x ⦋0⦌) := fun x p q h =>
      boxOf (fun | ⟨0, _⟩ => (0 : Fin 2) | ⟨1, _⟩ => p | ⟨2, _⟩ => (0 : Fin 1))
        (fun | ⟨0, _⟩ => (1 : Fin 2) | ⟨1, _⟩ => q | ⟨2, _⟩ => (0 : Fin 1))
        (fun | ⟨0, _⟩ => Fin.zero_le (1 : Fin 2) | ⟨1, _⟩ => h | ⟨2, _⟩ => le_refl (0 : Fin 1))
    have hmap : ∀ (d : Fin 3) (p q : Fin 2) (h : p ≤ q),
        (box ⦋1⦌ p q h).map ((cellIndexFunctor 2 3).map
          ((SimplexCategory.δ d, 𝟙 ⦋0⦌) : (⦋1⦌, ⦋0⦌) ⟶ (⦋2⦌, ⦋0⦌))) =
          box ⦋2⦌ ((SimplexCategory.δ d).toOrderHom p) ((SimplexCategory.δ d).toOrderHom q)
            ((SimplexCategory.δ d).toOrderHom.monotone h) := fun d p q h =>
      GridBox.ext (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
        (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
    have face₂ : ∀ (p q : Fin 2) (h : p ≤ q), T.1 (box ⦋2⦌ ((SimplexCategory.δ 2).toOrderHom p)
        ((SimplexCategory.δ 2).toOrderHom q) ((SimplexCategory.δ 2).toOrderHom.monotone h)) = _ :=
      fun p q h => (congrArg T.1 (hmap 2 p q h)).symm.trans
        (congrFun (congrArg Subtype.val (congrFun h₂ (0 : Fin 1))) (box ⦋1⦌ p q h))
    have face₁ : ∀ (p q : Fin 2) (h : p ≤ q), T.1 (box ⦋2⦌ ((SimplexCategory.δ 1).toOrderHom p)
        ((SimplexCategory.δ 1).toOrderHom q) ((SimplexCategory.δ 1).toOrderHom.monotone h)) =
          (x (0 : Fin 1)).1 (box ⦋0⦌ 0 0 le_rfl) :=
      fun p q h => (congrArg T.1 (hmap 1 p q h)).symm.trans
        ((congrFun (congrArg Subtype.val (congrFun h₁ (0 : Fin 1))) (box ⦋1⦌ p q h)).trans
          (congrArg (x (0 : Fin 1)).1 (GridBox.ext
            (funext fun i => match i with
              | ⟨0, _⟩ => rfl | ⟨1, _⟩ => Subsingleton.elim (α := Fin 1) _ _ | ⟨2, _⟩ => rfl)
            (funext fun i => match i with
              | ⟨0, _⟩ => rfl | ⟨1, _⟩ => Subsingleton.elim (α := Fin 1) _ _ | ⟨2, _⟩ => rfl))))
    have e₂ : T.1 (box ⦋2⦌ 0 1 (by decide)) = a := (face₂ 0 1 (by decide)).trans rfl
    have e₀ : T.1 (box ⦋2⦌ 0 0 le_rfl) = 0 := (face₂ 0 0 le_rfl).trans rfl
    have e₁ : T.1 (box ⦋2⦌ 0 2 (by decide)) = 0 :=
      (face₁ 0 1 (by decide)).trans ((face₁ 0 0 le_rfl).symm.trans e₀)
    have e := T.2.split 1 (box ⦋2⦌ 0 2 (by decide)) (box ⦋2⦌ 0 1 (by decide))
      (box ⦋2⦌ 1 2 (by decide)) rfl
      (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl)
      (fun i hi => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => absurd rfl hi | ⟨2, _⟩ => rfl)
      (fun i hi => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => absurd rfl hi | ⟨2, _⟩ => rfl)
    rw [e₁, e₂] at e
    exact absorb e.symm

end Adjoints

end FurtherTheory.AbsorbingCells
