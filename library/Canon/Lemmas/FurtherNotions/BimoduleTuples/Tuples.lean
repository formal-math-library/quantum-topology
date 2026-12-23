import Canon.InfinityCat.RegularBimodule
import Canon.Lemmas.InfinityCat.SpanDiagram.LevelTuples

/-!
# The tuples of an object as a bimodule over itself

Let `X` be an object of a category with a map `δ` to an object `P` and two maps `φ₁` and `φ₂`
back to `X` that `δ` is a section of, such as the diagonal and the projections of a product.  The
constant tuples of `X` on the doubles of the intervals `[n]` map to the tuples `(P, …, P, X)` of
`n` copies of `P` and a marked entry `X`, by the projections at mirrored cells, and these map to
the constant tuples of `P` by leaving out the marked entry.

## Main definitions

* `FurtherNotions.BimoduleTuples.pairTuples δ`: the tuples `(P, …, P, X)`.
* `FurtherNotions.BimoduleTuples.pairing`: the map from the constant tuples of `X` on the doubles.
* `FurtherNotions.BimoduleTuples.skipping`: the map to the constant tuples of `P`.
-/

universe v w

open CategoryTheory InfinityCat InfinityCat.PointedTuple Opposite

noncomputable section

namespace FurtherNotions.BimoduleTuples

variable {C : Type w} [Category.{v} C] {X P : C}

variable (X P) in
/-- The entry at a cell that is marked or not. -/
def entry : Bool → C
  | true => X
  | false => P

/-- The map back between the entries at two cells, the first of which is marked only if the second
is. -/
def back (δ : X ⟶ P) : ∀ b b' : Bool, b ≤ b' → (entry X P b' ⟶ entry X P b)
  | true, true, _ => 𝟙 X
  | false, true, _ => δ
  | false, false, _ => 𝟙 P
  | true, false, h => absurd h (by decide)

/-- The maps back compose. -/
theorem back_comp (δ : X ⟶ P) : ∀ (b b' b'' : Bool) (h : b ≤ b') (h' : b' ≤ b'')
    (h'' : b ≤ b''), back δ b' b'' h' ≫ back δ b b' h = back δ b b'' h''
  | true, true, true, _, _, _ => Category.id_comp _
  | false, true, true, _, _, _ => Category.id_comp _
  | false, false, true, _, _, _ => Category.comp_id _
  | false, false, false, _, _, _ => Category.id_comp _
  | true, false, _, h, _, _ => absurd h (by decide)
  | _, true, false, _, h, _ => absurd h (by decide)

/-- The map back from an entry to itself is the identity. -/
theorem back_self (δ : X ⟶ P) : ∀ (b : Bool) (h : b ≤ b), back δ b b h = 𝟙 _
  | true, _ => rfl
  | false, _ => rfl

/-- The number of a cell of an object of `Δ¹`: the interval of `[n]` that it is. -/
def cellNumber (a : DeltaN.{w} 1) (i : Fin (DeltaN.numCells a.shape)) : ℕ :=
  (DeltaN.cellEquiv a.shape).symm i 0

/-- The cells of an interval `[n]` are numbered below `n`. -/
theorem cellNumber_lt (a : DeltaN.{w} 1) (i : Fin (DeltaN.numCells a.shape)) :
    cellNumber a i < (a.shape 0).len :=
  ((DeltaN.cellEquiv a.shape).symm i 0).is_lt

/-- The image of a cell under the cut functor covers it. -/
theorem covers_of_cut_map {a b : (DeltaN.{w} 1)ᵒᵖ} (f : a ⟶ b)
    {i : Fin (DeltaN.numCells a.unop.shape)} {j : Fin (DeltaN.numCells b.unop.shape)}
    (h : (DeltaN.cut 1).map f i = some j) :
    DeltaN.valFn (f.unop 0) (cellNumber b.unop j) ≤ cellNumber a.unop i ∧
      cellNumber a.unop i + 1 ≤ DeltaN.valFn (f.unop 0) (cellNumber b.unop j + 1) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv a.unop.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv b.unop.shape).surjective j
  have h' := (DeltaN.cut_map_eq_some_iff f.unop c d).1 h 0
  rw [cellNumber, cellNumber, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨(DeltaN.valFn_eq (f.unop 0) (d 0).castSucc).trans_le h'.1,
    LE.le.trans_eq h'.2 (DeltaN.valFn_eq (f.unop 0) (d 0).succ).symm⟩

/-- The extended values of a map extended by the marked vertex. -/
theorem valFn_addTop {a b : SimplexCategory} (f : a ⟶ b) (k : ℕ) :
    DeltaN.valFn (SimplexCategory.addTop.map f) k =
      if k ≤ a.len then DeltaN.valFn f k else b.len + 1 := by
  refine (DeltaN.addTop_map_val f ⟨min k (a.len + 1), by omega⟩).trans ?_
  by_cases h : k ≤ a.len
  · rw [if_pos h, if_pos (by change min k (a.len + 1) ≤ a.len; omega)]
    exact congrArg (DeltaN.valFn f) (min_eq_left (by omega))
  · rw [if_neg h, if_neg (by change ¬ min k (a.len + 1) ≤ a.len; omega)]

/-- The extended values of a double below its end. -/
theorem valFn_doubleMap {a b : SimplexCategory} (f : a ⟶ b) {k : ℕ} (hk : k ≤ 2 * a.len + 1) :
    DeltaN.valFn (DeltaN.doubleMap f) k = if k ≤ a.len then DeltaN.valFn f k
      else 2 * b.len + 1 - DeltaN.valFn f (2 * a.len + 1 - k) :=
  (DeltaN.valFn_eq (DeltaN.doubleMap f) ⟨k, Nat.lt_succ_of_le hk⟩).trans
    (DeltaN.doubleMap_val f ⟨k, Nat.lt_succ_of_le hk⟩)

/-- The cell over the marked cell is marked. -/
theorem eq_len_of_covers {a b : SimplexCategory} (f : a ⟶ b) {j : ℕ} (hj : j < a.len + 1)
    (h : b.len + 1 ≤ DeltaN.valFn (SimplexCategory.addTop.map f) (j + 1)) : j = a.len := by
  rw [valFn_addTop] at h
  have := DeltaN.valFn_le f (j + 1)
  split_ifs at h <;> omega

/-- A cell of `[n + 1]` is marked if it is the last one. -/
def marked (a : DeltaN.{w} 1) (i : Fin (DeltaN.numCells (DeltaN.addMarked.obj a).shape)) : Bool :=
  decide (cellNumber (DeltaN.addMarked.obj a) i = (a.shape 0).len)

/-- A map of intervals that fixes the marked vertex carries marked cells to marked cells. -/
theorem marked_le {a b : (DeltaN.{w} 1)ᵒᵖ} (f : a ⟶ b)
    {i : Fin (DeltaN.numCells (DeltaN.addMarked.obj a.unop).shape)}
    {j : Fin (DeltaN.numCells (DeltaN.addMarked.obj b.unop).shape)}
    (h : (DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f i = some j) :
    marked a.unop i ≤ marked b.unop j := by
  obtain ⟨-, h₂⟩ := covers_of_cut_map (a := op (DeltaN.addMarked.obj a.unop))
    (b := op (DeltaN.addMarked.obj b.unop)) (DeltaN.addMarked.map f.unop).op h
  refine Bool.le_iff_imp.2 fun hi => decide_eq_true (eq_len_of_covers (f.unop 0)
    (cellNumber_lt (DeltaN.addMarked.obj b.unop) j) ?_)
  exact (congrArg (· + 1) (of_decide_eq_true hi).symm).trans_le h₂

/-- The tuples `(P, …, P, X)` of `n` copies of `P` and a marked entry `X`. -/
def pairTuples (δ : X ⟶ P) : (DeltaN.{w} 1)ᵒᵖ ⥤ PointedTuple C where
  obj a := ⟨(DeltaN.addMarked.op ⋙ DeltaN.cut 1).obj a, fun i => entry X P (marked a.unop i)⟩
  map f := ⟨(DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f, fun i j h => back δ _ _ (marked_le f h)⟩
  map_id a := Hom.ext' ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map_id a) fun i j hf hg => by
    obtain rfl : i = j := Option.some.inj hg
    exact back_self δ _ _
  map_comp {a b c} f g := Hom.ext' ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map_comp f g)
    fun i k hf hg => by
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 hg
      refine Eq.trans ?_ (Hom.comp_map _ _ hj hk hg).symm
      exact (back_comp δ _ _ _ _ _ _).symm

/-- The constant tuples of `X` on the doubles of the intervals. -/
abbrev doubleTuples (X : C) : (DeltaN.{w} 1)ᵒᵖ ⥤ PointedTuple C :=
  DeltaN.double.op ⋙ DeltaN.cut 1 ⋙ everywhere X

/-- The constant tuples of `P` on the intervals. -/
abbrev algebraTuples (P : C) : (DeltaN.{w} 1)ᵒᵖ ⥤ PointedTuple C :=
  DeltaN.cut 1 ⋙ everywhere P

/-- The map from an entry to `X` at the cell `c` of the double of `[n]`: a projection on each
half, and the identity in the middle. -/
def toSide (φ₁ φ₂ : P ⟶ X) (n c : ℕ) : ∀ b : Bool, entry X P b ⟶ X
  | true => 𝟙 X
  | false => if c < n then φ₁ else φ₂

/-- The maps to `X` commute with the maps back, at cells on the same side. -/
theorem back_toSide {δ : X ⟶ P} {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X)
    {n n' c c' : ℕ} : ∀ (b b' : Bool) (h : b ≤ b'), (b' = false → (c < n ↔ c' < n')) →
      back δ b b' h ≫ toSide φ₁ φ₂ n c b = toSide φ₁ φ₂ n' c' b'
  | true, true, _, _ => Category.id_comp _
  | false, true, _, _ => by
    change δ ≫ (if c < n then φ₁ else φ₂) = 𝟙 X
    split_ifs
    exacts [h₁, h₂]
  | false, false, _, h => by
    change 𝟙 P ≫ (if c < n then φ₁ else φ₂) = if c' < n' then φ₁ else φ₂
    rw [Category.id_comp, if_congr (h rfl) rfl rfl]
  | true, false, h, _ => absurd h (by decide)

/-- A map of doubles keeps the halves. -/
theorem lt_iff_of_covers {a b : SimplexCategory} (f : a ⟶ b) {i j : ℕ} (hj : j < 2 * a.len + 1)
    (hja : j ≠ a.len) (h₁ : DeltaN.valFn (DeltaN.doubleMap f) j ≤ i)
    (h₂ : i + 1 ≤ DeltaN.valFn (DeltaN.doubleMap f) (j + 1)) : i < b.len ↔ j < a.len := by
  rw [valFn_doubleMap f (by omega)] at h₁ h₂
  have := DeltaN.valFn_le f (j + 1)
  have := DeltaN.valFn_le f (2 * a.len + 1 - j)
  split_ifs at h₁ h₂ <;> omega

/-- The number of the cell that a cell of the double is paired to. -/
theorem cellNumber_pairing {a : (DeltaN.{w} 1)ᵒᵖ}
    {i : Fin (DeltaN.numCells (DeltaN.double.obj a.unop).shape)}
    {j : Fin (DeltaN.numCells (DeltaN.addMarked.obj a.unop).shape)}
    (h : DeltaN.pairing.app a i = some j) : cellNumber (DeltaN.addMarked.obj a.unop) j =
      min (cellNumber (DeltaN.double.obj a.unop) i)
        (2 * (a.unop.shape 0).len - cellNumber (DeltaN.double.obj a.unop) i) := by
  obtain rfl := Option.some.inj h
  exact congrArg (fun c : DeltaN.Cell (DeltaN.addMarked.obj a.unop).shape => (c 0 : ℕ))
    (Equiv.symm_apply_apply _ _)

/-- The projections at mirrored cells, from the constant tuples of `X` on the doubles to the tuples
`(P, …, P, X)`. -/
def pairing (δ : X ⟶ P) (φ₁ φ₂ : P ⟶ X) (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X) :
    doubleTuples X ⟶ pairTuples δ where
  app a := ⟨DeltaN.pairing.app a, fun i j _ => toSide φ₁ φ₂ (a.unop.shape 0).len
    (cellNumber (DeltaN.double.obj a.unop) i) (marked a.unop j)⟩
  naturality a b f := Hom.ext' (DeltaN.pairing.naturality f) fun i k hf hg => by
    obtain ⟨i', hi, hk⟩ := Option.bind_eq_some_iff.1
      (show ((DeltaN.double.op ⋙ DeltaN.cut 1).map f i).bind (DeltaN.pairing.app b) = some k
        from hf)
    obtain ⟨j, hj, hk'⟩ := Option.bind_eq_some_iff.1
      (show (DeltaN.pairing.app a i).bind ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f) = some k
        from hg)
    refine (Hom.comp_map _ _ hi hk hf).trans (Eq.trans ?_ (Hom.comp_map _ _ hj hk' hg).symm)
    refine (Category.comp_id _).trans (back_toSide h₁ h₂ _ _ (marked_le f hk') fun hb => ?_).symm
    obtain ⟨e₁, e₂⟩ := covers_of_cut_map (a := op (DeltaN.double.obj a.unop))
      (b := op (DeltaN.double.obj b.unop)) (DeltaN.double.map f.unop).op hi
    refine lt_iff_of_covers (f.unop 0) (cellNumber_lt (DeltaN.double.obj b.unop) i')
      (fun e => of_decide_eq_false hb ((cellNumber_pairing hk).trans ?_)) e₁ e₂
    exact (congrArg (fun x => min x (2 * (b.unop.shape 0).len - x)) e).trans
      (by
        change min (b.unop.shape 0).len (2 * (b.unop.shape 0).len - (b.unop.shape 0).len) = _
        omega)

/-- The marked cell is left out. -/
theorem marked_le_false {a : DeltaN.{w} 1}
    {i : Fin (DeltaN.numCells (DeltaN.addMarked.obj a).shape)} {j : Fin (DeltaN.numCells a.shape)}
    (h : (DeltaN.cut 1).map (DeltaN.skipMarked.app a).op i = some j) : marked a i ≤ false := by
  obtain ⟨-, h₂⟩ := covers_of_cut_map (a := op (DeltaN.addMarked.obj a)) (b := op a)
    (DeltaN.skipMarked.app a).op h
  refine Bool.le_iff_imp.2 fun hi => absurd (of_decide_eq_true hi) (Nat.ne_of_lt ?_)
  refine Nat.lt_of_succ_le (h₂.trans ?_)
  change (((Fin.last ((a.shape 0).len + 1)).succAbove
    ⟨min _ (a.shape 0).len, _⟩ : Fin ((a.shape 0).len + 1 + 1)) : ℕ) ≤ _
  rw [Fin.succAbove_last]
  exact min_le_right _ _

/-- The projections that leave out the marked entry. -/
def skipping (δ : X ⟶ P) : pairTuples δ ⟶ algebraTuples P where
  app a := ⟨(DeltaN.cut 1).map (DeltaN.skipMarked.app a.unop).op,
    fun i _ h => back δ (marked a.unop i) false (marked_le_false h)⟩
  naturality a b f := Hom.ext' (by
    exact ((DeltaN.cut 1).map_comp (DeltaN.addMarked.map f.unop).op _).symm.trans ((congrArg
      (fun g => (DeltaN.cut 1).map (Quiver.Hom.op g))
        (DeltaN.skipMarked.naturality f.unop).symm).trans
      ((DeltaN.cut 1).map_comp _ _))) fun i k hf hg => by
    obtain ⟨i', hi, hk⟩ := Option.bind_eq_some_iff.1
      (show ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f i).bind
        ((DeltaN.cut 1).map (DeltaN.skipMarked.app b.unop).op) = some k from hf)
    obtain ⟨j, hj, hk'⟩ := Option.bind_eq_some_iff.1
      (show ((DeltaN.cut 1).map (DeltaN.skipMarked.app a.unop).op i).bind ((DeltaN.cut 1).map f) =
        some k from hg)
    refine (Hom.comp_map _ _ hi hk hf).trans (Eq.trans ?_ (Hom.comp_map _ _ hj hk' hg).symm)
    exact (back_comp δ _ _ _ _ _ (marked_le_false hj)).trans (Category.id_comp _).symm

end FurtherNotions.BimoduleTuples

end
