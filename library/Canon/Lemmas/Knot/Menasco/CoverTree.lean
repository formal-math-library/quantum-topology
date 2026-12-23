/-
The two trees of the cover of a two-vertex square complex.
-/
import Canon.Lemmas.Knot.Menasco.Cover
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

/-!
# The trees of the cover and the centraliser of a diagonal

Contracting the black edges of the cover, or the white ones, gives a tree: the number of white,
respectively black, letters of a word is the distance from the base, and a vertex has one
neighbour nearer the base.  A vertex is determined by its images in the two trees.  An
automorphism that moves the base along two edges of different colours moves the images of the base
to neighbours, so that every vertex with this property has the images of a power of the
automorphism applied to the base.

## Main results

* `Knot.Menasco.DepthTree.exists_zpow_eq`: a bijection of a rooted tree that keeps adjacency and
  moves the root to a neighbour moves only the points of the orbit of the root to neighbours;
* `Knot.Menasco.SquareData.commute_of_commute_diagonal`: the centraliser of a diagonal is
  commutative.
-/

namespace Knot.Menasco

/-- A tree with a root, given by its adjacency, the distance from the root and, for every point,
the one neighbour nearer the root. -/
structure DepthTree (T : Type*) where
  /-- Adjacency. -/
  Adj : T → T → Prop
  /-- The distance from the root. -/
  depth : T → ℕ
  /-- The root. -/
  root : T
  symm : ∀ {x y}, Adj x y → Adj y x
  eq_root : ∀ {x}, depth x = 0 → x = root
  depth_root : depth root = 0
  step : ∀ {x y}, Adj x y → depth y = depth x + 1 ∨ depth x = depth y + 1
  exists_lower : ∀ {x}, 0 < depth x → ∃ y, Adj x y ∧ depth y + 1 = depth x
  lower_unique : ∀ {x y z}, Adj x y → Adj x z → depth y < depth x → depth z < depth x → y = z

namespace DepthTree

variable {T : Type*} (D : DepthTree T)

/-- A bijection that keeps adjacency and moves the root to a neighbour raises the distance from
the root by one at most. -/
theorem depth_apply_le (f : Equiv.Perm T) (hf : ∀ {x y}, D.Adj x y → D.Adj (f x) (f y))
    (h0 : D.Adj D.root (f D.root)) (x : T) : D.depth (f x) ≤ D.depth x + 1 := by
  induction h : D.depth x generalizing x with
  | zero =>
    rw [D.eq_root h]
    rcases D.step h0 with h' | h' <;> have := D.depth_root <;> omega
  | succ n ih =>
    obtain ⟨y, hxy, hy⟩ := D.exists_lower (x := x) (by omega)
    have := ih y (by omega)
    rcases D.step (hf hxy) with h' | h' <;> omega

/-- If a bijection that keeps adjacency moves the root to a neighbour, the points that it moves
to neighbours are the orbit of the root. -/
theorem exists_zpow_eq (f : Equiv.Perm T) (hf : ∀ {x y}, D.Adj x y → D.Adj (f x) (f y))
    (hf' : ∀ {x y}, D.Adj x y → D.Adj (f⁻¹ x) (f⁻¹ y)) (h0 : D.Adj D.root (f D.root)) {x : T}
    (hx : D.Adj x (f x)) : ∃ i : ℤ, x = (f ^ i) D.root := by
  classical
  -- the nearest point of the orbit of `x`
  have hne : ∃ r, ∃ i : ℤ, D.depth ((f ^ i) x) = r := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hne
  have hmin : ∀ j : ℤ, D.depth ((f ^ i) x) ≤ D.depth ((f ^ j) x) :=
    fun j => hi.trans_le (Nat.find_min' hne ⟨j, rfl⟩)
  have hadj : ∀ j : ℤ, D.Adj ((f ^ j) x) (f ((f ^ j) x)) := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ k ih =>
      rw [add_comm, zpow_one_add]
      exact hf ih
    | pred k ih =>
      have h := hf' ih
      rw [Equiv.Perm.inv_def] at h
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
      simpa [Equiv.Perm.inv_def] using h
  rcases Nat.eq_zero_or_pos (D.depth ((f ^ i) x)) with hr | hr
  · refine ⟨-i, ?_⟩
    rw [← D.eq_root hr, ← Equiv.Perm.mul_apply, ← zpow_add]
    simp
  -- else its neighbour nearer the root lies on the orbit as well
  exfalso
  set p := (f ^ i) x with hp
  obtain ⟨q, hpq, hq⟩ := D.exists_lower hr
  have hfp : D.depth (f p) = D.depth p + 1 := by
    have h1 : D.depth p ≤ D.depth ((f ^ (1 + i)) x) := hmin _
    rw [zpow_one_add] at h1
    change D.depth p ≤ D.depth (f p) at h1
    rcases D.step (show D.Adj p (f p) from hadj i) with h | h <;> omega
  have hfq : f q = p := by
    refine D.lower_unique (hf hpq) (D.symm (hadj i)) ?_ (by omega)
    have := D.depth_apply_le f hf h0 q
    omega
  have h2 : D.depth p ≤ D.depth ((f ^ (-1 + i)) x) := hmin _
  have e : f⁻¹ p = q := by rw [← hfq]; simp
  rw [zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ← hp, e] at h2
  omega

end DepthTree

namespace SquareData

variable {H V K : Type*} (S : SquareData H V K)

/-- The number of white letters. -/
def numWhite {H V : Type*} : List (H ⊕ V) → ℕ
  | [] => 0
  | .inl _ :: w => numWhite w + 1
  | .inr _ :: w => numWhite w

/-- The number of black letters. -/
def numBlack {H V : Type*} : List (H ⊕ V) → ℕ
  | [] => 0
  | .inl _ :: w => numBlack w
  | .inr _ :: w => numBlack w + 1

/-- A black edge keeps the number of white letters. -/
theorem numWhite_stepV (b : V) (w : List (H ⊕ V)) : numWhite (S.stepV b w) = numWhite w := by
  induction w generalizing b with
  | nil => rfl
  | cons x v ih =>
    rcases x with a | b'
    · simp only [stepV]
      split <;> simp [numWhite, ih]
    · simp only [stepV]
      split <;> simp [numWhite]

/-- A white edge keeps the number of black letters. -/
theorem numBlack_stepH (a : H) (w : List (H ⊕ V)) : numBlack (stepH a w) = numBlack w := by
  rcases w with _ | ⟨a' | b', v⟩ <;> simp only [stepH]
  · rfl
  · split <;> simp [numBlack]
  · rfl

/-- A white edge changes the number of white letters by one. -/
theorem numWhite_stepH (a : H) (w : List (H ⊕ V)) :
    numWhite (stepH a w) = numWhite w + 1 ∨ numWhite w = numWhite (stepH a w) + 1 := by
  rcases w with _ | ⟨a' | b', v⟩ <;> simp only [stepH]
  · exact .inl rfl
  · split <;> simp [numWhite]
  · exact .inl rfl

/-- A black edge changes the number of black letters by one. -/
theorem numBlack_stepV (b : V) (w : List (H ⊕ V)) :
    numBlack (S.stepV b w) = numBlack w + 1 ∨ numBlack w = numBlack (S.stepV b w) + 1 := by
  induction w generalizing b with
  | nil => exact .inl rfl
  | cons x v ih =>
    rcases x with a | b'
    · simp only [stepV]
      split
      · simp only [numBlack]
        exact ih _
      · exact .inl rfl
    · simp only [stepV]
      split <;> simp [numBlack]

/-- The vertices with one image in the tree of white edges. -/
def WhiteTree : Type _ := Quot fun w w' : S.Vertex => ∃ b, S.step (.inr b) w = w'

/-- The vertices with one image in the tree of black edges. -/
def BlackTree : Type _ := Quot fun w w' : S.Vertex => ∃ a, S.step (.inl a) w = w'

/-- The vertex before the last white edge of a word, in the tree of white edges. -/
noncomputable def parentW : List (H ⊕ V) → S.WhiteTree
  | [] => Quot.mk _ S.base
  | .inl _ :: v => Quot.mk _ (S.walkTo v S.base)
  | .inr _ :: v => parentW v

/-- The vertex before the last black edge of a word, in the tree of black edges. -/
noncomputable def parentB : List (H ⊕ V) → S.BlackTree
  | [] => Quot.mk _ S.base
  | .inr _ :: v => Quot.mk _ (S.walkTo v S.base)
  | .inl _ :: v => parentB v

/-- A black move does not change the parent in the tree of white edges. -/
theorem parentW_stepV (b : V) (w : List (H ⊕ V)) :
    S.parentW (S.stepV b w) = S.parentW w := by
  rcases w with _ | ⟨a | b', v⟩
  · rfl
  · cases hc : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
    | none => simp only [stepV, hc]; rfl
    | some k =>
      rw [S.stepV_inl_of_corner hc]
      simp only [parentW]
      rw [S.walkTo_stepV (S.bl (S.nw k)) v (t := S.base) rfl]
      exact (Quot.sound ⟨_, rfl⟩).symm
  · simp only [stepV]
    split <;> rfl

/-- A white move does not change the parent in the tree of black edges. -/
theorem parentB_stepH (a : H) (w : List (H ⊕ V)) : S.parentB (stepH a w) = S.parentB w := by
  rcases w with _ | ⟨a' | b', v⟩ <;> simp only [stepH]
  · rfl
  · split <;> rfl
  · rfl

/-- A white move towards the base leads to the parent in the tree of white edges. -/
theorem mk_eq_parentW {a : H} {w : S.Vertex}
    (h : numWhite (S.step (.inl a) w).1 < numWhite w.1) :
    Quot.mk _ (S.step (.inl a) w) = S.parentW w.1 := by
  obtain ⟨w, hw⟩ := w
  change numWhite (stepH a w) < numWhite w at h
  rcases w with _ | ⟨a' | b', v⟩
  · simp [stepH, numWhite] at h
  · by_cases h' : a' = a
    · simp only [parentW]
      refine congrArg _ (Subtype.ext ?_)
      rw [S.walkTo_base hw.1]
      show stepH a (Sum.inl a' :: v) = v
      simp [stepH, h']
    · simp [stepH, h', numWhite] at h
  · simp [stepH, numWhite] at h

/-- A black move towards the base leads to the parent in the tree of black edges. -/
theorem mk_eq_parentB {b : V} {w : S.Vertex}
    (h : numBlack (S.step (.inr b) w).1 < numBlack w.1) :
    Quot.mk _ (S.step (.inr b) w) = S.parentB w.1 := by
  obtain ⟨w, hw⟩ := w
  change numBlack (S.stepV b w) < numBlack w at h
  induction w generalizing b with
  | nil => simp [stepV, numBlack] at h
  | cons x v ih =>
    rcases x with a | b'
    · cases hc : S.corner (wordSide (Sum.inl a :: v : List (H ⊕ V))) a b with
      | none => simp [stepV, hc, numBlack] at h
      | some k =>
        rw [S.stepV_inl_of_corner hc] at h
        simp only [numBlack] at h
        refine Eq.trans (Quot.sound ⟨S.wh (S.nb k), ?_⟩) (ih hw.1 h)
        refine Subtype.ext ?_
        show stepH (S.wh (S.nb k)) (S.stepV b (Sum.inl a :: v)) = S.stepV (S.bl (S.nw k)) v
        rw [S.stepV_inl_of_corner hc]
        simp [stepH]
    · by_cases h' : b' = b
      · simp only [parentB]
        refine congrArg _ (Subtype.ext ?_)
        rw [S.walkTo_base hw.1]
        show S.stepV b (Sum.inr b' :: v) = v
        simp [stepV, h']
      · simp [stepV, h', numBlack] at h

/-- A vertex without white letters lies over the root of the tree of white edges. -/
theorem mk_eq_base_of_numWhite {w : List (H ⊕ V)} (h : numWhite w = 0) :
    (Quot.mk _ (S.walkTo w S.base) : S.WhiteTree) = Quot.mk _ S.base := by
  induction w with
  | nil => rfl
  | cons x v ih =>
    rcases x with a | b
    · simp [numWhite] at h
    · exact (Quot.sound ⟨b, rfl⟩).symm.trans (ih h)

/-- A vertex without black letters lies over the root of the tree of black edges. -/
theorem mk_eq_base_of_numBlack {w : List (H ⊕ V)} (h : numBlack w = 0) :
    (Quot.mk _ (S.walkTo w S.base) : S.BlackTree) = Quot.mk _ S.base := by
  induction w with
  | nil => rfl
  | cons x v ih =>
    rcases x with a | b
    · exact (Quot.sound ⟨a, rfl⟩).symm.trans (ih h)
    · simp [numBlack] at h

/-- A word with white letters has a white edge towards the base somewhere over its image in the
tree of white edges. -/
theorem exists_lowerW {w : List (H ⊕ V)} (hw : S.IsNormal w) (h : 0 < numWhite w) :
    ∃ (u : S.Vertex) (a : H), (Quot.mk _ u : S.WhiteTree) = Quot.mk _ (S.walkTo w S.base) ∧
      numWhite (S.step (.inl a) u).1 + 1 = numWhite w := by
  induction w with
  | nil => simp [numWhite] at h
  | cons x v ih =>
    rcases x with a | b
    · refine ⟨S.walkTo (.inl a :: v) S.base, a, rfl, ?_⟩
      show numWhite (stepH a (S.walkTo (.inl a :: v) S.base).1) + 1 = _
      rw [S.walkTo_base hw]
      simp [stepH, numWhite]
    · obtain ⟨u, a, hu, hn⟩ := ih hw.1 h
      exact ⟨u, a, hu.trans (Quot.sound ⟨b, rfl⟩), hn⟩

/-- A word with black letters has a black edge towards the base somewhere over its image in the
tree of black edges. -/
theorem exists_lowerB {w : List (H ⊕ V)} (hw : S.IsNormal w) (h : 0 < numBlack w) :
    ∃ (u : S.Vertex) (b : V), (Quot.mk _ u : S.BlackTree) = Quot.mk _ (S.walkTo w S.base) ∧
      numBlack (S.step (.inr b) u).1 + 1 = numBlack w := by
  induction w with
  | nil => simp [numBlack] at h
  | cons x v ih =>
    rcases x with a | b
    · obtain ⟨u, b, hu, hn⟩ := ih hw.1 h
      exact ⟨u, b, hu.trans (Quot.sound ⟨a, rfl⟩), hn⟩
    · refine ⟨S.walkTo (.inr b :: v) S.base, b, rfl, ?_⟩
      show numBlack (S.stepV b (S.walkTo (.inr b :: v) S.base).1) + 1 = _
      rw [S.walkTo_base hw]
      simp [stepV, numBlack]

/-- The tree of white edges of the cover. -/
noncomputable def whiteTree : DepthTree S.WhiteTree where
  Adj x y := ∃ (w : S.Vertex) (a : H), Quot.mk _ w = x ∧ Quot.mk _ (S.step (.inl a) w) = y
  depth := Quot.lift (fun w => numWhite w.1) fun w w' ⟨b, h⟩ => by
    rw [← h]
    exact (S.numWhite_stepV b w.1).symm
  root := Quot.mk _ S.base
  symm := fun ⟨w, a, h, h'⟩ => ⟨S.step (.inl a) w, a, h', by rw [S.step_step, h]⟩
  eq_root {x} h := by
    induction x using Quot.ind with
    | mk w =>
      have := S.mk_eq_base_of_numWhite (w := w.1) h
      rwa [show S.walkTo w.1 S.base = w from Subtype.ext (S.walkTo_base w.2)] at this
  depth_root := rfl
  step := by
    rintro x y ⟨w, a, rfl, rfl⟩
    exact numWhite_stepH a w.1
  exists_lower {x} h := by
    induction x using Quot.ind with
    | mk w =>
      obtain ⟨u, a, hu, hn⟩ := S.exists_lowerW w.2 h
      rw [show S.walkTo w.1 S.base = w from Subtype.ext (S.walkTo_base w.2)] at hu
      exact ⟨_, ⟨u, a, hu, rfl⟩, hn⟩
  lower_unique := by
    rintro x y z ⟨w, a, rfl, rfl⟩ ⟨w', a', he, rfl⟩ hy hz
    have key : S.parentW w'.1 = S.parentW w.1 := congrArg
      (Quot.lift (fun w : S.Vertex => S.parentW w.1) fun u u' ⟨b, h⟩ => by
        rw [← h]
        exact (S.parentW_stepV b u.1).symm) he
    rw [S.mk_eq_parentW hy, S.mk_eq_parentW (w := w') (a := a'), key]
    rw [← he] at hz
    exact hz

/-- The tree of black edges of the cover. -/
noncomputable def blackTree : DepthTree S.BlackTree where
  Adj x y := ∃ (w : S.Vertex) (b : V), Quot.mk _ w = x ∧ Quot.mk _ (S.step (.inr b) w) = y
  depth := Quot.lift (fun w => numBlack w.1) fun w w' ⟨a, h⟩ => by
    rw [← h]
    exact (numBlack_stepH a w.1).symm
  root := Quot.mk _ S.base
  symm := fun ⟨w, b, h, h'⟩ => ⟨S.step (.inr b) w, b, h', by rw [S.step_step, h]⟩
  eq_root {x} h := by
    induction x using Quot.ind with
    | mk w =>
      have := S.mk_eq_base_of_numBlack (w := w.1) h
      rwa [show S.walkTo w.1 S.base = w from Subtype.ext (S.walkTo_base w.2)] at this
  depth_root := rfl
  step := by
    rintro x y ⟨w, b, rfl, rfl⟩
    exact S.numBlack_stepV b w.1
  exists_lower {x} h := by
    induction x using Quot.ind with
    | mk w =>
      obtain ⟨u, b, hu, hn⟩ := S.exists_lowerB w.2 h
      rw [show S.walkTo w.1 S.base = w from Subtype.ext (S.walkTo_base w.2)] at hu
      exact ⟨_, ⟨u, b, hu, rfl⟩, hn⟩
  lower_unique := by
    rintro x y z ⟨w, b, rfl, rfl⟩ ⟨w', b', he, rfl⟩ hy hz
    have key : S.parentB w'.1 = S.parentB w.1 := congrArg
      (Quot.lift (fun w : S.Vertex => S.parentB w.1) fun u u' ⟨a, h⟩ => by
        rw [← h]
        exact (S.parentB_stepH a u.1).symm) he
    rw [S.mk_eq_parentB hy, S.mk_eq_parentB (w := w') (b := b'), key]
    rw [← he] at hz
    exact hz

/-- Only the base lies over the roots of both trees. -/
theorem eq_base_of_mk_eq {w : S.Vertex}
    (hW : (Quot.mk _ w : S.WhiteTree) = Quot.mk _ S.base)
    (hB : (Quot.mk _ w : S.BlackTree) = Quot.mk _ S.base) : w = S.base := by
  have h1 : numWhite w.1 = 0 := congrArg S.whiteTree.depth hW
  have h2 : numBlack w.1 = 0 := congrArg S.blackTree.depth hB
  obtain ⟨w, hw⟩ := w
  rcases w with _ | ⟨a | b, v⟩
  · rfl
  · simp [numWhite] at h1
  · simp [numBlack] at h2

section Action

variable {G : Type*} [Group G] [MulAction G S.Vertex]

/-- **The centraliser of a diagonal is commutative.**  Let a group act on the cover, commuting
with the edges, so that only the identity fixes the base.  If an element moves the base along a
white and a black edge, the elements that commute with it commute with one another. -/
theorem commute_of_commute_diagonal (hG : ∀ (g : G) x w, g • S.step x w = S.step x (g • w))
    (hfree : ∀ g : G, g • S.base = S.base → g = 1) {m : G} {a : H} {b : V}
    (hm : m • S.base = S.step (.inr b) (S.step (.inl a) S.base)) {g g' : G} (hg : Commute g m)
    (hg' : Commute g' m) : Commute g g' := by
  -- the action on the two trees
  let actW : G → S.WhiteTree → S.WhiteTree := fun h => Quot.map (h • ·)
    fun w w' ⟨c, e⟩ => ⟨c, by rw [← e, hG]⟩
  let actB : G → S.BlackTree → S.BlackTree := fun h => Quot.map (h • ·)
    fun w w' ⟨c, e⟩ => ⟨c, by rw [← e, hG]⟩
  have hW1 : ∀ x, actW 1 x = x := Quot.ind fun w => congrArg (Quot.mk _) (one_smul G w)
  have hB1 : ∀ x, actB 1 x = x := Quot.ind fun w => congrArg (Quot.mk _) (one_smul G w)
  have hWm : ∀ h h' x, actW (h * h') x = actW h (actW h' x) := fun h h' =>
    Quot.ind fun w => congrArg (Quot.mk _) (mul_smul h h' w)
  have hBm : ∀ h h' x, actB (h * h') x = actB h (actB h' x) := fun h h' =>
    Quot.ind fun w => congrArg (Quot.mk _) (mul_smul h h' w)
  let pW : G →* Equiv.Perm S.WhiteTree :=
    { toFun := fun h => ⟨actW h, actW h⁻¹, fun x => by rw [← hWm, inv_mul_cancel, hW1],
        fun x => by rw [← hWm, mul_inv_cancel, hW1]⟩
      map_one' := Equiv.ext hW1
      map_mul' := fun h h' => Equiv.ext (hWm h h') }
  let pB : G →* Equiv.Perm S.BlackTree :=
    { toFun := fun h => ⟨actB h, actB h⁻¹, fun x => by rw [← hBm, inv_mul_cancel, hB1],
        fun x => by rw [← hBm, mul_inv_cancel, hB1]⟩
      map_one' := Equiv.ext hB1
      map_mul' := fun h h' => Equiv.ext (hBm h h') }
  have hWadj : ∀ h {x y}, S.whiteTree.Adj x y → S.whiteTree.Adj (pW h x) (pW h y) := by
    rintro h x y ⟨w, c, rfl, rfl⟩
    exact ⟨h • w, c, rfl, congrArg (Quot.mk _) (hG h (.inl c) w).symm⟩
  have hBadj : ∀ h {x y}, S.blackTree.Adj x y → S.blackTree.Adj (pB h x) (pB h y) := by
    rintro h x y ⟨w, c, rfl, rfl⟩
    exact ⟨h • w, c, rfl, congrArg (Quot.mk _) (hG h (.inr c) w).symm⟩
  have hmW : S.whiteTree.Adj (Quot.mk _ S.base) (pW m (Quot.mk _ S.base)) := by
    refine ⟨S.base, a, rfl, Eq.trans ?_ (congrArg (Quot.mk _) hm).symm⟩
    exact Quot.sound ⟨b, rfl⟩
  have hmB : S.blackTree.Adj (Quot.mk _ S.base) (pB m (Quot.mk _ S.base)) :=
    ⟨S.step (.inl a) S.base, b, (Quot.sound ⟨a, rfl⟩).symm, (congrArg (Quot.mk _) hm).symm⟩
  -- the images of the base under the centraliser
  have key : ∀ h : G, Commute h m → ∃ i j : ℤ,
      pW h (Quot.mk _ S.base) = pW (m ^ i) (Quot.mk _ S.base) ∧
        pB h (Quot.mk _ S.base) = pB (m ^ j) (Quot.mk _ S.base) := by
    intro h hh
    have hW : S.whiteTree.Adj (pW h (Quot.mk _ S.base)) (pW m (pW h (Quot.mk _ S.base))) := by
      have e := hWadj h hmW
      have c : ∀ o, pW h (pW m o) = pW m (pW h o) := fun o => by
        have h2 := DFunLike.congr_fun (congrArg pW hh.eq) o
        rw [map_mul, map_mul] at h2
        exact h2
      exact c _ ▸ e
    have hB : S.blackTree.Adj (pB h (Quot.mk _ S.base)) (pB m (pB h (Quot.mk _ S.base))) := by
      have e := hBadj h hmB
      have c : ∀ o, pB h (pB m o) = pB m (pB h o) := fun o => by
        have h2 := DFunLike.congr_fun (congrArg pB hh.eq) o
        rw [map_mul, map_mul] at h2
        exact h2
      exact c _ ▸ e
    obtain ⟨i, hi⟩ := S.whiteTree.exists_zpow_eq (pW m) (hWadj m)
      (fun {x y} e => by rw [← map_inv]; exact hWadj _ e) hmW hW
    obtain ⟨j, hj⟩ := S.blackTree.exists_zpow_eq (pB m) (hBadj m)
      (fun {x y} e => by rw [← map_inv]; exact hBadj _ e) hmB hB
    exact ⟨i, j, by rw [hi, map_zpow]; rfl, by rw [hj, map_zpow]; rfl⟩
  obtain ⟨i, j, hi, hj⟩ := key g hg
  obtain ⟨i', j', hi', hj'⟩ := key g' hg'
  -- both products move the base to the same images
  have hc : ∀ {T : Type _} (p : G →* Equiv.Perm T) (o : T) (i i' : ℤ),
      p g o = p (m ^ i) o → p g' o = p (m ^ i') o → p ((g' * g)⁻¹ * (g * g')) o = o := by
    intro T p o i i' e e'
    have e1 : p (g * g') o = p (m ^ (i + i')) o := by
      rw [map_mul, Equiv.Perm.mul_apply, e', ← Equiv.Perm.mul_apply, ← map_mul,
        (hg.zpow_right i').eq, map_mul, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← map_mul,
        ← zpow_add, add_comm]
    have e2 : p (g' * g) o = p (m ^ (i + i')) o := by
      rw [map_mul, Equiv.Perm.mul_apply, e, ← Equiv.Perm.mul_apply, ← map_mul,
        (hg'.zpow_right i).eq, map_mul, Equiv.Perm.mul_apply, e', ← Equiv.Perm.mul_apply,
        ← map_mul, ← zpow_add]
    rw [map_mul, Equiv.Perm.mul_apply, e1, ← e2, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have h1 := hfree _ (S.eq_base_of_mk_eq (hc pW _ i i' hi hi') (hc pB _ j j' hj hj'))
  exact (inv_mul_eq_one.1 h1).symm

end Action

end SquareData

end Knot.Menasco
