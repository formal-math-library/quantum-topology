import Canon.Lemmas.InfinityCat.NerveChainInsertion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# Inner anodyne extensions from pushes between levels

A category `E` is graded by levels `0, …, n`, arrows going up.  Every object of level `j` has a
push to level `j + 1`, initial among the arrows from it to levels above `j`; for the objects of a
distinguished class, called null, the push collapses to a null object, initially among its
arrows to null objects.  If `j + 1 < n` then the chains that miss a level other than `j + 1`,
together with the chains of null objects, include into the nerve of `E` by an inner anodyne
extension.

For `E` the category of semi-inert maps of pointed finite sets over a simplex, the levels are
pushed by pushouts.  So maps out of it extend over inner horns, with the values at null maps
given, and modules over commutative algebras form inner fibrations (compare Lurie, Higher
Algebra, Theorem 3.3.3.9, proved there with flat inner fibrations).

## Main results

* `InfinityCat.LevelPush.innerAnodyneExtensions_given`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat

variable {E : Type u} [Category.{v} E] {n : ℕ}

/-- Pushes from the level `j` to the level `j + 1`, with collapses for null objects. -/
structure LevelPush (lev : E → Fin (n + 1)) (j : Fin n) (N : E → Prop) where
  /-- Arrows go up. -/
  lev_mono : ∀ {a b : E}, (a ⟶ b) → lev a ≤ lev b
  /-- The push of an object of level `j`. -/
  push : ∀ a, lev a = j.castSucc → E
  /-- The arrow to the push. -/
  unit : ∀ a ha, a ⟶ push a ha
  /-- The push has level `j + 1`. -/
  lev_push : ∀ a ha, lev (push a ha) = j.succ
  /-- The push is initial among arrows to higher levels. -/
  existsUnique_desc : ∀ a ha {c : E} (g : a ⟶ c), j.succ ≤ lev c →
    ∃! t : push a ha ⟶ c, unit a ha ≫ t = g
  /-- The null object under a push of a null object which is not null. -/
  nullPush : ∀ a ha, N a → ¬ N (push a ha) → E
  /-- The collapse to it. -/
  collapse : ∀ a ha hN hP, push a ha ⟶ nullPush a ha hN hP
  /-- It has level `j + 1`. -/
  lev_nullPush : ∀ a ha hN hP, lev (nullPush a ha hN hP) = j.succ
  /-- It is null. -/
  null_nullPush : ∀ a ha hN hP, N (nullPush a ha hN hP)
  /-- The collapse is initial among arrows to null objects. -/
  existsUnique_descNull : ∀ a ha hN hP {c : E} (t : push a ha ⟶ c), N c →
    ∃! s : nullPush a ha hN hP ⟶ c, collapse a ha hN hP ≫ s = t

namespace LevelPush

open NerveChain

variable {lev : E → Fin (n + 1)} {j : Fin n} {N : E → Prop} (L : LevelPush lev j N)

/-- A chain which misses a level other than `j + 1` or consists of null objects. -/
def IsGiven (lev : E → Fin (n + 1)) (j : Fin n) (N : E → Prop) {m : ℕ}
    (x : ComposableArrows E m) : Prop :=
  (∃ l ≠ j.succ, ∀ t, lev (x.obj t) ≠ l) ∨ ∀ t, N (x.obj t)

/-- The chains which miss a level other than `j + 1` or consist of null objects, as a
subcomplex. -/
def given (lev : E → Fin (n + 1)) (j : Fin n) (N : E → Prop) : (nerve E).Subcomplex where
  obj Δ := {x | IsGiven lev j N (x : ComposableArrows E Δ.unop.len)}
  map _ _ hx := hx.imp (fun ⟨l, hl, h⟩ ↦ ⟨l, hl, fun _ ↦ h _⟩) fun h _ ↦ h _

variable {m : ℕ}

/-- The arrow from position `t` is the last one leaving the levels up to `j`. -/
def IsTop (lev : E → Fin (n + 1)) (j : Fin n) (x : ComposableArrows E m) (t : Fin m) : Prop :=
  lev (x.obj t.castSucc) = j.castSucc ∧ j.castSucc < lev (x.obj t.succ)

/-- The arrow from position `t` is the arrow to the push of its source. -/
def IsPushed (x : ComposableArrows E m) (t : Fin m) : Prop :=
  ∃ ha, arr x t.castSucc t.succ t.castSucc_le_succ = Arrow.mk (L.unit (x.obj t.castSucc) ha)

/-- The arrow from position `q` is the collapse of the push of the object at position `t`. -/
def IsCollapsed (x : ComposableArrows E m) (t q : Fin m) : Prop :=
  ∃ ha hN hP, arr x q.castSucc q.succ q.castSucc_le_succ =
    Arrow.mk (L.collapse (x.obj t.castSucc) ha hN hP)

/-- All objects of the chain but the one at `p` are null. -/
def NullExcept (N : E → Prop) (x : ComposableArrows E m) (p : Fin (m + 1)) : Prop :=
  ∀ s, s ≠ p → N (x.obj s)

/-- The levels along a chain increase. -/
theorem lev_le (L : LevelPush lev j N) (x : ComposableArrows E m) {a b : Fin (m + 1)}
    (h : a ≤ b) : lev (x.obj a) ≤ lev (x.obj b) :=
  L.lev_mono (x.map (homOfLE h))

/-- A face, position by position, before the removed one. -/
theorem succAbove_val_of_lt {i : Fin (m + 2)} {a : Fin (m + 1)} (h : (a : ℕ) < i) :
    (i.succAbove a : ℕ) = a := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using h))]; rfl

/-- A face, position by position, from the removed one on. -/
theorem succAbove_val_of_le {i : Fin (m + 2)} {a : Fin (m + 1)} (h : (i : ℕ) ≤ a) :
    (i.succAbove a : ℕ) = a + 1 := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simpa using h))]; simp

include L in
/-- The last arrow leaving the levels up to `j` is unique. -/
theorem isTop_unique {x : ComposableArrows E m} {t t' : Fin m} (h : IsTop lev j x t)
    (h' : IsTop lev j x t') : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h.2.trans_le (L.lev_le x (Fin.succ_le_castSucc_iff.2 hlt))).ne' h'.1
  · exact (h'.2.trans_le (L.lev_le x (Fin.succ_le_castSucc_iff.2 hlt))).ne' h.1

/-- The target of a pushed arrow has level `j + 1`. -/
theorem lev_of_isPushed {x : ComposableArrows E m} {t : Fin m} (h : L.IsPushed x t) :
    lev (x.obj t.succ) = j.succ := by
  obtain ⟨ha, h⟩ := h
  exact (congrArg lev (congrArg Comma.right h :)).trans (L.lev_push _ ha)

/-- The target of a collapsed arrow is null. -/
theorem null_of_isCollapsed {x : ComposableArrows E m} {t q : Fin m} (h : L.IsCollapsed x t q) :
    N (x.obj q.succ) := by
  obtain ⟨ha, hN, hP, h⟩ := h
  have e : x.obj q.succ = L.nullPush _ ha hN hP := congrArg Comma.right h
  exact e ▸ L.null_nullPush _ ha hN hP

/-- Composing with an identification does not change an arrow. -/
theorem arrow_mk_eqToHom_comp {a b c : E} (e : a = b) (f : b ⟶ c) :
    Arrow.mk (eqToHom e ≫ f) = Arrow.mk f := by
  subst e; rw [eqToHom_refl, Category.id_comp]

/-- The arrows to the pushes of equal objects agree. -/
theorem unit_congr {a a' : E} (h : a = a') (ha : lev a = j.castSucc) (ha' : lev a' = j.castSucc) :
    Arrow.mk (L.unit a ha) = Arrow.mk (L.unit a' ha') := by
  subst h; rfl

/-- The collapses of the pushes of equal objects agree. -/
theorem collapse_congr {a a' : E} (h : a = a') (ha : lev a = j.castSucc) (hN : N a)
    (hP : ¬ N (L.push a ha)) (ha' : lev a' = j.castSucc) (hN' : N a')
    (hP' : ¬ N (L.push a' ha')) :
    Arrow.mk (L.collapse a ha hN hP) = Arrow.mk (L.collapse a' ha' hN' hP') := by
  subst h; rfl

/-- An arrow out of a push is determined by its composite with the arrow to the push. -/
theorem cancel_unit {a : E} (ha : lev a = j.castSucc) {x y z x' y' z' : E} {f : x ⟶ y}
    {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (hf : Arrow.mk f = Arrow.mk (L.unit a ha))
    (hf' : Arrow.mk f' = Arrow.mk (L.unit a ha)) (h : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g')) :
    Arrow.mk g = Arrow.mk g' := by
  obtain rfl : x = a := congrArg Comma.left hf
  obtain rfl : x' = x := congrArg Comma.left hf'
  obtain rfl : y = L.push _ ha := congrArg Comma.right hf
  obtain rfl : y' = L.push _ ha := congrArg Comma.right hf'
  obtain rfl : z = z' := congrArg Comma.right h
  have hz : j.succ ≤ lev z := (L.lev_push _ ha).symm.le.trans (L.lev_mono g)
  rw [Arrow.mk_injective _ _ hf] at h
  rw [Arrow.mk_injective _ _ hf'] at h
  exact congrArg Arrow.mk
    ((L.existsUnique_desc _ ha _ hz).unique (Arrow.mk_injective _ _ h) rfl)

/-- An arrow out of a push whose composite with the arrow to the push is that arrow is an
identity. -/
theorem eq_id_of_comp_eq_unit {a : E} (ha : lev a = j.castSucc) {x y z : E} {f : x ⟶ y}
    {g : y ⟶ z} (hf : Arrow.mk f = Arrow.mk (L.unit a ha))
    (h : Arrow.mk (f ≫ g) = Arrow.mk (L.unit a ha)) : Arrow.mk g = Arrow.mk (𝟙 y) := by
  have e : Arrow.mk g = Arrow.mk (𝟙 (L.push a ha)) :=
    L.cancel_unit ha hf rfl (h.trans (congrArg Arrow.mk (Category.comp_id _).symm))
  obtain rfl : y = L.push a ha := congrArg Comma.right hf
  exact e

/-- An arrow to a null object out of a collapse is determined by its composite with the
collapse. -/
theorem cancel_collapse {a : E} (ha : lev a = j.castSucc) (hN : N a) (hP : ¬ N (L.push a ha))
    {x y z x' y' z' : E} {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (hf : Arrow.mk f = Arrow.mk (L.collapse a ha hN hP))
    (hf' : Arrow.mk f' = Arrow.mk (L.collapse a ha hN hP))
    (h : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g')) (hz : N z) : Arrow.mk g = Arrow.mk g' := by
  obtain rfl : x = L.push a ha := congrArg Comma.left hf
  obtain rfl : x' = L.push a ha := congrArg Comma.left hf'
  obtain rfl : y = L.nullPush _ ha hN hP := congrArg Comma.right hf
  obtain rfl : y' = L.nullPush _ ha hN hP := congrArg Comma.right hf'
  obtain rfl : z = z' := congrArg Comma.right h
  rw [Arrow.mk_injective _ _ hf] at h
  rw [Arrow.mk_injective _ _ hf'] at h
  exact congrArg Arrow.mk
    ((L.existsUnique_descNull _ ha hN hP _ hz).unique (Arrow.mk_injective _ _ h) rfl)

/-- An arrow to a null object out of a collapse whose composite with the collapse is that
collapse is an identity. -/
theorem eq_id_of_comp_eq_collapse {a : E} (ha : lev a = j.castSucc) (hN : N a)
    (hP : ¬ N (L.push a ha)) {x y z : E} {f : x ⟶ y} {g : y ⟶ z}
    (hf : Arrow.mk f = Arrow.mk (L.collapse a ha hN hP))
    (h : Arrow.mk (f ≫ g) = Arrow.mk (L.collapse a ha hN hP)) :
    Arrow.mk g = Arrow.mk (𝟙 y) := by
  have hz' : z = L.nullPush a ha hN hP := congrArg Comma.right h
  have hz : N z := hz' ▸ L.null_nullPush a ha hN hP
  have e : Arrow.mk g = Arrow.mk (𝟙 (L.nullPush a ha hN hP)) :=
    L.cancel_collapse ha hN hP hf rfl
      (h.trans (congrArg Arrow.mk (Category.comp_id _).symm)) hz
  obtain rfl : y = L.nullPush a ha hN hP := congrArg Comma.right hf
  exact e

/-- Nondegenerate chains have no identity arrows. -/
theorem nonDegenerate_iff (x : (nerve E) _⦋m + 1⦌) :
    x ∈ (nerve E).nonDegenerate (m + 1) ↔ ∀ k : Fin (m + 1),
      arr (x : ComposableArrows E (m + 1)) k.castSucc k.succ k.castSucc_le_succ ≠
        Arrow.mk (𝟙 ((x : ComposableArrows E (m + 1)).obj k.castSucc)) := by
  rw [← not_iff_not, ← mem_degenerate_iff_notMem_nonDegenerate, NerveChain.mem_degenerate_iff]
  push Not
  rfl

/-- The type (I) chains: either the push is inserted, or it is the only object which is not null
and its collapse is inserted after it. -/
structure Cell where
  /-- The dimension of the face, less one. -/
  m : ℕ
  /-- The chain. -/
  y : ComposableArrows E (m + 2)
  /-- The last arrow leaving the levels up to `j`. -/
  t : Fin (m + 2)
  /-- The arrow to the removed object. -/
  q : Fin (m + 1)
  /-- `t` is that arrow. -/
  isTop : IsTop lev j y t
  /-- It is pushed. -/
  isPushed : L.IsPushed y t
  /-- No arrow is an identity. -/
  nonDegenerate : (y : (nerve E) _⦋m + 2⦌) ∈ (nerve E).nonDegenerate (m + 2)
  /-- The face is not given. -/
  notGiven : ¬ IsGiven lev j N ((nerve E).δ q.succ.castSucc y : ComposableArrows E (m + 1))
  /-- Which of the two kinds of cells. -/
  kind : (q : ℕ) = t ∨
    ((q : ℕ) = t + 1 ∧ NullExcept N y t.succ ∧ L.IsCollapsed y t q.castSucc)

namespace Cell

variable {L} (s : L.Cell)

/-- The face that is paired with a cell. -/
def face : ComposableArrows E (s.m + 1) := (nerve E).δ s.q.succ.castSucc s.y

/-- In a face before the removed position the objects are those of the cell. -/
theorem face_obj_of_le (a : Fin (s.m + 2)) (b : Fin (s.m + 3)) (hab : (a : ℕ) = b)
    (h : (a : ℕ) ≤ s.q) : s.face.obj a = s.y.obj b :=
  congrArg s.y.obj (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans hab))

/-- From the removed position on they are the following ones. -/
theorem face_obj_of_lt (a : Fin (s.m + 2)) (b : Fin (s.m + 3)) (hab : (a : ℕ) + 1 = b)
    (h : (s.q : ℕ) < a) : s.face.obj a = s.y.obj b :=
  congrArg s.y.obj (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans hab))

/-- The top of the face, in the position of that of the cell. -/
def faceTop : Fin (s.m + 1) := ⟨s.t, by rcases s.kind with h | ⟨h, -, -⟩ <;> omega⟩

/-- The position of the top of the face is that of the cell. -/
theorem faceTop_le : (s.t : ℕ) ≤ s.q := by rcases s.kind with h | ⟨h, -, -⟩ <;> omega

/-- The face has its top at the same position. -/
theorem isTop_faceTop : IsTop lev j s.face s.faceTop := by
  refine ⟨?_, ?_⟩
  · rw [s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl
    (by simpa [faceTop] using s.faceTop_le)]
    exact s.isTop.1
  · by_cases h : (s.t : ℕ) + 1 ≤ s.q
    · rw [s.face_obj_of_le s.faceTop.succ s.t.succ (by simp [faceTop]) (by simpa [faceTop] using h)]
      exact s.isTop.2
    · rw [s.face_obj_of_lt s.faceTop.succ ⟨s.t + 2, by have := s.faceTop_le; omega⟩
        (by simp [faceTop]) (by simp [faceTop]; omega)]
      exact s.isTop.2.trans_le (L.lev_le s.y (Fin.le_def.2 (by simp)))

/-- The arrows around the removed position, composed, give the arrow of the face. -/
theorem arr_face_q :
    arr s.face s.q.castSucc s.q.succ s.q.castSucc_le_succ =
      Arrow.mk (s.y.map (homOfLE (show s.q.castSucc.castSucc ≤ s.q.succ.castSucc from
          Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ _))) ≫
        s.y.map (homOfLE (show s.q.succ.castSucc ≤ s.q.succ.succ from
          Fin.castSucc_le_succ _))) := by
  rw [← arr_eq_comp]
  exact arr_congr s.y (Fin.ext (succAbove_val_of_lt (by simp)))
    (Fin.ext (succAbove_val_of_le (by simp))) _ _

/-- Arrows of a face before the removed position. -/
theorem arr_face_of_le (a : Fin (s.m + 1)) (b : Fin (s.m + 2)) (hab : (a : ℕ) = b)
    (h : (a : ℕ) < s.q) :
    arr s.face a.castSucc a.succ a.castSucc_le_succ =
      arr s.y b.castSucc b.succ b.castSucc_le_succ :=
  arr_congr s.y (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans hab))
    (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp [hab]))) _ _

/-- The source of the arrow removed in the second kind is not null, its target is null. -/
theorem not_null_succ (hC : (s.q : ℕ) = s.t + 1) : ¬ N (s.y.obj s.t.succ) := by
  intro hN
  refine s.notGiven (Or.inr fun a ↦ ?_)
  change N (s.y.obj _)
  rcases s.kind with h | ⟨-, h, -⟩
  · omega
  · by_cases e : s.q.succ.castSucc.succAbove a = s.t.succ
    · exact (congrArg (fun b ↦ N (s.y.obj b)) e).mpr hN
    · exact h _ e

/-- The face is not pushed in the first kind. -/
theorem not_isPushed_faceTop (hA : (s.q : ℕ) = s.t) : ¬ L.IsPushed s.face s.faceTop := by
  rintro ⟨ha, h⟩
  obtain ⟨ha₀, h₀⟩ := s.isPushed
  refine (nonDegenerate_iff _).1 s.nonDegenerate s.q.succ
    (L.eq_id_of_comp_eq_unit ha₀ (f := s.y.map (homOfLE
        (show s.q.castSucc.castSucc ≤ s.q.succ.castSucc from
          Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ _))))
      ((arr_congr s.y (Fin.ext (by simpa using hA)) (Fin.ext (by simpa using hA)) _ _).trans h₀) ?_)
  exact s.arr_face_q.symm.trans (((arr_congr s.face (Fin.ext (by simpa [faceTop] using hA))
    (Fin.ext (by simpa [faceTop] using hA)) _ s.faceTop.castSucc_le_succ).trans h).trans
      (L.unit_congr (s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl
        (by simpa [faceTop] using s.faceTop_le)) ha ha₀))

/-- The face is pushed in the second kind. -/
theorem isPushed_faceTop (hC : (s.q : ℕ) = s.t + 1) : L.IsPushed s.face s.faceTop := by
  obtain ⟨ha₀, h₀⟩ := s.isPushed
  have e := s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl
    (by simpa [faceTop] using s.faceTop_le)
  refine ⟨(congrArg lev e).trans ha₀, ?_⟩
  rw [s.arr_face_of_le s.faceTop s.t rfl (by simp [faceTop]; omega), h₀]
  exact L.unit_congr e.symm _ _

/-- In the second kind all objects of the face but the target of its top are null. -/
theorem nullExcept_faceTop (hC : (s.q : ℕ) = s.t + 1) :
    NullExcept N s.face s.faceTop.succ ∧ ¬ N (s.face.obj s.faceTop.succ) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · rcases s.kind with h | ⟨-, h, -⟩
    · omega
    · refine h _ fun e ↦ ha (Fin.ext ?_)
      have e' := congrArg Fin.val e
      change (s.q.succ.castSucc.succAbove a : ℕ) = _ at e'
      by_cases hq : (a : ℕ) ≤ s.q
      · rw [succAbove_val_of_lt (by simp; omega)] at e'
        simpa [faceTop] using e'
      · rw [succAbove_val_of_le (by simp; omega)] at e'
        simp at e'
        omega
  · rw [s.face_obj_of_le s.faceTop.succ s.t.succ (by simp [faceTop]) (by simp [faceTop]; omega)]
    exact s.not_null_succ hC

/-- In the second kind the face is not collapsed. -/
theorem not_isCollapsed_face (hC : (s.q : ℕ) = s.t + 1) :
    ¬ L.IsCollapsed s.face s.faceTop s.q := by
  rintro ⟨ha, hN, hP, h⟩
  rcases s.kind with h' | ⟨-, -, ha₀, hN₀, hP₀, h₀⟩
  · omega
  refine (nonDegenerate_iff _).1 s.nonDegenerate s.q.succ
    (L.eq_id_of_comp_eq_collapse ha₀ hN₀ hP₀ (f := s.y.map (homOfLE
        (show s.q.castSucc.castSucc ≤ s.q.succ.castSucc from
          Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ _))))
      ((arr_congr s.y rfl (Fin.succ_castSucc _).symm _ s.q.castSucc.castSucc_le_succ).trans h₀) ?_)
  exact (s.arr_face_q.symm.trans h).trans
    (L.collapse_congr (s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl
      (by simpa [faceTop] using s.faceTop_le)) ha hN hP ha₀ hN₀ hP₀)

/-- A cell is not given. -/
theorem notGiven_y : ¬ IsGiven lev j N s.y := fun h ↦
  s.notGiven ((given lev j N).map (SimplexCategory.δ s.q.succ.castSucc).op h)

/-- A face is nondegenerate. -/
theorem nonDegenerate_face :
    (s.face : (nerve E) _⦋s.m + 1⦌) ∈ (nerve E).nonDegenerate (s.m + 1) := by
  refine (nonDegenerate_iff _).2 fun k hk ↦ ?_
  rcases lt_trichotomy (k : ℕ) s.q with h | h | h
  · refine (nonDegenerate_iff _).1 s.nonDegenerate ⟨k, by omega⟩ ?_
    rw [← s.arr_face_of_le k ⟨k, by omega⟩ rfl h, hk]
    exact congrArg (fun a ↦ Arrow.mk (𝟙 a))
      (s.face_obj_of_le k.castSucc _ rfl (by simp; omega))
  · obtain rfl : k = s.q := Fin.ext h
    have e : s.face.obj s.q.succ = s.face.obj s.q.castSucc := congrArg Comma.right hk
    rw [s.face_obj_of_le s.q.castSucc s.q.castSucc.castSucc rfl (by simp),
      s.face_obj_of_lt s.q.succ s.q.succ.succ (by simp) (by simp)] at e
    rcases s.kind with hA | ⟨hC, hNE, -⟩
    · have := congrArg lev e
      rw [show s.q.castSucc.castSucc = s.t.castSucc from Fin.ext (by simpa using hA),
        s.isTop.1] at this
      exact (s.isTop.2.trans_le (L.lev_le s.y (Fin.le_def.2 (by simp; omega)))).ne' this
    · refine s.not_null_succ hC ?_
      rw [show s.t.succ = s.q.castSucc.castSucc from Fin.ext (by simp; omega), ← e]
      exact hNE _ fun h ↦ by
        have := congrArg Fin.val h
        simp at this
        omega
  · refine (nonDegenerate_iff _).1 s.nonDegenerate k.succ ?_
    have ek : s.q.succ.castSucc.succAbove k.castSucc = k.succ.castSucc :=
      Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp))
    have ek' : s.q.succ.castSucc.succAbove k.succ = k.succ.succ :=
      Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp))
    exact ((arr_congr s.y ek ek' ((Fin.strictMono_succAbove _).monotone k.castSucc_le_succ)
      (Fin.castSucc_le_succ _)).symm.trans hk).trans
        (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (congrArg s.y.obj ek))

/-- Cells with the same chain are equal. -/
theorem eq_of_y {s s' : L.Cell}
    (h : (S.mk (s.y : (nerve E) _⦋s.m + 2⦌) : (nerve E).S) =
      S.mk (s'.y : (nerve E) _⦋s'.m + 2⦌)) : s = s' := by
  obtain ⟨m, y, t, q, hT, hU, hd, hg, hk⟩ := s
  obtain ⟨m', y', t', q', hT', hU', hd', hg', hk'⟩ := s'
  obtain rfl : m = m' := by simpa using S.dim_eq_of_eq h
  obtain rfl : y = y' := (S.ext_iff _ _).1 h
  obtain rfl := L.isTop_unique hT hT'
  have key : ∀ {a b : Fin (m + 1)}, (a : ℕ) = t →
      ¬ IsGiven lev j N ((nerve E).δ a.succ.castSucc y : ComposableArrows E (m + 1)) →
      NullExcept N y t.succ → (b : ℕ) = t + 1 → False := fun {a _} ha hg hNE _ ↦
    hg (Or.inr fun x ↦ hNE _ fun e ↦ Fin.succAbove_ne a.succ.castSucc x
      (e.trans (Fin.ext (by simp [ha]))))
  obtain rfl : q = q' := Fin.ext (by
    rcases hk with a | ⟨a, b, -⟩ <;> rcases hk' with a' | ⟨a', b', -⟩
    · omega
    · exact (key a hg b' a').elim
    · exact (key a' hg' b a).elim
    · omega)
  rfl

/-- The top of a face, its position and whether it is pushed. -/
theorem exists_top_of_eq_face {k : ℕ} (x : ComposableArrows E (k + 1)) (s : L.Cell)
    (h : (S.mk (x : (nerve E) _⦋k + 1⦌) : (nerve E).S) =
      S.mk (s.face : (nerve E) _⦋s.m + 1⦌)) :
    ∃ a : Fin (k + 1), (a : ℕ) = s.t ∧ IsTop lev j x a ∧ (L.IsPushed x a ↔ (s.q : ℕ) ≠ s.t) := by
  obtain rfl : k = s.m := by simpa using S.dim_eq_of_eq h
  obtain rfl : x = s.face := (S.ext_iff _ _).1 h
  refine ⟨s.faceTop, rfl, s.isTop_faceTop, fun hp e ↦ s.not_isPushed_faceTop e hp, fun hne ↦ ?_⟩
  rcases s.kind with e | ⟨e, -, -⟩
  exacts [absurd e hne, s.isPushed_faceTop e]

/-- Cells with the same face are equal. -/
theorem eq_of_face {s s' : L.Cell}
    (h : (S.mk (s.face : (nerve E) _⦋s.m + 1⦌) : (nerve E).S) =
      S.mk (s'.face : (nerve E) _⦋s'.m + 1⦌)) : s = s' := by
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := exists_top_of_eq_face s.face s' h
  obtain ⟨b, hb₁, hb₂, hb₃⟩ := exists_top_of_eq_face s.face s rfl
  obtain rfl := L.isTop_unique ha₂ hb₂
  have htt : (s.t : ℕ) = s'.t := hb₁.symm.trans ha₁
  have hqq : (s.q : ℕ) = s'.q := by
    have := ha₃.symm.trans hb₃
    rcases s.kind with e | ⟨e, -, -⟩ <;> rcases s'.kind with e' | ⟨e', -, -⟩ <;> omega
  obtain ⟨m, y, t, q, hT, hU, hd, hg, hk⟩ := s
  obtain ⟨m', y', t', q', hT', hU', hd', hg', hk'⟩ := s'
  obtain rfl : m = m' := by simpa using S.dim_eq_of_eq h
  obtain rfl : t = t' := Fin.ext htt
  obtain rfl : q = q' := Fin.ext hqq
  let s : L.Cell := ⟨m, y, t, q, hT, hU, hd, hg, hk⟩
  let s' : L.Cell := ⟨m, y', t, q, hT', hU', hd', hg', hk'⟩
  change s = s'
  have hf : s.face = s'.face := (S.ext_iff _ _).1 h
  suffices y = y' by subst this; rfl
  obtain ⟨ha, hu⟩ := hU
  obtain ⟨ha', hu'⟩ := hU'
  have hq : (nerve E).δ q.succ.castSucc y = (nerve E).δ q.succ.castSucc y' := hf
  have et : y.obj t.castSucc = y'.obj t.castSucc := by
    have e := congrArg (fun x : ComposableArrows E (m + 1) ↦ x.obj s.faceTop.castSucc) hf
    rwa [s.face_obj_of_le s.faceTop.castSucc t.castSucc rfl (by simpa [faceTop] using s.faceTop_le),
      s'.face_obj_of_le s.faceTop.castSucc t.castSucc rfl
        (by simpa [faceTop] using s'.faceTop_le)] at e
  have hle₁ : q.castSucc.castSucc ≤ q.succ.castSucc :=
    Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ _)
  have hle₂ : q.succ.castSucc ≤ q.succ.succ := Fin.castSucc_le_succ _
  have hcomp : Arrow.mk (y.map (homOfLE hle₁) ≫ y.map (homOfLE hle₂)) =
      Arrow.mk (y'.map (homOfLE hle₁) ≫ y'.map (homOfLE hle₂)) :=
    (s.arr_face_q.symm.trans
      (congrArg (fun x ↦ arr x q.castSucc q.succ q.castSucc_le_succ) hf)).trans s'.arr_face_q
  have hu₂ := hu'.trans (L.unit_congr et.symm ha' ha)
  rcases hk with hA | ⟨hC, hNE, ha₀, hN₀, hP₀, hc⟩
  · have key : ∀ z : ComposableArrows E (m + 2),
        arr z q.castSucc.castSucc q.castSucc.succ (Fin.castSucc_le_succ _) =
          arr z t.castSucc t.succ t.castSucc_le_succ := fun z ↦
      arr_congr z (Fin.ext (by simpa using hA)) (Fin.ext (by simpa using hA)) _ _
    refine eq_of_face_eq q hq ((key y).trans ((hu.trans hu₂.symm).trans (key y').symm)) ?_
    exact L.cancel_unit ha ((key y).trans hu) ((key y').trans hu₂) hcomp
  · rcases hk' with hA' | ⟨-, -, ha₁, hN₁, hP₁, hc'⟩
    · omega
    have hc₂ := hc'.trans (L.collapse_congr et.symm ha₁ hN₁ hP₁ ha₀ hN₀ hP₀)
    refine eq_of_face_eq q hq (hc.trans hc₂.symm) ?_
    have hz : N (y.obj q.succ.succ) := hNE _ fun e' ↦ by
      have := congrArg Fin.val e'
      simp at this
      omega
    exact L.cancel_collapse ha₀ hN₀ hP₀ hc hc₂ hcomp hz

/-- The face of a cell is no cell. -/
theorem y_ne_face (s s' : L.Cell) :
    (S.mk (s.y : (nerve E) _⦋s.m + 2⦌) : (nerve E).S) ≠
      S.mk (s'.face : (nerve E) _⦋s'.m + 1⦌) := by
  obtain ⟨m, y, t, q, hT, hU, hd, hg, hk⟩ := s
  intro h
  obtain ⟨m', y', t', q', hT', hU', hd', hg', hk'⟩ := s'
  obtain rfl : m' = m + 1 := by simpa using (S.dim_eq_of_eq h).symm
  let s' : L.Cell := ⟨m + 1, y', t', q', hT', hU', hd', hg', hk'⟩
  have hf : y = s'.face := (S.ext_iff _ _).1 h
  subst hf
  have htop : t = s'.faceTop := L.isTop_unique hT s'.isTop_faceTop
  subst htop
  rcases hk' with a' | ⟨a', b', c'⟩
  · exact s'.not_isPushed_faceTop a' hU
  · rcases hk with a | ⟨a, -, c⟩
    · refine hg (Or.inr fun x ↦ (s'.nullExcept_faceTop a').1 _ fun e ↦
        Fin.succAbove_ne q.succ.castSucc x (e.trans (Fin.ext ?_)))
      simp [a]
    · have e : (q : ℕ) = t' + 1 := a
      have : q.castSucc = q' := Fin.ext (by simp; omega)
      exact s'.not_isCollapsed_face a'
        ((congrArg (L.IsCollapsed s'.face s'.faceTop) this).mp c)

end Cell

/-- A face with nondegenerate neighbours extends to a nondegenerate chain. -/
theorem nonDegenerate_of_face (y : ComposableArrows E (m + 2)) (q : Fin (m + 1))
    {x : ComposableArrows E (m + 1)} (hx : (nerve E).δ q.succ.castSucc y = x)
    (hxd : (x : (nerve E) _⦋m + 1⦌) ∈ (nerve E).nonDegenerate (m + 1))
    (h₁ : y.obj q.castSucc.castSucc ≠ y.obj q.castSucc.succ)
    (h₂ : arr y q.succ.castSucc q.succ.succ (Fin.castSucc_le_succ _) ≠
      Arrow.mk (𝟙 (y.obj q.succ.castSucc))) :
    (y : (nerve E) _⦋m + 2⦌) ∈ (nerve E).nonDegenerate (m + 2) := by
  subst hx
  refine (nonDegenerate_iff _).2 fun k hk ↦ ?_
  have key : ∀ (a : Fin (m + 1)), q.succ.castSucc.succAbove a.castSucc = k.castSucc →
      q.succ.castSucc.succAbove a.succ = k.succ → False := fun a e₁ e₂ ↦ by
    refine (nonDegenerate_iff _).1 hxd a ?_
    exact ((arr_congr y e₁ e₂ ((Fin.strictMono_succAbove _).monotone a.castSucc_le_succ)
      k.castSucc_le_succ).trans hk).trans
        (congrArg (fun b ↦ Arrow.mk (𝟙 b)) (congrArg y.obj e₁).symm)
  rcases lt_trichotomy (k : ℕ) q with h | h | h
  · exact key ⟨k, by omega⟩
      (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp)))
      (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp)))
  · obtain rfl : k = q.castSucc := Fin.ext h
    exact h₁ (congrArg Comma.right hk).symm
  · by_cases h' : (k : ℕ) = q + 1
    · obtain rfl : k = q.succ := Fin.ext (by simpa using h')
      exact h₂ hk
    · exact key ⟨k - 1, by omega⟩
        (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp; omega)))
        (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp; omega)))

section

variable (hj : j.succ ≠ Fin.last n)
include hj

/-- A chain which is not given has a last arrow leaving the levels up to `j`. -/
theorem exists_isTop (L : LevelPush lev j N) {x : ComposableArrows E m}
    (hx : ¬ IsGiven lev j N x) : ∃ t, IsTop lev j x t := by
  simp only [IsGiven, not_or, not_exists, not_and, not_forall, not_not] at hx
  obtain ⟨a₀, ha₀⟩ := hx.1 j.castSucc j.castSucc_lt_succ.ne
  obtain ⟨c, hc⟩ := hx.1 (Fin.last n) (Ne.symm hj)
  let A := Finset.univ.filter fun t ↦ lev (x.obj t) ≤ j.castSucc
  have hA : A.Nonempty := ⟨a₀, by simp [A, ha₀]⟩
  have ha : lev (x.obj (A.max' hA)) ≤ j.castSucc :=
    (Finset.mem_filter.1 (A.max'_mem hA)).2
  have hne : A.max' hA ≠ Fin.last m := fun e ↦ by
    have := (L.lev_le x ((Fin.le_last c).trans e.ge)).trans ha
    rw [hc] at this
    exact absurd (Fin.last_le_iff.1 this) j.castSucc_ne_last
  obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hne
  refine ⟨t, ht ▸ le_antisymm ha ?_, lt_of_not_ge fun h ↦ ?_⟩
  · rw [← ha₀]
    exact L.lev_le x (A.le_max' _ (by simp [A, ha₀]))
  · have := A.le_max' t.succ (by simp [A, h])
    rw [← ht] at this
    exact absurd this t.castSucc_lt_succ.not_ge

/-- A vertex of level `j + 1` is not the last one of a chain which is not given. -/
theorem ne_last_of_lev (L : LevelPush lev j N) {x : ComposableArrows E m}
    (hx : ¬ IsGiven lev j N x) {b : Fin (m + 1)} (hb : lev (x.obj b) = j.succ) :
    b ≠ Fin.last m := by
  rintro rfl
  simp only [IsGiven, not_or, not_exists, not_and, not_forall, not_not] at hx
  obtain ⟨c, hc⟩ := hx.1 (Fin.last n) (Ne.symm hj)
  have := L.lev_le x (Fin.le_last c)
  rw [hc, hb] at this
  exact hj (Fin.last_le_iff.1 this)

omit hj in
/-- A chain whose top arrow is not pushed is the face of a cell. -/
theorem exists_cell_of_not_isPushed {x : ComposableArrows E (m + 1)}
    (hxd : (x : (nerve E) _⦋m + 1⦌) ∈ (nerve E).nonDegenerate (m + 1))
    (hx : ¬ IsGiven lev j N x) {t : Fin (m + 1)} (ht : IsTop lev j x t) (hU : ¬ L.IsPushed x t) :
    ∃ s : L.Cell, (S.mk (x : (nerve E) _⦋m + 1⦌) : (nerve E).S) =
        S.mk (s.y : (nerve E) _⦋s.m + 2⦌) ∨
      (S.mk (x : (nerve E) _⦋m + 1⦌) : (nerve E).S) = S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  obtain ⟨ha, hb⟩ := ht
  have hne₁ : ∀ {c : E}, lev c = j.succ → x.obj t.castSucc ≠ c := fun hc e ↦
    j.castSucc_lt_succ.ne (ha.symm.trans ((congrArg lev e).trans hc))
  obtain ⟨w, hw, -⟩ := L.existsUnique_desc _ ha (x.map (homOfLE t.castSucc_le_succ))
    (Fin.castSucc_lt_iff_succ_le.1 hb)
  obtain ⟨y, hy, hy₁, hy₂⟩ := exists_insert x t (L.unit _ ha) w hw
  have e₀ : y.obj t.castSucc.castSucc = x.obj t.castSucc := congrArg Comma.left hy₁
  have e₁ : y.obj t.castSucc.succ = L.push _ ha := congrArg Comma.right hy₁
  refine ⟨⟨m, y, t.castSucc, t, ⟨by rw [e₀]; exact ha, by
      rw [e₁, L.lev_push]; exact j.castSucc_lt_succ⟩,
    ⟨by rw [e₀]; exact ha, hy₁.trans (L.unit_congr e₀.symm _ _)⟩, ?_,
    by rw [hy]; exact hx, Or.inl rfl⟩,
    Or.inr (congrArg (fun z : (nerve E) _⦋m + 1⦌ ↦ (S.mk z : (nerve E).S)) hy.symm)⟩
  refine nonDegenerate_of_face y t hy hxd (by rw [e₀, e₁]; exact hne₁ (L.lev_push _ _)) ?_
  intro hid
  refine hU ⟨ha, ?_⟩
  refine (congrArg (fun z : ComposableArrows E (m + 1) ↦
    arr z t.castSucc t.succ t.castSucc_le_succ) hy).symm.trans ?_
  change arr ((nerve E).δ t.succ.castSucc y : ComposableArrows E (m + 1)) _ _ _ = _
  rw [arr_δ, arr_congr y (a' := t.castSucc.castSucc) (b' := t.succ.succ)
    (Fin.ext ((succAbove_val_of_lt (by simp)).trans (by simp)))
    (Fin.ext ((succAbove_val_of_le (by simp)).trans (by simp))) _
    (Fin.le_def.2 (by simp; omega))]
  exact ((arr_comp_of_right_eq_id y (a := t.castSucc.castSucc) (b := t.succ.castSucc)
    (c := t.succ.succ) (Fin.le_def.2 (by simp)) (Fin.castSucc_le_succ _) hid).trans
      ((arr_congr y rfl rfl _ _).trans hy₁))

/-- A chain whose pushed top is its only arrow to an object which is not null is a cell or the
face of one. -/
theorem exists_cell_of_nullExcept {x : ComposableArrows E (m + 2)}
    (hxd : (x : (nerve E) _⦋m + 2⦌) ∈ (nerve E).nonDegenerate (m + 2))
    (hx : ¬ IsGiven lev j N x) {t : Fin (m + 2)} (ht : IsTop lev j x t) (hU : L.IsPushed x t)
    {q : Fin (m + 2)} (hq : q.castSucc = t.succ) (hNE : NullExcept N x t.succ) :
    ∃ s : L.Cell, (S.mk (x : (nerve E) _⦋m + 2⦌) : (nerve E).S) =
        S.mk (s.y : (nerve E) _⦋s.m + 2⦌) ∨
      (S.mk (x : (nerve E) _⦋m + 2⦌) : (nerve E).S) = S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  obtain ⟨ha, hb⟩ := ht
  have hqv : (q : ℕ) = t + 1 := by simpa using congrArg Fin.val hq
  have hPn : ¬ N (x.obj t.succ) := fun h ↦ hx (Or.inr fun a ↦ by
    by_cases e : a = t.succ
    exacts [e ▸ h, hNE a e])
  have hN : N (x.obj t.castSucc) := hNE _ t.castSucc_lt_succ.ne
  obtain ⟨ha', hu⟩ := hU
  have hPe : x.obj t.succ = L.push _ ha' := congrArg Comma.right hu
  have hP : ¬ N (L.push _ ha') := hPe ▸ hPn
  have hqN : N (x.obj q.succ) := hNE _ fun e ↦ by
    have := congrArg Fin.val e
    simp at this
    omega
  by_cases hc : L.IsCollapsed x t q
  · have hqlt : (q : ℕ) + 1 < m + 2 := by
      obtain ⟨ha₁, hN₁, hP₁, hc₁⟩ := hc
      have := L.ne_last_of_lev hj hx ((congrArg lev (congrArg Comma.right hc₁ :)).trans
        (L.lev_nullPush _ ha₁ hN₁ hP₁))
      rw [ne_eq, Fin.ext_iff] at this
      simp at this
      omega
    have hq' : (q : ℕ) < m + 1 := by omega
    have ht' : (t : ℕ) + 1 < m + 2 := by omega
    refine ⟨⟨m, x, t, ⟨q, hq'⟩, ⟨ha, hb⟩, ⟨ha', hu⟩, hxd, ?_,
      Or.inr ⟨hqv, hNE, ?_⟩⟩, Or.inl rfl⟩
    · intro hg
      rcases hg with ⟨l, hl, hl'⟩ | hall
      · simp only [IsGiven, not_or, not_exists, not_and, not_forall, not_not] at hx
        obtain ⟨c, hc'⟩ := hx.1 l hl
        rcases Fin.eq_self_or_eq_succAbove
          ((⟨q, hq'⟩ : Fin (m + 1)).succ.castSucc) c with rfl | ⟨c, rfl⟩
        · refine hl (hc'.symm.trans ?_)
          obtain ⟨ha₁, hN₁, hP₁, hc₁⟩ := hc
          exact (congrArg lev ((congrArg x.obj (Fin.ext (by simp))).trans
            (congrArg Comma.right hc₁ :))).trans (L.lev_nullPush _ ha₁ hN₁ hP₁)
        · exact hl' c hc'
      · refine hPn ?_
        have := hall ⟨t + 1, ht'⟩
        rwa [show t.succ = (⟨q, hq'⟩ : Fin (m + 1)).succ.castSucc.succAbove
          ⟨t + 1, ht'⟩ from Fin.ext (by
            rw [succAbove_val_of_lt (by simp; omega)]; simp)]
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      exact ⟨h1, h2, h3, (arr_congr x (Fin.ext rfl) (Fin.ext rfl) _ _).trans h4⟩
  · have hP' : ¬ N (L.push (x.obj t.castSucc) ha) := hP
    have eP : x.obj q.castSucc = L.push (x.obj t.castSucc) ha :=
      (congrArg x.obj hq).trans (congrArg Comma.right hu :)
    obtain ⟨w, hw, -⟩ := L.existsUnique_descNull _ ha hN hP'
      (eqToHom eP.symm ≫ x.map (homOfLE q.castSucc_le_succ)) hqN
    obtain ⟨y, hy, hy₁, hy₂⟩ := exists_insert x q
      (eqToHom eP ≫ L.collapse _ ha hN hP') w (by
        rw [Category.assoc, hw, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    have hcol : arr y q.castSucc.castSucc q.castSucc.succ (Fin.castSucc_le_succ _) =
        Arrow.mk (L.collapse _ ha hN hP') :=
      hy₁.trans (arrow_mk_eqToHom_comp eP _)
    have hobj : ∀ (a : Fin (m + 3)) (b : Fin (m + 4)), (a : ℕ) = b → (a : ℕ) ≤ q →
        y.obj b = x.obj a := fun a b hab haq ↦ by
      have := congrArg (fun z : ComposableArrows E (m + 2) ↦ z.obj a) hy
      refine Eq.trans (congrArg y.obj (Fin.ext ?_)) this
      exact hab.symm.trans (succAbove_val_of_lt (by simp; omega)).symm
    have e₀ : y.obj t.castSucc.castSucc = x.obj t.castSucc :=
      hobj _ _ rfl (by simp; omega)
    have e₁ : y.obj t.castSucc.succ = x.obj t.succ := hobj _ _ (by simp) (by simp; omega)
    have hNy : y.obj q.castSucc.succ = L.nullPush _ ha hN hP' := congrArg Comma.right hcol
    refine ⟨⟨m + 1, y, t.castSucc, q, ⟨by rw [e₀]; exact ha, by rw [e₁]; exact hb⟩,
      ⟨by rw [e₀]; exact ha, ?_⟩, ?_, by rw [hy]; exact hx, Or.inr ⟨hqv, ?_, ?_⟩⟩,
      Or.inr (congrArg (fun z : (nerve E) _⦋m + 2⦌ ↦ (S.mk z : (nerve E).S)) hy.symm)⟩
    · refine (((congrArg (fun z : ComposableArrows E (m + 2) ↦
        arr z t.castSucc t.succ t.castSucc_le_succ) hy).symm.trans ?_).symm.trans hu).trans
          (L.unit_congr e₀.symm _ _)
      exact arr_congr y (Fin.ext (succAbove_val_of_lt (by simp; omega)))
        (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))) _ _
    · refine nonDegenerate_of_face y q hy hxd ?_ ?_
      · rw [hobj q.castSucc _ rfl (by simp), hNy, eP]
        exact fun e ↦ hP' (e ▸ L.null_nullPush _ ha hN hP')
      · intro hid
        refine hc ⟨ha, hN, hP', ?_⟩
        refine (congrArg (fun z : ComposableArrows E (m + 2) ↦
          arr z q.castSucc q.succ q.castSucc_le_succ) hy).symm.trans ?_
        change arr ((nerve E).δ q.succ.castSucc y : ComposableArrows E (m + 2)) _ _ _ = _
        rw [arr_δ, arr_congr y (a' := q.castSucc.castSucc) (b' := q.succ.succ)
          (Fin.ext ((succAbove_val_of_lt (by simp)).trans (by simp)))
          (Fin.ext ((succAbove_val_of_le (by simp)).trans (by simp))) _
          (Fin.le_def.2 (by simp; omega))]
        exact ((arr_congr y rfl rfl _ _).trans (arr_comp_of_right_eq_id y
          (a := q.castSucc.castSucc) (b := q.succ.castSucc) (c := q.succ.succ)
          (Fin.le_def.2 (by simp)) (Fin.castSucc_le_succ _) hid)).trans
            ((arr_congr y rfl rfl _ _).trans hcol)
    · intro b hb'
      rcases Fin.eq_self_or_eq_succAbove q.succ.castSucc b with rfl | ⟨b, rfl⟩
      · rw [← Fin.succ_castSucc, hNy]
        exact L.null_nullPush _ ha hN hP'
      · rw [show y.obj (q.succ.castSucc.succAbove b) = x.obj b from
          congrArg (fun z : ComposableArrows E (m + 2) ↦ z.obj b) hy]
        refine hNE _ fun e ↦ hb' (Fin.ext ?_)
        rw [succAbove_val_of_lt (by simp [e]; omega), e]
        simp
    · exact ⟨by rw [e₀]; exact ha, by rw [e₀]; exact hN, by
        simp only [e₀]; exact hP', hcol.trans (L.collapse_congr e₀.symm _ _ _ _ _ _)⟩

omit hj in
/-- A chain with pushed top and two objects which are not null is a cell. -/
theorem exists_cell_of_not_nullExcept {x : ComposableArrows E (m + 2)}
    (hxd : (x : (nerve E) _⦋m + 2⦌) ∈ (nerve E).nonDegenerate (m + 2))
    (hx : ¬ IsGiven lev j N x) {t : Fin (m + 2)} (ht : IsTop lev j x t) (hU : L.IsPushed x t)
    {q : Fin (m + 2)} (hq : q.castSucc = t.succ) (hNE : ¬ NullExcept N x t.succ) :
    ∃ s : L.Cell, (S.mk (x : (nerve E) _⦋m + 2⦌) : (nerve E).S) =
        S.mk (s.y : (nerve E) _⦋s.m + 2⦌) ∨
      (S.mk (x : (nerve E) _⦋m + 2⦌) : (nerve E).S) = S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  obtain ⟨ha, hb⟩ := ht
  have hqv : (q : ℕ) = t + 1 := by simpa using congrArg Fin.val hq
  have hk := L.lev_of_isPushed hU
  have htlt : (t : ℕ) < m + 1 := by have := q.isLt; omega
  refine ⟨⟨m, x, t, ⟨t, htlt⟩, ⟨ha, hb⟩, hU, hxd, ?_, Or.inl rfl⟩, Or.inl rfl⟩
  intro hg
  rcases hg with ⟨l, hl, hl'⟩ | hall
  · simp only [IsGiven, not_or, not_exists, not_and, not_forall, not_not] at hx
    obtain ⟨c, hc'⟩ := hx.1 l hl
    rcases Fin.eq_self_or_eq_succAbove
      ((⟨t, htlt⟩ : Fin (m + 1)).succ.castSucc) c with rfl | ⟨c, rfl⟩
    · exact hl (hc'.symm.trans ((congrArg (fun i ↦ lev (x.obj i)) (Fin.ext (by simp))).trans hk))
    · exact hl' c hc'
  · refine hNE fun b hb' ↦ ?_
    rcases Fin.eq_self_or_eq_succAbove
      ((⟨t, htlt⟩ : Fin (m + 1)).succ.castSucc) b with rfl | ⟨b, rfl⟩
    · exact absurd (Fin.ext (by simp)) hb'
    · exact hall b

/-- Every chain which is not given is a cell or the face of one. -/
theorem exists_cell (x : ComposableArrows E m)
    (hxd : (x : (nerve E) _⦋m⦌) ∈ (nerve E).nonDegenerate m) (hx : ¬ IsGiven lev j N x) :
    ∃ s : L.Cell, (S.mk (x : (nerve E) _⦋m⦌) : (nerve E).S) =
        S.mk (s.y : (nerve E) _⦋s.m + 2⦌) ∨
      (S.mk (x : (nerve E) _⦋m⦌) : (nerve E).S) = S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  obtain ⟨t, ht⟩ := L.exists_isTop hj hx
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := t.isLt; omega⟩
  by_cases hU : L.IsPushed x t
  · obtain ⟨q, hq⟩ :=
      Fin.exists_castSucc_eq.2 (L.ne_last_of_lev hj hx (L.lev_of_isPushed hU))
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by
      have := congrArg Fin.val hq
      have := q.isLt
      simp at *
      omega⟩
    by_cases hNE : NullExcept N x t.succ
    · exact L.exists_cell_of_nullExcept hj hxd hx ht hU hq hNE
    · exact L.exists_cell_of_not_nullExcept hxd hx ht hU hq hNE
  · exact L.exists_cell_of_not_isPushed hxd hx ht hU

/-- The cells and their faces form a pairing of the chains which are not given. -/
def pairingCore : (given lev j N).PairingCore where
  ι := L.Cell
  dim s := s.m + 1
  simplex s := s.y
  index s := s.q.succ.castSucc
  nonDegenerate₁ s := s.nonDegenerate
  nonDegenerate₂ s := s.nonDegenerate_face
  notMem₁ s := s.notGiven_y
  notMem₂ s := s.notGiven
  injective_type₁' h := Cell.eq_of_y h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := Cell.y_ne_face s t
  surjective' x := L.exists_cell hj x.simplex x.nonDegenerate x.notMem

omit hj in
/-- The other faces of a cell differ from its distinguished face. -/
theorem eq_index_of_face_eq (s : L.Cell) (i : Fin (s.m + 3))
    (hi : (nerve E).δ i s.y = (s.face : (nerve E) _⦋s.m + 1⦌)) : i = s.q.succ.castSucc := by
  by_contra hne
  have hne' : (i : ℕ) ≠ s.q + 1 := fun e ↦ hne (Fin.ext (by simpa using e))
  have hv : ∀ a, s.y.obj (i.succAbove a) = s.face.obj a := fun a ↦
    congrArg (fun z : ComposableArrows E (s.m + 1) ↦ z.obj a) hi
  have htle := s.faceTop_le
  by_cases h₁ : (i : ℕ) ≤ s.t
  · have e := hv s.faceTop.castSucc
    rw [s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl (by simpa [Cell.faceTop] using htle),
      show i.succAbove s.faceTop.castSucc = s.t.succ from Fin.ext
        ((succAbove_val_of_le (by simpa [Cell.faceTop] using h₁)).trans
          (by simp [Cell.faceTop]))] at e
    exact j.castSucc_lt_succ.ne'
      ((L.lev_of_isPushed s.isPushed).symm.trans ((congrArg lev e).trans s.isTop.1))
  rcases s.kind with hA | ⟨hC, hNE, ha, hN, hP, hcol⟩
  · refine s.not_isPushed_faceTop hA ?_
    obtain ⟨ha, hu⟩ := s.isPushed
    have e := s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl
      (by simpa [Cell.faceTop] using htle)
    refine ⟨(congrArg lev e).trans ha, ?_⟩
    refine (congrArg (fun z : ComposableArrows E (s.m + 1) ↦
      arr z s.faceTop.castSucc s.faceTop.succ s.faceTop.castSucc_le_succ) hi).symm.trans ?_
    change arr ((nerve E).δ i s.y : ComposableArrows E (s.m + 1)) _ _ _ = _
    rw [arr_δ, arr_congr s.y (a' := s.t.castSucc) (b' := s.t.succ)
      (Fin.ext ((succAbove_val_of_lt (by simp [Cell.faceTop]; omega)).trans
        (by simp [Cell.faceTop])))
      (Fin.ext ((succAbove_val_of_lt (by simp [Cell.faceTop]; omega)).trans
        (by simp [Cell.faceTop])))
      _ s.t.castSucc_le_succ, hu]
    exact L.unit_congr e.symm _ _
  · by_cases h₂ : (i : ℕ) = s.t + 1
    · refine (s.nullExcept_faceTop hC).2 (hv _ ▸ hNE _ fun e ↦ Fin.succAbove_ne i _
        (e.trans (Fin.ext ?_)))
      simp [h₂]
    · refine s.not_isCollapsed_face hC ?_
      have e := s.face_obj_of_le s.faceTop.castSucc s.t.castSucc rfl
        (by simpa [Cell.faceTop] using htle)
      refine ⟨(congrArg lev e).trans ha, e ▸ hN, by simp only [e]; exact hP, ?_⟩
      refine (congrArg (fun z : ComposableArrows E (s.m + 1) ↦
        arr z s.q.castSucc s.q.succ s.q.castSucc_le_succ) hi).symm.trans ?_
      change arr ((nerve E).δ i s.y : ComposableArrows E (s.m + 1)) _ _ _ = _
      rw [arr_δ, arr_congr s.y (a' := s.q.castSucc.castSucc) (b' := s.q.castSucc.succ)
        (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp)))
        (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp)))
        _ (Fin.castSucc_le_succ _), hcol]
      exact L.collapse_congr e.symm _ _ _ _ _ _

/-- The pairing is proper. -/
theorem isProper_pairingCore : (L.pairingCore hj).IsProper where
  isUniquelyCodimOneFace s :=
    (S.IsUniquelyCodimOneFace.iff _ _).2
      ⟨s.q.succ.castSucc, rfl, fun i hi ↦ L.eq_index_of_face_eq s i hi⟩

/-- The pairing is regular: the top moves down, or a push becomes a collapse. -/
theorem isRegular_pairingCore : (L.pairingCore hj).IsRegular := by
  have := L.isProper_pairingCore hj
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular
    (α := ℕ) ⟨fun s ↦ 2 * (s.t : ℕ) + if (s.q : ℕ) = s.t then 1 else 0, ?_⟩
  intro s s' ⟨hne, hlt⟩ hdim
  obtain ⟨m, y, t, q, hT, hU, hd, hg, hk⟩ := s
  obtain ⟨m', y', t', q', hT', hU', hd', hg', hk'⟩ := s'
  obtain rfl : m = m' := by simpa [pairingCore] using hdim
  let s : L.Cell := ⟨m, y, t, q, hT, hU, hd, hg, hk⟩
  let s' : L.Cell := ⟨m, y', t', q', hT', hU', hd', hg', hk'⟩
  obtain ⟨f, hf, hfx⟩ := (SSet.N.le_iff_exists_mono
    (x := ((L.pairingCore hj).type₂ s).toN) (y := ((L.pairingCore hj).type₁ s').toN)).1 hlt.le
  obtain ⟨i, rfl⟩ := @SimplexCategory.eq_δ_of_mono (m + 1) f hf
  have hfx' : (nerve E).δ i y' = (s.face : (nerve E) _⦋m + 1⦌) := hfx
  have hiq : (i : ℕ) ≠ q' + 1 := fun e ↦ hne (Cell.eq_of_face (s' := s')
    (congrArg (fun z : (nerve E) _⦋m + 1⦌ ↦ (S.mk z : (nerve E).S))
      (hfx'.symm.trans (congrArg (fun a ↦ (nerve E).δ a y')
        (Fin.ext (by simpa using e) : i = q'.succ.castSucc)))))
  have hv : ∀ a, y'.obj (i.succAbove a) = s.face.obj a := fun a ↦
    congrArg (fun z : ComposableArrows E (m + 1) ↦ z.obj a) hfx'
  have htop := s.isTop_faceTop
  have htle : (t : ℕ) ≤ q := s.faceTop_le
  have htle' : (t' : ℕ) ≤ q' := s'.faceTop_le
  have hp : (i.succAbove s.faceTop.castSucc : ℕ) ≤ t' := by
    by_contra hlt'
    have h₁ : lev (y'.obj t'.succ) ≤ lev (y'.obj (i.succAbove s.faceTop.castSucc)) :=
      L.lev_le y' (Fin.le_def.2 (by simp; omega))
    rw [hv, htop.1] at h₁
    exact absurd hT'.2 (not_lt.2 h₁)
  change 2 * (t : ℕ) + (if (q : ℕ) = t then 1 else 0) <
    2 * (t' : ℕ) + (if (q' : ℕ) = t' then 1 else 0)
  by_cases hi₁ : (i : ℕ) ≤ t'
  · have : (t : ℕ) < t' := by
      by_cases h : (t : ℕ) < i
      · omega
      · rw [succAbove_val_of_le (by simp [s, Cell.faceTop]; omega)] at hp
        simp [s, Cell.faceTop] at hp
        omega
    split_ifs <;> omega
  have htt : (t : ℕ) = t' := by
    have h₁ : IsTop lev j s.face (⟨t', by omega⟩ : Fin (m + 1)) := by
      refine ⟨(congrArg lev (hv _)).symm.trans ?_, lt_of_lt_of_le hT'.2 ?_⟩
      · rw [show i.succAbove (⟨t', by omega⟩ : Fin (m + 1)).castSucc = t'.castSucc from
          Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))]
        exact hT'.1
      · rw [← hv]
        refine L.lev_le y' (Fin.le_def.2 ?_)
        by_cases h : (t' : ℕ) + 1 < i
        · rw [succAbove_val_of_lt (by simpa using h)]; simp
        · rw [succAbove_val_of_le (by simp; omega)]; simp
    simpa [s, Cell.faceTop] using congrArg Fin.val (L.isTop_unique htop h₁)
  by_cases hi₂ : (i : ℕ) = t' + 1
  · rcases hk' with a' | ⟨a', b', -⟩
    · omega
    refine absurd (Or.inr fun a ↦ ?_) hg
    change N (s.face.obj a)
    rw [← hv]
    exact b' _ fun e ↦ Fin.succAbove_ne i a (e.trans (Fin.ext (by simp [hi₂])))
  have hpush : L.IsPushed s.face s.faceTop := by
    obtain ⟨ha, hu⟩ := hU'
    have e := hv s.faceTop.castSucc
    rw [show i.succAbove s.faceTop.castSucc = t'.castSucc from
      Fin.ext ((succAbove_val_of_lt (by simp [s, Cell.faceTop]; omega)).trans
        (by simp [s, Cell.faceTop, htt]))] at e
    refine ⟨(congrArg lev e).symm.trans ha, ?_⟩
    refine (congrArg (fun z : ComposableArrows E (m + 1) ↦
      arr z s.faceTop.castSucc s.faceTop.succ s.faceTop.castSucc_le_succ) hfx').symm.trans ?_
    change arr ((nerve E).δ i y' : ComposableArrows E (m + 1)) _ _ _ = _
    rw [arr_δ, arr_congr y' (a' := t'.castSucc) (b' := t'.succ)
      (Fin.ext ((succAbove_val_of_lt (by simp [s, Cell.faceTop]; omega)).trans
        (by simp [s, Cell.faceTop, htt])))
      (Fin.ext ((succAbove_val_of_lt (by simp [s, Cell.faceTop]; omega)).trans
        (by simp [s, Cell.faceTop, htt])))
      _ t'.castSucc_le_succ, hu]
    exact L.unit_congr e _ _
  have hq : (q : ℕ) = t + 1 := by
    rcases hk with a | ⟨a, -, -⟩
    · exact absurd hpush (s.not_isPushed_faceTop a)
    · exact a
  rcases hk' with a' | ⟨a', -, ha, hN', hP', hcol⟩
  · rw [if_pos a', if_neg (show ¬ (q : ℕ) = t by omega)]
    omega
  · exfalso
    refine s.not_isCollapsed_face hq ?_
    have e := hv s.faceTop.castSucc
    rw [show i.succAbove s.faceTop.castSucc = t'.castSucc from
      Fin.ext ((succAbove_val_of_lt (by simp [s, Cell.faceTop]; omega)).trans
        (by simp [s, Cell.faceTop, htt]))] at e
    refine ⟨(congrArg lev e).symm.trans ha, e ▸ hN', by simp only [← e]; exact hP', ?_⟩
    refine (congrArg (fun z : ComposableArrows E (m + 1) ↦
      arr z q.castSucc q.succ q.castSucc_le_succ) hfx').symm.trans ?_
    change arr ((nerve E).δ i y' : ComposableArrows E (m + 1)) _ _ _ = _
    rw [arr_δ, arr_congr y' (a' := q'.castSucc.castSucc) (b' := q'.castSucc.succ)
      (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp; omega)))
      (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp; omega)))
      _ (Fin.castSucc_le_succ _), hcol]
    exact L.collapse_congr e _ _ _ _ _ _

include L in
/-- Chains missing a level other than `j + 1`, with the chains of null objects, include into
the nerve by an inner anodyne extension. -/
theorem innerAnodyneExtensions_given : innerAnodyneExtensions (given lev j N).ι := by
  have := L.isRegular_pairingCore hj
  have : (L.pairingCore hj).IsInner :=
    { ne_zero := fun _ ↦ Fin.ne_zero_of_lt (a := 0) (Fin.lt_def.2 (by simp [pairingCore]))
      ne_last := fun _ ↦ Fin.castSucc_ne_last _ }
  exact (L.pairingCore hj).pairing.innerAnodyneExtensions

end

end LevelPush

end InfinityCat
