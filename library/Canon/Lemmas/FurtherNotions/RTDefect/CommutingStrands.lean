/-
Strands along pieces of walls commute.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PassingStrands
import Canon.Lemmas.FurtherNotions.RTDefect.PieceOrder
import Canon.Lemmas.FurtherNotions.RTDefect.RegularPair

/-!
# Strands along pieces of walls

On a drawn sphere the actions of the algebras of the walls at the punctures commute up to the
braiding, in the order in which the walls are met.  Along every piece of a wall a strand of its
algebra can be joined to the morphisms between the two rows of punctures.  This is a projection.  As
pieces of walls do not cross, these projections commute.

## Main results

* `FurtherNotions.RTDefect.pairwise_actions`: the actions at a puncture.
* `FurtherNotions.RTDefect.IsPieceStrand d p`: `p` is the strand along a piece of a wall.
* `FurtherNotions.RTDefect.IsPieceStrand.isIdempotentElem`: it is a projection.
* `FurtherNotions.RTDefect.IsPieceStrand.commute`: the strands along two pieces.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT DefectTQFT.RTDefect
open FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

/-- The opposite of an algebra, which passes behind, acts on it before the algebra itself. -/
theorem braidCommute_mul_inv {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    (A : B) [MonObj A] : BraidCommute ((β_ A A).inv ≫ μ[A]) μ[A] := by
  have h := BraidedCategory.braiding_inv_naturality_right A μ[A]
  rw [BraidedCategory.braiding_tensor_left_inv] at h
  rw [BraidCommute, reassoc_of% h]
  simp [MonObj.mul_assoc]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The walls at a puncture act on its object one after the other. -/
theorem pairwise_actions {R : Finset ι} (X : StrandLabel P E R) :
    X.actions.Pairwise fun e e' => BraidCommute e.2.2 e'.2.2 := by
  match X with
  | .inl x => exact List.pairwise_ofFn.2 fun i j h => (lineMultimodule x.1 x.2).2.2 i j h
  | .inr (w, s) =>
    refine List.pairwise_pair.2 ?_
    have h (A : (regionProduct E R).carrier) {M : (regionProduct E R).carrier} (a : A ⊗ M ⟶ M) :
        𝟙 A ▷ M ≫ a = a := by simp
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (braidCommute_mul_inv _).restrict_left _
    · exact (congrArg (BraidCommute _) (h _ _)).mpr (braidCommute_mul _)

variable {d : EquatorialSphere P E} {behind behind' b b' : Bool} {i : Fin (d.marks b).length}
  {i' : Fin (d.marks b').length}

/-- The position of a member in a list without repetitions, from the other end. -/
theorem idxOf_reverse_lt {l : List ℕ} (hl : l.Nodup) {m n : ℕ} {a b : ℕ} (hm : l[m]? = some a)
    (hn : l[n]? = some b) : l.reverse.idxOf a < l.reverse.idxOf b ↔ n < m := by
  obtain ⟨hm₁, rfl⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨hn₁, rfl⟩ := List.getElem?_eq_some_iff.1 hn
  have key {m : ℕ} (hm : m < l.length) : l.reverse.idxOf l[m] = l.length - 1 - m := by
    have h := (List.nodup_reverse.2 hl).idxOf_getElem (l.length - 1 - m) (by simp; omega)
    have h' : l.length - 1 - (l.length - 1 - m) = m := by omega
    simpa only [List.getElem_reverse, h'] using h
  rw [key hm₁, key hn₁]
  omega

/-- The next vertices in the walls at a mark are different. -/
theorem nodup_next (d : EquatorialSphere P E) (b : Bool) (i : Fin (d.marks b).length)
    (behind : Bool) : (d.next b i behind).Nodup := by
  obtain ⟨M, h, -, hM⟩ := exists_sector d b i behind
  have h := (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_cons.1 h).2).2).1.sublist hM
  cases behind
  · exact h
  · exact List.nodup_reverse.1 h

/-- The walls at a puncture by their places. -/
theorem mem_ends_iff_getElem? {u : ℕ} {e : WallAction P E (d.obj b i)} :
    (u, e) ∈ d.ends b i behind ↔ ∃ m : ℕ, (d.around b i)[m]? = some u ∧
      (d.strand b i).actions[m]? = some e ∧ decide (m < (d.next b i true).length) = behind := by
  rw [← d.next_append, EquatorialSphere.ends, List.mem_iff_getElem?]
  cases behind
  · simp only [List.getElem?_zip_eq_some, List.getElem?_drop]
    constructor
    · rintro ⟨m, h, h'⟩
      exact ⟨_ + m, (List.getElem?_append_right (Nat.le_add_right _ _)).trans (by simpa using h),
        h', by simp⟩
    · rintro ⟨m, h, h', hm⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (of_decide_eq_false hm))
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
      exact ⟨m, h, h'⟩
  · simp only [List.getElem?_zip_eq_some, if_true, List.drop_zero]
    constructor
    · rintro ⟨m, h, h'⟩
      have hm := (List.getElem?_eq_some_iff.1 h).1
      exact ⟨m, by rwa [List.getElem?_append_left hm], h', by simpa using hm⟩
    · rintro ⟨m, h, h', hm⟩
      exact ⟨m, by rwa [List.getElem?_append_left (of_decide_eq_true hm)] at h, h'⟩

/-- The order of two walls around a mark and their order from the left to the right. -/
theorem xor_isLeftOf {m n u t : ℕ} (hu : (d.around b i)[m]? = some u)
    (ht : (d.around b i)[n]? = some t) (hm : decide (m < (d.next b i true).length) = behind)
    (hn : decide (n < (d.next b i true).length) = behind') (h : m ≠ n) :
    (decide (behind = behind' ∧ IsLeftOf d behind i u i t) ^^ behind) = decide (m < n) := by
  rw [← d.next_append] at hu ht
  have hidx {m u : ℕ} (h : (d.next b i false)[m]? = some u) : (d.next b i false).idxOf u = m := by
    obtain ⟨h₁, rfl⟩ := List.getElem?_eq_some_iff.1 h
    exact (nodup_next d b i false).idxOf_getElem m h₁
  rcases behind <;> rcases behind' <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hm hn
  · rw [List.getElem?_append_right hm] at hu
    rw [List.getElem?_append_right hn] at ht
    simp [IsLeftOf, nextRight, hidx hu, hidx ht]
    omega
  · simp
    omega
  · simp
    omega
  · rw [List.getElem?_append_left hm] at hu
    rw [List.getElem?_append_left hn] at ht
    have h' := idxOf_reverse_lt (nodup_next d b i true) hu ht
    rcases h.lt_or_gt with h | h <;> simp [IsLeftOf, nextRight, h', h, h.not_gt]

/-- Two walls at a mark, of which one comes before the other. -/
theorem braidCommute_of_ends {x z : ℕ × WallAction P E (d.obj b i)} (hx : x ∈ d.ends b i behind)
    (hz : z ∈ d.ends b i behind') (hne : behind = behind' → x.1 ≠ z.1) :
    if (decide (behind = behind' ∧ IsLeftOf d behind i x.1 i z.1)) ^^ behind then
      BraidCommute x.2.2.2 z.2.2.2 else BraidCommute z.2.2.2 x.2.2.2 := by
  obtain ⟨m, hu, hm, hb⟩ := mem_ends_iff_getElem?.1 hx
  obtain ⟨n, ht, hn, hb'⟩ := mem_ends_iff_getElem?.1 hz
  have hmn : m ≠ n := fun e =>
    hne (hb.symm.trans (e ▸ hb')) (Option.some.inj (hu.symm.trans (e ▸ ht)))
  have key {m n : ℕ} {x z} (hm : (d.strand b i).actions[m]? = some x)
      (hn : (d.strand b i).actions[n]? = some z) (h : m < n) : BraidCommute x.2.2 z.2.2 := by
    obtain ⟨hm₁, rfl⟩ := List.getElem?_eq_some_iff.1 hm
    obtain ⟨hn₁, rfl⟩ := List.getElem?_eq_some_iff.1 hn
    exact List.pairwise_iff_getElem.1 (pairwise_actions (d.strand b i)) m n hm₁ hn₁ h
  rw [xor_isLeftOf hu ht hb hb' hmn]
  rcases lt_or_gt_of_ne hmn with h | h
  · simpa [h] using key hm hn h
  · simpa [h.not_gt] using key hn hm h

/-- Strands from the left to two marks in one row pass each other. -/
theorem passes_of_ends {i' : Fin (d.marks b).length} {x : ℕ × WallAction P E (d.obj b i)}
    {z : ℕ × WallAction P E (d.obj b i')} (hx : x ∈ d.ends b i behind)
    (hz : z ∈ d.ends b i' behind') (hne : behind = behind' → i = i' → x.1 ≠ z.1)
    {A A' : (regionProduct E d.regions).carrier} (f : A ⟶ (x.2.1.mon E).X)
    (g : A' ⟶ (z.2.1.mon E).X) :
    Passes ((decide (behind = behind' ∧ IsLeftOf d behind i x.1 i' z.1)) ^^ behind)
      (passAlong behind' (d.obj b) i' (g ▷ _ ≫ z.2.2.2))
      (passAlong behind (d.obj b) i (f ▷ _ ≫ x.2.2.2)) := by
  rw [passes_iff]
  rcases lt_trichotomy i i' with h | rfl | h
  · have hl : IsLeftOf d behind i x.1 i' z.1 := ⟨rfl, .inl h⟩
    have hb := braidCommute_passAlong_of_lt behind (d.obj b) (f ▷ _ ≫ x.2.2.2) (g ▷ _ ≫ z.2.2.2) h
    have e : (decide (behind = behind' ∧ IsLeftOf d behind i x.1 i' z.1) ^^ behind) = !behind' := by
      cases behind <;> cases behind' <;> simp [hl]
    rw [e]
    cases behind'
    exacts [hb.1, hb.2]
  · have hb := braidCommute_of_ends hx hz fun h => hne h rfl
    generalize hσ : (decide (behind = behind' ∧ IsLeftOf d behind i x.1 i z.1) ^^ behind) = σ at *
    have h : σ = behind ∨ σ = !behind' := by
      subst hσ
      by_cases hl : IsLeftOf d behind i x.1 i z.1 <;> cases behind <;> cases behind' <;> simp [hl]
    cases σ
    · exact braidCommute_passAlong (by revert h; cases behind <;> cases behind' <;> decide) _ i
        ((BraidCommute.restrict_left hb g).restrict f)
    · exact braidCommute_passAlong (by revert h; cases behind <;> cases behind' <;> decide) _ i
        ((BraidCommute.restrict_left hb f).restrict g)
  · have hl : ¬ IsLeftOf d behind i x.1 i' z.1 := fun h' => by
      rcases h'.2 with h' | h'
      · exact h.asymm h'
      · exact h.ne (Fin.ext h'.1).symm
    have hb := braidCommute_passAlong_of_lt behind' (d.obj b) (g ▷ _ ≫ z.2.2.2) (f ▷ _ ≫ x.2.2.2) h
    simp only [hl, and_false, decide_false, Bool.false_xor]
    cases behind
    exacts [hb.1, hb.2]

/-- The same for strands to any two marks. -/
theorem rowPasses_of_ends {x : ℕ × WallAction P E (d.obj b i)}
    {z : ℕ × WallAction P E (d.obj b' i')} (hx : x ∈ d.ends b i behind)
    (hz : z ∈ d.ends b' i' behind')
    (hne : behind = behind' → (d.marks b)[i] = (d.marks b')[i'] → x.1 ≠ z.1)
    {A A' : (regionProduct E d.regions).carrier} (f : A ⟶ (x.2.1.mon E).X)
    (g : A' ⟶ (z.2.1.mon E).X) :
    RowPasses (M := fun b => orderedTensor (d.obj b)) behind
      (decide (behind = behind' ∧ IsLeftOf d behind i x.1 i' z.1))
      (passAlong behind' (d.obj b') i' (g ▷ _ ≫ z.2.2.2))
      (passAlong behind (d.obj b) i (f ▷ _ ≫ x.2.2.2)) := by
  have hbb : b ≠ b' → decide (behind = behind' ∧ IsLeftOf d behind i x.1 i' z.1) = false :=
    fun h => decide_eq_false fun h' => h h'.2.1
  rcases b <;> rcases b'
  · exact passes_of_ends hx hz (fun h h' => hne h (congrArg (fun i => (d.marks false)[i]) h')) f g
  · exact hbb Bool.false_ne_true
  · exact hbb Bool.false_ne_true.symm
  · exact passes_of_ends hx hz (fun h h' => hne h (congrArg (fun i => (d.marks true)[i]) h')) f g

/-- The next vertex in a wall at a mark determines the wall and its action. -/
theorem eq_of_mem_ends {x z : ℕ × WallAction P E (d.obj b i)} (hx : x ∈ d.ends b i behind)
    (hz : z ∈ d.ends b i behind) (h : x.1 = z.1) : x = z := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hz
  obtain ⟨hm', hx⟩ := List.getElem?_eq_some_iff.1 (List.getElem?_zip_eq_some.1 hm).1
  obtain ⟨hn', hz⟩ := List.getElem?_eq_some_iff.1 (List.getElem?_zip_eq_some.1 hn).1
  obtain rfl := (nodup_next d b i behind).getElem_inj_iff.1 (hx.trans (h.trans hz.symm))
  exact Option.some.inj (hm.symm.trans hn)

/-- If an end of one piece is between those of another one, then the other end is so as well. -/
theorem isLeftOf_eq_or {u t u' t' : ℕ} {c' : Bool} {j i : Fin (d.marks b).length}
    {j' : Fin (d.marks c').length}
    (h : (IsLeftOf d behind i u i' u' ↔ IsLeftOf d behind j t i' u') ↔
      (IsLeftOf d behind i u j' t' ↔ IsLeftOf d behind j t j' t')) :
    ((IsLeftOf d behind i u i' u' ↔ IsLeftOf d behind j t i' u') ∧
      (IsLeftOf d behind i u j' t' ↔ IsLeftOf d behind j t j' t')) ∨
    ((IsLeftOf d behind i u i' u' ↔ IsLeftOf d behind i u j' t') ∧
      (IsLeftOf d behind j t i' u' ↔ IsLeftOf d behind j t j' t')) := by
  by_cases h₁ : b = b' ∧ b = c'
  · obtain ⟨rfl, rfl⟩ := h₁
    simp only [IsLeftOf, true_and] at h ⊢
    omega
  · left
    rcases not_and_or.1 h₁ with h₁ | h₁
    · have h₂ := iff_of_false (fun h : IsLeftOf d behind i u i' u' => h₁ h.1)
        fun h : IsLeftOf d behind j t i' u' => h₁ h.1
      exact ⟨h₂, h.1 h₂⟩
    · have h₂ := iff_of_false (fun h : IsLeftOf d behind i u j' t' => h₁ h.1)
        fun h : IsLeftOf d behind j t j' t' => h₁ h.1
      exact ⟨h.2 h₂, h₂⟩

attribute [local instance] wallFrobenius

variable (d) in
/-- `p` joins a strand along a piece of a wall, in one half of the drawn sphere, to the morphisms
between the two rows.  The wall leaves the first of its two ends, and `r` says whether this is left
of the other one in the same row. -/
inductive IsPieceStrand :
    Module.End k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)) → Prop
  | intro {behind r b i u c j t w s s' a a'} (hi : (u, ⟨w, s, a⟩) ∈ d.ends b i behind)
      (hj : (t, ⟨w, s', a'⟩) ∈ d.ends c j behind) (hs : s = if b then -1 else 1)
      (hr : r = decide (IsLeftOf d behind i u j t))
      (hl : ∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧
        [(d.marks b)[i], u] <+: l ∧ [(d.marks c)[j], t] <+: l.reverse) :
      IsPieceStrand (alongPiece k behind b c i j
        (strandTurn (regionProduct E d.regions).twist behind s b c (!r).toNat r.toNat _ ▷ _ ≫ a)
        (strandTurn (regionProduct E d.regions).twist behind s' c b r.toNat (!r).toNat _ ▷ _ ≫ a'))

section Piece

variable {r c : Bool} {j : Fin (d.marks c).length} {u t : ℕ} {w : WallAmong P d.regions}
  {s s' : ℤˣ} {a : (w.mon E).X ⊗ d.obj b i ⟶ d.obj b i} {a' : (w.mon E).X ⊗ d.obj c j ⟶ d.obj c j}
  (hi : (u, ⟨w, s, a⟩) ∈ d.ends b i behind) (hj : (t, ⟨w, s', a'⟩) ∈ d.ends c j behind)
  (hs : s = if b then -1 else 1) {l : List ℕ}
  (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [(d.marks b)[i], u] <+: l)
  (hq : [(d.marks c)[j], t] <+: l.reverse)
include hi hj hs hl hp hq

/-- The sign of the wall at the second end of a piece. -/
theorem sign_of_isPiece : s' = if c then 1 else -1 := by
  have h := isInward_of_isPiece d hl hp hq
  rw [(label_end d b i behind hi).2, (label_end d c j behind hj).2, hs] at h
  by_contra hs'
  exact (by decide : ∀ b : Bool, (if b then (-1 : ℤˣ) else 1) ≠ if b then 1 else -1) b (h.2 hs')

/-- The projection of a piece, with its image. -/
theorem isProj_of_ends (hr : r = decide (IsLeftOf d behind i u j t)) :
    let τ := (regionProduct E d.regions).twist
    let T := strandTurn τ behind s b c (!r).toNat r.toNat _ ▷ _ ≫ a
    let T' := strandTurn τ behind s' c b r.toNat (!r).toNat _ ▷ _ ≫ a'
    LinearMap.IsProj
      (LinearMap.eqLocus (strandMap k (X := d.obj) behind b i T) (strandMap k behind c j T'))
      (alongPiece k (X := d.obj) behind b c i j T T') := by
  refine isProj_alongPiece (regionProduct E d.regions).isTwist (comul_mul_wall w) behind r hs
    (sign_of_isPiece hi hj hs hl hp hq) (isSignedAction_of_mem_ends hi)
    (isSignedAction_of_mem_ends hj) ?_
  have h := rowPasses_of_ends hi hj (fun _ e (e' : u = t) => ?_) (𝟙 _) (𝟙 _)
  · simpa [hr] using h
  · have h := isInward_of_isPiece d hl hp hq
    rw [← e, ← e'] at h
    exact iff_not_self h

end Piece

/-- A strand along a piece of a wall is a projection. -/
theorem IsPieceStrand.isIdempotentElem
    {p : Module.End k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))}
    (h : IsPieceStrand d p) : IsIdempotentElem p := by
  obtain ⟨hi, hj, hs, hr, l, hl, hp, hq⟩ := h
  have h := isProj_of_ends hi hj hs hl hp hq hr
  exact LinearMap.ext fun f => h.map_id _ (h.map_mem f)

/-- The strands along two pieces of walls commute, as the pieces do not cross. -/
theorem IsPieceStrand.commute {p q : Module.End k (orderedTensor (d.obj false) ⟶
    orderedTensor (d.obj true))} (hp : IsPieceStrand d p) (hq : IsPieceStrand d q) :
    Commute p q := by
  obtain @⟨behind, x, b, i, u, c, j, t, w, s, s', a, a', hi, hj, hs, hx, l, hl, hli, hlj⟩ := hp
  obtain @⟨behind', x', b', i', u', c', j', t', w', r, r', e, e', hi', hj', hr, hx', l', hl', hli',
    hlj'⟩ := hq
  have hM (v : ℕ) (x) (h : d.sphere.label {v} = some ⟨1, x⟩) :
      v ∈ {v | ∃ b, v ∈ d.marks b} := ⟨_, d.mem_marks v x h⟩
  have hS := (isDefectSphere_sphere d).1
  have hfirst {l : List ℕ} {x y x' y' : ℕ} (h : [x, y] <+: l) (h' : [x', y'] <+: l) :
      x = x' ∧ y = y' := by
    obtain ⟨r, rfl⟩ := h
    obtain ⟨r', h⟩ := h'
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨h.1.symm, h.2.1.symm⟩
  by_cases h : behind = behind' ∧ (l = l' ∨ l.reverse = l')
  · obtain ⟨rfl, rfl | rfl⟩ := h
    · obtain ⟨h₁, rfl⟩ := hfirst hli hli'
      obtain ⟨rfl, h₁⟩ := eq_of_marks_eq d h₁
      obtain rfl := Fin.ext h₁
      cases eq_of_mem_ends hi hi' rfl
      obtain ⟨h₁, rfl⟩ := hfirst hlj hlj'
      obtain ⟨rfl, h₁⟩ := eq_of_marks_eq d h₁
      obtain rfl := Fin.ext h₁
      cases eq_of_mem_ends hj hj' rfl
      obtain rfl := hx.trans hx'.symm
      exact .refl _
    · obtain ⟨h₁, rfl⟩ := hfirst hlj hli'
      obtain ⟨rfl, h₁⟩ := eq_of_marks_eq d h₁
      obtain rfl := Fin.ext h₁
      cases eq_of_mem_ends hj hi' rfl
      have h₁ := isInward_of_isPiece d hl hli hlj
      rw [(label_end d b i behind hi).2, (label_end d c j behind hj).2, hs, hr] at h₁
      exact ((by decide : ∀ b c : Bool, ¬ ((if b then (-1 : ℤˣ) else 1) = (if b then 1 else -1) ↔
        ¬ (if c then (-1 : ℤˣ) else 1) = if c then 1 else -1)) b c h₁).elim
  refine commute_alongPiece k (rowPasses_of_ends hi hi' ?_ _ _) (rowPasses_of_ends hj hi' ?_ _ _)
    (rowPasses_of_ends hi hj' ?_ _ _) (rowPasses_of_ends hj hj' ?_ _ _) ?_ ?_
  · rintro hb h₄ (h₅ : u = u')
    rw [h₄, h₅] at hli
    exact h ⟨hb, .inl (eq_of_isPiece hS hM hl hl' hli.isInfix hli'.isInfix)⟩
  · rintro hb h₄ (h₅ : t = u')
    rw [h₄, h₅] at hlj
    exact h ⟨hb, .inr (eq_of_isPiece hS hM (isPiece_reverse hl) hl' hlj.isInfix hli'.isInfix)⟩
  · rintro hb h₄ (h₅ : u = t')
    rw [h₄, h₅] at hli
    exact h ⟨hb, .inr (List.reverse_eq_iff.2 (eq_of_isPiece hS hM hl (isPiece_reverse hl')
      hli.isInfix hlj'.isInfix))⟩
  · rintro hb h₄ (h₅ : t = t')
    rw [h₄, h₅] at hlj
    exact h ⟨hb, .inl (List.reverse_injective (eq_of_isPiece hS hM (isPiece_reverse hl)
      (isPiece_reverse hl') hlj.isInfix hlj'.isInfix))⟩
  all_goals
    rcases eq_or_ne behind behind' with rfl | hb
    swap
    · simp [hb]
    have hmem {b : Bool} {i : Fin (d.marks b).length} {x : ℕ × WallAction P E (d.obj b i)}
        (hx : x ∈ d.ends b i behind) : x.1 ∈ d.next b i behind := (List.of_mem_zip hx).1
    have hpar := isLeftOf_iff hl hli hlj (hmem hi) (hmem hj) hl' hli' hlj' (hmem hi') (hmem hj')
      (fun e => h ⟨rfl, .inl e⟩) fun e => h ⟨rfl, .inr e⟩
    simp only [true_and, decide_eq_decide]
  · exact hpar
  · rintro rfl
    exact isLeftOf_eq_or hpar

end FurtherNotions.RTDefect

end
