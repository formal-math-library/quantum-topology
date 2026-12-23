/-
Berge bases from chains with linear ends.
-/
import Canon.Lemmas.FurtherProofs.VertexBasis.Chain

/-!
# Berge bases with linear ends

For a chain of combinations of segments and runs with linear ends, the norms, the entries at `0` and
the number of vectors are computed with the coefficients as well.  As many vectors as the lattice
has dimensions, forming a chain, span it as soon as their span contains the standard vectors.

## Main definitions

* `FurtherProofs.VertexBasis.Mark`, `IsMarks`: norms and entries at `0`.

## Main statements

* `FurtherProofs.VertexBasis.isVertexChain`: chain, norms and entries by comparison.
* `FurtherProofs.VertexBasis.IsVertexChain.hasBergeBasis`: a Berge basis from such a chain.
* `FurtherProofs.VertexBasis.mem_span_of_sum`: membership in the span of a list.
-/

namespace FurtherProofs.VertexBasis

open Greene Matrix

variable {n a b c : ℕ} {N : Form} {J : Comb} {I : List Item}

/-! ### Norms and entries -/

/-- A norm with an entry at `0`, or a run of vectors of norm two that vanish there. -/
inductive Mark
  /-- A norm and an entry. -/
  | one (f : Form) (w : ℤ)
  /-- The length of a run. -/
  | two (f : Form)

/-- The norms and entries of a mark. -/
def Mark.list (a b c : ℕ) : Mark → List (ℤ × ℤ)
  | one f w => [((f.eval a b c : ℕ), w)]
  | two f => List.replicate (f.eval a b c) (2, 0)

/-- Whether all segments of a combination start at `0` or later, and whether they are not empty. -/
def Comb.placed (J : Comb) : Bool :=
  J.all fun p => Form.le ⟨1, 0, 0, 0⟩ p.s || p.s.same ⟨0, 0, 0, 0⟩ && Form.le ⟨1, 0, 0, 0⟩ p.e

/-- The entry at `0` of a placed combination. -/
def Comb.entry : Comb → ℤ
  | [] => 0
  | p :: J => (bif p.s.same ⟨0, 0, 0, 0⟩ then bif p.neg then -1 else 1 else 0) + entry J

/-- The entry at `0`. -/
theorem Comb.vec_dotProduct_unit (h : J.placed = true) :
    (J.vec a b c : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = J.entry := by
  induction J with
  | nil => exact zero_dotProduct _
  | cons p J ih =>
    rw [placed, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
    have hz : ∀ f : Form, f.same ⟨0, 0, 0, 0⟩ = true → f.eval a b c = 0 := fun f hf => by
      rw [Form.eval_eq hf]
      simp [Form.eval]
    have h1 : ∀ f : Form, Form.le ⟨1, 0, 0, 0⟩ f = true → 1 ≤ f.eval a b c := fun f hf =>
      (by simp [Form.eval] : 1 = Form.eval a b c ⟨1, 0, 0, 0⟩).trans_le (Form.eval_le hf)
    have key : (seg (p.s.eval a b c) (p.e.eval a b c) : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 =
        bif p.s.same ⟨0, 0, 0, 0⟩ then 1 else 0 := by
      rw [seg_dotProduct_unit _ _ (Nat.zero_le _)]
      cases hs : p.s.same ⟨0, 0, 0, 0⟩
      · rw [hs] at h
        have := h1 _ (h.1.resolve_right fun e => Bool.false_ne_true e.1)
        exact if_neg (by omega)
      · rw [hz _ hs]
        rcases h.1 with e | e
        · have := h1 _ e
          rw [hz _ hs] at this
          omega
        · exact if_pos ⟨le_rfl, h1 _ e.2⟩
    rw [vec, add_dotProduct, ih h.2, entry]
    congr 1
    rw [pieceVec]
    cases p.neg
    · rw [cond_false, key]
      rfl
    · rw [cond_true, neg_dotProduct, key]
      cases p.s.same ⟨0, 0, 0, 0⟩ <;> rfl

/-- Whether the norms and the entries at `0` of a list of items are the given ones. -/
def marks (N : Form) : List Item → List Mark → Bool
  | [], [] => true
  | .vec J :: I, .one f w :: D => J.comparable N J && (Comb.count false J J).same
      ((Comb.count true J J).add f) && (J.placed && decide (J.entry = w)) && marks N I D
  | .run r :: I, .two f :: D => r.inside N && (Form.le ⟨2, 0, 0, 0⟩ r.s && r.len.same f) &&
      marks N I D
  | _, _ => false

/-- The norms and the entries at `0`. -/
theorem decoration_vectors (hN : N.eval a b c = n) : ∀ {I : List Item} {D : List Mark},
    marks N I D = true → decoration (vectors a b c I : List (Fin (n + 1) → ℤ)) =
      D.flatMap (Mark.list a b c)
  | [], [], _ => rfl
  | .vec J :: I, .one f w :: D, h => by
    rw [marks, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_iff] at h
    rw [List.flatMap_cons, ← decoration_vectors hN h.2]
    refine congrArg (· :: _) (Prod.ext ?_ ((Comb.vec_dotProduct_unit h.1.2.1).trans h.1.2.2))
    have := Form.eval_eq (a := a) (b := b) (c := c) h.1.1.2
    rw [Form.eval_add] at this
    refine (Comb.dotProduct_eq hN h.1.1.1).trans ?_
    push_cast [this]
    ring
  | .run r :: I, .two f :: D, h => by
    rw [marks, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have hs := Form.eval_le (a := a) (b := b) (c := c) h.1.2.1
    rw [show Form.eval a b c ⟨2, 0, 0, 0⟩ = 2 by simp [Form.eval]] at hs
    rw [List.flatMap_cons, ← decoration_vectors hN h.2,
      show (vectors a b c (.run r :: I) : List (Fin (n + 1) → ℤ)) =
        r.list a b c ++ vectors a b c I from List.flatMap_cons .., decoration_append, Mark.list,
      ← Form.eval_eq h.1.2.2]
    congr 1
    refine List.eq_replicate_iff.2 ⟨?_, fun y hy => ?_⟩
    · rw [decoration, List.length_map, Run.list, List.length_map, Run.indices]
      cases r.rev <;> simp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hin := Run.le_of_inside hN h.1.1 hi
      have hi' := Run.mem_indices.1 hi
      have e1 : (stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ stepVec i = 2 := by
        rw [stepVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          unit_dotProduct_unit _ (by omega), unit_dotProduct_unit _ hin.2,
          unit_dotProduct_unit _ (by omega), unit_dotProduct_unit _ hin.2, if_pos rfl,
          if_neg (by omega), if_neg (by omega), if_pos rfl]
        rfl
      have e0 : (stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
        rw [stepVec, sub_dotProduct, unit_dotProduct_unit _ (by omega),
          unit_dotProduct_unit _ (by omega), if_neg (by omega), if_neg (by omega), sub_self]
      rw [Run.vec]
      cases r.neg
      · exact Prod.ext e1 e0
      · have e1' : (-stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ -stepVec i = 2 := by
          rw [neg_dotProduct, dotProduct_neg, neg_neg, e1]
        have e0' : (-stepVec i : Fin (n + 1) → ℤ) ⬝ᵥ unit 0 = 0 := by
          rw [neg_dotProduct, e0, neg_zero]
        exact Prod.ext e1' e0'

/-! ### The number of vectors -/

/-- The number of vectors of a list of items. -/
def size : List Item → Form
  | [] => ⟨0, 0, 0, 0⟩
  | .vec _ :: I => (size I).succ
  | .run r :: I => r.len.add (size I)

/-- The number of vectors. -/
theorem length_vectors : ∀ I : List Item,
    (vectors a b c I : List (Fin (n + 1) → ℤ)).length = (size I).eval a b c
  | [] => by simp [vectors, size, Form.eval]
  | .vec J :: I => by
    rw [size, Form.eval_succ, ← length_vectors I]
    rfl
  | .run r :: I => by
    rw [size, Form.eval_add, ← length_vectors I, vectors, List.flatMap_cons, List.length_append]
    congr 1
    rw [Item.list, Run.list, List.length_map, Run.indices]
    cases r.rev <;> simp

/-! ### Reading norms and entries -/

/-- An integer that is the value of a form. -/
class IsInt (a b c : ℕ) (z : ℤ) (f : outParam Form) : Prop where
  /-- The value of the form. -/
  eq : (f.eval a b c : ℤ) = z

namespace IsInt

variable {y z : ℤ} {t : ℕ} {f g : Form}

/-- A numeral. -/
instance (k : ℕ) : IsInt a b c (no_index (OfNat.ofNat k)) ⟨k, 0, 0, 0⟩ :=
  ⟨by simp [Form.eval]; rfl⟩

/-- A natural number. -/
instance [ht : IsForm a b c t f] : IsInt a b c (t : ℤ) f := ⟨congrArg _ ht.eq⟩

/-- A sum. -/
instance [hy : IsInt a b c y f] [hz : IsInt a b c z g] : IsInt a b c (y + z) (f.add g) :=
  ⟨by rw [Form.eval_add, Nat.cast_add, hy.eq, hz.eq]⟩

end IsInt

/-- A list of norms and entries that is the list of some marks. -/
class IsMarks (a b c : ℕ) (d : List (ℤ × ℤ)) (D : outParam (List Mark)) : Prop where
  /-- The list of the marks. -/
  eq : D.flatMap (Mark.list a b c) = d

namespace IsMarks

variable {d e : List (ℤ × ℤ)} {D E : List Mark} {z w : ℤ} {s t : ℕ} {f g : Form}

/-- The empty list. -/
instance : IsMarks a b c [] [] := ⟨rfl⟩

/-- A list with a first norm. -/
instance [hz : IsInt a b c z f] [hd : IsMarks a b c d D] :
    IsMarks a b c ((z, w) :: d) (.one f w :: D) :=
  ⟨by rw [← hz.eq, ← hd.eq]; rfl⟩

/-- A concatenation. -/
instance [hd : IsMarks a b c d D] [he : IsMarks a b c e E] : IsMarks a b c (d ++ e) (D ++ E) :=
  ⟨by rw [← hd.eq, ← he.eq]; exact List.flatMap_append⟩

/-- The norms of a run. -/
instance [ht : IsForm a b c t f] : IsMarks a b c (List.replicate t (2, 0)) [.two f] :=
  ⟨by rw [← ht.eq]; exact List.append_nil _⟩

/-- An empty tail. -/
instance : IsMarks a b c ((tailTwos z 0).map fun y => (y, (0 : ℤ))) [] := ⟨rfl⟩

/-- A tail by its first norm. -/
instance [hz : IsInt a b c z f] [ht : IsForm a b c t g] :
    IsMarks a b c ((tailTwos z (t + 1)).map fun y => (y, (0 : ℤ))) [.one f 0, .two g] :=
  ⟨by
    rw [← hz.eq, ← ht.eq, tailTwos, List.map_cons, List.map_replicate]
    exact congrArg _ (List.append_nil _)⟩

end IsMarks

/-! ### Berge bases -/

/-- **As many vectors as there are standard vectors, whose span contains these, lie in the
lattice.** -/
theorem dotProduct_eq_zero_of_span {σ : Fin (n + 1) → ℤ} (h : IsChangemaker σ)
    {l : List (Fin (n + 1) → ℤ)} (hlen : l.length = n)
    (hspan : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈ Submodule.span ℤ {x | x ∈ l}) :
    ∀ x ∈ l, x ⬝ᵥ σ = 0 := by
  let x : Fin n → Fin (n + 1) → ℤ := fun i => l[(i : ℕ)]'(i.isLt.trans_eq hlen.symm)
  have hset : {y | y ∈ l} = Set.range x := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      exact ⟨⟨i, hi.trans_eq hlen⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem _
  have hC : ∀ j : Fin n, ∃ C : Fin n → ℤ, ∑ i, C i • x i = standardVector σ j.succ := fun j => by
    have := hspan j.succ (Nat.succ_pos _) (Nat.le_of_lt_succ j.succ.isLt)
    rw [hset, stdVec, dif_pos j.succ.isLt] at this
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
  choose C hC using hC
  have hdet : (Matrix.of C).det ≠ 0 := fun h0 => by
    obtain ⟨w, hw, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hw (funext fun j => ?_)
    refine Fintype.linearIndependent_iff.1 h.standardBasis.linearIndependent w
      (Subtype.ext ?_) j
    rw [Submodule.coe_sum, Submodule.coe_zero]
    have : ∀ j, (((w j • h.standardBasis j : perp σ)) : Fin (n + 1) → ℤ) =
        ∑ i, (w j * C j i) • x i := fun j => by
      rw [Submodule.coe_smul, h.standardBasis_apply]
      change w j • standardVector σ j.succ = _
      rw [← hC, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul (w j) (C j i) (x i)
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul, show ∑ j, w j * C j i = 0 from congrFun hz i, zero_smul]
  have hz : (Matrix.of C).mulVec (fun i => x i ⬝ᵥ σ) = 0 := funext fun j => by
    have := h.standardVector_dotProduct (Fin.succ_ne_zero j)
    rw [← hC, sum_dotProduct] at this
    rw [Pi.zero_apply, ← this, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => (smul_dotProduct (C j i) (x i) σ).symm
  intro y hy
  obtain ⟨i, rfl⟩ : y ∈ Set.range x := hset ▸ hy
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hz) i

/-- A chain with norms and entries at `0` as given, of as many vectors as the lattice has
dimensions. -/
structure IsVertexChain (l : List (Fin (n + 1) → ℤ)) (d : List (ℤ × ℤ)) : Prop where
  /-- The vectors form a chain. -/
  chain : IsChainList l
  /-- The norms and the entries at `0`. -/
  decoration_eq : decoration l = d
  /-- The norms are at least two. -/
  two_le : ∀ y ∈ d, 2 ≤ y.1
  /-- The number of vectors. -/
  length_eq : l.length = n

/-- Whether the norm of a mark is at least two. -/
def Mark.large : Mark → Bool
  | one f _ => Form.le ⟨2, 0, 0, 0⟩ f
  | two _ => true

/-- **A chain with its norms and entries by comparison of the coefficients.** -/
theorem isVertexChain (a b c : ℕ) {l : List (Fin (n + 1) → ℤ)} {d : List (ℤ × ℤ)} {D : List Mark}
    [hn : IsForm a b c n N] [hl : IsItems a b c l I] [hd : IsMarks a b c d D]
    (h : (isChain N I && (marks N I D && (D.all Mark.large && (size I).same N))) = true) :
    IsVertexChain l d := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain rfl := hl.eq
  obtain rfl := hd.eq
  refine ⟨isChainList_vectors hn.eq h1, decoration_vectors hn.eq h2, fun y hy => ?_, ?_⟩
  · obtain ⟨m, hm, hy⟩ := List.mem_flatMap.1 hy
    have := List.all_eq_true.1 h3 m hm
    cases m with
    | one f w =>
      rw [List.mem_singleton.1 hy]
      have := Form.eval_le (a := a) (b := b) (c := c) this
      rw [show Form.eval a b c ⟨2, 0, 0, 0⟩ = 2 by simp [Form.eval]] at this
      exact Int.ofNat_le.2 this
    | two f => rw [List.eq_of_mem_replicate hy]
  · rw [length_vectors, Form.eval_eq h4, hn.eq]

/-- **A Berge basis from a chain.** -/
theorem IsVertexChain.hasBergeBasis {σ : Fin (n + 1) → ℤ} {l : List (Fin (n + 1) → ℤ)}
    {d : List (ℤ × ℤ)} (hl : IsVertexChain l d) (h : IsChangemaker σ)
    (hspan : ∀ j, 1 ≤ j → j ≤ n → stdVec σ j ∈ Submodule.span ℤ {x | x ∈ l})
    (hk : IsBergeParameter (num (d.map Prod.fst)) (weightSum [] d) ∨
      IsBergeParameter (num (d.map Prod.fst)) (-weightSum [] d)) : HasBergeBasis σ := by
  obtain ⟨hc, rfl, h2, hlen⟩ := hl
  rw [map_fst_decoration] at hk
  refine ⟨l, ⟨hc, dotProduct_eq_zero_of_span h hlen hspan, fun a ha => ?_, fun j hj => ?_⟩, hk⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact h2 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  · have := hspan j (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hj)) (Nat.le_of_lt_succ j.isLt)
    rwa [stdVec, dif_pos j.isLt] at this

/-! ### Membership in the span -/

/-- The jumps of a multiple of a combination. -/
def Comb.jumps (z : ℤ) : Comb → List (ℤ × Form)
  | [] => []
  | p :: J => (bif p.neg then -z else z, p.s) :: (bif p.neg then z else -z, p.e) :: jumps z J

/-- Whether all segments of a combination run upwards. -/
def Comb.upward (J : Comb) : Bool := J.all fun p => p.s.le p.e

/-- The vector of jumps. -/
def jumpVec (a b c : ℕ) (T : List (ℤ × Form)) : Fin (n + 1) → ℤ :=
  (T.map fun q => q.1 • (seg (q.2.eval a b c) (n + 1) : Fin (n + 1) → ℤ)).sum

/-- A multiple of a combination by its jumps. -/
theorem jumpVec_jumps {z : ℤ} (h : J.upward = true) :
    (jumpVec a b c (J.jumps z) : Fin (n + 1) → ℤ) = z • J.vec a b c := by
  induction J with
  | nil => exact (smul_zero z).symm
  | cons p J ih =>
    rw [Comb.upward, List.all_cons, Bool.and_eq_true] at h
    have hp : (seg (p.s.eval a b c) (p.e.eval a b c) : Fin (n + 1) → ℤ) =
        seg (p.s.eval a b c) (n + 1) - seg (p.e.eval a b c) (n + 1) := by
      funext i
      have := Form.eval_le (a := a) (b := b) (c := c) h.1
      have := i.isLt
      simp only [Pi.sub_apply, seg_apply]
      split_ifs <;> omega
    have := ih h.2
    rw [jumpVec] at this
    rw [jumpVec, Comb.jumps, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, this,
      Comb.vec, Comb.pieceVec, smul_add, ← add_assoc]
    congr 1
    cases p.neg
    · rw [cond_false, cond_false, cond_false, hp, smul_sub, neg_smul, sub_eq_add_neg]
    · rw [cond_true, cond_true, cond_true, hp, smul_neg, smul_sub, neg_smul, neg_sub,
        sub_eq_neg_add]

/-- A list of jumps with one more jump. -/
def addJump (q : ℤ × Form) : List (ℤ × Form) → List (ℤ × Form)
  | [] => [q]
  | p :: T => bif p.2.same q.2 then (p.1 + q.1, p.2) :: T else p :: addJump q T

/-- The vector with one more jump. -/
theorem jumpVec_addJump (q : ℤ × Form) (T : List (ℤ × Form)) :
    (jumpVec a b c (addJump q T) : Fin (n + 1) → ℤ) = jumpVec a b c (q :: T) := by
  induction T with
  | nil => rfl
  | cons p T ih =>
    rw [addJump]
    cases h : p.2.same q.2
    · rw [cond_false, jumpVec, List.map_cons, List.sum_cons, ← jumpVec, ih]
      simp only [jumpVec, List.map_cons, List.sum_cons]
      exact add_left_comm _ _ _
    · simp only [cond_true, jumpVec, List.map_cons, List.sum_cons, add_smul, Form.eval_eq h]
      abel

/-- Whether the jumps of a list cancel. -/
def cancels (T : List (ℤ × Form)) : Bool := (T.foldr addJump []).all fun q => decide (q.1 = 0)

/-- Jumps that cancel give the vector zero. -/
theorem jumpVec_eq_zero {T : List (ℤ × Form)} (h : cancels T = true) :
    (jumpVec a b c T : Fin (n + 1) → ℤ) = 0 := by
  have hT : (jumpVec a b c (T.foldr addJump []) : Fin (n + 1) → ℤ) = jumpVec a b c T := by
    clear h
    induction T with
    | nil => rfl
    | cons q T ih =>
      rw [List.foldr_cons, jumpVec_addJump]
      simp only [jumpVec, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
  rw [← hT, jumpVec]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [of_decide_eq_true (List.all_eq_true.1 h q hq), zero_smul]

/-- The sum of the vectors of a run, and a combination itself. -/
def Item.total : Item → Comb
  | vec J => J
  | run r => [⟨r.neg, r.s.sub ⟨1, 0, 0, 0⟩, r.s⟩, ⟨!r.neg, r.top, r.top.succ⟩]

/-- Whether the total of an item is its sum. -/
def Item.sound : Item → Bool
  | vec J => J.upward
  | run r => Form.le ⟨1, 0, 0, 0⟩ r.s

/-- The jumps of a sum of multiples of items, with a list of coefficients. -/
def sumJumps : List Item → List ℤ → List (ℤ × Form)
  | i :: I, z :: Z => bif decide (z = 0) then sumJumps I Z else i.total.jumps z ++ sumJumps I Z
  | _, _ => []

/-- The vectors of norm two from `s` on add up to a difference of unit vectors. -/
theorem sum_stepRun (s : ℕ) (hs : 1 ≤ s) (t : ℕ) :
    (stepRun s t : List (Fin (n + 1) → ℤ)).sum = unit (s - 1) - unit (s + t - 1) := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [stepRun_succ, List.sum_cons, ih _ (Nat.succ_pos _), stepVec, Nat.succ_sub_one,
      sub_add_sub_cancel]
    congr 2
    omega

/-- The sum of the vectors of a run. -/
theorem Run.sum_list (r : Run) : (r.list a b c : List (Fin (n + 1) → ℤ)).sum =
    bif r.neg then -(stepRun (r.s.eval a b c) (r.len.eval a b c)).sum
    else (stepRun (r.s.eval a b c) (r.len.eval a b c)).sum := by
  have hneg : ∀ l : List ℕ, (l.map fun i => (-stepVec i : Fin (n + 1) → ℤ)).sum =
      -(l.map stepVec).sum := fun l => by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]
  rw [list, indices, stepRun, show (r.vec : ℕ → Fin (n + 1) → ℤ) = fun i => r.vec i from rfl]
  unfold vec
  cases r.neg <;> cases r.rev <;> simp [List.map_reverse, List.sum_reverse, hneg]

/-- The total of an item as a sum of its vectors. -/
theorem Item.total_vec {i : Item} (h : i.sound = true) :
    i.total.upward = true ∧
      (i.total.vec a b c : Fin (n + 1) → ℤ) = (i.list a b c : List (Fin (n + 1) → ℤ)).sum := by
  cases i with
  | vec J => exact ⟨h, (add_zero _).symm⟩
  | run r =>
    have hle : (r.s.sub ⟨1, 0, 0, 0⟩).le r.s = true := by
      simp [Form.le, Form.sub]
    have htop : r.top.le r.top.succ = true := by simp [Form.le, Form.succ]
    have hs : 1 ≤ r.s.eval a b c :=
      (by simp [Form.eval] : 1 = Form.eval a b c ⟨1, 0, 0, 0⟩).trans_le (Form.eval_le h)
    have e1 : (seg ((r.s.sub ⟨1, 0, 0, 0⟩).eval a b c) (r.s.eval a b c) : Fin (n + 1) → ℤ) =
        unit (r.s.eval a b c - 1) := by
      rw [Form.eval_sub h, ← seg_self_succ, show Form.eval a b c ⟨1, 0, 0, 0⟩ = 1 by
        simp [Form.eval], Nat.sub_add_cancel hs]
    have e2 : (seg (r.top.eval a b c) (r.top.succ.eval a b c) : Fin (n + 1) → ℤ) =
        unit (r.s.eval a b c + r.len.eval a b c - 1) := by
      rw [Form.eval_succ, seg_self_succ, Run.eval_top h]
    refine ⟨by simp [Comb.upward, total, hle, htop], ?_⟩
    rw [list, Run.sum_list, sum_stepRun _ hs, total, Comb.vec, Comb.vec, Comb.vec, Comb.pieceVec,
      Comb.pieceVec, e1, e2, add_zero]
    cases r.neg
    · exact (sub_eq_add_neg _ _).symm
    · rw [Bool.not_true, cond_true, cond_true, cond_false, neg_sub, sub_eq_neg_add]

/-- **Membership in the span of a list.** A combination that is a sum of multiples of the vectors of
the list and of the sums of its runs. -/
theorem mem_span_of_sum (a b c : ℕ) {l : List (Fin (n + 1) → ℤ)} {x : Fin (n + 1) → ℤ}
    [hl : IsItems a b c l I] [hx : IsComb a b c x J] (Z : List ℤ)
    (h : (I.all Item.sound && (J.upward && cancels (J.jumps (-1) ++ sumJumps I Z))) = true) :
    x ∈ Submodule.span ℤ {y | y ∈ l} := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hI, hJ, h0⟩ := h
  obtain rfl := hl.eq
  obtain rfl := hx.eq
  have hsum : ∀ (I : List Item) (Z : List ℤ), I.all Item.sound = true →
      (jumpVec a b c (sumJumps I Z) : Fin (n + 1) → ℤ) ∈
        Submodule.span ℤ {y | y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ))} := by
    intro I
    induction I with
    | nil => exact fun Z _ => Submodule.zero_mem _
    | cons i I ih =>
      intro Z hI
      rw [List.all_cons, Bool.and_eq_true] at hI
      have hmono : Submodule.span ℤ {y | y ∈ (vectors a b c I : List (Fin (n + 1) → ℤ))} ≤
          Submodule.span ℤ {y | y ∈ (vectors a b c (i :: I) : List (Fin (n + 1) → ℤ))} :=
        Submodule.span_mono fun y hy => by
          change y ∈ i.list a b c ++ vectors a b c I
          exact List.mem_append_right _ hy
      cases Z with
      | nil => exact Submodule.zero_mem _
      | cons z Z =>
        rw [sumJumps]
        cases decide (z = 0)
        · obtain ⟨hup, htot⟩ := Item.total_vec (n := n) (a := a) (b := b) (c := c) hI.1
          have : (jumpVec a b c (i.total.jumps z ++ sumJumps I Z) : Fin (n + 1) → ℤ) =
              z • (i.list a b c : List (Fin (n + 1) → ℤ)).sum + jumpVec a b c (sumJumps I Z) := by
            rw [← htot, ← jumpVec_jumps hup, jumpVec, List.map_append, List.sum_append]
            rfl
          rw [cond_false, this]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (list_sum_mem fun y hy =>
            Submodule.subset_span ?_)) (hmono (ih Z hI.2))
          change y ∈ i.list a b c ++ vectors a b c I
          exact List.mem_append_left _ hy
        · exact hmono (ih Z hI.2)
  have key := jumpVec_eq_zero (n := n) (a := a) (b := b) (c := c) h0
  rw [jumpVec, List.map_append, List.sum_append, ← jumpVec, ← jumpVec, jumpVec_jumps hJ, neg_smul,
    one_smul, neg_add_eq_zero] at key
  rw [key]
  exact hsum I Z hI

end FurtherProofs.VertexBasis
