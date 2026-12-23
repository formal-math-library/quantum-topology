import Canon.Lemmas.GroupTheory.FreeGroup.LetterPerm
import Canon.Lemmas.GroupTheory.FreeGroup.WhiteheadMove
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Peak reduction for Whitehead automorphisms

Outer automorphisms are weighed on a list of elements by the total cyclic length of the images.
If two Whitehead generators do not raise the weight of the identity and one lowers it, then at
most six generators lead from the first to the second with all weights in between below that of
the identity. The proof reads the change of weight as a difference of two cuts in the Whitehead
graph and uses that cuts are submodular.

## Main definitions

* `FreeGroup.OuterAut`, `FreeGroup.weight`
* `FreeGroup.WhiteheadGen`: moves and permutations of the letters.
* `FreeGroup.Linked`: joined by few generators through smaller weights.

## Main results

* `FreeGroup.WhiteheadGen.linked_of_le`: peak reduction.
-/

namespace FreeGroup

/-- Inner automorphisms form a normal subgroup. -/
instance normal_range_conj {G : Type*} [Group G] : (MulAut.conj (G := G)).range.Normal where
  conj_mem := by
    rintro - ⟨c, rfl⟩ φ
    exact ⟨φ c, MulEquiv.ext fun x => by simp⟩

/-- Automorphisms of a free group modulo inner ones. -/
abbrev OuterAut (α : Type*) := MulAut (FreeGroup α) ⧸ (MulAut.conj (G := FreeGroup α)).range

variable {α : Type*} [DecidableEq α]

/-- The class of an automorphism modulo inner ones. -/
abbrev toOuter : MulAut (FreeGroup α) →* OuterAut α := QuotientGroup.mk' _

omit [DecidableEq α] in
/-- An inner factor does not change the outer class. -/
theorem toOuter_conj_mul (c : FreeGroup α) (φ : MulAut (FreeGroup α)) :
    toOuter (MulAut.conj c * φ) = toOuter φ := by
  rw [_root_.map_mul, show toOuter (MulAut.conj c) = 1 from
    (QuotientGroup.eq_one_iff _).2 ⟨c, rfl⟩, one_mul]

/-- The total cyclic length of the images of given elements under an automorphism. -/
def autWeight (V : List (FreeGroup α)) (φ : MulAut (FreeGroup α)) : ℕ :=
  (V.map fun g => cyclicLength (φ g)).sum

/-- The weight depends only on the outer class. -/
theorem autWeight_congr (V : List (FreeGroup α)) {φ ψ : MulAut (FreeGroup α)}
    (h : toOuter φ = toOuter ψ) : autWeight V φ = autWeight V ψ := by
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 h
  obtain rfl : ψ = φ * MulAut.conj c := by rw [hc]; group
  simp [autWeight, MulAut.conj_apply]

/-- The total cyclic length of the images of given elements under an outer automorphism. -/
def weight (V : List (FreeGroup α)) (φ : OuterAut α) : ℕ :=
  Quotient.liftOn φ (autWeight V) fun _ _ h => autWeight_congr V (Quotient.sound h)

/-- The weight of an outer class is that of a representative. -/
@[simp] theorem weight_toOuter (V : List (FreeGroup α)) (φ : MulAut (FreeGroup α)) :
    weight V (toOuter φ) = autWeight V φ :=
  rfl

/-- Weighing on an image of a family is weighing the composed class. -/
theorem weight_map (V : List (FreeGroup α)) (θ : MulAut (FreeGroup α)) (φ : OuterAut α) :
    weight (V.map θ) φ = weight V (φ * toOuter θ) := by
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk'_surjective _ φ
  rw [← _root_.map_mul, weight_toOuter, weight_toOuter]
  simp [autWeight, List.map_map, Function.comp_def]

/-- The total number of crossings of a set of letters with the Whitehead graph of given
elements. -/
def cut (V : List (FreeGroup α)) (A : Finset (α × Bool)) : ℕ :=
  (V.map fun g => crossings A (cyclicWord g)).sum

/-- The crossings of a word are submodular in the set of letters. -/
theorem crossings_inter_add_union (A B : Finset (α × Bool)) (w : List (α × Bool)) :
    crossings (A ∩ B) w + crossings (A ∪ B) w ≤ crossings A w + crossings B w := by
  unfold crossings
  induction turns w with
  | nil => simp
  | cons t T ih =>
    have h : (if Crosses (A ∩ B) t then 1 else 0) + (if Crosses (A ∪ B) t then 1 else 0) ≤
        (if Crosses A t then 1 else 0) + (if Crosses B t then 1 else 0 : ℕ) := by
      by_cases a1 : t.1 ∈ A <;> by_cases a2 : flipLetter t.2 ∈ A <;> by_cases b1 : t.1 ∈ B <;>
        by_cases b2 : flipLetter t.2 ∈ B <;> simp [Crosses, a1, a2, b1, b2]
    simp only [List.countP_cons, decide_eq_true_eq]
    omega

/-- The cut is submodular in the set of letters. -/
theorem cut_inter_add_union (V : List (FreeGroup α)) (A B : Finset (α × Bool)) :
    cut V (A ∩ B) + cut V (A ∪ B) ≤ cut V A + cut V B := by
  induction V with
  | nil => simp [cut]
  | cons g V ih =>
    have := crossings_inter_add_union A B (cyclicWord g)
    simp only [cut, List.map_cons, List.sum_cons] at *
    omega

/-- A set of letters and its complement have the same cut. -/
theorem cut_compl [Fintype α] (V : List (FreeGroup α)) (A : Finset (α × Bool)) :
    cut V Aᶜ = cut V A := by
  refine congrArg List.sum (List.map_congr_left fun g _ => List.countP_congr fun t _ => ?_)
  simp only [decide_eq_true_eq]
  simp [Crosses, not_iff_not]

/-- A letter and its inverse have the same cut. -/
theorem cut_flipLetter (V : List (FreeGroup α)) (a : α × Bool) :
    cut V {flipLetter a} = cut V {a} := by
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  rw [crossings_singleton _ (isCyclicallyReduced_cyclicWord g),
    crossings_singleton _ (isCyclicallyReduced_cyclicWord g)]
  rfl

/-- A Whitehead move changes the weight by the cut of its set less that of its letter. -/
theorem WhiteheadMove.autWeight_add_cut (m : WhiteheadMove α) (V : List (FreeGroup α)) :
    autWeight V m.aut + cut V {m.letter} = autWeight V 1 + cut V m.set := by
  induction V with
  | nil => simp [autWeight, cut]
  | cons g V ih =>
    have := m.cyclicLength_aut g
    simp only [autWeight, cut, List.map_cons, List.sum_cons, MulAut.one_apply] at *
    omega

namespace WhiteheadMove

variable [Fintype α] (m : WhiteheadMove α)

/-- The move with the complementary set. -/
def compl : WhiteheadMove α where
  set := m.setᶜ
  letter := flipLetter m.letter
  letter_mem := Finset.mem_compl.2 m.flip_notMem
  flip_notMem := by simp [m.letter_mem]

/-- The complementary move differs by conjugation with its letter. -/
theorem aut_compl : m.compl.aut = MulAut.conj (letterVal m.letter) * m.aut := by
  refine mulAut_ext_letters fun l => ?_
  rw [MulAut.mul_apply, aut_letterVal, aut_letterVal, MulAut.conj_apply]
  by_cases h : l.1 = m.letter.1
  · rw [m.compl.value_of_fst_eq h, m.value_of_fst_eq h]
    rcases fst_eq_fst_iff.1 h with rfl | rfl <;> simp
  · rw [m.compl.value_of_fst_ne h, m.value_of_fst_ne h]
    by_cases h1 : l ∈ m.set <;> by_cases h2 : flipLetter l ∈ m.set <;>
      simp [compl, mult, h1, h2, mul_assoc]

/-- Complementary moves have one outer class. -/
theorem toOuter_compl : toOuter m.compl.aut = toOuter m.aut := by
  rw [aut_compl, toOuter_conj_mul]

end WhiteheadMove

/-- A Whitehead generator: a move or a permutation of the letters. -/
inductive WhiteheadGen (α : Type*)
  /-- A move. -/
  | move (m : WhiteheadMove α)
  /-- A permutation of the letters. -/
  | perm (π : letterPerms α)

namespace WhiteheadGen

/-- The automorphism of a generator. -/
def aut : WhiteheadGen α → MulAut (FreeGroup α)
  | move m => m.aut
  | perm π => permAut π

/-- The outer automorphism of a generator. -/
def outer (t : WhiteheadGen α) : OuterAut α := toOuter t.aut

/-- The inverse generator. -/
def symm : WhiteheadGen α → WhiteheadGen α
  | move m => move m.symm
  | perm π => perm π⁻¹

/-- The inverse generator has the inverse outer class. -/
theorem outer_symm (t : WhiteheadGen α) : t.symm.outer = t.outer⁻¹ := by
  cases t with
  | move m => simp [outer, symm, aut, m.aut_symm]
  | perm π => simp [outer, symm, aut]

/-- A permutation generator keeps the weight. -/
theorem weight_perm (π : letterPerms α) (V : List (FreeGroup α)) (φ : OuterAut α) :
    weight V ((perm π).outer * φ) = weight V φ := by
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk'_surjective _ φ
  rw [outer, ← _root_.map_mul, weight_toOuter, weight_toOuter]
  simp [autWeight, aut]

end WhiteheadGen

/-- The outer automorphism of a list of generators, the head acting first. -/
def pathOuter : List (WhiteheadGen α) → OuterAut α
  | [] => 1
  | t :: L => pathOuter L * t.outer

/-- The value of a concatenation is the product of the values in reverse order. -/
theorem pathOuter_append (L M : List (WhiteheadGen α)) :
    pathOuter (L ++ M) = pathOuter M * pathOuter L := by
  induction L with
  | nil => simp [pathOuter]
  | cons t L ih => simp [pathOuter, ih, mul_assoc]

/-- All proper intermediate weights of a path from `φ` are less than `b`. -/
def Below (V : List (FreeGroup α)) (b : ℕ) : OuterAut α → List (WhiteheadGen α) → Prop
  | _, [] => True
  | φ, t :: L => (L ≠ [] → weight V (t.outer * φ) < b) ∧ Below V b (t.outer * φ) L

/-- Two paths below a bound that meet below it join to a path below it. -/
theorem below_append {V : List (FreeGroup α)} {b : ℕ} {φ : OuterAut α}
    {L M : List (WhiteheadGen α)} (hL : Below V b φ L) (hM : Below V b (pathOuter L * φ) M)
    (hmid : weight V (pathOuter L * φ) < b) : Below V b φ (L ++ M) := by
  induction L generalizing φ with
  | nil => simpa [pathOuter] using hM
  | cons t L ih =>
    simp only [pathOuter, mul_assoc] at hM hmid
    refine ⟨fun hne => ?_, ih hL.2 hM hmid⟩
    rcases L.eq_nil_or_concat' with rfl | ⟨L', s, rfl⟩
    · simpa [pathOuter] using hmid
    · exact hL.1 (by simp)

/-- At most `k` generators lead from `φ` to `ψ` with all weights in between below that of the
identity. -/
def Linked (V : List (FreeGroup α)) (k : ℕ) (φ ψ : OuterAut α) : Prop :=
  ∃ L : List (WhiteheadGen α), L.length ≤ k ∧ pathOuter L * φ = ψ ∧
    Below V (weight V 1) φ L

variable {V : List (FreeGroup α)} {φ ψ χ : OuterAut α} {i j : ℕ}

/-- A link by few steps is one by any larger number of steps. -/
theorem Linked.mono (h : Linked V i φ ψ) (hij : i ≤ j) : Linked V j φ ψ :=
  let ⟨L, hL, he, hb⟩ := h
  ⟨L, hL.trans hij, he, hb⟩

/-- One generator links two classes in one step. -/
theorem Linked.single (t : WhiteheadGen α) (h : t.outer * φ = ψ) : Linked V 1 φ ψ :=
  ⟨[t], le_rfl, by simpa [pathOuter] using h, fun h => absurd rfl h, trivial⟩

/-- Links that meet at a class lighter than the identity compose. -/
theorem Linked.trans (h : Linked V i φ χ) (h' : Linked V j χ ψ)
    (hχ : weight V χ < weight V 1) : Linked V (i + j) φ ψ := by
  obtain ⟨L, hL, rfl, hb⟩ := h
  obtain ⟨M, hM, rfl, hb'⟩ := h'
  exact ⟨L ++ M, by simp; omega, by rw [pathOuter_append, mul_assoc], below_append hb hb' hχ⟩

/-- Links can be reversed. -/
theorem Linked.symm (h : Linked V i φ ψ) : Linked V i ψ φ := by
  obtain ⟨L, hL, he, hb⟩ := h
  suffices key : ∀ (L : List (WhiteheadGen α)) (φ : OuterAut α), Below V (weight V 1) φ L →
      Linked V L.length (pathOuter L * φ) φ from (he ▸ key L φ hb).mono hL
  intro L
  induction L with
  | nil => exact fun φ _ => ⟨[], le_rfl, by simp [pathOuter], trivial⟩
  | cons t L ih =>
    intro φ hb
    have h1 : Linked V 1 (t.outer * φ) φ := .single t.symm (by simp [WhiteheadGen.outer_symm])
    rcases L.eq_nil_or_concat' with rfl | hne
    · simpa [pathOuter] using h1
    · have h2 := (ih _ hb.2).trans h1 (hb.1 (by rintro rfl; simp at hne))
      simpa [pathOuter, mul_assoc, List.length_cons] using h2

namespace WhiteheadMove

variable {m n : WhiteheadMove α}

/-- The weight of a move and the cut of its letter add up to the weight of the identity and the cut
of its set. -/
theorem weight_add_cut (m : WhiteheadMove α) :
    weight V (toOuter m.aut) + cut V {m.letter} = weight V 1 + cut V m.set := by
  rw [weight_toOuter, m.autWeight_add_cut]
  rfl

/-- Two moves with the same letter whose sets meet in it alone compose to one on the union. -/
theorem aut_mul_of_inter {k : WhiteheadMove α} (hl : k.letter = m.letter)
    (hn : n.letter = m.letter) (hset : k.set = n.set ∪ m.set)
    (hinter : n.set ∩ m.set = {m.letter}) : n.aut * m.aut = k.aut := by
  refine mulAut_ext_letters fun l => ?_
  rw [MulAut.mul_apply, m.aut_letterVal, k.aut_letterVal]
  by_cases h : l.1 = m.letter.1
  · rw [m.value_of_fst_eq h, n.aut_letterVal, n.value_of_fst_eq (by rw [hn]; exact h),
      k.value_of_fst_eq (by rw [hl]; exact h)]
  · have hna : n.aut (letterVal m.letter) = letterVal m.letter := by
      rw [n.aut_letterVal, ← hn, n.value_letter]
    have hd : ∀ p : α × Bool, p.1 ≠ m.letter.1 → k.mult p = n.mult p * n.aut (m.mult p) := by
      intro p hp
      have hne : p ≠ m.letter := fun e => hp (by rw [e])
      have hnot : ¬(p ∈ n.set ∧ p ∈ m.set) := fun e => hne (by
        simpa [hinter] using (Finset.mem_inter.2 e : p ∈ n.set ∩ m.set))
      by_cases h1 : p ∈ n.set <;> by_cases h2 : p ∈ m.set
      · exact absurd ⟨h1, h2⟩ hnot
      all_goals simp [mult, hset, hl, hn, h1, h2, hna]
    rw [m.value_of_fst_ne h, _root_.map_mul n.aut, _root_.map_mul n.aut, _root_.map_inv n.aut,
      n.aut_letterVal, n.value_of_fst_ne (by rw [hn]; exact h),
      k.value_of_fst_ne (by rw [hl]; exact h), hd l h, hd (flipLetter l) h]
    group

variable [Fintype α]

/-- Disjoint sets with inverse letters: one move leads from the first to the second. -/
theorem linked_of_letter_eq_flip (hd : Disjoint m.set n.set)
    (hb : n.letter = flipLetter m.letter) :
    Linked V 1 (toOuter m.aut) (toOuter n.aut) := by
  let r : WhiteheadMove α := ⟨insert m.letter (n.setᶜ \ m.set), m.letter,
    Finset.mem_insert_self _ _, by
      rw [← hb, Finset.mem_insert, not_or]
      exact ⟨fun e => flipLetter_ne m.letter (hb.symm.trans e), by simp [n.letter_mem]⟩⟩
  have hsub : ∀ p ∈ m.set, p ∉ n.set := fun p hp => Finset.disjoint_left.1 hd hp
  have h : r.aut * m.aut = n.compl.aut := by
    refine aut_mul_of_inter (by simp [compl, hb]) rfl ?_ ?_
    · ext p
      by_cases hp : p ∈ m.set
      · simp [r, compl, hp, hsub p hp]
      · simp [r, compl, hp, show p ≠ m.letter from fun e => hp (e ▸ m.letter_mem)]
    · ext p
      by_cases hp : p = m.letter <;> simp [r, hp, m.letter_mem]
  refine .single (.move r) ?_
  rw [WhiteheadGen.outer, WhiteheadGen.aut, ← _root_.map_mul, h, toOuter_compl]

omit [Fintype α] in
/-- Disjoint sets whose letters do not see each other: the weight of the composite. -/
theorem autWeight_mul_add_cut_le (hd : Disjoint m.set n.set)
    (hne : n.letter ≠ flipLetter m.letter) (hna : flipLetter m.letter ∉ n.set) :
    autWeight V (n.aut * m.aut) + cut V {m.letter} + cut V {n.letter} ≤
      autWeight V 1 + cut V m.set + cut V n.set := by
  have hsub : ∀ p ∈ m.set, p ∉ n.set := fun p hp => Finset.disjoint_left.1 hd hp
  have hab : n.letter.1 ≠ m.letter.1 := fun e => by
    rcases fst_eq_fst_iff.1 e with e | e
    · exact hsub _ m.letter_mem (e ▸ n.letter_mem)
    · exact hne e
  have hma : n.aut (letterVal m.letter) = letterVal m.letter := by
    rw [n.aut_letterVal, n.value_of_fst_ne (Ne.symm hab)]
    simp [mult, hna, hsub _ m.letter_mem]
  let e : α × Bool → FreeGroup α := fun p => n.mult p * m.mult p
  let core : α × Bool → List (α × Bool) := fun p =>
    if p.1 = m.letter.1 ∨ p.1 = n.letter.1 then [] else [p]
  have hb : n.letter ∉ m.set := fun h => hsub _ h n.letter_mem
  have hval : ∀ l, (n.aut * m.aut).toMonoidHom (letterVal l) =
      (e (flipLetter l))⁻¹ * mk (core l) * e l := by
    intro l
    rw [MulEquiv.coe_toMonoidHom, MulAut.mul_apply, m.aut_letterVal]
    by_cases h : l.1 = m.letter.1
    · rw [m.value_of_fst_eq h]
      rcases fst_eq_fst_iff.1 h with rfl | rfl
      · simp [e, core, hma, mult, m.letter_mem, hna, m.flip_notMem, hsub _ m.letter_mem,
          ← one_eq_mk]
      · simp [e, core, h, hma, mult, m.letter_mem, hna, m.flip_notMem, hsub _ m.letter_mem,
          ← one_eq_mk]
    · rw [m.value_of_fst_ne h, _root_.map_mul n.aut, _root_.map_mul n.aut,
        _root_.map_inv n.aut, n.aut_letterVal]
      by_cases h' : l.1 = n.letter.1
      · rw [n.value_of_fst_eq h']
        rcases fst_eq_fst_iff.1 h' with rfl | rfl
        · by_cases h2 : flipLetter n.letter ∈ m.set <;>
            simp [e, core, mult, hma, hb, n.letter_mem, n.flip_notMem, h2, ← one_eq_mk]
        · by_cases h2 : flipLetter n.letter ∈ m.set <;>
            simp [e, core, h', mult, hma, hb, n.letter_mem, n.flip_notMem, h2, ← one_eq_mk]
      · rw [n.value_of_fst_ne h']
        have hcase : ∀ p : α × Bool, n.aut (m.mult p) = m.mult p := fun p => by
          by_cases h1 : p ∈ m.set <;> simp [mult, h1, hma]
        have hcomm : ∀ p : α × Bool, m.mult p * n.mult p = n.mult p * m.mult p := fun p => by
          by_cases h1 : p ∈ m.set
          · simp [mult, h1, hsub p h1]
          · simp [mult, h1]
        simp only [e, core, h, h', or_self, if_false, hcase]
        rw [show mk [l] = letterVal l from rfl]
        simp only [mul_inv_rev, mul_assoc, ← hcomm l]
  suffices H : ∀ g : FreeGroup α, cyclicLength ((n.aut * m.aut) g) +
      crossings {m.letter} (cyclicWord g) + crossings {n.letter} (cyclicWord g) ≤
        cyclicLength g + crossings m.set (cyclicWord g) + crossings n.set (cyclicWord g) by
    induction V with
    | nil => simp [autWeight, cut]
    | cons g V ih =>
      have := H g
      simp only [autWeight, cut, List.map_cons, List.sum_cons, MulAut.one_apply] at *
      omega
  intro g
  have hbound := cyclicLength_le_expand hval g
  have hw := isCyclicallyReduced_cyclicWord g
  rw [crossings_singleton _ hw, crossings_singleton _ hw]
  rw [MulEquiv.coe_toMonoidHom] at hbound
  have hcore : ((cyclicWord g).map fun l => (core l).length).sum +
      (cyclicWord g).countP (fun l => decide (l.1 = m.letter.1)) +
      (cyclicWord g).countP (fun l => decide (l.1 = n.letter.1)) = cyclicLength g := by
    rw [cyclicLength]
    induction cyclicWord g with
    | nil => rfl
    | cons l L ih =>
      have h1 : (core l).length + (if l.1 = m.letter.1 then 1 else 0) +
          (if l.1 = n.letter.1 then 1 else 0) = 1 := by
        by_cases h1 : l.1 = m.letter.1
        · simp [core, h1, Ne.symm hab]
        · by_cases h2 : l.1 = n.letter.1 <;> simp [core, h1, h2, hab]
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq,
        List.length_cons] at *
      omega
  have hjun : ((turns (cyclicWord g)).map fun t =>
      norm (e t.1 * (e (flipLetter t.2))⁻¹)).sum ≤
        crossings m.set (cyclicWord g) + crossings n.set (cyclicWord g) := by
    unfold crossings
    induction turns (cyclicWord g) with
    | nil => simp
    | cons t T ih =>
      have h1 : norm (e t.1 * (e (flipLetter t.2))⁻¹) ≤
          (if Crosses m.set t then 1 else 0) + (if Crosses n.set t then 1 else 0) := by
        have hn1 : ∀ a : α × Bool, norm (letterVal a) = 1 := fun a => by
          simp [norm, letterVal, toWord_mk]
        have hn2 : ∀ a b : α × Bool, norm (letterVal a * (letterVal b)⁻¹) ≤ 2 := fun a b =>
          (norm_mul_le _ _).trans (by rw [norm_inv_eq, hn1, hn1])
        by_cases a1 : t.1 ∈ m.set <;> by_cases a2 : flipLetter t.2 ∈ m.set <;>
          by_cases b1 : t.1 ∈ n.set <;> by_cases b2 : flipLetter t.2 ∈ n.set <;>
            first
              | exact absurd b1 (hsub _ a1)
              | exact absurd b2 (hsub _ a2)
              | simp [e, mult, Crosses, a1, a2, b1, b2, hn1, hn2]
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
      omega
  omega

omit [Fintype α] in
/-- Disjoint sets, the inverse of the first letter outside the second: linked through the
composite. -/
theorem linked_of_flip_notMem (hd : Disjoint m.set n.set)
    (hne : n.letter ≠ flipLetter m.letter) (hna : flipLetter m.letter ∉ n.set)
    (hlt : cut V m.set + cut V n.set < cut V {m.letter} + cut V {n.letter}) :
    Linked V 2 (toOuter m.aut) (toOuter n.aut) := by
  have hsub : ∀ p ∈ m.set, p ∉ n.set := fun p hp => Finset.disjoint_left.1 hd hp
  have hab : m.letter ≠ n.letter := fun e => hsub _ m.letter_mem (e ▸ n.letter_mem)
  have hab' : n.letter.1 ≠ m.letter.1 := fun e => by
    rcases fst_eq_fst_iff.1 e with e | e
    exacts [hab e.symm, hne e]
  let r : WhiteheadMove α :=
    if flipLetter n.letter ∈ m.set then
      ⟨(m.set ∪ n.set).erase n.letter, m.letter, by simp [m.letter_mem, hab],
        by simp [m.flip_notMem, hna]⟩
    else m
  have hr : r.aut * n.aut = n.aut * m.aut := by
    refine mulAut_ext_letters fun l => ?_
    rw [MulAut.mul_apply, MulAut.mul_apply, n.aut_letterVal, m.aut_letterVal]
    have hrl : r.letter = m.letter := by by_cases h : flipLetter n.letter ∈ m.set <;> simp [r, h]
    have hra : r.aut (letterVal m.letter) = letterVal m.letter := by
      rw [r.aut_letterVal, ← hrl, r.value_letter]
    have hnm : n.aut (letterVal m.letter) = letterVal m.letter := by
      rw [n.aut_letterVal, n.value_of_fst_ne (Ne.symm hab')]
      simp [mult, hna, hsub _ m.letter_mem]
    have hb : n.letter ∉ m.set := fun h => hsub _ h n.letter_mem
    by_cases h : l.1 = m.letter.1
    · rw [m.value_of_fst_eq h]
      have hln : l.1 ≠ n.letter.1 := h ▸ Ne.symm hab'
      rcases fst_eq_fst_iff.1 h with rfl | rfl
      · rw [hnm, n.value_of_fst_ne hln]
        simp [mult, hna, hsub _ m.letter_mem, hra]
      · rw [n.value_of_fst_ne hln, letterVal_flipLetter, _root_.map_inv n.aut, hnm]
        simp [mult, hna, hsub _ m.letter_mem, hra]
    rw [m.value_of_fst_ne h, _root_.map_mul n.aut, _root_.map_mul n.aut, _root_.map_inv n.aut,
      n.aut_letterVal]
    have hm : ∀ p : α × Bool, n.aut (m.mult p) = m.mult p := fun p => by
      by_cases h1 : p ∈ m.set <;> simp [mult, h1, hnm]
    rw [hm, hm]
    by_cases h' : l.1 = n.letter.1
    · rw [n.value_of_fst_eq h', r.aut_letterVal,
        r.value_of_fst_ne (by rw [hrl]; exact h)]
      rcases fst_eq_fst_iff.1 h' with rfl | rfl <;>
        by_cases h2 : flipLetter n.letter ∈ m.set <;>
          simp [r, mult, h2, hb, n.letter_mem, n.flip_notMem]
    · rw [n.value_of_fst_ne h', _root_.map_mul r.aut, _root_.map_mul r.aut,
        _root_.map_inv r.aut, r.aut_letterVal, r.value_of_fst_ne (by rw [hrl]; exact h)]
      have hrb : r.aut (letterVal n.letter) =
          (r.mult (flipLetter n.letter))⁻¹ * letterVal n.letter * r.mult n.letter := by
        rw [r.aut_letterVal, r.value_of_fst_ne (by rw [hrl]; exact hab')]
      have hrset : r.set =
          if flipLetter n.letter ∈ m.set then (m.set ∪ n.set).erase n.letter else m.set := by
        by_cases h : flipLetter n.letter ∈ m.set <;> simp [r, h]
      have hp : ∀ p : α × Bool, p ≠ n.letter →
          r.mult p * r.aut (n.mult p) = n.mult p * m.mult p := by
        intro p hp
        have hbr : n.letter ∉ r.set := by rw [hrset]; split_ifs <;> simp [hb]
        by_cases h1 : p ∈ m.set
        · have h3 := hsub p h1
          by_cases h2 : flipLetter n.letter ∈ m.set <;> simp [mult, hrset, hrl, h2, h1, h3, hp]
        · by_cases h3 : p ∈ n.set
          · have hval : r.aut (n.mult p) = (r.mult (flipLetter n.letter))⁻¹ * letterVal n.letter :=
              by rw [show n.mult p = letterVal n.letter from if_pos h3, hrb,
                show r.mult n.letter = 1 from if_neg hbr, mul_one]
            rw [hval]
            by_cases h2 : flipLetter n.letter ∈ m.set <;>
              simp [mult, hrset, hrl, h2, h1, h3, hp, n.flip_notMem]
          · by_cases h2 : flipLetter n.letter ∈ m.set <;> simp [mult, hrset, h2, h1, h3]
      have hl : l ≠ n.letter := fun e => h' (by rw [e])
      have hl' : flipLetter l ≠ n.letter := fun e => h' (by rw [← e]; rfl)
      calc (r.aut (n.mult (flipLetter l)))⁻¹ * ((r.mult (flipLetter l))⁻¹ * letterVal l *
            r.mult l) * r.aut (n.mult l)
          = (r.mult (flipLetter l) * r.aut (n.mult (flipLetter l)))⁻¹ * letterVal l *
              (r.mult l * r.aut (n.mult l)) := by group
        _ = _ := by
          rw [hp l hl, hp _ hl']
          group
  have hw := autWeight_mul_add_cut_le (V := V) hd hne hna
  have hlow : weight V (toOuter (n.aut * m.aut)) < weight V 1 := by
    have h1 : weight V (1 : OuterAut α) = autWeight V 1 := rfl
    rw [weight_toOuter, h1]
    omega
  refine ((Linked.single (.move n) ?_).trans (Linked.single (.move r.symm) ?_) hlow)
  · rw [WhiteheadGen.outer, WhiteheadGen.aut, ← _root_.map_mul]
  · rw [WhiteheadGen.outer, WhiteheadGen.aut, r.aut_symm, _root_.map_inv, inv_mul_eq_iff_eq_mul,
      ← _root_.map_mul, hr]

omit [Fintype α] in
/-- Two moves on one set with letters both in it differ by one move and a permutation. -/
theorem exists_perm_mul_move (k : WhiteheadMove α) (hk : k.set = m.set)
    (hne : k.letter.1 ≠ m.letter.1) :
    ∃ (π : letterPerms α) (μ : WhiteheadMove α), permAut π * μ.aut * m.aut = k.aut := by
  obtain ⟨a, ha⟩ : ∃ a, a = m.letter := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k.letter := ⟨_, rfl⟩
  rw [← ha, ← hc] at hne
  rw [Ne, fst_eq_fst_iff, not_or] at hne
  have hac : a ≠ flipLetter c := fun e => hne.2 (by rw [e, flipLetter_flipLetter])
  let f : Equiv.Perm (α × Bool) :=
    Equiv.swap c (flipLetter a) * Equiv.swap (flipLetter c) a *
      (Equiv.swap a (flipLetter a))
  have hca : flipLetter c ≠ flipLetter a := fun e => hne.1 (flipLetter_injective e)
  have hfc : f c = flipLetter a := by
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2,
      Equiv.swap_apply_of_ne_of_ne (ne_flipLetter c) hne.1, Equiv.swap_apply_left]
  have hfa : f a = c := by
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca.symm (flipLetter_ne a),
      Equiv.swap_apply_right]
  have hfc' : f (flipLetter c) = a := by
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hac.symm hca, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hne.1) (ne_flipLetter a)]
  have hfa' : f (flipLetter a) = flipLetter c := by
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (flipLetter_ne c) hca]
  have hfo : ∀ l, l.1 ≠ a.1 → l.1 ≠ c.1 → f l = l := by
    intro l h h'
    rw [Ne, fst_eq_fst_iff, not_or] at h h'
    simp only [f, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2, Equiv.swap_apply_of_ne_of_ne h'.2 h.1,
      Equiv.swap_apply_of_ne_of_ne h'.1 h.2]
  have hf : ∀ l, f (flipLetter l) = flipLetter (f l) := by
    intro l
    by_cases h : l.1 = a.1
    · rcases fst_eq_fst_iff.1 h with rfl | rfl <;> simp [hfa, hfa']
    by_cases h' : l.1 = c.1
    · rcases fst_eq_fst_iff.1 h' with rfl | rfl <;> simp [hfc, hfc']
    rw [hfo l h h', hfo (flipLetter l) h h']
  let μ : WhiteheadMove α := ⟨insert (flipLetter a) (m.set.erase a), c,
    Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne.1, hc ▸ hk ▸ k.letter_mem⟩), by
      rw [Finset.mem_insert, not_or]
      exact ⟨hca, fun e => (hc ▸ hk ▸ k.flip_notMem) (Finset.mem_of_mem_erase e)⟩⟩
  refine ⟨⟨f, hf⟩, μ, mulAut_ext_letters fun l => ?_⟩
  rw [MulAut.mul_apply, MulAut.mul_apply, m.aut_letterVal, k.aut_letterVal]
  have hμa : μ.aut (letterVal a) = (letterVal c)⁻¹ * letterVal a := by
    rw [μ.aut_letterVal, μ.value_of_fst_ne (by simpa [μ, fst_eq_fst_iff] using
      ⟨Ne.symm hne.1, hac⟩)]
    simp [μ, mult, ne_flipLetter]
  have hkey : permAut ⟨f, hf⟩ (μ.aut (letterVal a)) = letterVal a * letterVal c := by
    rw [hμa]
    simp [hfa, hfc]
  have hm : a ∈ m.set := ha ▸ m.letter_mem
  have hm' : flipLetter a ∉ m.set := ha ▸ m.flip_notMem
  have hcm : c ∈ m.set := hc ▸ hk ▸ k.letter_mem
  have hcm' : flipLetter c ∉ m.set := hc ▸ hk ▸ k.flip_notMem
  by_cases h : l.1 = a.1
  · rw [m.value_of_fst_eq (ha ▸ h), k.value_of_fst_ne (by
      rw [← hc, h, Ne, fst_eq_fst_iff, not_or]; exact ⟨Ne.symm hne.1, hac⟩)]
    rcases fst_eq_fst_iff.1 h with rfl | rfl
    · simp [hkey, mult, hk, hm, hm', ← hc]
    · simp [_root_.map_inv, hkey, mult, hk, hm, hm', ← hc]
  rw [m.value_of_fst_ne (ha ▸ h)]
  have hmult : ∀ p, permAut ⟨f, hf⟩ (μ.aut (m.mult p)) =
      if p ∈ m.set then letterVal a * letterVal c else 1 := fun p => by
    by_cases h1 : p ∈ m.set <;> simp [mult, h1, ← ha, hkey]
  simp only [_root_.map_mul, _root_.map_inv, hmult]
  by_cases h' : l.1 = c.1
  · rw [μ.aut_letterVal, μ.value_of_fst_eq h', k.value_of_fst_eq (hc ▸ h')]
    rcases fst_eq_fst_iff.1 h' with rfl | rfl <;> simp [hcm, hcm', hfc, mul_assoc]
  rw [μ.aut_letterVal, μ.value_of_fst_ne h', k.value_of_fst_ne (hc ▸ h')]
  have hfl : f l = l := hfo l h h'
  have hμm : ∀ p, p.1 ≠ a.1 → (p ∈ μ.set ↔ p ∈ m.set) := fun p hp => by
    rw [Ne, fst_eq_fst_iff, not_or] at hp
    simp [μ, hp.1, hp.2]
  by_cases h1 : l ∈ m.set <;> by_cases h2 : flipLetter l ∈ m.set <;>
    simp [mult, hμm l h, hμm (flipLetter l) h, h1, h2, hk, ← hc, hfl, hfc, mul_assoc,
      show μ.letter = c from rfl]

/-- Peak reduction for moves with disjoint sets. -/
theorem linked_of_disjoint (hd : Disjoint m.set n.set)
    (hlt : cut V m.set + cut V n.set < cut V {m.letter} + cut V {n.letter}) :
    Linked V 3 (toOuter m.aut) (toOuter n.aut) := by
  by_cases hne : n.letter = flipLetter m.letter
  · exact (linked_of_letter_eq_flip hd hne).mono (by omega)
  by_cases hna : flipLetter m.letter ∉ n.set
  · exact (linked_of_flip_notMem hd hne hna hlt).mono (by omega)
  by_cases hnb : flipLetter n.letter ∉ m.set
  · exact (linked_of_flip_notMem hd.symm
      (fun e => hne (by rw [e, flipLetter_flipLetter])) hnb (by omega)).symm.mono (by omega)
  simp only [not_not] at hna hnb
  -- the letters see each other: one of the mixed moves lowers the weight
  have key : ∀ {m n : WhiteheadMove α}, Disjoint m.set n.set →
      n.letter ≠ flipLetter m.letter → flipLetter n.letter ∈ m.set →
      cut V m.set < cut V {n.letter} → Linked V 3 (toOuter m.aut) (toOuter n.aut) := by
    intro m n hd hne hnb hlt
    have hsub : ∀ p ∈ m.set, p ∉ n.set := fun p hp => Finset.disjoint_left.1 hd hp
    let C : WhiteheadMove α := ⟨m.set, flipLetter n.letter, hnb, by
      simpa using fun h => hsub _ h n.letter_mem⟩
    have hC : C.letter.1 ≠ m.letter.1 := by
      show n.letter.1 ≠ m.letter.1
      rw [Ne, fst_eq_fst_iff, not_or]
      exact ⟨fun e => hsub _ m.letter_mem (e ▸ n.letter_mem), hne⟩
    obtain ⟨π, μ, hμ⟩ := exists_perm_mul_move (m := m) C rfl hC
    have hClow : weight V (toOuter C.aut) < weight V 1 := by
      have h := C.weight_add_cut (V := V)
      rw [show C.letter = flipLetter n.letter from rfl, cut_flipLetter,
        show C.set = m.set from rfl] at h
      omega
    have hπ : (WhiteheadGen.perm π).outer * toOuter (μ.aut * m.aut) = toOuter C.aut := by
      rw [← hμ, mul_assoc, _root_.map_mul toOuter (permAut π)]
      rfl
    have hmid : weight V (toOuter (μ.aut * m.aut)) < weight V 1 := by
      rwa [← WhiteheadGen.weight_perm π, hπ]
    have h1 : Linked V 1 (toOuter m.aut) (toOuter (μ.aut * m.aut)) := .single (.move μ) (by
      rw [WhiteheadGen.outer, WhiteheadGen.aut, _root_.map_mul])
    exact (h1.trans (.single _ hπ) hmid).trans
      (linked_of_letter_eq_flip (m := C) hd (by simp [C])) hClow
  rcases Nat.lt_or_ge (cut V m.set) (cut V {n.letter}) with h | h
  · exact key hd hne hnb h
  · exact (key hd.symm (fun e => hne (by rw [e, flipLetter_flipLetter])) hna (by omega)).symm

end WhiteheadMove

namespace WhiteheadGen

variable [Fintype α]

/-- A set of letters or its complement. -/
private def side (A : Finset (α × Bool)) (s : Bool) : Finset (α × Bool) := if s then A else Aᶜ

/-- A letter is on a side exactly when its membership is that side's sign. -/
private theorem mem_side {A : Finset (α × Bool)} {s : Bool} {p : α × Bool} :
    p ∈ side A s ↔ decide (p ∈ A) = s := by
  cases s <;> simp [side]

/-- The other side is the complement. -/
private theorem side_not (A : Finset (α × Bool)) (s : Bool) : side A (!s) = (side A s)ᶜ := by
  cases s <;> simp [side]

/-- Both sides have the cut of the set. -/
private theorem cut_side (A : Finset (α × Bool)) (s : Bool) : cut V (side A s) = cut V A := by
  cases s <;> simp [side, cut_compl]

/-- Two lowering moves give a quadrant of their sets that is crossed less than a letter in it. -/
theorem exists_quadrant (m n : WhiteheadMove α)
    (hlt : cut V m.set + cut V n.set < cut V {m.letter} + cut V {n.letter}) :
    ∃ c P, c ∈ P ∧ flipLetter c ∉ P ∧ cut V P < cut V {c} ∧
      (Disjoint m.set P ∨ P ⊆ m.set) ∧ (Disjoint n.set P ∨ P ⊆ n.set) := by
  let sA : α × Bool → Bool := fun p => decide (p ∈ m.set)
  let sB : α × Bool → Bool := fun p => decide (p ∈ n.set)
  let q : α × Bool → Finset (α × Bool) := fun p => side m.set (sA p) ∩ side n.set (sB p)
  by_contra hcon
  have hge : ∀ p, (p = m.letter ∨ p = flipLetter m.letter ∨ p = n.letter ∨
      p = flipLetter n.letter) → cut V {p} ≤ cut V (q p) := by
    intro p hp
    by_contra hlt'
    refine hcon ⟨p, q p, ?_, ?_, not_le.1 hlt', ?_, ?_⟩
    · simp [q, mem_side, sA, sB]
    · intro hq
      obtain ⟨hA, hB⟩ := Finset.mem_inter.1 hq
      rw [mem_side] at hA hB
      simp only [sA, sB, decide_eq_decide] at hA hB
      rcases hp with e | e | e | e <;> subst e
      · exact m.flip_notMem (hA.2 m.letter_mem)
      · exact m.flip_notMem (hA.1 (by simpa using m.letter_mem))
      · exact n.flip_notMem (hB.2 n.letter_mem)
      · exact n.flip_notMem (hB.1 (by simpa using n.letter_mem))
    · rcases hs : sA p with _ | _
      · refine .inl (Finset.disjoint_left.2 fun x hx hx' => ?_)
        simp [q, hs, mem_side, hx] at hx'
      · refine .inr fun x hx => ?_
        simpa [q, hs, mem_side] using (Finset.mem_inter.1 hx).1
    · rcases hs : sB p with _ | _
      · refine .inl (Finset.disjoint_left.2 fun x hx hx' => ?_)
        simp [q, hs, mem_side, hx] at hx'
      · refine .inr fun x hx => ?_
        simpa [q, hs, mem_side] using (Finset.mem_inter.1 hx).2
  -- quadrants that are opposite
  have hopp : ∀ p r, sA r = !sA p → sB r = !sB p →
      cut V (q p) + cut V (q r) ≤ cut V m.set + cut V n.set := by
    intro p r h1 h2
    have h := cut_inter_add_union V (side m.set (sA p)) (side n.set (sB p))
    rw [cut_side, cut_side, ← cut_compl V (side m.set (sA p) ∪ _), Finset.compl_union,
      ← side_not, ← side_not, ← h1, ← h2] at h
    exact h
  have ha := hge _ (.inl rfl)
  have ha' := hge _ (.inr (.inl rfl))
  have hb := hge _ (.inr (.inr (.inl rfl)))
  have hb' := hge _ (.inr (.inr (.inr rfl)))
  rw [cut_flipLetter] at ha' hb'
  have ea : sA (flipLetter m.letter) = !sA m.letter := by
    simp [sA, m.letter_mem, m.flip_notMem]
  have eb : sB (flipLetter n.letter) = !sB n.letter := by
    simp [sB, n.letter_mem, n.flip_notMem]
  have ha1 : sA m.letter = true := by simp [sA, m.letter_mem]
  have hb1 : sB n.letter = true := by simp [sB, n.letter_mem]
  rw [ha1] at ea
  rw [hb1] at eb
  have d1 := hopp m.letter n.letter
  have d2 := hopp m.letter (flipLetter n.letter)
  have d3 := hopp (flipLetter m.letter) n.letter
  have d4 := hopp (flipLetter m.letter) (flipLetter n.letter)
  have d5 := hopp m.letter (flipLetter m.letter)
  have d6 := hopp n.letter (flipLetter n.letter)
  rw [ea, eb, ha1, hb1] at *
  cases h1 : sA n.letter <;> cases h2 : sB m.letter <;> cases h3 : sA (flipLetter n.letter) <;>
    cases h4 : sB (flipLetter m.letter) <;>
      simp only [h1, h2, h3, h4, Bool.not_true, Bool.not_false, forall_const, reduceCtorEq,
        IsEmpty.forall_iff] at d1 d2 d3 d4 d5 d6 <;> omega

/-- **Peak reduction.** If two generators do not raise the weight and one lowers it, at most six
generators lead from one to the other below the weight of the identity. -/
theorem linked_of_le (s t : WhiteheadGen α) (hs : weight V s.outer ≤ weight V 1)
    (ht : weight V t.outer ≤ weight V 1)
    (hlt : weight V s.outer + weight V t.outer < weight V 1 + weight V 1) :
    Linked V 6 s.outer t.outer := by
  -- a permutation against a lowering move
  have perm_move : ∀ (π : letterPerms α) (t : WhiteheadGen α),
      weight V t.outer < weight V 1 → (∀ ρ, t ≠ perm ρ) →
        Linked V 2 t.outer (perm π).outer := by
    intro π t ht hne
    obtain ⟨m⟩ | ⟨ρ⟩ := t
    swap; · exact absurd rfl (hne ρ)
    let mπ : WhiteheadMove α :=
      ⟨m.set.map (π : Equiv.Perm (α × Bool)).toEmbedding,
        (π : Equiv.Perm (α × Bool)) m.letter, by simp [m.letter_mem],
        by rw [← letterPerms_apply_flipLetter]; simp [m.flip_notMem]⟩
    have hconj : mπ.aut * permAut π = permAut π * m.aut := by
      refine mulAut_ext_letters fun l => ?_
      rw [MulAut.mul_apply, MulAut.mul_apply, permAut_letterVal, mπ.aut_letterVal,
        m.aut_letterVal]
      have hmult : ∀ p, permAut π (m.mult p) = mπ.mult ((π : Equiv.Perm (α × Bool)) p) :=
        fun p => by by_cases h1 : p ∈ m.set <;> simp [WhiteheadMove.mult, mπ, h1]
      have hfst : ((π : Equiv.Perm (α × Bool)) l).1 = mπ.letter.1 ↔ l.1 = m.letter.1 := by
        simp only [fst_eq_fst_iff, mπ, ← letterPerms_apply_flipLetter,
          EmbeddingLike.apply_eq_iff_eq]
      by_cases h : l.1 = m.letter.1
      · rw [m.value_of_fst_eq h, mπ.value_of_fst_eq (hfst.2 h), permAut_letterVal]
      · rw [m.value_of_fst_ne h, mπ.value_of_fst_ne (mt hfst.1 h), _root_.map_mul (permAut π),
          _root_.map_mul (permAut π), _root_.map_inv (permAut π), hmult, hmult,
          letterPerms_apply_flipLetter, permAut_letterVal]
    refine ((Linked.single (perm π) rfl).trans (Linked.single (move mπ.symm) ?_) ?_)
    · simp only [outer, aut, mπ.aut_symm, _root_.map_inv, inv_mul_eq_iff_eq_mul,
        ← _root_.map_mul, hconj]
    · rwa [weight_perm]
  have hperm : ∀ π : letterPerms α, weight V (perm π).outer = weight V 1 := fun π => by
    simpa using weight_perm π V (1 : OuterAut α)
  rcases s with m | π <;> rcases t with n | ρ
  · have h1 := m.weight_add_cut (V := V)
    have h2 := n.weight_add_cut (V := V)
    simp only [outer, aut] at hs ht hlt ⊢
    obtain ⟨c, P, hc, hc', hPlow, hmP, hnP⟩ := exists_quadrant (V := V) m n (by omega)
    let C : WhiteheadMove α := ⟨P, c, hc, hc'⟩
    have hC : weight V (toOuter C.aut) < weight V 1 := by
      have h := C.weight_add_cut (V := V)
      rw [show C.set = P from rfl, show C.letter = c from rfl] at h
      omega
    have side_link : ∀ m : WhiteheadMove α, cut V m.set ≤ cut V {m.letter} →
        (Disjoint m.set P ∨ P ⊆ m.set) → Linked V 3 (toOuter m.aut) (toOuter C.aut) := by
      intro m hm h
      rcases h with h | h
      · exact WhiteheadMove.linked_of_disjoint (n := C) h (by
          rw [show C.set = P from rfl, show C.letter = c from rfl]; omega)
      · rw [← m.toOuter_compl]
        have hm' : cut V m.compl.set ≤ cut V {m.compl.letter} := by
          simpa [WhiteheadMove.compl, cut_compl, cut_flipLetter] using hm
        exact WhiteheadMove.linked_of_disjoint (n := C)
          (Finset.disjoint_left.2 fun x hx hx' => Finset.mem_compl.1 hx (h hx'))
          (by rw [show C.set = P from rfl, show C.letter = c from rfl]; omega)
    exact (side_link m (by omega) hmP).trans (side_link n (by omega) hnP).symm hC
  · exact (perm_move ρ (move m) (by rw [hperm] at hlt; omega)
      (fun _ => by simp)).mono (by omega)
  · exact ((perm_move π (move n) (by rw [hperm] at hlt; omega)
      (fun _ => by simp)).symm).mono (by omega)
  · rw [hperm, hperm] at hlt
    omega

end WhiteheadGen

end FreeGroup
