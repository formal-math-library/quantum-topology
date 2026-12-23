/-
Bundles split into smaller bundles that are joined by words.
-/
import Canon.Lemmas.Braid.ShuffleWord
import Canon.Lemmas.LMOV.Cable.Refinement
import Canon.Lemmas.LMOV.Configuration.Flip.Crossing
import Canon.Lemmas.LMOV.Configuration.GeneralLemmas
import Canon.Lemmas.LMOV.Configuration.Ordinary

/-!
# Refinement of decorated bundles

A class of bundles of `m c * g c` strands whose decoration is an element on the first `g c`
strands times the braid of a word `u c` on `m c` bundles is the same as `m c` positions of bundles
of `g c` strands, the word `u c` standing above the first position of the class.

* `LMOV.Configuration.Bundled.refine`: the refined word.
* `LMOV.Configuration.Bundled.value_refine`: it has the same value.
* `LMOV.Configuration.Bundled.isWordOn_refine`, `LMOV.Configuration.Bundled.lab_perm_refine`,
  `LMOV.Configuration.Bundled.sameCycle_refine`, `LMOV.Configuration.Bundled.IsValid.refine`:
  its validity.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB

/-- A word shifted up moves the shifted positions as the word does. -/
theorem wordPerm_shiftWord (o : ℕ) : ∀ (v : List (ℕ × Bool)) (j : ℕ),
    wordPerm (Garside.shiftWord o v) (o + j) = o + wordPerm v j
  | [], _ => rfl
  | l :: v, j => by
    rw [Garside.shiftWord_cons, wordPerm_cons, wordPerm_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, wordPerm_shiftWord o v j, swapPos_apply, swapPos_apply]
    dsimp only
    split_ifs <;> omega

/-- A product with one factor that is not one. -/
theorem prod_map_range_eq_single {M : Type*} [Monoid M] {f : ℕ → M} {n : ℕ} (hn : 0 < n)
    (h : ∀ j, j ≠ 0 → f j = 1) : ((List.range n).map f).prod = f 0 := by
  rw [prod_map_range_eq_mul f (fun q hq => by rw [h q hq]; exact Commute.one_right _) n hn,
    show Function.update f 0 1 = fun _ => 1 from funext fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · exact Function.update_self ..
      · rw [Function.update_of_ne hj, h j hj]]
  simp

/-- A product of products of factors that commute past each other. -/
theorem prod_map_range_mul {M : Type*} [Monoid M] (a b : ℕ → M) : ∀ k,
    (∀ p q, p < q → q < k → Commute (b p) (a q)) →
    ((List.range k).map fun p => a p * b p).prod =
      ((List.range k).map a).prod * ((List.range k).map b).prod
  | 0, _ => by simp
  | k + 1, h => by
    have hc : Commute ((List.range k).map b).prod (a k) :=
      Commute.list_prod_left _ _ fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact h p k (List.mem_range.1 hp) (Nat.lt_succ_self k)
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton,
      prod_map_range_mul a b k fun p q h1 h2 => h p q h1 (Nat.lt_succ_of_lt h2)]
    rw [mul_assoc, ← mul_assoc ((List.range k).map b).prod, hc.eq, mul_assoc, mul_assoc]

namespace Bundled

variable (B : Bundled) (m g : ℕ → ℕ) (u : ℕ → List (ℕ × Bool))

/-- The number of positions into which a position is split. -/
def parts (p : ℕ) : ℕ := if p < B.k then m (B.lab p) else 0

open Classical in
/-- The position of which a refined position is a part. -/
def coarse (q : ℕ) : ℕ :=
  if h : ∃ p, q < offset (B.parts m) (p + 1) then Nat.find h else B.k

/-- The word of a class above its first position, on the refined positions. -/
def blockWord (p : ℕ) : List (ℕ × Bool) :=
  if ∀ q < p, B.lab q ≠ B.lab p then Garside.shiftWord (offset (B.parts m) p) (u (B.lab p)) else []

/-- The words of the classes above their first positions. -/
def refineWord : List (ℕ × Bool) := (List.range B.k).flatMap (B.blockWord m u)

/-- The refined word: `m c` positions of bundles of `g c` strands for a position of class `c`,
joined by the word `u c` above the first position of the class. -/
def refine : Bundled where
  k := offset (B.parts m) B.k
  word := B.refineWord m u ++ expandWord B.word (B.parts m)
  lab q := B.lab (B.coarse m q)
  size := g

variable {B m g u}

/-- The parts of a position. -/
theorem parts_of_lt {p : ℕ} (hp : p < B.k) : B.parts m p = m (B.lab p) := if_pos hp

/-- The position of a part. -/
theorem coarse_offset_add {p j : ℕ} (hj : j < B.parts m p) :
    B.coarse m (offset (B.parts m) p + j) = p := by
  classical
  have h : ∃ r, offset (B.parts m) p + j < offset (B.parts m) (r + 1) :=
    ⟨p, by rw [offset_succ]; omega⟩
  rw [coarse, dif_pos h, Nat.find_eq_iff]
  refine ⟨by rw [offset_succ]; omega, fun r hr => ?_⟩
  have := offset_mono (B.parts m) (show r + 1 ≤ p from hr)
  omega

/-- Every refined position is a part of a position. -/
theorem exists_eq_offset_add {q k : ℕ} (h : q < offset (B.parts m) k) :
    ∃ p < k, ∃ j < B.parts m p, q = offset (B.parts m) p + j :=
  exists_offset_le h

/-- A refined position lies among the refined positions. -/
theorem offset_add_lt {p j : ℕ} (hp : p < B.k) (hj : j < B.parts m p) :
    offset (B.parts m) p + j < offset (B.parts m) B.k :=
  (Nat.add_lt_add_left hj _).trans_le (offset_add_le (B.parts m) hp)

/-- The class of a refined position. -/
theorem lab_refine {p j : ℕ} (hj : j < B.parts m p) :
    (B.refine m g u).lab (offset (B.parts m) p + j) = B.lab p :=
  congrArg B.lab (coarse_offset_add hj)

/-- The size of a refined position in a sublink. -/
theorem sizes_refine {S : Finset ℕ} {p j : ℕ} (hp : p < B.k) (hj : j < B.parts m p) :
    (B.refine m g u).sizes S (offset (B.parts m) p + j) =
      if B.lab p ∈ S then g (B.lab p) else 0 := by
  rw [sizes, lab_refine hj, show (B.refine m g u).size = g from rfl,
    show (B.refine m g u).k = offset (B.parts m) B.k from rfl]
  simp [offset_add_lt hp hj]

/-- The offsets inside a refined position. -/
theorem offset_sizes_refine_add {S : Finset ℕ} {p j : ℕ} (hp : p < B.k) (hj : j ≤ B.parts m p) :
    offset ((B.refine m g u).sizes S) (offset (B.parts m) p + j) =
      offset ((B.refine m g u).sizes S) (offset (B.parts m) p) +
        j * if B.lab p ∈ S then g (B.lab p) else 0 := by
  rw [offset_add, offset_congr (sz' := fun _ => if B.lab p ∈ S then g (B.lab p) else 0)
    fun i hi => sizes_refine hp (hi.trans_le hj), offset, offset, offset]
  simp

/-- **The refined bundles fill the bundles.** -/
theorem offset_sizes_refine (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (S : Finset ℕ) : ∀ {p : ℕ}, p ≤ B.k →
      offset (B.sizes S) p = offset ((B.refine m g u).sizes S) (offset (B.parts m) p)
  | 0, _ => rfl
  | p + 1, hp => by
    have hp' : p < B.k := hp
    rw [offset_succ, offset_succ (B.parts m), offset_sizes_refine_add hp' le_rfl,
      offset_sizes_refine hm S hp'.le, parts_of_lt hp', sizes]
    simp only [hp', true_and]
    split_ifs with h
    · rw [(hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp'))).2]
    · simp

/-- The refined sublink has the same strands. -/
theorem strands_refine (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) (S : Finset ℕ) :
    (B.refine m g u).strands S = B.strands S :=
  (offset_sizes_refine hm S le_rfl).symm

/-- The refined word has the same classes. -/
theorem classes_refine (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) :
    (B.refine m g u).classes = B.classes := by
  ext c
  simp only [classes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_eq_offset_add (show q < offset (B.parts m) B.k from hq)
    exact ⟨p, hp, (lab_refine hj).symm⟩
  · rintro ⟨p, hp, rfl⟩
    have hj : 0 < B.parts m p :=
      parts_of_lt hp ▸ (hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp))).1
    exact ⟨_, offset_add_lt hp hj, lab_refine hj⟩

/-- A refined position is the first of its class when it is the first part of the first position
of the class. -/
theorem first_refine_iff (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) {p j : ℕ}
    (hp : p < B.k) (hj : j < B.parts m p) :
    (∀ q < offset (B.parts m) p + j, (B.refine m g u).lab q ≠ B.lab p) ↔
      j = 0 ∧ ∀ r < p, B.lab r ≠ B.lab p := by
  constructor
  · intro h
    refine ⟨Nat.eq_zero_of_not_pos fun hj0 => ?_, fun r hr e => ?_⟩
    · exact h (offset (B.parts m) p) (by omega) (lab_refine (j := 0) (by omega))
    · have hr0 : 0 < B.parts m r := parts_of_lt (hr.trans hp) ▸
        (hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (hr.trans hp)))).1
      have := offset_add_le (B.parts m) hr
      exact h (offset (B.parts m) r + 0) (by omega) ((lab_refine hr0).trans e)
  · rintro ⟨rfl, h⟩ q hq e
    obtain ⟨r, hr, i, hi, rfl⟩ :=
      exists_eq_offset_add (show q < offset (B.parts m) p by omega)
    rw [lab_refine hi] at e
    exact h r hr e

variable {R : Type*} [CommRing R] (s : Rˣ) (circle param : R)

/-- The decorations of the refined word, over the positions. -/
theorem decoProd_refine (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) (N : ℕ)
    (S : Finset ℕ) (D : ∀ c, Hk s (g c)) :
    (B.refine m g u).decoProd s N S D = ((List.range B.k).map fun p =>
      if B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p then
        slot _ _ N (offset (B.sizes S) p) (D (B.lab p)) else 1).prod := by
  unfold decoProd
  rw [show (B.refine m g u).k = offset (B.parts m) B.k from rfl, prod_map_range_offset]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hp' := List.mem_range.1 hp
  have hpos : 0 < B.parts m p :=
    parts_of_lt hp' ▸ (hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp'))).1
  have key : ∀ j, j < B.parts m p →
      (if (B.refine m g u).lab (offset (B.parts m) p + j) ∈ S ∧
          ∀ q < offset (B.parts m) p + j,
            (B.refine m g u).lab q ≠ (B.refine m g u).lab (offset (B.parts m) p + j) then
        slot _ _ N (offset ((B.refine m g u).sizes S) (offset (B.parts m) p + j))
          (D ((B.refine m g u).lab (offset (B.parts m) p + j))) else (1 : Hk s N)) =
      if j = 0 ∧ B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p then
        slot _ _ N (offset (B.sizes S) p) (D (B.lab p)) else 1 := by
    intro j hj
    have hl : (B.refine m g u).lab (offset (B.parts m) p + j) = B.lab p := lab_refine hj
    generalize (B.refine m g u).lab (offset (B.parts m) p + j) = c at hl ⊢
    subst hl
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [first_refine_iff hm hp' hj, true_and]
      rw [Nat.add_zero, offset_sizes_refine hm S hp'.le]
    · rw [if_neg fun h => hj0 ((first_refine_iff hm hp' hj).1 h.2).1, if_neg fun h => hj0 h.1]
  refine (congrArg List.prod (List.map_congr_left fun j hj => key j (List.mem_range.1 hj))).trans ?_
  rw [prod_map_range_eq_single hpos fun j hj => if_neg fun h => hj h.1]
  simp

/-- The letters of a block stay inside the position. -/
theorem mem_blockWord (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) {p : ℕ} (hp : p < B.k)
    {x : ℕ × Bool} (hx : x ∈ B.blockWord m u p) :
    ∃ i, i + 1 < B.parts m p ∧ x.1 = offset (B.parts m) p + i := by
  unfold blockWord at hx
  split_ifs at hx
  · obtain ⟨l, hl, rfl⟩ := Garside.mem_shiftWord.1 hx
    exact ⟨l.1, parts_of_lt hp ▸ hu _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)) l hl,
      Nat.add_comm _ _⟩
  · simp at hx

/-- The letters of the words of the classes stay inside positions. -/
theorem mem_refineWord (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) {x : ℕ × Bool}
    (hx : x ∈ B.refineWord m u) :
    ∃ p < B.k, ∃ i, i + 1 < B.parts m p ∧ x.1 = offset (B.parts m) p + i := by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  exact ⟨p, List.mem_range.1 hp, mem_blockWord hu (List.mem_range.1 hp) hx⟩

/-- The words of the classes keep the position of every part. -/
theorem sizesAfter_refineWord_coarse (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) :
    sizesAfter (B.refineWord m u) (B.coarse m) = B.coarse m :=
  sizesAfter_eq_self _ _ fun x hx => by
    obtain ⟨p, -, i, hi, e⟩ := mem_refineWord hu hx
    rw [e, coarse_offset_add (by omega), Nat.add_assoc, coarse_offset_add (by omega)]

/-- The words of some positions exchange equal sizes only. -/
theorem sizes_refine_blockWords (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) (S : Finset ℕ)
    {j : ℕ} (hj : j ≤ B.k) : ∀ x ∈ (List.range j).flatMap (B.blockWord m u),
      (B.refine m g u).sizes S x.1 = (B.refine m g u).sizes S (x.1 + 1) := fun x hx => by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  have hp' : p < B.k := (List.mem_range.1 hp).trans_le hj
  obtain ⟨i, hi, e⟩ := mem_blockWord hu hp' hx
  rw [e, sizes_refine hp' (by omega), Nat.add_assoc, sizes_refine hp' (by omega)]

/-- **The braid of a word on bundles inside one bundle is the slot of its braid.** -/
theorem crossHom_wordBraid_shiftWord {N n γ o L : ℕ} {fine : ℕ → ℕ} (hL : n * γ = L)
    (hfine : ∀ j < n, fine (o + j) = γ) (hN : offset fine o + L ≤ N) :
    ∀ {v : List (ℕ × Bool)}, IsWordOn n v →
      (crossHom s N (wordBraid N (Garside.shiftWord o v) fine) : Hk s N) =
        slot _ _ N (offset fine o) (crossHom s L (wordBraid L v fun _ => γ) : Hk s L)
  | [], _ => by
    rw [Garside.shiftWord_nil, wordBraid, wordBraid, map_one, map_one, Units.val_one, Units.val_one,
      slot_one_eq]
  | (i, σ) :: v, hv => by
    obtain ⟨hi, hv⟩ := isWordOn_cons.1 hv
    dsimp only at hi
    have e : ∀ j, j < n → offset fine (o + j) = offset fine o + j * γ := fun j hj => by
      rw [offset_add, offset_congr (sz' := fun _ => γ) fun x hx => hfine x (hx.trans hj)]
      simp [offset]
    have hswap : fine ∘ swapPos (i + o) = fine := funext fun x => by
      rw [Function.comp_apply, swapPos_apply]
      split_ifs with h1 h2
      · rw [h1, show i + o + 1 = o + (i + 1) by omega, Nat.add_comm i o, hfine i (by omega),
          hfine (i + 1) hi]
      · rw [h2, show i + o + 1 = o + (i + 1) by omega, Nat.add_comm i o, hfine i (by omega),
          hfine (i + 1) hi]
      · rfl
    have h2 : i * γ + (γ + γ) ≤ L := by
      rw [← hL, show i * γ + (γ + γ) = (i + 2) * γ by ring]
      exact Nat.mul_le_mul_right γ hi
    have ho : offset (fun _ => γ) i = i * γ := by simp [offset]
    rw [Garside.shiftWord_cons, wordBraid, wordBraid, map_mul, map_mul, Units.val_mul,
      Units.val_mul, hswap, crossHom_wordBraid_shiftWord hL hfine hN hv,
      show (fun _ => γ) ∘ swapPos i = fun _ => γ from rfl, Flip.slot_mul _ _ hN,
      Flip.crossHom_letterBraid s (sz := fine) (i := i + o) (m := γ + γ)
        (by rw [show i + o + 1 = o + (i + 1) by omega, Nat.add_comm i o, hfine i (by omega),
          hfine (i + 1) hi]) σ (by rw [Nat.add_comm i o, e i (by omega)]; omega),
      Flip.crossHom_letterBraid s (sz := fun _ => γ) (i := i) (m := γ + γ) rfl σ
        (by rw [ho]; omega),
      ho, Flip.slot_slot _ _ hN h2, show i + o + 1 = o + (i + 1) by omega, Nat.add_comm i o,
      e i (by omega), hfine i (by omega), hfine (i + 1) hi]

/-- The braid of the words of the classes. -/
theorem crossHom_refineWord (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N) :
    (crossHom s N (wordBraid N (B.refineWord m u) ((B.refine m g u).sizes S)) : Hk s N) =
      ((List.range B.k).map fun p => if B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p then
        slot _ _ N (offset (B.sizes S) p) (crossHom s (B.size (B.lab p))
          (wordBraid (B.size (B.lab p)) (u (B.lab p)) fun _ => g (B.lab p)) :
            Hk s (B.size (B.lab p))) else 1).prod := by
  suffices h : ∀ k ≤ B.k, (crossHom s N (wordBraid N
      ((List.range k).flatMap (B.blockWord m u)) ((B.refine m g u).sizes S)) : Hk s N) =
      ((List.range k).map fun p => if B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p then
        slot _ _ N (offset (B.sizes S) p) (crossHom s (B.size (B.lab p))
          (wordBraid (B.size (B.lab p)) (u (B.lab p)) fun _ => g (B.lab p)) :
            Hk s (B.size (B.lab p))) else 1).prod from h B.k le_rfl
  intro k
  induction k with
  | zero => simp [wordBraid]
  | succ k ih =>
    intro hk
    have hk' : k < B.k := hk
    have hc := hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk'))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, wordBraid_append, map_mul,
      Units.val_mul, sizesAfter_eq_self _ _ (sizes_refine_blockWords hu S hk'.le), ih hk'.le]
    congr 1
    unfold blockWord
    by_cases hf : ∀ q < k, B.lab q ≠ B.lab k
    · by_cases hS : B.lab k ∈ S
      · rw [if_pos hf, if_pos ⟨hS, hf⟩, offset_sizes_refine (u := u) hm S hk'.le]
        refine crossHom_wordBraid_shiftWord s hc.2.symm (fun j hj => ?_) ?_
          (hu _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk')))
        · rw [sizes_refine hk' (by rwa [parts_of_lt hk']), if_pos hS]
        · rw [← offset_sizes_refine hm S hk'.le]
          exact offset_add_size_le hN hk' hS
      · rw [if_pos hf, if_neg fun h => hS h.1]
        have hz : ∀ j < B.parts m k,
            (B.refine m g u).sizes S (offset (B.parts m) k + j) = 0 := fun j hj => by
          rw [sizes_refine hk' hj, if_neg hS]
        have hv := hu _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk'))
        revert hv
        generalize u (B.lab k) = v
        intro hv
        induction v with
        | nil => simp [wordBraid]
        | cons l v ihv =>
          obtain ⟨hl, hv⟩ := isWordOn_cons.1 hv
          rw [← parts_of_lt (m := m) hk'] at hl
          have h1 : (B.refine m g u).sizes S (l.1 + offset (B.parts m) k) =
              (B.refine m g u).sizes S (l.1 + offset (B.parts m) k + 1) := by
            rw [Nat.add_comm l.1, hz _ (by omega), Nat.add_assoc, hz _ (by omega)]
          have hsw : (B.refine m g u).sizes S ∘ swapPos (l.1 + offset (B.parts m) k) =
              (B.refine m g u).sizes S := funext fun x => by
            rw [Function.comp_apply, swapPos_apply]
            split_ifs with h2 h3
            exacts [h2 ▸ h1.symm, h3 ▸ h1, rfl]
          rw [Garside.shiftWord_cons, wordBraid, hsw, letterBraid_eq_one N
            (Or.inl (by rw [Nat.add_comm l.1]; exact hz _ (by omega))), one_mul]
          exact ihv hv
    · rw [if_neg hf, if_neg fun h => hf h.2]
      simp [wordBraid]

/-- **Refinement keeps the value.** -/
theorem value_refine (hB : B.IsValid) (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    {D : ∀ c, Hk s (B.size c)} {D' : ∀ c, Hk s (g c)}
    (hD : ∀ c ∈ B.classes, c ∈ S → D c = slot _ _ (B.size c) 0 (D' c) *
      (crossHom s (B.size c) (wordBraid (B.size c) (u c) fun _ => g c) : Hk s (B.size c))) :
    B.value s circle param N D S = (B.refine m g u).value s circle param N D' S := by
  unfold value
  rw [strands_refine hm, decoProd_refine s hm,
    show (B.refine m g u).word = B.refineWord m u ++ expandWord B.word (B.parts m) from rfl,
    wordBraid_append, map_mul (crossHom s N), Units.val_mul,
    sizesAfter_eq_self ((B.refine m g u).sizes S) (B.refineWord m u)
      (sizes_refine_blockWords hu S le_rfl),
    wordBraid_expandWord hB.isWordOn (sz := B.sizes S) hN
      (fun p hp => offset_sizes_refine hm S hp),
    crossHom_refineWord s hm hu hN, ← mul_assoc]
  unfold decoProd
  congr 3
  rw [← prod_map_range_mul]
  · congr 1
    refine List.map_congr_left fun p hp => ?_
    by_cases h : B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p
    · have hp' := List.mem_range.1 hp
      have hc := hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp'))
      have hfit := offset_add_size_le hN hp' h.1
      rw [if_pos h, if_pos h, if_pos h,
        hD _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp')) h.1, Flip.slot_mul _ _ hfit,
        Flip.slot_slot _ _ hfit (by rw [hc.2, Nat.zero_add]; exact Nat.le_mul_of_pos_left _ hc.1),
        Nat.add_zero]
    · rw [if_neg h, if_neg h, if_neg h, mul_one]
  · intro p q hpq hqk
    by_cases h : B.lab p ∈ S ∧ ∀ r < p, B.lab r ≠ B.lab p
    · rw [if_pos h]
      by_cases h' : B.lab q ∈ S ∧ ∀ r < q, B.lab r ≠ B.lab q
      · rw [if_pos h']
        exact commute_slot _ _
          ((sizes_eq_size (hpq.trans hqk) h.1) ▸ offset_add_le (B.sizes S) hpq) _ _
      · rw [if_neg h']
        exact Commute.one_right _
    · rw [if_neg h]
      exact Commute.one_left _

/-! ### Validity -/

/-- The word keeps the numbers of parts. -/
theorem sizesAfter_parts (hB : B.IsValid) : sizesAfter B.word (B.parts m) = B.parts m := by
  funext p
  by_cases hp : p < B.k
  · rw [sizesAfter_eq, Function.comp_apply, parts_of_lt hp,
      parts_of_lt (wordPerm_lt hB.isWordOn hp), hB.lab_perm p hp]
  · exact sizesAfter_apply_of_le hB.isWordOn _ (not_lt.1 hp)

/-- The refined word lives on the refined positions. -/
theorem isWordOn_refine (hB : B.IsValid) (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) :
    IsWordOn (B.refine m g u).k (B.refine m g u).word :=
  isWordOn_append.2 ⟨fun x hx => by
    obtain ⟨p, hp, i, hi, e⟩ := mem_refineWord hu hx
    rw [e, show (B.refine m g u).k = offset (B.parts m) B.k from rfl, Nat.add_assoc]
    exact offset_add_lt hp hi, IsWordOn.expandWord hB.isWordOn _⟩

/-- The permutation of the refined word moves a part to a part of the next position. -/
theorem coarse_wordPerm_refine (hB : B.IsValid) (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c))
    {p j : ℕ} (hp : p < B.k) (hj : j < B.parts m p) :
    B.coarse m (wordPerm (B.refine m g u).word (offset (B.parts m) p + j)) =
      wordPerm B.word p := by
  have h1 := wordPerm_expandWord hB.isWordOn (parts := B.parts m) (j := j) hp
    (by rwa [sizesAfter_parts hB])
  rw [sizesAfter_parts hB] at h1
  have hj' : j < B.parts m (wordPerm B.word p) := by
    rw [parts_of_lt (wordPerm_lt hB.isWordOn hp), hB.lab_perm p hp, ← parts_of_lt (m := m) hp]
    exact hj
  rw [show (B.refine m g u).word = B.refineWord m u ++ expandWord B.word (B.parts m) from rfl,
    wordPerm_append, Equiv.Perm.mul_apply, h1]
  have h2 := sizesAfter_refineWord_coarse hu
  rw [sizesAfter_eq] at h2
  exact (congrFun h2 _).trans (coarse_offset_add hj')

/-- The refined classes are unions of cycles. -/
theorem lab_perm_refine (hB : B.IsValid) (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) :
    ∀ q < (B.refine m g u).k,
      (B.refine m g u).lab (wordPerm (B.refine m g u).word q) = (B.refine m g u).lab q := by
  intro q hq
  obtain ⟨p, hp, j, hj, rfl⟩ := exists_eq_offset_add (show q < offset (B.parts m) B.k from hq)
  rw [lab_refine hj]
  exact (congrArg B.lab (coarse_wordPerm_refine hB hu hp hj)).trans (hB.lab_perm p hp)

/-- The words of the classes move only the parts of first positions. -/
theorem wordPerm_refineWord (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) {p j : ℕ} (hp : p < B.k)
    (hj : j < B.parts m p) :
    wordPerm (B.refineWord m u) (offset (B.parts m) p + j) = offset (B.parts m) p +
      if ∀ q < p, B.lab q ≠ B.lab p then wordPerm (u (B.lab p)) j else j := by
  have hout : ∀ r, r < B.k → r ≠ p → ∀ i, i < B.parts m p →
      wordPerm (B.blockWord m u r) (offset (B.parts m) p + i) = offset (B.parts m) p + i := by
    intro r hr hrp i hi
    rcases lt_or_gt_of_ne hrp with h | h
    · have hw : IsWordOn (offset (B.parts m) p) (B.blockWord m u r) := fun x hx => by
        obtain ⟨l, hl, e⟩ := mem_blockWord hu hr hx
        have := offset_add_le (B.parts m) h
        omega
      have h' := sizesAfter_apply_of_le hw (id : ℕ → ℕ) (Nat.le_add_right _ i)
      rwa [sizesAfter_eq] at h'
    · have hle := offset_add_le (B.parts m) h
      have hw : ∀ x ∈ B.blockWord m u r, offset (B.parts m) p + i < x.1 := fun x hx => by
        obtain ⟨l, hl, e⟩ := mem_blockWord hu hr hx
        omega
      revert hw
      generalize B.blockWord m u r = v
      intro hw
      induction v with
      | nil => rfl
      | cons x v ih =>
        have := hw x List.mem_cons_self
        rw [wordPerm_cons, Equiv.Perm.mul_apply,
          ih fun y hy => hw y (List.mem_cons_of_mem _ hy), swapPos_apply, if_neg (by omega),
          if_neg (by omega)]
  have hj' : wordPerm (B.blockWord m u p) (offset (B.parts m) p + j) = offset (B.parts m) p +
      if ∀ q < p, B.lab q ≠ B.lab p then wordPerm (u (B.lab p)) j else j := by
    unfold blockWord
    split_ifs with h
    · exact wordPerm_shiftWord _ _ _
    · rfl
  have hbd : (if ∀ q < p, B.lab q ≠ B.lab p then wordPerm (u (B.lab p)) j else j) <
      B.parts m p := by
    split_ifs with h
    · rw [parts_of_lt hp] at hj ⊢
      exact wordPerm_lt (hu _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp))) hj
    · exact hj
  suffices h : ∀ k ≤ B.k, wordPerm ((List.range k).flatMap (B.blockWord m u))
      (offset (B.parts m) p + j) = if p < k then offset (B.parts m) p +
        (if ∀ q < p, B.lab q ≠ B.lab p then wordPerm (u (B.lab p)) j else j)
      else offset (B.parts m) p + j by
    rw [refineWord, h B.k le_rfl, if_pos hp]
  intro k
  induction k with
  | zero => intro _; simp [wordPerm]
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, wordPerm_append,
      Equiv.Perm.mul_apply]
    rcases eq_or_ne k p with rfl | hkp
    · rw [hj', if_pos (Nat.lt_succ_self k)]
      have hlow : ∀ i, i < B.parts m k → ∀ n ≤ k,
          wordPerm ((List.range n).flatMap (B.blockWord m u)) (offset (B.parts m) k + i) =
            offset (B.parts m) k + i := by
        intro i hi n
        induction n with
        | zero => intro _; simp [wordPerm]
        | succ n ihn =>
          intro hn
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, wordPerm_append,
            Equiv.Perm.mul_apply, hout n (by omega) (by omega) i hi, ihn (by omega)]
      exact hlow _ hbd k le_rfl
    · rw [hout k hk hkp j hj, ih (Nat.le_of_succ_le hk)]
      simp only [show p < k + 1 ↔ p < k by omega]

/-- A class whose word joins all its parts is one cycle after refinement. -/
theorem sameCycle_refine (hB : B.IsValid) (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c)) {c : ℕ}
    (hc : ∀ j < m c, (wordPerm (u c)).SameCycle 0 j) :
    ∀ q < (B.refine m g u).k, ∀ q' < (B.refine m g u).k, (B.refine m g u).lab q = c →
      (B.refine m g u).lab q' = c →
      (wordPerm (B.refine m g u).word).SameCycle q q' := by
  set π := wordPerm (B.refine m g u).word with hπ
  set o := offset (B.parts m) with ho
  intro q hq q' hq' hqc hqc'
  obtain ⟨p, hp, j, hj, rfl⟩ := exists_eq_offset_add (show q < o B.k from hq)
  obtain ⟨p', hp', j', hj', rfl⟩ := exists_eq_offset_add (show q' < o B.k from hq')
  rw [lab_refine hj] at hqc
  rw [lab_refine hj'] at hqc'
  subst hqc
  have hmem : B.lab p ∈ B.classes := Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)
  obtain ⟨hp0, hl0⟩ := firstPos_spec hmem
  set p0 := B.firstPos (B.lab p) with hp0def
  have hfirst : ∀ r, r < B.k → B.lab r = B.lab p →
      ((∀ x < r, B.lab x ≠ B.lab r) ↔ r = p0) := fun r _ e => by
    rw [← firstPos_lab_eq_iff, e, eq_comm]
  -- One step of the refined permutation.
  have hstep : ∀ r i, r < B.k → B.lab r = B.lab p → i < m (B.lab p) →
      π (o r + i) = o (wordPerm B.word r) +
        if wordPerm B.word r = p0 then wordPerm (u (B.lab p)) i else i := by
    intro r i hr hlr hi
    have hi' : i < B.parts m r := by rw [parts_of_lt hr, hlr]; exact hi
    have h1 := wordPerm_expandWord hB.isWordOn (parts := B.parts m) (j := i) hr
      (by rwa [sizesAfter_parts hB])
    rw [sizesAfter_parts hB] at h1
    have hw := wordPerm_lt hB.isWordOn hr
    have hlw : B.lab (wordPerm B.word r) = B.lab p := (hB.lab_perm r hr).trans hlr
    rw [hπ, show (B.refine m g u).word = B.refineWord m u ++ expandWord B.word (B.parts m)
      from rfl, wordPerm_append, Equiv.Perm.mul_apply, h1,
      wordPerm_refineWord hu hw (by rw [parts_of_lt hw, hlw]; exact hi)]
    simp only [hfirst _ hw hlw]
    rw [hlw]
  -- Every part of a position is in the cycle of a part of the first position.
  have hreach : ∀ n r i, r < B.k → B.lab r = B.lab p → i < m (B.lab p) →
      (wordPerm B.word ^ (n + 1)) r = p0 →
      π.SameCycle (o r + i) (o p0 + wordPerm (u (B.lab p)) i) := by
    intro n
    induction n with
    | zero =>
      intro r i hr hlr hi e
      rw [zero_add, pow_one] at e
      refine ⟨1, ?_⟩
      rw [zpow_one, hstep r i hr hlr hi, if_pos e, e]
    | succ n ih =>
      intro r i hr hlr hi e
      by_cases h : wordPerm B.word r = p0
      · refine ⟨1, ?_⟩
        rw [zpow_one, hstep r i hr hlr hi, if_pos h, h]
      · have h1 : π.SameCycle (o r + i) (o (wordPerm B.word r) + i) :=
          ⟨1, by rw [zpow_one, hstep r i hr hlr hi, if_neg h]⟩
        rw [pow_succ, Equiv.Perm.mul_apply] at e
        exact h1.trans (ih _ i (wordPerm_lt hB.isWordOn hr) ((hB.lab_perm r hr).trans hlr) hi e)
  have hall : ∀ r i, r < B.k → B.lab r = B.lab p → i < m (B.lab p) →
      π.SameCycle (o r + i) (o p0 + wordPerm (u (B.lab p)) i) := by
    intro r i hr hlr hi
    obtain ⟨z, hz⟩ := hB.sameCycle r hr p0 hp0 (hlr.trans hl0.symm)
    obtain ⟨M, hM⟩ := exists_pow_wordPerm_eq hB hr
    have hpos : 0 < z + ((|z| + 1) : ℤ) * ((M + 1 : ℕ) : ℤ) := by
      have h1 : (1 : ℤ) ≤ ((M + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos M
      nlinarith [neg_abs_le z, abs_nonneg z]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine hreach n' r i hr hlr hi ?_
    rw [← zpow_natCast, ← hn, zpow_add, Equiv.Perm.mul_apply, mul_comm, zpow_mul, zpow_natCast,
      Function.IsFixedPt.perm_zpow hM, hz]
  have hblock : ∀ i, (wordPerm (u (B.lab p))).SameCycle 0 i →
      π.SameCycle (o p0) (o p0 + i) := by
    rintro i ⟨z, rfl⟩
    clear hq hq' hj hj'
    have hm0 : ∀ z : ℤ, 0 < m (B.lab p) → (wordPerm (u (B.lab p)) ^ z) 0 < m (B.lab p) := by
      intro z hpos
      induction z using Int.induction_on with
      | zero => simpa using hpos
      | succ n ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        exact wordPerm_lt (hu _ hmem) ih
      | pred n ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          ← wordPerm_invLetters]
        exact wordPerm_lt (hu _ hmem).invLetters ih
    rcases Nat.eq_zero_or_pos (m (B.lab p)) with h0 | hpos
    · have hnil : u (B.lab p) = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
        have := hu _ hmem l hl
        omega
      rw [hnil, show wordPerm [] = 1 from rfl, one_zpow, Equiv.Perm.one_apply, Nat.add_zero]
    induction z using Int.induction_on with
    | zero => simp only [zpow_zero, Equiv.Perm.one_apply, Nat.add_zero]; rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + n from add_comm _ _, zpow_one_add, Equiv.Perm.mul_apply]
      exact ih.trans (hall p0 _ hp0 hl0 (hm0 _ hpos))
    | pred n ih =>
      have h := hall p0 _ hp0 hl0 (hm0 (-(n : ℤ) - 1) hpos)
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
        show 1 + (-(n : ℤ) - 1) = -n by ring] at h
      exact ih.trans h.symm
  have hmp : ∀ r i, r < B.k → B.lab r = B.lab p → i < B.parts m r →
      π.SameCycle (o p0) (o r + i) := fun r i hr hlr hi => by
    rw [parts_of_lt hr, hlr] at hi
    exact (hblock _ (hc _ (wordPerm_lt (hu _ hmem) hi))).trans (hall r i hr hlr hi).symm
  exact (hmp p j hp rfl hj).symm.trans (hmp p' j' hp' hqc' hj')

/-- A refinement by words that join all parts of their classes is valid. -/
theorem IsValid.refine (hB : B.IsValid) (hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c))
    (hc : ∀ c ∈ B.classes, ∀ j < m c, (wordPerm (u c)).SameCycle 0 j) :
    (B.refine m g u).IsValid where
  isWordOn := isWordOn_refine hB hu
  lab_perm := lab_perm_refine hB hu
  sameCycle q hq q' hq' e := by
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_eq_offset_add (show q < offset (B.parts m) B.k from hq)
    exact sameCycle_refine hB hu (hc _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hp))) _ hq _
      hq' (lab_refine hj) (e.symm.trans (lab_refine hj))

end Bundled

end LMOV.Configuration
