/-
The values of decorated bundles of any sizes: base change, linearity, the position of a decoration.
-/
import Canon.Lemmas.LMOV.Cable.Moves
import Canon.Lemmas.LMOV.Configuration.BaseChange
import Canon.Lemmas.LMOV.Configuration.General

/-!
# Values of decorated bundles

* `LMOV.Configuration.Bundled.map_value`: the value commutes with homomorphisms of the ground ring.
* `LMOV.Configuration.Bundled.valueAt_eq_value`: a decoration may sit on any position of its class.
* `LMOV.Configuration.Bundled.exists_trace_eq_value_update`: the value is a trace in each
  decoration.
* `LMOV.Configuration.Config.value_eq_bundled`: a configuration is a decorated bundle, up to its
  weight.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB

/-- A factor that commutes with the others can be moved to the end of a product. -/
theorem prod_map_range_eq_mul {M : Type*} [Monoid M] (f : ℕ → M) {p : ℕ}
    (h : ∀ q, q ≠ p → Commute (f p) (f q)) : ∀ k, p < k →
      ((List.range k).map f).prod = ((List.range k).map (Function.update f p 1)).prod * f p
  | 0, hk => absurd hk (Nat.not_lt_zero p)
  | k + 1, hk => by
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton]
    rcases eq_or_ne p k with rfl | hpk
    · rw [Function.update_self, mul_one]
      congr 2
      exact List.map_congr_left fun q hq =>
        (Function.update_of_ne (List.mem_range.1 hq).ne _ f).symm
    · rw [Function.update_of_ne (Ne.symm hpk), prod_map_range_eq_mul f h k (by omega), mul_assoc,
        mul_assoc, (h k (Ne.symm hpk)).eq]

namespace Bundled

variable (B : Bundled) {R : Type*} [CommRing R] (s : Rˣ) (circle param : R)

/-- The decorations, one on the position `g c` of each class `c` of `S`. -/
def decoProdAt (N : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) (D : ∀ c, Hk s (B.size c)) : Hk s N :=
  ((List.range B.k).map fun p => if B.lab p ∈ S ∧ g (B.lab p) = p then
    slot _ _ N (offset (B.sizes S) p) (D (B.lab p)) else 1).prod

/-- The value with the decorations on the positions `g`. -/
def valueAt (N : ℕ) (g : ℕ → ℕ) (D : ∀ c, Hk s (B.size c)) (S : Finset ℕ) : R :=
  circle ^ B.strands S * Induced.family param N (B.decoProdAt s N S g D *
    (crossHom s N (wordBraid N B.word (B.sizes S)) : Hk s N))

/-- The first position of a class. -/
def firstPos (c : ℕ) : ℕ := sInf {p | B.lab p = c}

variable {B}

/-- The first position of a class that occurs. -/
theorem firstPos_spec {c : ℕ} (hc : c ∈ B.classes) :
    B.firstPos c < B.k ∧ B.lab (B.firstPos c) = c := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  exact ⟨(Nat.sInf_le (show p ∈ {q | B.lab q = B.lab p} from rfl)).trans_lt
    (Finset.mem_range.1 hp), Nat.sInf_mem ⟨p, show p ∈ {q | B.lab q = B.lab p} from rfl⟩⟩

/-- Being the first position of a class. -/
theorem firstPos_lab_eq_iff (p : ℕ) :
    B.firstPos (B.lab p) = p ↔ ∀ q < p, B.lab q ≠ B.lab p := by
  have hp : p ∈ {q | B.lab q = B.lab p} := rfl
  constructor
  · intro h q hq e
    exact absurd ((h.symm.le.trans (Nat.sInf_le (show q ∈ {q | B.lab q = B.lab p} from e))))
      (by omega)
  · intro h
    refine le_antisymm (Nat.sInf_le hp) (not_lt.1 fun hlt => ?_)
    exact h _ hlt (Nat.sInf_mem ⟨p, hp⟩)

/-- The decorations of `decoProd` sit on the first positions. -/
theorem decoProd_eq (N : ℕ) (S : Finset ℕ) (D : ∀ c, Hk s (B.size c)) :
    B.decoProd s N S D = B.decoProdAt s N S B.firstPos D := by
  unfold decoProd decoProdAt
  simp only [firstPos_lab_eq_iff]

/-- The value has the decorations on the first positions. -/
theorem value_eq_valueAt (N : ℕ) (D : ∀ c, Hk s (B.size c)) (S : Finset ℕ) :
    B.value s circle param N D S = B.valueAt s circle param N B.firstPos D S := by
  rw [value, valueAt, decoProd_eq]

/-- The value depends only on the decorations of the classes of `S`. -/
theorem value_congr {N : ℕ} {D D' : ∀ c, Hk s (B.size c)} {S : Finset ℕ}
    (h : ∀ c ∈ B.classes, c ∈ S → D c = D' c) :
    B.value s circle param N D S = B.value s circle param N D' S := by
  unfold value decoProd
  congr 4
  refine List.map_congr_left fun p hp => ?_
  by_cases hc : B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p
  · rw [if_pos hc, if_pos hc, h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2
      (List.mem_range.1 hp))) hc.1]
  · rw [if_neg hc, if_neg hc]

/-- **The value commutes with homomorphisms of the ground ring.** -/
theorem map_value {R' : Type*} [CommRing R'] (f : R →+* R') (N : ℕ)
    (D : ∀ c, Hk s (B.size c)) (S : Finset ℕ) :
    f (B.value s circle param N D S) =
      B.value (Units.map (f : R →* R') s) (f circle) (f param) N
        (fun c => mapHk f s (B.size c) (D c)) S := by
  rw [value, value, map_mul, map_pow, map_family f s, map_mul, mapHk_crossHom, decoProd,
    decoProd, map_list_prod, List.map_map]
  congr 4
  refine List.map_congr_left fun p _ => ?_
  rw [Function.comp_apply, apply_ite (mapHk f s N), map_one, mapHk_slot]

/-- The sizes in a sublink at a position of one of its classes. -/
theorem sizes_eq_size {S : Finset ℕ} {p : ℕ} (hp : p < B.k) (hS : B.lab p ∈ S) :
    B.sizes S p = B.size (B.lab p) :=
  if_pos ⟨hp, hS⟩

/-- A bundle of the sublink fits into the strands. -/
theorem offset_add_size_le {S : Finset ℕ} {p N : ℕ} (hN : B.strands S ≤ N) (hp : p < B.k)
    (hS : B.lab p ∈ S) : offset (B.sizes S) p + B.size (B.lab p) ≤ N := by
  rw [← sizes_eq_size hp hS]
  exact (offset_add_le (B.sizes S) hp).trans hN

/-- Elements on the bundles of two positions commute. -/
theorem commute_slot_sizes {S : Finset ℕ} {p q l l' : ℕ} (N : ℕ) (hpq : p ≠ q)
    (hl : B.sizes S p = l) (hl' : B.sizes S q = l') (x : Hk s l) (y : Hk s l') :
    Commute (slot _ _ N (offset (B.sizes S) p) x) (slot _ _ N (offset (B.sizes S) q) y) := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact commute_slot _ _ (hl ▸ offset_add_le (B.sizes S) h) x y
  · exact (commute_slot _ _ (hl' ▸ offset_add_le (B.sizes S) h) y x).symm

/-- The trace of the sublink with `x` on the position `p` and the decorations of the classes
other than `c`. -/
def classTrace (N : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) (D : ∀ c, Hk s (B.size c)) (c p : ℕ)
    (x : Hk s (B.size c)) : R :=
  Induced.family param N (B.decoProdAt s N S g (Function.update D c 1) *
    slot _ _ N (offset (B.sizes S) p) x *
    (crossHom s N (wordBraid N B.word (B.sizes S)) : Hk s N))

/-- A slot of one is one. -/
theorem slot_one_eq {l : ℕ} (N o : ℕ) : slot _ _ N o (1 : Hk s l) = 1 := by
  by_cases h : o + l ≤ N
  · rw [slot_of_le _ _ h, map_one, map_one]
  · rw [slot, dif_neg h]

/-- The decorations of the classes other than `c` do not see its position. -/
theorem decoProdAt_update_congr (N : ℕ) (S : Finset ℕ) {g g' : ℕ → ℕ} {c : ℕ}
    (h : ∀ d, d ≠ c → g d = g' d) (D : ∀ c, Hk s (B.size c)) :
    B.decoProdAt s N S g (Function.update D c 1) =
      B.decoProdAt s N S g' (Function.update D c 1) := by
  unfold decoProdAt
  congr 1
  refine List.map_congr_left fun p _ => ?_
  by_cases hp : B.lab p = c
  · obtain rfl := hp
    rw [Function.update_self, slot_one_eq]
    simp
  · rw [h _ hp]

/-- The decoration of one class can be taken out of the product. -/
theorem decoProdAt_eq_mul {N : ℕ} {S : Finset ℕ} {g : ℕ → ℕ} {c : ℕ} (hcS : c ∈ S)
    (hg : g c < B.k ∧ B.lab (g c) = c) (D : ∀ c, Hk s (B.size c)) :
    B.decoProdAt s N S g D = B.decoProdAt s N S g (Function.update D c 1) *
      slot _ _ N (offset (B.sizes S) (g c)) (D c) := by
  obtain ⟨hk, hlab⟩ := hg
  set F : ℕ → Hk s N := fun p => if p < B.k ∧ B.lab p ∈ S ∧ g (B.lab p) = p then
    slot _ _ N (offset (B.sizes S) p) (D (B.lab p)) else 1 with hF
  have hcomm : ∀ q, q ≠ g c → Commute (F (g c)) (F q) := fun q hq => by
    simp only [hF]
    split_ifs with h1 h2
    exacts [commute_slot_sizes s N hq.symm (sizes_eq_size h1.1 h1.2.1)
      (sizes_eq_size h2.1 h2.2.1) _ _, Commute.one_right _, Commute.one_left _, Commute.one_left _]
  have h := prod_map_range_eq_mul F hcomm B.k hk
  have hFc : F (g c) = slot _ _ N (offset (B.sizes S) (g c)) (D c) := by
    simp only [hF]
    rw [if_pos ⟨hk, by rw [hlab]; exact hcS, by rw [hlab]⟩]
    clear h hcomm hF F
    generalize g c = p at hlab ⊢
    subst hlab
    rfl
  rw [hFc] at h
  have e1 : (List.range B.k).map F = (List.range B.k).map fun p =>
      if B.lab p ∈ S ∧ g (B.lab p) = p then
        slot _ _ N (offset (B.sizes S) p) (D (B.lab p)) else 1 :=
    List.map_congr_left fun p hp => by simp [hF, List.mem_range.1 hp]
  have e2 : (List.range B.k).map (Function.update F (g c) 1) = (List.range B.k).map fun p =>
      if B.lab p ∈ S ∧ g (B.lab p) = p then
        slot _ _ N (offset (B.sizes S) p) (Function.update D c 1 (B.lab p)) else 1 :=
    List.map_congr_left fun p hp => by
      by_cases hpc : B.lab p = c
      · obtain rfl := hpc
        rw [Function.update_self, slot_one_eq, ite_self]
        by_cases e : p = g (B.lab p)
        · rw [← e, Function.update_self]
        · rw [Function.update_of_ne e, hF]
          exact if_neg fun hh => e hh.2.2.symm
      · rw [Function.update_of_ne hpc, Function.update_of_ne (fun e => hpc (by rw [e, hlab]))]
        simp [hF, List.mem_range.1 hp]
  rw [e1, e2] at h
  exact h

/-- The value reads the decoration of a class through `classTrace`. -/
theorem valueAt_eq_classTrace {N : ℕ} {S : Finset ℕ} {g : ℕ → ℕ} {c : ℕ} (hcS : c ∈ S)
    (hg : g c < B.k ∧ B.lab (g c) = c) (D : ∀ c, Hk s (B.size c)) :
    B.valueAt s circle param N g D S =
      circle ^ B.strands S * B.classTrace s param N S g D c (g c) (D c) := by
  rw [valueAt, classTrace, decoProdAt_eq_mul s hcS hg]

/-- The decorations of the other classes commute with the bundles of `c`. -/
theorem commute_decoProdAt_update {N : ℕ} {S : Finset ℕ} (g : ℕ → ℕ) {c p : ℕ} (hp : p < B.k)
    (hpc : B.lab p = c) (hcS : c ∈ S) (D : ∀ c, Hk s (B.size c)) (x : Hk s (B.size c)) :
    Commute (slot _ _ N (offset (B.sizes S) p) x)
      (B.decoProdAt s N S g (Function.update D c 1)) := by
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  split_ifs with h
  · by_cases hqc : B.lab q = c
    · obtain rfl := hqc
      rw [Function.update_self, slot_one_eq]
      exact Commute.one_right _
    · subst hpc
      exact commute_slot_sizes s N (fun e => hqc (by rw [e])) (sizes_eq_size hp hcS)
        (sizes_eq_size (List.mem_range.1 hq) h.1) _ _
  · exact Commute.one_right _

/-! ### Sliding around a class -/

/-- The word fixes the positions from `k` on. -/
theorem wordPerm_of_le (hB : B.IsValid) {p : ℕ} (hp : B.k ≤ p) : wordPerm B.word p = p := by
  have h := sizesAfter_apply_of_le hB.isWordOn (id : ℕ → ℕ) hp
  rwa [sizesAfter_eq] at h

/-- The sizes below the word are those above it. -/
theorem sizesAfter_sizes (hB : B.IsValid) (S : Finset ℕ) :
    sizesAfter B.word (B.sizes S) = B.sizes S := by
  funext p
  by_cases hp : p < B.k
  · rw [sizesAfter_eq, Function.comp_apply, sizes, sizes, hB.lab_perm p hp]
    simp [wordPerm_lt hB.isWordOn hp, hp]
  · exact sizesAfter_apply_of_le hB.isWordOn _ (not_lt.1 hp)

/-- An element slides through the word to the next position of its class. -/
theorem crossHom_mul_slot_sizes (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    {c p : ℕ} (hp : p < B.k) (hpc : B.lab p = c) (hcS : c ∈ S) (x : Hk s (B.size c)) :
    (crossHom s N (wordBraid N B.word (B.sizes S)) : Hk s N) *
        slot _ _ N (offset (B.sizes S) p) x =
      slot _ _ N (offset (B.sizes S) (wordPerm B.word p)) x *
        crossHom s N (wordBraid N B.word (B.sizes S)) := by
  subst hpc
  have h := crossHom_wordBraid_mul_slot s hB.isWordOn (sz := B.sizes S) hN hp
    (l := B.size (B.lab p)) (by rw [sizesAfter_sizes hB, sizes_eq_size hp hcS]) x
  rwa [sizesAfter_sizes hB] at h

/-- The class trace does not see which position of the class carries the element. -/
theorem classTrace_wordPerm (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    (g : ℕ → ℕ) {c p : ℕ} (hp : p < B.k) (hpc : B.lab p = c) (hcS : c ∈ S)
    (D : ∀ c, Hk s (B.size c)) (x : Hk s (B.size c)) :
    B.classTrace s param N S g D c (wordPerm B.word p) x =
      B.classTrace s param N S g D c p x := by
  rw [classTrace, classTrace, mul_assoc (B.decoProdAt s N S g (Function.update D c 1)),
    ← crossHom_mul_slot_sizes s hB hN hp hpc hcS x, ← mul_assoc, Induced.family_comm, ← mul_assoc,
    (commute_decoProdAt_update s g hp hpc hcS D x).eq]

/-- The powers of the word permutation keep the positions of a class. -/
theorem zpow_wordPerm_mem (hB : B.IsValid) {c : ℕ} (i : ℤ) :
    ∀ {p : ℕ}, p < B.k → B.lab p = c →
      (wordPerm B.word ^ i) p < B.k ∧ B.lab ((wordPerm B.word ^ i) p) = c := by
  induction i using Int.induction_on with
  | zero => exact fun h1 h2 => ⟨h1, h2⟩
  | succ i ih =>
    intro p hp hpc
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    exact ih (wordPerm_lt hB.isWordOn hp) (by rw [hB.lab_perm p hp, hpc])
  | pred i ih =>
    intro p hp hpc
    obtain ⟨q, hq⟩ := (wordPerm B.word).surjective p
    have hqk : q < B.k := not_le.1 fun h => by
      rw [wordPerm_of_le hB h] at hq
      omega
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ← hq, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    exact ih hqk (by rw [← hB.lab_perm q hqk, hq, hpc])

/-- The class trace is the same at all positions of the class. -/
theorem classTrace_eq (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    (g : ℕ → ℕ) {c p q : ℕ} (hp : p < B.k) (hpc : B.lab p = c) (hq : q < B.k)
    (hqc : B.lab q = c) (hcS : c ∈ S) (D : ∀ c, Hk s (B.size c)) (x : Hk s (B.size c)) :
    B.classTrace s param N S g D c p x = B.classTrace s param N S g D c q x := by
  obtain ⟨i, hi⟩ := hB.sameCycle p hp q hq (hpc.trans hqc.symm)
  rw [← hi]
  clear hi hq hqc q
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    obtain ⟨h1, h2⟩ := zpow_wordPerm_mem hB (i : ℤ) hp hpc
    rw [ih, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      classTrace_wordPerm s param hB hN g h1 h2 hcS D x]
  | pred i ih =>
    obtain ⟨h1, h2⟩ := zpow_wordPerm_mem hB (-(i : ℤ) - 1) hp hpc
    rw [ih, ← classTrace_wordPerm s param hB hN g h1 h2 hcS D x, ← Equiv.Perm.mul_apply,
      ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -i by ring]

/-- Some power of the word permutation brings a position back. -/
theorem exists_pow_wordPerm_eq (hB : B.IsValid) {p : ℕ} (hp : p < B.k) :
    ∃ m : ℕ, (wordPerm B.word ^ (m + 1)) p = p := by
  obtain ⟨a, -, b, -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (B.k + 1)) (t := Finset.range B.k) (by simp)
    (f := fun l : ℕ => (wordPerm B.word ^ (l : ℤ)) p) fun l _ =>
      Finset.mem_range.2 (zpow_wordPerm_mem hB (l : ℤ) hp rfl).1
  simp only [zpow_natCast] at he
  wlog hab : a < b generalizing a b
  · exact this b a hne.symm he.symm (by omega)
  refine ⟨b - a - 1, (wordPerm B.word ^ a).injective ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a - 1 + 1) = b by omega]
  exact he.symm

/-- The class trace is a trace. -/
theorem classTrace_mul_comm (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    (g : ℕ → ℕ) {c p : ℕ} (hp : p < B.k) (hpc : B.lab p = c) (hcS : c ∈ S)
    (D : ∀ c, Hk s (B.size c)) (x y : Hk s (B.size c)) :
    B.classTrace s param N S g D c p (x * y) = B.classTrace s param N S g D c p (y * x) := by
  set W : Hk s N := (crossHom s N (wordBraid N B.word (B.sizes S)) : Hk s N) with hW
  set P := B.decoProdAt s N S g (Function.update D c 1) with hP
  set Y : ℕ → Hk s (B.size c) → Hk s N := fun q z => slot _ _ N (offset (B.sizes S) q) z with hY
  let ψ : ℕ → R := fun q => Induced.family param N (P * Y p x * Y q y * W)
  have hfit : offset (B.sizes S) p + B.size c ≤ N := by
    subst hpc
    exact offset_add_size_le hN hp hcS
  have hmul : ∀ z z', Y p (z * z') = Y p z * Y p z' := fun z z' => by
    simp only [hY, slot_of_le _ _ hfit, map_mul]
  have hstep : ∀ q, q < B.k → B.lab q = c →
      ψ (wordPerm B.word q) = Induced.family param N (P * Y q y * Y p x * W) := fun q hq hqc => by
    simp only [ψ]
    rw [mul_assoc (P * Y p x), ← crossHom_mul_slot_sizes s hB hN hq hqc hcS y, ← mul_assoc,
      Induced.family_comm, ← mul_assoc, ← mul_assoc,
      (commute_decoProdAt_update s g hq hqc hcS D y).eq]
  have hback : ψ (wordPerm B.word p) = B.classTrace s param N S g D c p (y * x) := by
    rw [hstep p hp hpc, mul_assoc P, ← hmul]
    rfl
  have hall : ∀ j : ℕ, ψ ((wordPerm B.word ^ (j + 1)) p) =
      B.classTrace s param N S g D c p (y * x) := by
    intro j
    induction j with
    | zero => simpa using hback
    | succ j ih =>
      rw [pow_succ' _ (j + 1), Equiv.Perm.mul_apply]
      obtain ⟨h1, h2⟩ := zpow_wordPerm_mem hB ((j + 1 : ℕ) : ℤ) hp hpc
      rw [zpow_natCast] at h1 h2
      rcases eq_or_ne ((wordPerm B.word ^ (j + 1)) p) p with e | e
      · rw [e, hback]
      · have hc : Commute (Y ((wordPerm B.word ^ (j + 1)) p) y) (Y p x) :=
          commute_slot_sizes s N e (by rw [sizes_eq_size h1 (h2 ▸ hcS), h2])
            (by rw [sizes_eq_size hp (hpc ▸ hcS), hpc]) y x
        rw [hstep _ h1 h2, mul_assoc P, hc.eq, ← mul_assoc]
        exact ih
  obtain ⟨m, hm⟩ := exists_pow_wordPerm_eq hB hp
  rw [← hall m, hm]
  show Induced.family param N (P * Y p (x * y) * W) = _
  rw [hmul, ← mul_assoc]

/-- **A decoration may sit on any position of its class.** -/
theorem valueAt_eq_valueAt (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    {g g' : ℕ → ℕ} (hg : ∀ c ∈ B.classes, c ∈ S → g c < B.k ∧ B.lab (g c) = c)
    (hg' : ∀ c ∈ B.classes, c ∈ S → g' c < B.k ∧ B.lab (g' c) = c)
    (D : ∀ c, Hk s (B.size c)) :
    B.valueAt s circle param N g D S = B.valueAt s circle param N g' D S := by
  classical
  have key : ∀ T : Finset ℕ, T ⊆ B.classes.filter (fun c => c ∈ S) →
      B.valueAt s circle param N g D S =
        B.valueAt s circle param N (fun c => if c ∈ T then g' c else g c) D S := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert c T hcT ih =>
      intro hT
      rw [Finset.insert_subset_iff, Finset.mem_filter] at hT
      obtain ⟨⟨hc, hcS⟩, hT⟩ := hT
      have h1 := hg c hc hcS
      have h2 := hg' c hc hcS
      rw [ih hT, valueAt_eq_classTrace s circle param hcS (c := c) (by simpa [hcT] using h1),
        valueAt_eq_classTrace s circle param hcS (c := c) (by simpa using h2)]
      simp only [Finset.mem_insert, hcT, or_false, if_true, if_false]
      rw [classTrace_eq s param hB hN _ h1.1 h1.2 h2.1 h2.2 hcS]
      congr 1
      rw [classTrace, classTrace]
      congr 3
      exact decoProdAt_update_congr s N S (fun d hd => by simp [hd]) D
  rw [key _ subset_rfl, valueAt, valueAt, decoProdAt, decoProdAt]
  congr 4
  refine List.map_congr_left fun p hp => ?_
  by_cases hpS : B.lab p ∈ S
  · have h : B.lab p ∈ B.classes.filter fun c => c ∈ S := Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (List.mem_range.1 hp)), hpS⟩
    rw [if_pos h]
  · simp [hpS]

/-- **The decorations may sit on any positions of their classes.** -/
theorem valueAt_eq_value (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    {g : ℕ → ℕ} (hg : ∀ c ∈ B.classes, c ∈ S → g c < B.k ∧ B.lab (g c) = c)
    (D : ∀ c, Hk s (B.size c)) :
    B.valueAt s circle param N g D S = B.value s circle param N D S := by
  rw [value_eq_valueAt]
  exact valueAt_eq_valueAt s circle param hB hN hg (fun c hc _ => firstPos_spec hc) D

/-- **The value is a trace in each decoration.** -/
theorem exists_trace_eq_value_update (hB : B.IsValid) {N : ℕ} {S : Finset ℕ}
    (hN : B.strands S ≤ N) {c : ℕ} (hc : c ∈ B.classes) (hcS : c ∈ S)
    (D : ∀ c, Hk s (B.size c)) :
    ∃ τ : Hk s (B.size c) →ₗ[R] R,
      (∀ x, B.value s circle param N (Function.update D c x) S = τ x) ∧
        ∀ x y, τ (x * y) = τ (y * x) := by
  obtain ⟨hk, hlab⟩ := firstPos_spec hc
  have hfit : offset (B.sizes S) (B.firstPos c) + B.size c ≤ N := by
    have h := offset_add_size_le hN hk (by rw [hlab]; exact hcS)
    rwa [hlab] at h
  let τ : Hk s (B.size c) →ₗ[R] R := circle ^ B.strands S • (Induced.family param N ∘ₗ
    LinearMap.mulRight R (crossHom s N (wordBraid N B.word (B.sizes S)) : Hk s N) ∘ₗ
    LinearMap.mulLeft R (B.decoProdAt s N S B.firstPos (Function.update D c 1)) ∘ₗ
    ((incl _ _ hfit).comp (shift _ _ (offset (B.sizes S) (B.firstPos c)))).toLinearMap)
  have hτ : ∀ x, τ x = circle ^ B.strands S *
      B.classTrace s param N S B.firstPos D c (B.firstPos c) x := fun x => by
    rw [classTrace, slot_of_le _ _ hfit]
    rfl
  refine ⟨τ, fun x => ?_, fun x y => ?_⟩
  · rw [hτ, value_eq_valueAt, valueAt_eq_classTrace s circle param hcS ⟨hk, hlab⟩,
      Function.update_self, classTrace, classTrace, Function.update_idem]
  · rw [hτ, hτ, classTrace_mul_comm s param hB hN _ hk hlab hcS]

end Bundled

/-! ### Configurations as decorated bundles -/

namespace Config

variable (C : Config)

/-- The configuration as a decorated bundle. -/
def toBundled (n : ℕ) : Bundled where
  k := C.k
  word := C.word
  lab := C.lab
  size c := if C.marked c = true then n else 1

/-- The decorations of the configuration as a decorated bundle. -/
def bundledDeco {R : Type*} [CommRing R] (P : Setting R) (c : ℕ) :
    Hk P.s ((C.toBundled P.n).size c) :=
  if h : C.marked c = true then cast (congrArg (Hk P.s) (if_pos h).symm) P.deco else 1

/-- **A configuration is a decorated bundle, up to its weight.** -/
theorem value_eq_bundled {R : Type*} [CommRing R] (P : Setting R) (N : ℕ) (S : Finset ℕ) :
    C.value P N S = C.weightProd P S *
      (C.toBundled P.n).value P.s P.circle P.param N (C.bundledDeco P) S := by
  rw [Config.value, Config.valueAt, mul_assoc, Bundled.value]
  have hs : (C.toBundled P.n).sizes S = C.sizes P.n S := rfl
  have hd : C.decoProd P N S C.firstPositions =
      (C.toBundled P.n).decoProd P.s N S (C.bundledDeco P) := by
    rw [Config.decoProd, Bundled.decoProd, hs]
    change ((List.range C.k).map _).prod = ((List.range C.k).map _).prod
    congr 1
    refine List.map_congr_left fun p hp => ?_
    change _ = if C.lab p ∈ S ∧ ∀ q < p, C.lab q ≠ C.lab p then
      slot _ _ N (offset (C.sizes P.n S) p) (C.bundledDeco P (C.lab p)) else 1
    by_cases hm : C.marked (C.lab p) = true
    · rw [bundledDeco, dif_pos hm]
      have hh : ∀ (l : ℕ) (e : P.n = l), slot _ _ N (offset (C.sizes P.n S) p)
          (cast (congrArg (Hk P.s) e) P.deco) = slot _ _ N (offset (C.sizes P.n S) p) P.deco := by
        rintro l rfl
        rfl
      erw [hh _ (if_pos hm).symm]
      simp [firstPositions, List.mem_range.1 hp, hm, and_comm]
    · rw [bundledDeco, dif_neg hm, Bundled.slot_one_eq]
      simp [firstPositions, hm]
  rw [hd, hs]
  rfl

end Config

end LMOV.Configuration
