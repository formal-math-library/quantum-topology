/-
Planar collections of cyclic words are maps of genus zero.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side
import Mathlib.Data.ZMod.Basic

/-!
# Planar collections of cyclic words

A collection of cyclic words, in which every half-edge occurs once, is a map: the words are the
vertices.  In the proofs it is called planar when every set of edges that is even at every vertex
bounds.  This says that the first homology of the map with coefficients in the field with two
elements vanishes, so that the map has genus zero.

## Main results

* `Published3.Links.isGenusZero_iff_exists_potential`: a map has genus zero if and only if every
  cycle with coefficients in a given field is the coboundary of a function on the faces.
* `Published3.Links.PlanarWords.isPlanar_iff_isGenusZero`: a collection of cyclic words is planar
  if and only if the numbers of its vertices, edges and faces satisfy Euler's formula.
-/

open Module CombinatorialMapB

namespace Published3.Links

/-- A map with rotation `σ` and edges `α` has genus zero if and only if every one-cycle with
coefficients in the field `K` is the coboundary of a function on the faces. -/
theorem isGenusZero_iff_exists_potential (K : Type*) [Field K] {D : Type*} [Fintype D]
    {σ α : Equiv.Perm D} (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) :
    IsGenusZero σ α ↔ ∀ z : D → K, (∀ d, z (α d) = -z d) →
      (∀ u : D → K, (∀ d, u (σ d) = u d) → ∑ d, u d * z d = 0) →
        ∃ g : D → K, (∀ d, g (σ (α d)) = g d) ∧ ∀ d, z d = g d - g (α d) := by
  classical
  have hcard := card_eq_two_mul_numOrbits hα hα'
  constructor
  · intro h z hz hcycle
    refine exists_face_potential σ α hα hα' ?_ z hz hcycle
    rw [IsGenusZero, Nat.card_eq_fintype_card] at h
    omega
  · intro h
    have hsub : oneCycles K σ α ≤ LinearMap.range (faceCoboundary K σ α) := by
      intro z hz
      obtain ⟨g, hg, hgz⟩ := h z (apply_of_mem_oneCycles hα hα' hz) fun u hu =>
        sum_mul_eq_zero_of_mem_oneCycles hz u hu
      have hG : g ∈ fixedFunctions K ({σ * α} : Set (Equiv.Perm D)) := by
        rintro _ rfl d
        exact hg d
      exact ⟨⟨g, hG⟩, funext fun d => (hgz d).symm⟩
    have h1 := Submodule.finrank_mono hsub
    have h2 := LinearMap.finrank_range_add_finrank_ker (faceCoboundary K σ α)
    have h3 := le_finrank_ker_faceCoboundary (K := K) σ α
    have h4 := le_finrank_oneCycles (K := K) (σ := σ) hα hα'
    have h5 := euler_le σ α hα hα'
    have hF : finrank K (fixedFunctions K ({σ * α} : Set (Equiv.Perm D))) =
        numOrbits ({σ * α} : Set (Equiv.Perm D)) := finrank_fixedFunctions K _
    rw [IsGenusZero, Nat.card_eq_fintype_card]
    omega

namespace PlanarWords

open Canon Canon.StringNet.PlanarWords

universe w

variable {κ : Type w}

/-- The exchange of the two halves of each edge. -/
def flipPerm (κ : Type w) : Equiv.Perm (TangleEnd κ) :=
  Function.Involutive.toPerm TangleEnd.flip TangleEnd.flip_flip

/-- The half-edge that follows a half-edge in its cyclic word. -/
def next [DecidableEq κ] (W : List (List (TangleEnd κ))) : Equiv.Perm (TangleEnd κ) :=
  (W.map List.formPerm).prod

/-- The two values as the elements of the field with two elements. -/
def toZMod (b : Bool) : ZMod 2 := bif b then 1 else 0

theorem toZMod_xor (a b : Bool) : toZMod (xor a b) = toZMod a + toZMod b := by
  cases a <;> cases b <;> decide

theorem toZMod_injective : Function.Injective toZMod := by decide

theorem toZMod_surjective : Function.Surjective toZMod := by decide

theorem toZMod_parity (E : κ → Bool) (w : List (TangleEnd κ)) :
    toZMod (parity E w) = (w.map fun a => toZMod (E a.1)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← toZMod_xor]
    rfl

/-- Along a word the colour changes exactly at the chosen edges. -/
theorem follows_cons_iff {E : κ → Bool} {c : TangleEnd κ → Bool} (x y : Bool) (a : TangleEnd κ)
    (w : List (TangleEnd κ)) : Follows E c x (a :: w) y ↔ c a = xor x (E a.1) ∧
      List.IsChain (fun a b => c b = xor (c a) (E b.1)) (a :: w) ∧
        c ((a :: w).getLast (List.cons_ne_nil a w)) = y := by
  induction w generalizing x a with
  | nil => simp [Follows]
  | cons b w ih =>
    rw [Follows, ih, List.isChain_cons_cons, List.getLast_cons (List.cons_ne_nil b w)]
    tauto

/-- The colours around a vertex. -/
theorem exists_follows_iff [DecidableEq κ] {E : κ → Bool} {c : TangleEnd κ → Bool}
    {w : List (TangleEnd κ)} (hw : w.Nodup) :
    (∃ x, Follows E c x w x) ↔ ∀ a ∈ w, c (w.formPerm a) = xor (c a) (E (w.formPerm a).1) := by
  cases w with
  | nil => simp [Follows]
  | cons a w =>
    simp only [follows_cons_iff, List.isChain_iff_getElem]
    constructor
    · rintro ⟨x, hx, hc, rfl⟩ b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [List.formPerm_apply_getElem _ hw]
      rcases Nat.lt_or_ge (i + 1) (a :: w).length with h | h
      · simpa only [Nat.mod_eq_of_lt h] using hc i h
      · obtain rfl : i = (a :: w).length - 1 := by omega
        have : ((a :: w).length - 1 + 1) % (a :: w).length = 0 := by
          rw [Nat.sub_add_cancel (by simp), Nat.mod_self]
        simp only [this, List.getElem_cons_zero]
        rwa [List.getLast_eq_getElem] at hx
    · intro h
      refine ⟨_, ?_, fun i hi => ?_, rfl⟩
      · have := h _ (List.getLast_mem (List.cons_ne_nil a w))
        rwa [List.formPerm_apply_getLast] at this
      · have := h _ (List.getElem_mem (by omega : i < (a :: w).length))
        rwa [List.formPerm_apply_lt_getElem _ hw i hi] at this

variable [DecidableEq κ] {W : List (List (TangleEnd κ))}

theorem next_apply (hn : W.flatten.Nodup) {w : List (TangleEnd κ)} (hw : w ∈ W)
    {a : TangleEnd κ} (ha : a ∈ w) : next W a = w.formPerm a :=
  List.prod_map_formPerm_apply (List.nodup_flatten.1 hn).2 hw ha

/-- A function that is constant around the vertices is constant on each word. -/
theorem eq_of_mem_word {K : Type*} (hn : W.flatten.Nodup) {u : TangleEnd κ → K}
    (hu : ∀ a, u (next W a) = u a) {w : List (TangleEnd κ)} (hw : w ∈ W) {a b : TangleEnd κ}
    (ha : a ∈ w) (hb : b ∈ w) : u a = u b := by
  have hwn := (List.nodup_flatten.1 hn).1 w hw
  have key : ∀ i (hi : i < w.length), u w[i] = u (w[0]'(by omega)) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega), ← hu w[i], next_apply hn hw (List.getElem_mem _),
        List.formPerm_apply_lt_getElem _ hwn i hi]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rw [key i hi, key j hj]

/-- The sum over all half-edges is the sum over the words. -/
theorem sum_eq_sum_words [Fintype κ] (hn : W.flatten.Nodup) (hm : ∀ a, a ∈ W.flatten)
    (f : TangleEnd κ → ZMod 2) : ∑ a, f a = (W.map fun w => (w.map f).sum).sum := by
  have h : (Finset.univ : Finset (TangleEnd κ)) = W.flatten.toFinset := by
    ext a
    simpa using hm a
  rw [h, List.sum_toFinset _ hn, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- A set of edges is even at every vertex if and only if it is a cycle modulo two. -/
theorem forall_parity_iff [Fintype κ] (hn : W.flatten.Nodup) (hm : ∀ a, a ∈ W.flatten)
    (E : κ → Bool) : (∀ w ∈ W, parity E w = false) ↔
      ∀ u : TangleEnd κ → ZMod 2, (∀ a, u (next W a) = u a) → ∑ a, u a * toZMod (E a.1) = 0 := by
  constructor
  · intro h u hu
    rw [sum_eq_sum_words hn hm]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    cases hwc : w with
    | nil => rfl
    | cons b l =>
      have hb : ∀ a ∈ w, u a * toZMod (E a.1) = u b * toZMod (E a.1) := fun a ha => by
        rw [eq_of_mem_word hn hu hw ha (hwc ▸ List.mem_cons_self)]
      rw [← hwc, List.map_congr_left hb, List.sum_map_mul_left, ← toZMod_parity, h w hw]
      exact mul_zero _
  · intro h w hw
    have hinv : ∀ a, next W a ∈ w ↔ a ∈ w := by
      intro a
      obtain ⟨v, hv, ha⟩ := List.mem_flatten.1 (hm a)
      rw [next_apply hn hv ha]
      rcases eq_or_ne v w with rfl | hne
      · exact List.formPerm_mem_iff_mem
      · have : Std.Symm (List.Disjoint (α := TangleEnd κ)) := ⟨fun _ _ => List.Disjoint.symm⟩
        have hd : List.Disjoint v w := (List.nodup_flatten.1 hn).2.forall hv hw hne
        exact iff_of_false (hd (List.formPerm_apply_mem_of_mem ha)) (hd ha)
    have h0 := h (fun a => if a ∈ w then 1 else 0) fun a => by simp only [hinv]
    have h1 : (Finset.univ.filter fun a => a ∈ w) = w.toFinset := by
      ext a
      simp
    simp only [ite_mul, one_mul, zero_mul] at h0
    rw [← Finset.sum_filter, h1, List.sum_toFinset _ ((List.nodup_flatten.1 hn).1 w hw),
      ← toZMod_parity] at h0
    exact toZMod_injective h0

/-- A collection of cyclic words in which every half-edge occurs once is planar if and only if it is
a map of genus zero: its vertices are the words, and its faces are the closed walks that turn right
at every vertex. -/
theorem isPlanar_iff_isGenusZero [Fintype κ] (hn : W.flatten.Nodup) (hm : ∀ a, a ∈ W.flatten) :
    IsPlanar W ↔ IsGenusZero (next W)⁻¹ (flipPerm κ) := by
  rw [isGenusZero_iff_exists_potential (ZMod 2) TangleEnd.flip_flip flip_ne]
  have hcol : ∀ (E : κ → Bool) (c : TangleEnd κ → Bool),
      ((∀ a ∈ W.flatten, c a.flip = xor (c a) (E a.1)) ∧ ∀ w ∈ W, ∃ x, Follows E c x w x) ↔
        (∀ a, c ((next W)⁻¹ a.flip) = c a) ∧ ∀ a, c a.flip = xor (c a) (E a.1) := by
    intro E c
    have hf : (∀ w ∈ W, ∃ x, Follows E c x w x) ↔
        ∀ a, c (next W a) = xor (c a) (E (next W a).1) := by
      constructor
      · intro h a
        obtain ⟨w, hw, ha⟩ := List.mem_flatten.1 (hm a)
        rw [next_apply hn hw ha]
        exact (exists_follows_iff ((List.nodup_flatten.1 hn).1 w hw)).1 (h w hw) a ha
      · intro h w hw
        refine (exists_follows_iff ((List.nodup_flatten.1 hn).1 w hw)).2 fun a ha => ?_
        rw [← next_apply hn hw ha]
        exact h a
    rw [hf]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun a => ?_, fun a => h1 a (hm a)⟩
      have h3 := h2 ((next W)⁻¹ a.flip)
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, h1 a (hm a)] at h3
      exact (Bool.xor_left_inj.1 h3).symm
    · rintro ⟨h1, h2⟩
      refine ⟨fun a _ => h2 a, fun a => ?_⟩
      have h3 := h1 (next W a).flip
      rw [TangleEnd.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply, h2] at h3
      rw [h3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hneg : ∀ x y b, y = xor x b ↔ toZMod b = toZMod x - toZMod y := by decide
  constructor
  · intro h z hz hcycle
    choose E hE using fun e => toZMod_surjective (z (e, true))
    have hzE : ∀ a, z a = toZMod (E a.1) := by
      rintro ⟨e, _ | _⟩
      · exact (hz (e, true)).trans ((ZMod.neg_eq_self_mod_two _).trans (hE e).symm)
      · exact (hE e).symm
    obtain ⟨c, hc⟩ := h.exists_colour E ((forall_parity_iff hn hm E).2 fun u hu => by
      simpa only [hzE] using hcycle u fun a => by simpa using (hu ((next W)⁻¹ a)).symm)
    obtain ⟨h1, h2⟩ := (hcol E c).1 hc
    exact ⟨fun a => toZMod (c a), fun a => congrArg toZMod (h1 a), fun a =>
      (hzE a).trans ((hneg _ _ _).1 (h2 a))⟩
  · intro h
    refine ⟨hn, fun a _ => hm _, fun E hE => ?_⟩
    obtain ⟨g, h1, h2⟩ := h (fun a => toZMod (E a.1)) (fun a => (ZMod.neg_eq_self_mod_two _).symm)
      fun u hu => (forall_parity_iff hn hm E).1 hE u fun a => by simpa using (hu (next W a)).symm
    choose c hc using fun a => toZMod_surjective (g a)
    exact ⟨c, (hcol E c).2 ⟨fun a => toZMod_injective ((hc _).trans ((h1 a).trans (hc a).symm)),
      fun a => (hneg _ _ _).2 (by rw [hc, hc]; exact h2 a)⟩⟩

end PlanarWords

end Published3.Links
