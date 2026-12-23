import Canon.Lemmas.GroupTheory.FreeGroup.TripleProduct
import Canon.Lemmas.Links3.GroupTheory.NielsenOrder
import Canon.Lemmas.StableMappingClass.Generation.Middle
import Canon.Published3.GroupTheory.NielsenReducedPair

/-!
# Nielsen reduced sets in the proofs

Two notions of the proofs belong to the official notions `Published3.IsNielsenReduced`,
`Published3.IsNielsenReducedPair` and `Published3.NielsenLT`.

The systems `FreeGroup.IsReducedSystem` of images of the letters, which prove that the elementary
automorphisms generate, are the injective ones with a Nielsen reduced set of values.

`StableMappingClass.Generation.GoodPair e u w` is a condition on one product: `u w` comes before neither
`u` nor `w` in Nielsen's order, for the order of the letters by their codes `e`.  This is not the
condition that the pair `u`, `w` is Nielsen reduced.  A set without `1` is Nielsen reduced if all
products of its elements and their inverses, except `1`, are products of good pairs.  The converse is
false for each order of the letters.

## Main results

* `Published3.Links.NielsenPair.isReducedSystem_iff`: reduced systems.
* `Published3.Links.NielsenPair.goodPair_iff`: good pairs and Nielsen's order.
* `Published3.Links.NielsenPair.isNielsenReduced_of_goodPair`: good pairs give a Nielsen reduced set.
* `Published3.Links.NielsenPair.isNielsenReducedPair_not_goodPair`: the converse is false.
-/

open FreeGroup StableMappingClass.Generation
open scoped Pointwise

namespace Published3.Links.NielsenPair

variable {α : Type*} [DecidableEq α] {B : ℕ} {e : α × Bool → Fin B}

omit [DecidableEq α] in
/-- Words of one length are ordered by their codes. -/
theorem wordCode_lt_iff {L M : List (α × Bool)} (h : L.length = M.length) :
    wordCode e L < wordCode e M ↔ L.map e < M.map e := by
  induction L generalizing M with
  | nil => simp [List.length_eq_zero_iff.1 h.symm]
  | cons x L ih =>
    cases M with
    | nil => simp at h
    | cons y M =>
      have hn : L.length = M.length := by simpa using h
      have hL := wordCode_lt (e := e) L
      have hM := wordCode_lt (e := e) M
      rw [wordCode, wordCode, List.map_cons, List.map_cons, List.cons_lt_cons_iff, ← ih hn, hn]
      rw [hn] at hL
      rcases lt_trichotomy (e x) (e y) with hxy | hxy | hxy
      · have := Nat.mul_le_mul_right (B ^ M.length) (Nat.succ_le_of_lt (Fin.lt_def.1 hxy))
        rw [Nat.succ_mul] at this
        simp only [hxy, true_or, iff_true]
        omega
      · simp [hxy]
      · have := Nat.mul_le_mul_right (B ^ M.length) (Nat.succ_le_of_lt (Fin.lt_def.1 hxy))
        rw [Nat.succ_mul] at this
        simp only [hxy.not_gt, hxy.ne', false_and, or_false, iff_false]
        omega

/-- The initial halves of elements of one length are ordered by the codes of the first halves. -/
theorem initialHalf_lt_iff {v w : FreeGroup α} (h : norm v = norm w) :
    initialHalf e v < initialHalf e w ↔ wordCode e (firstHalf v) < wordCode e (firstHalf w) := by
  rw [initialHalf_eq, initialHalf_eq, wordCode_lt_iff]
  rw [firstHalf, firstHalf, List.length_take, List.length_take, ← norm, ← norm, h]

/-- The good pairs of the proof are the pairs whose product comes before neither of them in Nielsen's
order. -/
theorem goodPair_iff (u w : FreeGroup α) :
    GoodPair e u w ↔ ¬ NielsenLT e (u * w) u ∧ ¬ NielsenLT e (u * w) w := by
  have key (h1 : norm u ≤ norm (u * w)) (h2 : norm w ≤ norm (u * w)) : GoodPair e u w ↔
      ¬ NielsenLT e (u * w) u ∧ ¬ NielsenLT e (u * w) w := by
    rw [nielsenLT_mul_left_iff h2, nielsenLT_mul_right_iff h1, not_or, not_or, not_and, not_and]
    constructor
    · intro h
      refine ⟨⟨h1.not_gt, fun hn => ?_⟩, h2.not_gt, fun hn => ?_⟩
      · rw [initialHalf_lt_iff (by rwa [norm_inv_eq, norm_inv_eq]), not_lt]
        exact h.left_code hn
      · rw [initialHalf_lt_iff hn, not_lt]
        exact h.right_code hn
    · intro h
      refine ⟨h1, h2, fun hn => ?_, fun hn => ?_⟩
      · rw [← not_lt, ← initialHalf_lt_iff (by rwa [norm_inv_eq, norm_inv_eq])]
        exact h.1.2 hn
      · rw [← not_lt, ← initialHalf_lt_iff hn]
        exact h.2.2 hn
  exact ⟨fun h => (key h.left_le h.right_le).1 h, fun h =>
    (key (not_lt.1 fun hlt => h.1 (Or.inl hlt)) (not_lt.1 fun hlt => h.2 (Or.inl hlt))).2 h⟩

/-- If the products of the elements of a set and their inverses are good pairs, the set is Nielsen
reduced. -/
theorem isNielsenReduced_of_goodPair (he : Function.Injective e) {U : Set (FreeGroup α)} (h1 : 1 ∉ U)
    (h : ∀ x ∈ U ∪ U⁻¹, ∀ y ∈ U ∪ U⁻¹, x * y ≠ 1 → GoodPair e x y) : IsNielsenReduced U := by
  have hne (x : FreeGroup α) (hx : x ∈ U ∪ U⁻¹) : x ≠ 1 := by
    rintro rfl
    simp [h1] at hx
  refine ⟨hne, fun x hx y hy hxy => ⟨(h x hx y hy hxy).left_le, (h x hx y hy hxy).right_le⟩,
    fun x hx y hy z hz hxy hyz => ?_⟩
  have hk := (toWord_mul_eq x y).2.2.1
  have hl := (toWord_mul_eq y z).2.2.1
  have h2 := h x hx y hy hxy
  have h3 := h y hy z hz hyz
  have h4 := h2.left_le
  have h5 := h3.right_le
  rw [goodPair_iff] at h2 h3
  exact (overlap_add_lt_iff (by omega) (by omega)).1
    (overlap_add_lt_of_not_nielsenLT he (hne y hy) h2.1 h2.2 h3.1 h3.2)

/-- The converse fails, whatever the order of the letters is: for two generators `a` and `b`, the pair
`a b a b⁻¹`, `a b a⁻¹ a⁻¹` is Nielsen reduced, but the quotients of its elements are not all good
pairs. -/
theorem isNielsenReducedPair_not_goodPair {u v : FreeGroup (Fin 2)}
    (hu : u = .of 0 * .of 1 * .of 0 * (.of 1)⁻¹) (hv : v = .of 0 * .of 1 * (.of 0)⁻¹ * (.of 0)⁻¹) :
    IsNielsenReducedPair u v ∧ ∀ (B : ℕ) (e : Fin 2 × Bool → Fin B), Function.Injective e →
      ¬ (GoodPair e u⁻¹ v ∧ GoodPair e v⁻¹ u) := by
  constructor
  · have key {x : FreeGroup (Fin 2)} (hx : x ∈ ({u, v} ∪ {u, v}⁻¹ : Set (FreeGroup (Fin 2)))) :
        x ∈ [u⁻¹, v⁻¹, u, v] := by
      simpa [inv_eq_iff_eq_inv, or_assoc] using hx
    have h1 : ∀ x ∈ [u⁻¹, v⁻¹, u, v], x ≠ 1 := by
      subst hu hv
      decide
    have h2 : ∀ x ∈ [u⁻¹, v⁻¹, u, v], ∀ y ∈ [u⁻¹, v⁻¹, u, v], x * y ≠ 1 →
        norm x ≤ norm (x * y) ∧ norm y ≤ norm (x * y) := by
      subst hu hv
      decide
    have h3 : ∀ x ∈ [u⁻¹, v⁻¹, u, v], ∀ y ∈ [u⁻¹, v⁻¹, u, v], ∀ z ∈ [u⁻¹, v⁻¹, u, v],
        x * y ≠ 1 → y * z ≠ 1 → norm x + norm z < norm (x * y * z) + norm y := by
      subst hu hv
      decide
    exact ⟨fun x hx => h1 x (key hx), fun x hx y hy => h2 x (key hx) y (key hy),
      fun x hx y hy z hz => h3 x (key hx) y (key hy) z (key hz)⟩
  · intro B e he h
    have h1 := h.1.left_code (by subst hu hv; decide)
    have h2 := h.2.left_code (by subst hu hv; decide)
    have h3 : firstHalf u⁻¹⁻¹ = [(0, true), (1, true)] := by subst hu; decide
    have h4 : firstHalf v⁻¹⁻¹ = [(0, true), (1, true)] := by subst hv; decide
    have h5 : firstHalf (u⁻¹ * v)⁻¹ = [(0, true), (0, true)] := by subst hu hv; decide
    have h6 : firstHalf (v⁻¹ * u)⁻¹ = [(1, true), (0, false)] := by subst hu hv; decide
    rw [h3, h5] at h1
    rw [h4, h6] at h2
    simp only [wordCode, List.length_cons, List.length_nil, zero_add, pow_one, pow_zero, mul_one,
      add_zero] at h1 h2
    have h7 : (e (1, true) : ℕ) < e (0, true) :=
      lt_of_le_of_ne (by omega) fun h => absurd (he (Fin.ext h)) (by decide)
    have h8 := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h7)
    rw [Nat.succ_mul] at h8
    omega

/-- The systems of images of the letters that the proof of Nielsen's theorem on automorphisms calls
reduced are the injective ones with a Nielsen reduced set of values. -/
theorem isReducedSystem_iff {Y : α × Bool → FreeGroup α} (hY : ∀ l, Y (flipLetter l) = (Y l)⁻¹) :
    IsReducedSystem Y ↔ IsNielsenReduced (Set.range Y) ∧ Function.Injective Y := by
  have hinv : Set.range Y ∪ (Set.range Y)⁻¹ = Set.range Y := by
    refine Set.union_eq_left.2 ?_
    rintro x ⟨l, hl⟩
    exact ⟨flipLetter l, by rw [hY, hl, inv_inv]⟩
  have hone {l m : α × Bool} : Y l * Y m = 1 ↔ Y (flipLetter l) = Y m := by
    rw [hY, inv_eq_iff_mul_eq_one]
  have hk (x y : FreeGroup α) := (toWord_mul_eq x y).2.2.1
  constructor
  · intro h
    have hinj : Function.Injective Y := by
      intro l m hlm
      by_contra! hne
      have h1 := (h.two_mul_overlap_le l (flipLetter m)
        (flipLetter_injective.ne hne.symm)).1
      have h2 := hk (Y l) (Y (flipLetter m))
      rw [hone.2 (by rw [hY, hY, hlm]), norm_one, hY m, norm_inv_eq, ← hlm] at h2
      rw [hY m, ← hlm] at h1
      exact h.ne_one l (norm_eq_zero.1 (by omega))
    refine ⟨⟨?_, ?_, ?_⟩, hinj⟩ <;> rw [hinv]
    · rintro _ ⟨l, rfl⟩
      exact h.ne_one l
    · rintro _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ hlm
      have h1 := h.two_mul_overlap_le l m fun h0 => hlm (hone.2 (congrArg Y h0.symm))
      have h2 := hk (Y l) (Y m)
      omega
    · rintro _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ _ ⟨r, rfl⟩ hlm hmr
      have h1 : m ≠ flipLetter l := fun h0 => hlm (hone.2 (congrArg Y h0.symm))
      have h2 : r ≠ flipLetter m := fun h0 => hmr (hone.2 (congrArg Y h0.symm))
      exact (overlap_add_lt_iff (h.two_mul_overlap_le l m h1).2 (h.two_mul_overlap_le m r h2).1).1
        (h.overlap_add_lt l m r h1 h2)
  · rintro ⟨⟨h1, h2, h3⟩, hinj⟩
    rw [hinv] at h1 h2 h3
    have hne {l m : α × Bool} (h : m ≠ flipLetter l) : Y l * Y m ≠ 1 := fun h0 =>
      h (hinj (hone.1 h0)).symm
    have h4 (l m : α × Bool) (h : m ≠ flipLetter l) :
        2 * overlap (Y l) (Y m) ≤ norm (Y l) ∧ 2 * overlap (Y l) (Y m) ≤ norm (Y m) := by
      have := h2 _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ (hne h)
      have := hk (Y l) (Y m)
      omega
    exact ⟨fun l => h1 _ ⟨l, rfl⟩, h4, fun l m r hlm hmr =>
      (overlap_add_lt_iff (h4 l m hlm).2 (h4 m r hmr).1).2
        (h3 _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ _ ⟨r, rfl⟩ (hne hlm) (hne hmr))⟩

end Published3.Links.NielsenPair
