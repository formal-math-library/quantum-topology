/-
The values on the two sides of a crossing at the first letter.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Functional

/-!
# The values on the two sides of a crossing

The two signs of the first letter give equal values on a sublink that misses one of its bundles.
Otherwise their difference is `z` times the smoothing for two single strands, and for a marked
bundle it is given by the local identities of the setting: the smoothing and the functional of the
crossing at an error element, with the weight of the smoothed configuration.

## Main results

* `LMOV.Configuration.Config.valueAt_flip_of_notMem`, `LMOV.Configuration.Config.valueAt_flip_one`.
* `LMOV.Configuration.Config.valueAt_flip_mixed`, `LMOV.Configuration.Config.valueAt_flip_self`.
* `LMOV.Configuration.Config.valueAt_flip_arcRight`,
  `LMOV.Configuration.Config.valueAt_flip_arcLeft`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB Braid

variable {C : Config} {i : ℕ} {v : List (ℕ × Bool)} {R : Type*} [CommRing R] {P : Setting R}
  {N : ℕ}

/-- Equal sizes at the exchanged positions are kept by the exchange. -/
theorem comp_swapPos_eq {α : Type*} {f : ℕ → α} {i : ℕ} (h : f i = f (i + 1)) :
    f ∘ swapPos i = f := by
  funext p
  rw [Function.comp_apply, swapPos_apply]
  split_ifs with h₁ h₂
  · rw [h₁, h]
  · rw [h₂, h]
  · rfl

/-- Decorations of other configurations on the same bundles. -/
theorem decoProd_eq_of {C' : Config} {S S' F F' : Finset ℕ} (hk : C'.k = C.k)
    (hsz : C'.sizes P.n S' = C.sizes P.n S)
    (hF : ∀ p < C.k, (p ∈ F' ∧ C'.lab p ∈ S') ↔ (p ∈ F ∧ C.lab p ∈ S)) :
    C'.decoProd P N S' F' = C.decoProd P N S F := by
  rw [decoProd, decoProd, hk]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [if_congr (hF p (List.mem_range.1 hp)) rfl rfl, hsz]

/-- A configuration on the rest of the word with the same bundles has the values of the
functional. -/
theorem valueAt_smoothed {C' : Config} {S S' F F' G : Finset ℕ} {m : ℕ}
    (h : offset (C.sizes P.n S) i + m ≤ N) (X : Hk P.s m) (hk : C'.k = C.k) (hv : C'.word = v)
    (hsz : C'.sizes P.n S' = C.sizes P.n S) (heq : C.sizes P.n S i = C.sizes P.n S (i + 1))
    (hX : C.decoProd P N S F = C.decoProd P N S G * slot _ _ N (offset (C.sizes P.n S) i) X)
    (hF : ∀ p < C.k, (p ∈ F' ∧ C'.lab p ∈ S') ↔ (p ∈ F ∧ C.lab p ∈ S)) :
    C'.valueAt P N S' F' = C'.weightProd P S' * P.circle ^ C.strands P.n S *
      C.crossFamily P N S G i v h X := by
  have hs : C'.strands P.n S' = C.strands P.n S := by rw [strands, strands, hk, hsz]
  rw [valueAt, crossFamily_apply, comp_swapPos_eq heq, decoProd_eq_of hk hsz hF, hX, hs, hv, hsz]

/-- **Both signs agree** on a sublink that misses a bundle of the crossing. -/
theorem valueAt_flip_of_notMem {S F : Finset ℕ} (h : ¬(C.lab i ∈ S ∧ C.lab (i + 1) ∈ S))
    (σ τ : Bool) :
    (C.withWord ((i, σ) :: v)).valueAt P N S F = (C.withWord ((i, τ) :: v)).valueAt P N S F := by
  have hz : C.sizes P.n S i = 0 ∨ C.sizes P.n S (i + 1) = 0 := by
    by_cases hi : C.lab i ∈ S
    · exact Or.inr (if_neg fun hc => h ⟨hi, hc.2⟩)
    · exact Or.inl (if_neg fun hc => hi hc.2)
  show C.weightProd P S * P.circle ^ C.strands P.n S * Induced.family P.param N
      (C.decoProd P N S F *
        (crossHom P.s N (wordBraid N ((i, σ) :: v) (C.sizes P.n S)) : Hk P.s N)) =
    C.weightProd P S * P.circle ^ C.strands P.n S * Induced.family P.param N
      (C.decoProd P N S F *
        (crossHom P.s N (wordBraid N ((i, τ) :: v) (C.sizes P.n S)) : Hk P.s N))
  simp only [wordBraid, letterBraid_eq_one N (sz := C.sizes P.n S) (l := (i, σ)) hz,
    letterBraid_eq_one N (sz := C.sizes P.n S) (l := (i, τ)) hz]

/-- The weight and the number of marked classes count the marked positions. -/
theorem weightProd_mul_pow (S : Finset ℕ) :
    C.weightProd P S * P.weight ^ (C.markedClasses.filter fun c => c ∈ S).card =
      P.weight ^
        ((Finset.range C.k).filter fun p => C.marked (C.lab p) = true ∧ C.lab p ∈ S).card := by
  rw [weightProd, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    Finset.card_eq_sum_card_fiberwise (f := C.lab)
      (t := C.markedClasses.filter fun c => c ∈ S) (fun p hp => ?_), ← Finset.prod_pow_eq_pow_sum]
  · refine Finset.prod_congr rfl fun c hc => ?_
    obtain ⟨hc₁, hc₂⟩ := Finset.mem_filter.1 hc
    obtain ⟨hc₃, hc₄⟩ := Finset.mem_filter.1 hc₁
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 hc₃
    have hpos : 0 < (C.positions c).card :=
      Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpc⟩⟩
    have e : ((Finset.range C.k).filter fun p => C.marked (C.lab p) = true ∧ C.lab p ∈ S).filter
        (fun p => C.lab p = c) = C.positions c := by
      ext q
      simp only [positions, Finset.mem_filter, and_assoc]
      exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.symm ▸ hc₄, h.2.symm ▸ hc₂, h.2⟩⟩
    rw [e, ← pow_succ, Nat.sub_add_cancel hpos]
  · obtain ⟨hp₁, hp₂, hp₃⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hp₁, hp₂⟩, hp₃⟩)

/-- The weights of two configurations with the same marked positions. -/
theorem weightProd_eq_pow_mul {C' : Config} {S S' : Finset ℕ} (hw : P.weight * P.weight = 1)
    (hk : C'.k = C.k) (hp : ∀ p < C.k, (C'.marked (C'.lab p) = true ∧ C'.lab p ∈ S') ↔
      (C.marked (C.lab p) = true ∧ C.lab p ∈ S)) :
    C'.weightProd P S' = P.weight ^ ((C.markedClasses.filter fun c => c ∈ S).card +
      (C'.markedClasses.filter fun c => c ∈ S').card) * C.weightProd P S := by
  have e := weightProd_mul_pow (C := C') (P := P) S'
  rw [hk, Finset.filter_congr fun p hp' => hp p (Finset.mem_range.1 hp'),
    ← weightProd_mul_pow (C := C) (P := P) S] at e
  calc C'.weightProd P S' = C'.weightProd P S' * (P.weight * P.weight) ^
        (C'.markedClasses.filter fun c => c ∈ S').card := by rw [hw, one_pow, mul_one]
    _ = _ := by rw [mul_pow, ← mul_assoc, e, pow_add]; ring

/-- The error part of the difference at a crossing with weight `w`. -/
def crossError (C : Config) (P : Setting R) (N : ℕ) (S G : Finset ℕ) (i : ℕ)
    (v : List (ℕ × Bool)) {m : ℕ} (h : offset (C.sizes P.n S) i + m ≤ N) (w : R) (y : Hk P.s m) :
    R :=
  w * P.circle ^ C.strands P.n S * C.crossFamily P N S G i v h y

/-- The difference of the two signs through the functional. -/
theorem valueAt_flip_sub {S F G : Finset ℕ} {m : ℕ} (h : offset (C.sizes P.n S) i + m ≤ N)
    (X : Hk P.s m)
    (hX : C.decoProd P N S F = C.decoProd P N S G * slot _ _ N (offset (C.sizes P.n S) i) X)
    (hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = m) :
    (C.withWord ((i, true) :: v)).valueAt P N S F - (C.withWord ((i, false) :: v)).valueAt P N S F =
      C.crossError P N S G i v h (C.weightProd P S)
        (X * (Flip.crossPair P.s m (C.sizes P.n S i) (C.sizes P.n S (i + 1)) true -
          Flip.crossPair P.s m (C.sizes P.n S i) (C.sizes P.n S (i + 1)) false)) := by
  rw [valueAt_withWord_cons true h X hX hm, valueAt_withWord_cons false h X hX hm, crossError,
    mul_sub X, map_sub]
  ring

/-- The decoration of both bundles of a crossing. -/
theorem decoProd_insert_two {S G : Finset ℕ} (h₁ : C.lab i ∈ S) (h₂ : C.lab (i + 1) ∈ S)
    (m₁ : C.marked (C.lab i) = true) (m₂ : C.marked (C.lab (i + 1)) = true)
    (h : offset (C.sizes P.n S) i + (P.n + P.n) ≤ N) (hi : i + 1 < C.k) (hi' : i ∉ G)
    (hi'' : i + 1 ∉ G) (hG' : ∀ p ∈ G, C.marked (C.lab p) = true) :
    C.decoProd P N S (insert (i + 1) (insert i G)) = C.decoProd P N S G *
      slot _ _ N (offset (C.sizes P.n S) i) (onBundles P.s P.deco P.deco) := by
  rw [decoProd_insert hi h₂ m₂ (by simp [hi'']) (fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      exacts [m₁, hG' q hq]),
    decoProd_insert (show i < C.k by omega) h₁ m₁ hi' hG', onBundles, Flip.slot_mul _ _ h,
    Flip.slot_slot _ _ h (by omega), Flip.slot_slot _ _ h le_rfl, add_zero, offset_succ,
    C.sizes_marked (show i < C.k by omega) h₁ m₁, mul_assoc]

/-- The decoration of the left bundle of a crossing. -/
theorem decoProd_insert_left {S G : Finset ℕ} (h₁ : C.lab i ∈ S)
    (m₁ : C.marked (C.lab i) = true) (h : offset (C.sizes P.n S) i + (P.n + P.n) ≤ N)
    (hi : i + 1 < C.k) (hi' : i ∉ G) (hG' : ∀ p ∈ G, C.marked (C.lab p) = true) :
    C.decoProd P N S (insert i G) = C.decoProd P N S G *
      slot _ _ N (offset (C.sizes P.n S) i) (onBundles P.s P.deco 1) := by
  rw [decoProd_insert (show i < C.k by omega) h₁ m₁ hi' hG', onBundles,
    ← Flip.slotHom_apply _ _ (show P.n + P.n ≤ P.n + P.n from le_rfl), map_one, mul_one,
    Flip.slot_slot _ _ h (by omega), add_zero]

variable (hC : C.IsValid) (hw : C.word = (i, true) :: v) (hN : C.strands P.n C.classes ≤ N)
include hC hw hN

/-- The strands of the two bundles of the crossing are among all. -/
theorem offset_crossing_le (S : Finset ℕ) {m : ℕ}
    (hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = m) :
    offset (C.sizes P.n S) i + m ≤ N := by
  have := offset_add_le (C.sizes P.n S)
    (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  rw [offset_succ] at this
  have : offset (C.sizes P.n S) C.k ≤ N := C.strands_le_strands_classes.trans hN
  omega

/-- **Two single strands**: the difference is `z` times the smoothing. -/
theorem valueAt_flip_one {C' : Config} {S S' F F' : Finset ℕ}
    (h₁ : C.lab i ∈ S) (h₂ : C.lab (i + 1) ∈ S) (m₁ : C.marked (C.lab i) = false)
    (m₂ : C.marked (C.lab (i + 1)) = false) (hk : C'.k = C.k) (hv : C'.word = v)
    (hsz : C'.sizes P.n S' = C.sizes P.n S) (hW : C'.weightProd P S' = C.weightProd P S)
    (hF : ∀ p < C.k, (p ∈ F' ∧ C'.lab p ∈ S') ↔ (p ∈ F ∧ C.lab p ∈ S)) :
    (C.withWord ((i, true) :: v)).valueAt P N S F - (C.withWord ((i, false) :: v)).valueAt P N S F =
      skeinZ P.s * C'.valueAt P N S' F' := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := sizes_of_ordinary (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := sizes_of_ordinary (n := P.n) hi h₂ m₂
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = 1 + 1 := by rw [e₁, e₂]
  have h := offset_crossing_le hC hw hN S hm
  have hX : C.decoProd P N S F =
      C.decoProd P N S F * slot _ _ N (offset (C.sizes P.n S) i) (1 : Hk P.s (1 + 1)) := by
    rw [← Flip.slotHom_apply _ _ h, map_one, mul_one]
  rw [valueAt_flip_sub h 1 hX hm, e₁, e₂, Flip.crossPair_one_sub, one_mul, crossError, map_smul,
    valueAt_smoothed h 1 hk hv hsz (by rw [e₁, e₂]) hX hF, hW, smul_eq_mul]
  ring

variable {ys ym : Hk P.s (P.n + P.n)} {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n}
  (hL : P.HasLocal ys ym ya ya' yf yf') {S G : Finset ℕ}
  (hG : ∀ p ∈ G, C.marked (C.lab p) = true)
  (hGa : ∀ p ∈ G, C.lab p ≠ C.lab i) (hGb : ∀ p ∈ G, C.lab p ≠ C.lab (i + 1))
  (h₁ : C.lab i ∈ S) (h₂ : C.lab (i + 1) ∈ S)
include hL hG h₁ h₂

section TwoBundles

variable (m₁ : C.marked (C.lab i) = true) (m₂ : C.marked (C.lab (i + 1)) = true)
  (h : offset (C.sizes P.n S) i + (P.n + P.n) ≤ N)
include hGa hGb m₁ m₂

omit hL in
/-- The invariance of the functional between two bundles of one class. -/
theorem isBundleTrace_crossFamily (hab : C.lab i = C.lab (i + 1)) :
    IsBundleTrace (C.crossFamily P N S G i v h) := fun a b g => by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := C.sizes_marked (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := C.sizes_marked (n := P.n) hi h₂ m₂
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = P.n + P.n := by rw [e₁, e₂]
  have h0 : ∀ g' x, C.crossFamily P N S G i v h (g' * slot _ _ (P.n + P.n) 0 x) =
      C.crossFamily P N S G i v h (slot _ _ (P.n + P.n) 0 x * g') := fun g' x => by
    simpa using crossFamily_mul_slot hC hw hN hm h (t := i + 1) (u := i) (Or.inr ⟨rfl, rfl⟩) h₂
      m₂ hG hGb (d := i) (Or.inl ⟨hab.symm, rfl⟩) g' x
  have hn : ∀ g' x, C.crossFamily P N S G i v h (g' * slot _ _ (P.n + P.n) P.n x) =
      C.crossFamily P N S G i v h (slot _ _ (P.n + P.n) P.n x * g') := fun g' x => by
    simpa [e₁, e₂] using crossFamily_mul_slot hC hw hN hm h (t := i) (u := i + 1)
      (Or.inl ⟨rfl, rfl⟩) h₁ m₁ hG hGa (d := i + 1) (Or.inl ⟨hab, rfl⟩) g' x
  rw [onBundles, ← mul_assoc g, hn, ← mul_assoc, h0, ← mul_assoc]

omit hL in
/-- The invariance of the functional between two bundles of different classes. -/
theorem isSwapTrace_crossFamily (hab : C.lab i ≠ C.lab (i + 1)) :
    IsSwapTrace (C.crossFamily P N S G i v h) := fun a b g => by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := C.sizes_marked (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := C.sizes_marked (n := P.n) hi h₂ m₂
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = P.n + P.n := by rw [e₁, e₂]
  have h0 : ∀ g' x, C.crossFamily P N S G i v h (g' * slot _ _ (P.n + P.n) 0 x) =
      C.crossFamily P N S G i v h (slot _ _ (P.n + P.n) P.n x * g') := fun g' x => by
    simpa [e₁] using crossFamily_mul_slot hC hw hN hm h (t := i + 1) (u := i)
      (Or.inr ⟨rfl, rfl⟩) h₂ m₂ hG hGb (d := i + 1) (Or.inr ⟨hab.symm, rfl⟩) g' x
  have hn : ∀ g' x, C.crossFamily P N S G i v h (g' * slot _ _ (P.n + P.n) P.n x) =
      C.crossFamily P N S G i v h (slot _ _ (P.n + P.n) 0 x * g') := fun g' x => by
    simpa [e₂] using crossFamily_mul_slot hC hw hN hm h (t := i) (u := i + 1)
      (Or.inl ⟨rfl, rfl⟩) h₁ m₁ hG hGa (d := i) (Or.inr ⟨hab, rfl⟩) g' x
  rw [onBundles, onBundles, ← mul_assoc g, hn, ← mul_assoc, h0, ← mul_assoc,
    (commute_slot _ _ (le_of_eq (Nat.zero_add P.n)) a b).eq]

/-- **A crossing of two marked classes.** -/
theorem valueAt_flip_mixed {C' : Config} {S' F' : Finset ℕ} (hab : C.lab i ≠ C.lab (i + 1))
    (hk : C'.k = C.k) (hv : C'.word = v) (hsz : C'.sizes P.n S' = C.sizes P.n S)
    (hW : C.weightProd P S = P.weight * C'.weightProd P S')
    (hF : ∀ p < C.k, (p ∈ F' ∧ C'.lab p ∈ S') ↔ (p ∈ insert i G ∧ C.lab p ∈ S)) :
    (C.withWord ((i, true) :: v)).valueAt P N S (insert (i + 1) (insert i G)) -
        (C.withWord ((i, false) :: v)).valueAt P N S (insert (i + 1) (insert i G)) =
      (P.n : R) * skeinE P.s P.n ^ 2 * C'.valueAt P N S' F' +
        skeinE P.s P.n ^ 4 * C.crossError P N S G i v h (C'.weightProd P S') ym := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := C.sizes_marked (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := C.sizes_marked (n := P.n) hi h₂ m₂
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = P.n + P.n := by rw [e₁, e₂]
  have hi' : i ∉ G := fun hc => hGa i hc rfl
  have hi'' : i + 1 ∉ G := fun hc => hGb (i + 1) hc rfl
  rw [valueAt_flip_sub h _ (decoProd_insert_two h₁ h₂ m₁ m₂ h hi hi' hi'' hG) hm, e₁, e₂,
    crossError, crossError, valueAt_smoothed h _ hk hv hsz (by rw [e₁, e₂])
      (decoProd_insert_left h₁ m₁ h hi hi' hG) hF, hW]
  have key := hL.mixedCrossing _ (isSwapTrace_crossFamily hC hw hN hG hGa hGb h₁ h₂ m₁ m₂ h hab)
  simp only [Flip.crossPair]
  linear_combination (C'.weightProd P S' * P.circle ^ C.strands P.n S) * key

/-- **A crossing of a marked class with itself.** -/
theorem valueAt_flip_self {C' : Config} {S' F' : Finset ℕ} (hab : C.lab i = C.lab (i + 1))
    (hk : C'.k = C.k) (hv : C'.word = v) (hsz : C'.sizes P.n S' = C.sizes P.n S)
    (hW : C.weightProd P S = P.weight * C'.weightProd P S')
    (hF : ∀ p < C.k,
      (p ∈ F' ∧ C'.lab p ∈ S') ↔ (p ∈ insert (i + 1) (insert i G) ∧ C.lab p ∈ S)) :
    (C.withWord ((i, true) :: v)).valueAt P N S (insert i G) -
        (C.withWord ((i, false) :: v)).valueAt P N S (insert i G) =
      C'.valueAt P N S' F' +
        skeinE P.s P.n ^ 2 * C.crossError P N S G i v h (C'.weightProd P S') ys := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := C.sizes_marked (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := C.sizes_marked (n := P.n) hi h₂ m₂
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = P.n + P.n := by rw [e₁, e₂]
  have hi' : i ∉ G := fun hc => hGa i hc rfl
  have hi'' : i + 1 ∉ G := fun hc => hGb (i + 1) hc rfl
  rw [valueAt_flip_sub h _ (decoProd_insert_left h₁ m₁ h hi hi' hG) hm, e₁, e₂,
    crossError, crossError, valueAt_smoothed h _ hk hv hsz (by rw [e₁, e₂])
      (decoProd_insert_two h₁ h₂ m₁ m₂ h hi hi' hi'' hG) hF, hW]
  have key := hL.selfCrossing _
    (isBundleTrace_crossFamily hC hw hN hG hGa hGb h₁ h₂ m₁ m₂ h hab)
  simp only [Flip.crossPair]
  linear_combination (C'.weightProd P S' * P.circle ^ C.strands P.n S) * key

end TwoBundles

variable (h : offset (C.sizes P.n S) i + (P.n + 1) ≤ N)

/-- **A bundle with a strand on its right.** -/
theorem valueAt_flip_arcRight (m₁ : C.marked (C.lab i) = true)
    (m₂ : C.marked (C.lab (i + 1)) = false) (hGa : ∀ p ∈ G, C.lab p ≠ C.lab i) :
    (C.withWord ((i, true) :: v)).valueAt P N S (insert i G) -
        (C.withWord ((i, false) :: v)).valueAt P N S (insert i G) =
      skeinE P.s P.n ^ 2 * C.crossError P N S G i v h (C.weightProd P S) ya := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := C.sizes_marked (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := sizes_of_ordinary (n := P.n) hi h₂ m₂
  have hab : C.lab i ≠ C.lab (i + 1) := fun e => by simp [e, m₂] at m₁
  have hX : C.decoProd P N S (insert i G) = C.decoProd P N S G *
      slot _ _ N (offset (C.sizes P.n S) i) (slot _ _ (P.n + 1) 0 P.deco) := by
    rw [decoProd_insert (show i < C.k by omega) h₁ m₁ (fun hc => hGa i hc rfl) hG,
      Flip.slot_slot _ _ h (by omega), add_zero]
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = P.n + 1 := by rw [e₁, e₂]
  have key := hL.arcRight (C.crossFamily P N S G i v h) fun a g => by
    simpa [e₂] using (crossFamily_mul_slot hC hw hN hm h (t := i) (u := i + 1)
      (Or.inl ⟨rfl, rfl⟩) h₁ m₁ hG hGa (d := i) (Or.inr ⟨hab, rfl⟩) g a).symm
  rw [valueAt_flip_sub h _ hX hm, e₁, e₂, crossError, crossError]
  simp only [Flip.crossPair]
  linear_combination (C.weightProd P S * P.circle ^ C.strands P.n S) * key

/-- **A bundle with a strand on its left.** -/
theorem valueAt_flip_arcLeft (m₁ : C.marked (C.lab i) = false)
    (m₂ : C.marked (C.lab (i + 1)) = true) (hGb : ∀ p ∈ G, C.lab p ≠ C.lab (i + 1)) :
    (C.withWord ((i, true) :: v)).valueAt P N S (insert (i + 1) G) -
        (C.withWord ((i, false) :: v)).valueAt P N S (insert (i + 1) G) =
      skeinE P.s P.n ^ 2 * C.crossError P N S G i v h (C.weightProd P S) ya' := by
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn) : i + 1 < C.k ∧ IsWordOn C.k v).1
  have e₁ := sizes_of_ordinary (n := P.n) (show i < C.k by omega) h₁ m₁
  have e₂ := C.sizes_marked (n := P.n) hi h₂ m₂
  have hab : C.lab (i + 1) ≠ C.lab i := fun e => by simp [e, m₁] at m₂
  have hX : C.decoProd P N S (insert (i + 1) G) = C.decoProd P N S G *
      slot _ _ N (offset (C.sizes P.n S) i) (slot _ _ (P.n + 1) 1 P.deco) := by
    rw [decoProd_insert hi h₂ m₂ (fun hc => hGb (i + 1) hc rfl) hG,
      Flip.slot_slot _ _ h (by omega), offset_succ, e₁]
  have hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = P.n + 1 := by rw [e₁, e₂]; omega
  have key := hL.arcLeft (C.crossFamily P N S G i v h) fun a g => by
    simpa [e₁] using (crossFamily_mul_slot hC hw hN hm h (t := i + 1) (u := i)
      (Or.inr ⟨rfl, rfl⟩) h₂ m₂ hG hGb (d := i + 1) (Or.inr ⟨hab, rfl⟩) g a).symm
  rw [valueAt_flip_sub h _ hX hm, e₁, e₂, crossError, crossError]
  simp only [Flip.crossPair]
  linear_combination (C.weightProd P S * P.circle ^ C.strands P.n S) * key

end LMOV.Configuration.Config
