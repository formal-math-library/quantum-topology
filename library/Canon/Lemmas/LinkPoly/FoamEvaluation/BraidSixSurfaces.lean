/-
The surfaces and level data of coloured six-valent foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelData
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylSigns

/-!
# Surfaces at a six-valent frame

Colourings that agree outside a frame with linked choices make the same circles of each colour and
differ at pairs of colours by the letters of the frame.  With the surfaces of the chain this gives
the exponents of the pairs: those of the table for two roles and zero otherwise.

* `GlFoam.ChainStep.biSum_comm`: the two orders of a pair.
* `GlFoam.Vinyl.bottomLevel_window`, `GlFoam.Vinyl.pairLetters_window`: letters in a window.
* `GlFoam.BraidSix.roleSum`, `GlFoam.BraidSix.prod_pairFactor_roleSum`: functions of pairs of
  roles and the product over the pairs.
* `GlFoam.BraidDrawing.IsSixFrame.half_mono_eq_zero`,
  `GlFoam.BraidDrawing.IsSixFrame.half_bi_eq`: the exponents.
-/

namespace GlFoam

/-- Changes of renamed values. -/
theorem changesFrom_map {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) : ∀ (x : α) (l : List α),
      changesFrom (g x) (l.map g) = changesFrom x l
  | _, [] => rfl
  | x, y :: l => by simp [changesFrom, changesFrom_map hg y l, hg.ne_iff]

/-- Cyclic changes of renamed values. -/
theorem cyclicChanges_map {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (l : List α) : cyclicChanges (l.map g) = cyclicChanges l := by
  rw [cyclicChanges, cyclicChanges, List.getLast?_map]
  cases l.getLast? with
  | none => rfl
  | some x => exact changesFrom_map hg x l

namespace ChainStep

open LocalStep

variable {ι : Type*} [DecidableEq ι] {N : ℕ}

/-- A pair has the same surfaces in either order. -/
theorem biSum_comm : ∀ (P : List (ChainStep ι)) (A : List (Fin N))
    (T : ι → Fin 8 → Finset (Fin N)) (i j : Fin N), biSum P A T i j = biSum P A T j i
  | [], _, _, _, _ => by simp [biSum]
  | _ :: _, [], _, _, _ => rfl
  | s :: P, a :: A, T, i, j => by
    have e : (fun t : LocalStep ι => pigmentTurn T j t - pigmentTurn T i t) =
        Neg.neg ∘ fun t => pigmentTurn T i t - pigmentTurn T j t :=
      funext fun t => (neg_sub _ _).symm
    simp only [biSum, biSum_comm P A _ i j, e, ← List.map_map,
      cyclicChanges_map neg_injective, Iff.comm (a := j = a)]

end ChainStep

namespace Vinyl

variable {k k' a : ℕ} {C C' : Type*} [DecidableEq C] [DecidableEq C'] {win : Fin k' → Fin k}
  (hwin : ∀ q, (win q : ℕ) = a + q)

include hwin

omit [DecidableEq C] in
/-- Positivity at a letter of a window. -/
theorem isPositiveAt_window (i j : C) {x : ℕ} (hx : x + 1 < k') (y : Fin k → C) :
    IsPositiveAt i j (a + x) y ↔ IsPositiveAt i j x (y ∘ win) := by
  have h₀ := hwin ⟨x, by omega⟩
  have h₁ := hwin ⟨x + 1, hx⟩
  constructor
  · rintro ⟨h, e, e'⟩
    exact ⟨hx, (congrArg y (Fin.ext h₀)).trans e, (congrArg y (Fin.ext h₁)).trans e'⟩
  · rintro ⟨_, e, e'⟩
    have hlt : a + x + 1 < k := by
      have := (win ⟨x + 1, hx⟩).isLt
      simp only at h₁
      omega
    exact ⟨hlt, (congrArg y (Fin.ext h₀.symm)).trans e,
      (congrArg y (Fin.ext h₁.symm)).trans e'⟩

omit [DecidableEq C] in
/-- Letters in a window act there and nowhere else. -/
theorem bottomLevel_window : ∀ (L : List ℕ), (∀ x ∈ L, x + 1 < k') → ∀ (y : Fin k → C)
    (bs : List Bool), bottomLevel (L.map (a + ·)) y bs ∘ win = bottomLevel L (y ∘ win) bs ∧
      ∀ q, (∀ t, win t ≠ q) → bottomLevel (L.map (a + ·)) y bs q = y q
  | [], _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | x :: L, hL, y, bs => by
    obtain ⟨ih, ih'⟩ := bottomLevel_window L (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      (crossLevel (a + x) (bs.headD false) y) bs.tail
    have hx := hL x List.mem_cons_self
    simp only [List.map_cons, bottomLevel]
    refine ⟨by rw [ih, crossLevel_comp_window hwin hx], fun q hq => (ih' q hq).trans ?_⟩
    exact crossLevel_apply_of_ne
      (fun e => hq ⟨x, by omega⟩ (Fin.ext ((hwin _).trans e.symm)))
      (fun e => hq ⟨x + 1, hx⟩ (Fin.ext ((hwin _).trans e.symm))) _ _

/-- Pairs of colours at letters in a window. -/
theorem pairLetters_window (i j : C) : ∀ (L : List ℕ), (∀ x ∈ L, x + 1 < k') →
    ∀ (y : Fin k → C) (bs : List Bool),
      pairLetters i j (L.map (a + ·)) y bs = pairLetters i j L (y ∘ win) bs
  | [], _, _, _ => rfl
  | x :: L, hL, y, bs => by
    have hx := hL x List.mem_cons_self
    simp only [List.map_cons, pairLetters, isPositiveAt_window hwin _ _ hx,
      pairLetters_window i j L (fun z hz => hL z (List.mem_cons_of_mem _ hz)),
      crossLevel_comp_window hwin hx]

omit hwin

/-- Pairs of colours at two words in a row. -/
theorem pairLetters_append (i j : C) : ∀ (A B : List ℕ) (y : Fin k → C) (bs bs' : List Bool),
    bs.length = A.length → pairLetters i j (A ++ B) y (bs ++ bs') =
      pairLetters i j A y bs + pairLetters i j B (bottomLevel A y bs) bs'
  | [], B, y, bs, bs', h => by
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 h
    simp [pairLetters, bottomLevel]
  | x :: A, B, y, bs, bs', h => by
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    simp only [List.cons_append, pairLetters, List.headD_cons, List.tail_cons, bottomLevel,
      pairLetters_append i j A B _ bs bs' (Nat.succ.inj h), Nat.add_assoc]

/-- Pairs of renamed colours. -/
theorem pairLetters_comp {f : C → C'} (hf : Function.Injective f) (i j : C) :
    ∀ (L : List ℕ) (y : Fin k → C) (bs : List Bool),
      pairLetters (f i) (f j) L (f ∘ y) bs = pairLetters i j L y bs
  | [], _, _ => rfl
  | x :: L, y, bs => by
    simp only [pairLetters, comp_crossLevel, pairLetters_comp hf i j L, IsPositiveAt,
      Function.comp_apply, hf.eq_iff]
    rfl

omit [DecidableEq C] in
/-- A colour that is not there makes no pairs. -/
theorem pairLetters_eq_zero {f : C → C'} {i j : C'}
    (h : i ∉ Set.range f ∨ j ∉ Set.range f) :
    ∀ (L : List ℕ) (y : Fin k → C) (bs : List Bool), pairLetters i j L (f ∘ y) bs = 0
  | [], _, _ => rfl
  | x :: L, y, bs => by
    rw [pairLetters, comp_crossLevel, pairLetters_eq_zero h L, if_neg, add_zero]
    rintro (⟨_, e, e'⟩ | ⟨_, e, e'⟩) <;> rcases h with h | h <;>
      exact h (by first | exact ⟨_, e⟩ | exact ⟨_, e'⟩)

end Vinyl

namespace BraidSix

open Vinyl

variable {N : ℕ} {f : Fin 3 → Fin N}

/-- A function of two roles as one of two colours, zero away from the roles. -/
def roleSum (f : Fin 3 → Fin N) (φ : Fin 3 → Fin 3 → ℤ) (i j : Fin N) : ℤ :=
  ∑ a, ∑ b, if f a = i ∧ f b = j then φ a b else 0

/-- At two roles it is the function. -/
theorem roleSum_apply (hf : Function.Injective f) (φ : Fin 3 → Fin 3 → ℤ) (a b : Fin 3) :
    roleSum f φ (f a) (f b) = φ a b := by
  simp [roleSum, hf.eq_iff, ite_and]

/-- Away from the roles it is zero. -/
theorem roleSum_eq_zero {i j : Fin N} (h : i ∉ Set.range f ∨ j ∉ Set.range f)
    (φ : Fin 3 → Fin 3 → ℤ) : roleSum f φ i j = 0 :=
  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun e =>
    h.elim (fun h => h ⟨a, e.1⟩) fun h => h ⟨b, e.2⟩

/-- The factor of a pair in the other order. -/
theorem pairFactor_swap {δ δ' d : ℤ} (h : Even (δ + δ' + d)) {i j : Fin N} :
    pairFactor δ d i j = pairFactor δ' d j i := by
  have hne : ((-1 : FractionRing (MvPolynomial (Fin N) ℤ))) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [pairFactor, pairFactor, ← neg_sub (MvPolynomial.X i) (MvPolynomial.X j), map_neg,
    neg_eq_neg_one_mul (algebraMap _ _ (MvPolynomial.X i - MvPolynomial.X j)), mul_zpow,
    div_mul_eq_div_div, ← zpow_sub₀ hne]
  congr 1
  obtain ⟨n, hn⟩ := h
  rw [show δ = δ' - d + 2 * (n - δ') by omega, zpow_add₀ hne,
    Even.neg_one_zpow (n := 2 * (n - δ')) ⟨n - δ', by ring⟩, mul_one]

/-- The product over the pairs of colours is that over the three pairs of roles. -/
theorem prod_pairFactor_roleSum (hf : Function.Injective f) {δ d : Fin 3 → Fin 3 → ℤ}
    (hd : ∀ a b, d a b = d b a) (h : ∀ a b, a ≠ b → Even (δ a b + δ b a + d a b)) :
    ∏ p ∈ pigmentPairs N, pairFactor (roleSum f δ p.1 p.2) (roleSum f d p.1 p.2) p.1 p.2 =
      pairFactor (δ 0 1) (d 0 1) (f 0) (f 1) * pairFactor (δ 0 2) (d 0 2) (f 0) (f 2) *
        pairFactor (δ 1 2) (d 1 2) (f 1) (f 2) := by
  classical
  let σ : Fin 3 × Fin 3 → Fin N × Fin N := fun q =>
    (min (f q.1) (f q.2), max (f q.1) (f q.2))
  let T : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 2)}
  have hT : ∀ a b : Fin 3, a < b → (a, b) ∈ T := by decide
  have hT' : ∀ q ∈ T, q.1 < q.2 := by decide
  have hinj : Set.InjOn σ (T : Set (Fin 3 × Fin 3)) := by
    intro q hq q' hq' e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    have l := hT' q hq
    have l' := hT' q' hq'
    simp only [σ] at h₁ h₂
    rcases le_total (f q.1) (f q.2) with u | u <;>
      rcases le_total (f q'.1) (f q'.2) with u' | u' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, u, u'] at h₁ h₂ <;>
      have h₁' := hf h₁ <;> have h₂' := hf h₂ <;> refine Prod.ext ?_ ?_ <;> omega
  have hval : ∀ q ∈ T, pairFactor (roleSum f δ (σ q).1 (σ q).2)
      (roleSum f d (σ q).1 (σ q).2) (σ q).1 (σ q).2 =
        pairFactor (δ q.1 q.2) (d q.1 q.2) (f q.1) (f q.2) := by
    intro q hq
    rcases le_total (f q.1) (f q.2) with u | u <;>
      simp only [σ, min_eq_left, min_eq_right, max_eq_left, max_eq_right, u, roleSum_apply hf]
    rw [hd q.2 q.1]
    exact (pairFactor_swap (h _ _ (hT' q hq).ne)).symm
  rw [← Finset.prod_subset (s₁ := T.image σ) (fun p hp => ?_) fun p hp hn => ?_,
    Finset.prod_image hinj, Finset.prod_congr rfl hval]
  · simp [T, mul_assoc]
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, min_lt_max.2 (hf.ne (hT' q hq).ne)⟩
  · have hlt := (Finset.mem_filter.1 hp).2
    by_cases hr : p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := hr
      refine absurd (Finset.mem_image.2 ?_) hn
      rw [← ha, ← hb] at hlt
      rcases lt_or_gt_of_ne (fun e : a = b => hlt.ne (congrArg f e)) with h' | h'
      · exact ⟨(a, b), hT a b h',
          Prod.ext ((min_eq_left hlt.le).trans ha) ((max_eq_right hlt.le).trans hb)⟩
      · exact ⟨(b, a), hT b a h',
          Prod.ext ((min_eq_right hlt.le).trans ha) ((max_eq_left hlt.le).trans hb)⟩
    · rw [roleSum_eq_zero (not_and_or.1 hr), roleSum_eq_zero (not_and_or.1 hr), pairFactor_zero]

/-- The labelled letters are in the window. -/
theorem labelled_lt : ∀ top, ∀ x ∈ (labelled top).map Prod.fst, x + 1 < 3 := by
  decide

/-- An end has three letters. -/
theorem length_labelled : ∀ top, (labelled top).length = 3 := by
  decide

/-- The level below the frame from the letters of an end. -/
theorem bottomLevel_labelled : ∀ top (e : Fin 3 → Bool),
    bottomLevel ((labelled top).map Prod.fst) (id : Fin 3 → Fin 3) (List.ofFn e) =
      levelAt top e 4 := by
  decide +kernel

end BraidSix

namespace BraidDrawing

open Vinyl ChainStep

namespace IsSixFrame

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ} {back : Bool} (h : IsSixFrame w c a p back r r')

include h

/-- **Colourings that agree outside with linked choices have the same permutation.** -/
theorem strandPerm_eq {α : LevelColouring w N r} {β : LevelColouring w N r'}
    (hm : IsMatched p α β)
    (hl : BraidSix.IsLinked back (sixChoice c back α) (sixChoice c (!back) β)) :
    strandPerm (k := m) (wideWord w r') (choicesOf (wide w r') β.1) =
      strandPerm (wideWord w r) (choicesOf (wide w r) α.1) := by
  obtain ⟨-, eA, eB⟩ := (h.matched_iff α β).1 hm
  refine Equiv.ext fun q => congrFun (?_ : bottomLevel _ id _ = bottomLevel _ id _) q
  rw [h.wideWord_eq, h.choicesOf_eq α, h.symm.wideWord_eq, h.symm.choicesOf_eq β,
    h.before_after.1, h.before_after.2, ← eA, ← eB,
    bottomLevel_append _ _ _ _ _ (by simp),
    bottomLevel_append _ _ _ _ _ (by simp [BraidSix.length_labelled]),
    bottomLevel_append _ _ _ _ _ (by simp),
    bottomLevel_append _ _ _ _ _ (by simp [BraidSix.length_labelled])]
  refine congrArg (fun y => bottomLevel _ y _) ?_
  generalize bottomLevel ((before w r p).map fun d => (w.get d).1.1) id _ = z
  have key : ∀ top e, bottomLevel (((BraidSix.labelled top).map fun x => a + x.1)) z
      (List.ofFn e) ∘ h.strand = (z ∘ h.strand) ∘ BraidSix.levelAt top e 4 ∧
      ∀ q, (∀ t, h.strand t ≠ q) →
        bottomLevel (((BraidSix.labelled top).map fun x => a + x.1)) z (List.ofFn e) q = z q := by
    intro top e
    obtain ⟨e₁, e₂⟩ := bottomLevel_window (win := h.strand) (fun _ => rfl) _
      (BraidSix.labelled_lt top) z (List.ofFn e)
    rw [List.map_map] at e₁ e₂
    refine ⟨e₁.trans ?_, e₂⟩
    rw [← BraidSix.bottomLevel_labelled, ← comp_bottomLevel]
    rfl
  funext q
  by_cases hq : ∃ t, h.strand t = q
  · obtain ⟨t, rfl⟩ := hq
    exact ((congrFun (key _ _).1 t).trans
      (congrArg (z ∘ h.strand) (congrFun hl t).symm)).trans (congrFun (key _ _).1 t).symm
  · simp only [not_exists] at hq
    rw [(key _ _).2 q hq, (key _ _).2 q hq]

/-- The pairs of colours at the letters of a colouring. -/
theorem pairLetters_split (α : LevelColouring w N r) (i j : Fin N) :
    pairLetters i j (wideWord w r) (α.1 0) (choicesOf (wide w r) α.1) =
      pairLetters i j ((before w r p).map fun d => (w.get d).1.1) (α.1 0)
          ((before w r p).map fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) +
        pairLetters i j ((BraidSix.labelled back).map Prod.fst) (h.roles α)
          (List.ofFn (sixChoice c back α)) +
        pairLetters i j ((after w r p).map fun d => (w.get d).1.1)
          (α.1 ⟨p + 4, Nat.lt_succ_of_le h.le_length⟩)
          ((after w r p).map fun d => decide (α.1 d.succ ≠ α.1 d.castSucc)) := by
  have hlen : (List.ofFn (sixChoice c back α)).length =
      ((BraidSix.labelled back).map fun x => a + x.1).length := by
    cases back <;> rfl
  rw [h.wideWord_eq, h.choicesOf_eq, pairLetters_append _ _ _ _ _ _ _ (by simp),
    pairLetters_append _ _ _ _ _ _ _ hlen, h.bottomLevel_before, Nat.add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · have := pairLetters_window (win := h.strand) (fun _ => rfl) i j _
      (BraidSix.labelled_lt back) (α.1 (c 0).castSucc) (List.ofFn (sixChoice c back α))
    rw [List.map_map] at this
    exact this
  · refine congrArg (fun y => pairLetters i j _ y _) ?_
    obtain ⟨e₁, e₂⟩ := bottomLevel_window (win := h.strand) (fun _ => rfl) _
      (BraidSix.labelled_lt back) (α.1 (c 0).castSucc) (List.ofFn (sixChoice c back α))
    rw [List.map_map] at e₁ e₂
    obtain ⟨l₁, l₂⟩ :=
      h.level_window α 4 le_rfl ⟨p + 4, Nat.lt_succ_of_le h.le_length⟩ rfl
    funext q
    by_cases hq : ∃ t, h.strand t = q
    · obtain ⟨t, rfl⟩ := hq
      refine (congrFun e₁ t).trans (Eq.trans ?_ (congrFun l₁ t).symm)
      rw [← BraidSix.bottomLevel_labelled, ← comp_bottomLevel]
      rfl
    · simp only [not_exists] at hq
      exact (e₂ q hq).trans (l₂ q hq).symm

variable {α : LevelColouring w N r} {β : LevelColouring w N r'} (hm : IsMatched p α β)
  (hl : BraidSix.IsLinked back (sixChoice c back α) (sixChoice c (!back) β))

include hm

/-- The pairs of colours change by those at the frame. -/
theorem pairLetters_change (i j : Fin N) :
    (pairLetters i j (wideWord w r') (β.1 0) (choicesOf (wide w r') β.1) : ℤ) -
        pairLetters i j (wideWord w r) (α.1 0) (choicesOf (wide w r) α.1) =
      (pairLetters i j ((BraidSix.labelled (!back)).map Prod.fst) (h.roles α)
          (List.ofFn (sixChoice c (!back) β)) : ℤ) -
        pairLetters i j ((BraidSix.labelled back).map Prod.fst) (h.roles α)
          (List.ofFn (sixChoice c back α)) := by
  obtain ⟨e₀, eA, eB⟩ := (h.matched_iff α β).1 hm
  rw [h.pairLetters_split α, h.symm.pairLetters_split β, IsMatched.roles_eq h hm,
    h.before_after.1, h.before_after.2, ← eA, ← eB, ← e₀, ← hm _ (Or.inr le_rfl)]
  push_cast
  ring

include hl

/-- Each colour makes the same circles. -/
theorem strandCircles_eq (i : Fin N) :
    strandCircles i (wideWord w r') (β.1 0) (choicesOf (wide w r') β.1) =
      strandCircles i (wideWord w r) (α.1 0) (choicesOf (wide w r) α.1) := by
  rw [strandCircles, strandCircles, h.strandPerm_eq hm hl, ((h.matched_iff α β).1 hm).1]

variable (hf : Function.Injective (h.roles α))
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}
  {y : Colouring N W.toFoam}

include hf

/-- **One colour**: nothing changes. -/
theorem half_mono_eq_zero (i : Fin N)
    (hsum : 2 * eulerChar W.vertex (y.monochrome i) = monoSum (BraidSix.program back)
      ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
      (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i) :
    (eulerChar W.vertex (y.monochrome i) + (levelData β).mono i - (levelData α).mono i) / 2 =
      0 := by
  have h0 : monoSum (BraidSix.program back)
      ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
      (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i = 0 := by
    by_cases hi : i ∈ Set.range (h.roles α)
    · obtain ⟨q, rfl⟩ := hi
      rw [monoSum_image hf]
      exact BraidSix.monoSum_eq_zero back _ _ hl q
    · exact monoSum_of_notMem_range hf _ _ _ hi
  simp only [levelData, h.strandCircles_eq hm hl]
  omega

/-- **Two colours**: the exponent of the roles. -/
theorem half_bi_eq {i j : Fin N} (hij : i ≠ j)
    (hsum : 2 * eulerChar W.vertex (y.bichrome i j) = biSum (BraidSix.program back)
      ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
      (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i j) :
    (eulerChar W.vertex (y.bichrome i j) + (levelData β).bi i j - (levelData α).bi i j) / 2 =
      BraidSix.roleSum (h.roles α)
        (BraidSix.exponent back (sixChoice c back α) (sixChoice c (!back) β)) i j := by
  have hp := h.pairLetters_change hm i j
  simp only [levelData, h.strandCircles_eq hm hl]
  by_cases hr : i ∈ Set.range (h.roles α) ∧ j ∈ Set.range (h.roles α)
  · obtain ⟨⟨u, rfl⟩, v, rfl⟩ := hr
    rw [biSum_image hf] at hsum
    rw [BraidSix.roleSum_apply hf]
    have hb := BraidSix.biSum_eq back _ _ hl u v fun e => hij (congrArg _ e)
    have e : ∀ (L : List ℕ) bs, pairLetters (h.roles α u) (h.roles α v) L (h.roles α) bs =
        pairLetters u v L id bs := fun L bs => pairLetters_comp hf u v L id bs
    rw [e, e] at hp
    omega
  · have hr' := not_and_or.1 hr
    have e : ∀ (L : List ℕ) bs, pairLetters i j L (h.roles α) bs = 0 := fun L bs =>
      pairLetters_eq_zero (f := h.roles α) hr' L id bs
    rw [e, e] at hp
    have h0 : biSum (BraidSix.program back)
        ((BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map (h.roles α))
        (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) i j =
          0 := by
      rcases hr' with hi | hj
      · rw [biSum_comm, biSum_of_notMem_range hf _ _ _ _ hi]
        by_cases hj : j ∈ Set.range (h.roles α)
        · obtain ⟨q, rfl⟩ := hj
          rw [monoSum_image hf]
          exact BraidSix.monoSum_eq_zero back _ _ hl q
        · exact monoSum_of_notMem_range hf _ _ _ hj
      · rw [biSum_of_notMem_range hf _ _ _ _ hj]
        by_cases hi : i ∈ Set.range (h.roles α)
        · obtain ⟨q, rfl⟩ := hi
          rw [monoSum_image hf]
          exact BraidSix.monoSum_eq_zero back _ _ hl q
        · exact monoSum_of_notMem_range hf _ _ _ hi
    rw [BraidSix.roleSum_eq_zero hr']
    omega

end IsSixFrame

end BraidDrawing

end GlFoam
