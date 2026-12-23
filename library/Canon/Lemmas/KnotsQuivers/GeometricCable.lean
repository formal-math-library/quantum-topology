/-
The cable of a braid word and the parallels of the strands of its braid.
-/
import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.Braid.GeometricPlaneBraid
import Canon.Published3.Braid.GeometricCable

/-!
# The cable of a braid word is the cable of its braid

The word `KnotsQuivers.cableWord r w` replaces every letter of a braid word by the crossing of two
blocks of `r` strands.  Its braid is the one in which every strand of the braid of `w` is replaced
by `r` parallel copies.

## Main result

* `KnotsQuivers.homotopic_cableWord`
-/

open unitInterval Braid GeometricBraid Published3

namespace KnotsQuivers

variable {N : ℕ}

/-- The place to which a word of crossings at the places `ps` takes the strand from `x`. -/
def place : List ℕ → ℕ → ℕ
  | [], x => x
  | p :: ps, x => place ps (Equiv.swap p (p + 1) x)

/-- At every letter of the word, a strand of colour `-1` passes a strand of colour `1` from left to
right.  The colouring `c` tells the colours of the strands at the start. -/
def Passes : (ℕ → ℤ) → List ℕ → Prop
  | _, [] => True
  | c, p :: ps => c p = -1 ∧ c (p + 1) = 1 ∧ Passes (c ∘ Equiv.swap p (p + 1)) ps

theorem place_append (ps qs : List ℕ) (x : ℕ) : place (ps ++ qs) x = place qs (place ps x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem surjective_place (ps : List ℕ) : Function.Surjective (place ps) := by
  induction ps with
  | nil => exact fun x => ⟨x, rfl⟩
  | cons p ps ih => exact ih.comp (Equiv.swap p (p + 1)).surjective

theorem Passes.append {ps qs : List ℕ} {c c' : ℕ → ℤ} (h : Passes c ps)
    (hc : ∀ x, c' (place ps x) = c x) (h' : Passes c' qs) : Passes c (ps ++ qs) := by
  induction ps generalizing c with
  | nil => rwa [show c = c' from funext fun x => (hc x).symm]
  | cons p ps ih =>
    refine ⟨h.1, h.2.1, ih h.2.2 fun x => ?_⟩
    have := hc (Equiv.swap p (p + 1) x)
    rwa [place, Equiv.swap_apply_self] at this

/-- A strand passes `r` others. -/
theorem place_run (r q x : ℕ) : place ((List.range r).reverse.map (q + ·)) x =
    if x < q then x else if x < q + r then x + 1 else if x = q + r then q else x := by
  induction r generalizing x with
  | zero =>
    change x = _
    split_ifs <;> omega
  | succ r ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, place_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      place, ih, Equiv.swap_apply_def]
    split_ifs <;> omega

theorem passes_run (r q : ℕ) (c : ℕ → ℤ) (h : ∀ b < r, c (q + b) = -1) (h' : c (q + r) = 1) :
    Passes c ((List.range r).reverse.map (q + ·)) := by
  induction r generalizing c with
  | zero => trivial
  | succ r ih =>
    rw [List.range_succ, List.reverse_append, List.map_append]
    refine ⟨h r r.lt_succ_self, h', ih _ (fun b hb => ?_) ?_⟩
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by dsimp; omega) (by dsimp; omega)]
      exact h b (hb.trans r.lt_succ_self)
    · rw [Function.comp_apply, Equiv.swap_apply_left]
      exact h'

/-- The places of the crossings of the blocks of `r` strands that start at `q` and `q + r`. -/
def blockPlaces (r q m : ℕ) : List ℕ :=
  (List.range m).flatMap fun a => (List.range r).reverse.map (q + a + ·)

theorem blockPlaces_succ (r q m : ℕ) :
    blockPlaces r q (m + 1) = blockPlaces r q m ++ (List.range r).reverse.map (q + m + ·) := by
  simp [blockPlaces, List.range_succ]

theorem place_blockPlaces (r q m x : ℕ) : place (blockPlaces r q m) x =
    if x < q then x else if x < q + r then x + m else if x < q + r + m then x - r else x := by
  induction m with
  | zero =>
    change x = _
    split_ifs <;> omega
  | succ m ih =>
    rw [blockPlaces_succ, place_append, place_run, ih]
    split_ifs <;> omega

/-- The colours of the strands of two neighbouring blocks: `-1` for the left one, `1` for the right
one, and `0` for the other strands. -/
def blockColour (r q x : ℕ) : ℤ :=
  if x < q then 0 else if x < q + r then -1 else if x < q + r + r then 1 else 0

theorem passes_blockPlaces {r q m : ℕ} (hm : m ≤ r) :
    Passes (blockColour r q) (blockPlaces r q m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [blockPlaces_succ]
    refine (ih (by omega)).append (c' := fun x => if x < q then 0 else if x < q + m then 1 else
      if x < q + m + r then -1 else if x < q + r + r then 1 else 0) (fun x => ?_)
      (passes_run r (q + m) _ (fun b hb => ?_) ?_)
    · rw [place_blockPlaces, blockColour]
      split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

theorem perm_ofWord (w : List (Fin (N - 1) × Bool)) (j : Fin N) :
    ((ofWord w).perm j : ℕ) = place (w.map fun l => l.1.val) j := by
  induction w generalizing j with
  | nil => rfl
  | cons l w ih =>
    refine (ih _).trans (congrArg _ ?_)
    change ((Equiv.swap (⟨l.1, _⟩ : Fin N) ⟨l.1 + 1, _⟩ j : Fin N) : ℕ) = _
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl

/-- The strands of a positive word keep their order, except for those of colour `-1` that pass
strands of colour `1`; the former stay in front of the row of end points, the latter behind it. -/
theorem Passes.strand_ofWord {c : ℕ → ℤ} {w : List (Fin (N - 1) × Bool)}
    (hw : ∀ l ∈ w, l.2 = true) (h : Passes c (w.map fun l => l.1.val)) (t : I) :
    (∀ j k : Fin N, j < k → ¬(c j = -1 ∧ c k = 1) →
      ((ofWord w).strand j t).1 < ((ofWord w).strand k t).1) ∧
    (∀ j : Fin N, c j = -1 → ((ofWord w).strand j t).2 ≤ 0) ∧
    ∀ j : Fin N, c j = 1 → 0 ≤ ((ofWord w).strand j t).2 := by
  induction w generalizing c t with
  | nil =>
    refine ⟨fun j k hjk _ => ?_, fun j _ => le_rfl, fun j _ => le_rfl⟩
    exact Nat.cast_lt.2 hjk
  | cons l w ih =>
    obtain ⟨⟨i, hi⟩, b⟩ := l
    obtain rfl : b = true := hw _ List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at h1 h2 h3
    let e (j : Fin N) : Fin N := Equiv.swap (⟨i, by omega⟩ : Fin N) ⟨i + 1, by omega⟩ j
    have he (j : Fin N) : (e j : ℕ) = Equiv.swap i (i + 1) j := by
      simp only [e, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    have hce (j : Fin N) : (c ∘ Equiv.swap i (i + 1)) (e j) = c j := by
      rw [he, Function.comp_apply, Equiv.swap_apply_self]
    have hstrand (j : Fin N) : (ofWord ((⟨i, hi⟩, true) :: w)).strand j t =
        if h : (t : ℝ) ≤ 1 / 2 then
          ((j : ℝ) + 2 * t * generatorShift i j, -1 * (2 * t * (1 - 2 * t)) * generatorShift i j)
        else (ofWord w).strand (e j) ⟨2 * t - 1, two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 h).le, t.2.2⟩⟩ :=
      Path.trans_apply _ _ _
    have hne (j k : Fin N) (hc : ¬(c j = -1 ∧ c k = 1)) : ¬((j : ℕ) = i ∧ (k : ℕ) = i + 1) :=
      fun h => hc ⟨by rw [h.1, h1], by rw [h.2, h2]⟩
    simp only [hstrand]
    split_ifs with ht
    · have ht0 := t.2.1
      have hu : 0 ≤ 2 * (t : ℝ) * (1 - 2 * t) := mul_nonneg (by linarith) (by linarith)
      refine ⟨fun j k hjk hc => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have := hne j k hc
        have hjk' : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
        have hjk2 (h : (j : ℕ) + 2 ≤ k) : ((j : ℕ) : ℝ) + 2 ≤ (k : ℕ) := by exact_mod_cast h
        dsimp only [generatorShift]
        split_ifs <;> first | omega | linarith | linarith [hjk2 (by omega)]
      · dsimp only [generatorShift]
        split_ifs with hji hji' hji'
        · omega
        · linarith
        · rw [hji', h2] at hj
          norm_num at hj
        · linarith
      · dsimp only [generatorShift]
        split_ifs with hji hji' hji'
        · omega
        · rw [hji, h1] at hj
          norm_num at hj
        · linarith
        · linarith
    · have ih' := fun t => ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) h3 t
      refine ⟨fun j k hjk hc => (ih' _).1 _ _ ?_ (by rwa [hce, hce]),
        fun j hj => (ih' _).2.1 _ (by rwa [hce]), fun j hj => (ih' _).2.2 _ (by rwa [hce])⟩
      have := hne j k hc
      have hjk' : (j : ℕ) < k := hjk
      rw [Fin.lt_def, he, he, Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> omega

variable {n : ℕ}

theorem map_cableLetter (r : ℕ) (i : Fin (n - 1)) :
    (cableLetter r n i).map (fun l => l.1.val) = blockPlaces r (i * r) r := by
  simp [cableLetter, blockPlaces, List.map_flatMap, ← List.map_coe_finRange_eq_range,
    List.flatMap_map, Function.comp_def]

theorem snd_of_mem_cableLetter (r : ℕ) (i : Fin (n - 1)) : ∀ l ∈ cableLetter r n i, l.2 = true := by
  simp [cableLetter]

/-- The crossing of two blocks of strands is the cable of the crossing of two strands. -/
theorem homotopic_cableLetter (r : ℕ) (i : Fin (n - 1)) (h : HasDisjointBands (generator i true)) :
    (ofWord (cableLetter r n i)).planeBraid.Homotopic
      (cableBraid (generator i true) h r).planeBraid := by
  have hw := snd_of_mem_cableLetter r i
  have hc : Passes (blockColour r (i * r)) ((cableLetter r n i).map fun l => l.1.val) := by
    rw [map_cableLetter]
    exact passes_blockPlaces le_rfl
  have hr (j : Fin (n * r)) : 0 < r :=
    Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt j.isLt)
  have hdiv (j : Fin (n * r)) : r * (j / r : ℕ) + (j % r : ℕ) = j := Nat.div_add_mod _ _
  have hlt (j : Fin (n * r)) (k : ℕ) : (j : ℕ) < k * r ↔ (j / r : ℕ) < k :=
    (Nat.div_lt_iff_lt_mul (hr j)).symm
  have hcol (j : Fin (n * r)) : blockColour r (i * r) j =
      if (j / r : ℕ) = i then -1 else if (j / r : ℕ) = i + 1 then 1 else 0 := by
    rw [blockColour, ← Nat.succ_mul, ← Nat.succ_mul]
    simp only [hlt]
    split_ifs <;> omega
  have hstrand (j : Fin (n * r)) (t : I) : (cableBraid (generator i true) h r).strand j t =
      (r * (((j / r : ℕ) : ℝ) + t * generatorShift i (j / r : ℕ)) + ((j % r : ℕ) : ℝ),
        r * (-1 * ((t : ℝ) * (1 - t)) * generatorShift i (j / r : ℕ))) := rfl
  -- any two strands of which the left one need not pass the right one keep their order
  have hx (j k : Fin (n * r)) (hjk : j < k)
      (hjk' : ¬(blockColour r (i * r) j = -1 ∧ blockColour r (i * r) k = 1)) (t : I) :
      ((ofWord (cableLetter r n i)).strand j t).1 < ((ofWord (cableLetter r n i)).strand k t).1 ∧
        ((cableBraid (generator i true) h r).strand j t).1 <
          ((cableBraid (generator i true) h r).strand k t).1 := by
    refine ⟨(hc.strand_ofWord hw t).1 j k hjk hjk', ?_⟩
    rw [hstrand, hstrand]
    have hk0 : (0 : ℝ) ≤ ((k % r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hjr : ((j % r : ℕ) : ℝ) < r := Nat.cast_lt.2 (Nat.mod_lt _ (hr j))
    obtain hJK | hJK := (Nat.div_le_div_right (c := r) (Fin.le_def.1 hjk.le)).eq_or_lt
    · have : (j % r : ℕ) < (k % r : ℕ) := by
        have h1 := hdiv j
        have h2 := hdiv k
        rw [hJK] at h1
        have : (j : ℕ) < k := hjk
        omega
      rw [hJK]
      exact add_lt_add_right (Nat.cast_lt.2 this) _
    · have hne : ¬((j / r : ℕ) = i ∧ (k / r : ℕ) = i + 1) := fun h =>
        hjk' ⟨by rw [hcol, if_pos h.1], by rw [hcol, if_neg (by omega), if_pos h.2]⟩
      have hJK1 : ((j / r : ℕ) : ℝ) + 1 ≤ (k / r : ℕ) := by exact_mod_cast hJK
      have hJK2 (h : (j / r : ℕ) + 2 ≤ (k / r : ℕ)) : ((j / r : ℕ) : ℝ) + 2 ≤ (k / r : ℕ) := by
        exact_mod_cast h
      have ht0 := t.2.1
      have ht1 := t.2.2
      have hgap : ((j / r : ℕ) : ℝ) + t * generatorShift i (j / r : ℕ) + 1 ≤
          ((k / r : ℕ) : ℝ) + t * generatorShift i (k / r : ℕ) := by
        dsimp only [generatorShift]
        split_ifs <;> first | omega | linarith | linarith [hJK2 (by omega)]
      have := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) r)
      dsimp only
      linarith
  have hy (j k : Fin (n * r)) (hj : blockColour r (i * r) j = -1)
      (hk : blockColour r (i * r) k = 1) (t : I) :
      ((ofWord (cableLetter r n i)).strand j t).2 ≤ ((ofWord (cableLetter r n i)).strand k t).2 ∧
        ((cableBraid (generator i true) h r).strand j t).2 ≤
          ((cableBraid (generator i true) h r).strand k t).2 := by
    refine ⟨((hc.strand_ofWord hw t).2.1 j hj).trans ((hc.strand_ofWord hw t).2.2 k hk), ?_⟩
    have hu : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (sub_nonneg.2 t.2.2)
    have hJ : (j / r : ℕ) = i := by
      by_contra hne
      rw [hcol, if_neg hne] at hj
      split_ifs at hj
    have hK : (k / r : ℕ) = i + 1 := by
      by_contra hne
      rw [hcol, if_neg hne] at hk
      split_ifs at hk
      exact zero_ne_one hk
    rw [hstrand, hstrand, hJ, hK]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [generatorShift]
    norm_num
    linarith
  refine homotopic_planeBraid ?_ (fun x => blockColour r (i * r) x) fun j k hjk => ?_
  · ext x
    have hx := hdiv x
    have hperm : ((cableBraid (generator i true) h r).perm x : ℕ) =
        (x % r : ℕ) + r * Equiv.swap (i : ℕ) (i + 1) (x / r : ℕ) := by
      change (x % r : ℕ) + r * ((Equiv.swap (⟨i, _⟩ : Fin n) ⟨i + 1, _⟩ x.divNat : Fin n) : ℕ) = _
      simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.coe_divNat]
      split_ifs <;> rfl
    rw [perm_ofWord, map_cableLetter, place_blockPlaces, hperm, ← Nat.succ_mul, ← Nat.succ_mul]
    simp only [hlt, Equiv.swap_apply_def]
    by_cases h1 : (x / r : ℕ) = i
    · rw [h1] at hx ⊢
      rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), if_pos rfl, Nat.mul_succ]
      omega
    by_cases h2 : (x / r : ℕ) = i + 1
    · rw [h2, Nat.mul_succ] at hx
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
      omega
    · rw [if_neg h1, if_neg h2]
      split_ifs <;> omega
  · by_cases h1 : blockColour r (i * r) j = -1 ∧ blockColour r (i * r) k = 1
    · exact .inr (.inr (.inl ⟨by rw [h1.1, h1.2]; norm_num, hy j k h1.1 h1.2⟩))
    by_cases h2 : blockColour r (i * r) k = -1 ∧ blockColour r (i * r) j = 1
    · exact .inr (.inr (.inr ⟨by rw [h2.1, h2.2]; norm_num, hy k j h2.1 h2.2⟩))
    obtain hlt | hlt := hjk.lt_or_gt
    · exact .inl (hx j k hlt h1)
    · exact .inr (.inl (hx k j hlt h2))

private theorem one_le_abs_sub {j k : Fin n} (h : j ≠ k) :
    (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (k : ℕ)| := by
  have : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (k : ℕ)| := Int.one_le_abs (sub_ne_zero.2 fun e =>
    h (Fin.ext (by exact_mod_cast e)))
  exact_mod_cast this

/-- The strands of an elementary braid leave room for bands. -/
theorem hasDisjointBands_generator (i : Fin (n - 1)) (b : Bool) :
    HasDisjointBands (generator i b) := by
  intro t j k hjk h
  by_cases ht : (if b then (-1 : ℝ) else 1) * (t * (1 - t)) = 0
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by
      have hb : (if b then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
      obtain h0 | h0 := mul_eq_zero.1 ((mul_eq_zero.1 ht).resolve_left hb)
      · exact .inl (Subtype.ext h0)
      · exact .inr (Subtype.ext (sub_eq_zero.1 h0).symm)
    · rw [((generator i b).strand j).source, ((generator i b).strand k).source]
      exact one_le_abs_sub hjk
    · rw [((generator i b).strand j).target, ((generator i b).strand k).target]
      exact one_le_abs_sub ((generator i b).perm.injective.ne hjk)
  · have hs : generatorShift i j = generatorShift i k := mul_left_cancel₀ ht h
    change 1 ≤ |((j : ℕ) : ℝ) + t * generatorShift i j - (((k : ℕ) : ℝ) + t * generatorShift i k)|
    rw [hs, add_sub_add_right_eq_sub]
    exact one_le_abs_sub hjk

/-- The strands of the braid of a word leave room for bands. -/
theorem hasDisjointBands_ofWord (w : List (Fin (n - 1) × Bool)) : HasDisjointBands (ofWord w) := by
  induction w with
  | nil => exact fun t j k hjk _ => one_le_abs_sub hjk
  | cons l w ih =>
    intro t j k hjk h
    have e (j : Fin n) : (ofWord (l :: w)).strand j t = _ := Path.trans_apply _ _ _
    rw [e, e] at h ⊢
    split_ifs at h ⊢
    · exact hasDisjointBands_generator l.1 l.2 _ _ _ hjk h
    · exact ih _ _ _ ((generator l.1 l.2).perm.injective.ne hjk) h

/-- The strand `x` of a cable ends at the same place of the block of another strand. -/
theorem perm_cableBraid {β : GeometricBraid n} (h : HasDisjointBands β) (r : ℕ) (x : Fin (n * r)) :
    ((cableBraid β h r).perm x).divNat = β.perm x.divNat ∧
      ((cableBraid β h r).perm x).modNat = x.modNat :=
  Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (β.perm x.divNat, x.modNat))

theorem strand_cableBraid {β : GeometricBraid n} (h : HasDisjointBands β) (r : ℕ) (x : Fin (n * r))
    (t : I) : (cableBraid β h r).strand x t =
      ((r : ℝ) * (β.strand x.divNat t).1 + x.modNat, (r : ℝ) * (β.strand x.divNat t).2) :=
  rfl

/-- Cables of braids in a row. -/
theorem planeBraid_cableBraid_trans {β γ : GeometricBraid n} (hβ : HasDisjointBands β)
    (hγ : HasDisjointBands γ) (h : HasDisjointBands (β.trans γ)) (r : ℕ) :
    (cableBraid (β.trans γ) h r).planeBraid =
      (cableBraid β hβ r).planeBraid.stack (cableBraid γ hγ r).planeBraid := by
  rw [← planeBraid_trans]
  refine PlaneBraid.ext (congrArg strandGraph (funext fun x => funext fun t =>
    planeStrand_eq_iff.2 ?_))
  have hx := perm_cableBraid hβ r x
  change ((r : ℝ) * ((β.strand x.divNat).trans (γ.strand (β.perm x.divNat)) t).1 + x.modNat,
    (r : ℝ) * ((β.strand x.divNat).trans (γ.strand (β.perm x.divNat)) t).2) =
      ((cableBraid β hβ r).strand x).trans ((cableBraid γ hγ r).strand _) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · rfl
  · rw [strand_cableBraid, hx.1, hx.2]

/-- The cable of the inverse of an elementary braid. -/
theorem planeBraid_cableBraid_reverse (i : Fin (n - 1)) (r : ℕ) :
    (cableBraid (generator i false) (hasDisjointBands_generator i false) r).planeBraid =
      (cableBraid (generator i true) (hasDisjointBands_generator i true) r).planeBraid.reverse := by
  refine planeBraid_eq_reverse fun x t => ?_
  obtain ⟨h1, h2⟩ := perm_cableBraid (hasDisjointBands_generator i true) r x
  rw [strand_cableBraid, strand_cableBraid, h1, h2, strand_generator_symm]

/-- The class of the braid of a word is the product of the classes of its letters. -/
theorem mk_ofWord (w : List (Fin (n - 1) × Bool)) : PlaneBraidGroup.mk (ofWord w).planeBraid =
    (w.map fun l => PlaneBraidGroup.mk (generator l.1 l.2).planeBraid).prod := by
  induction w with
  | nil => exact congrArg PlaneBraidGroup.mk (planeBraid_refl n)
  | cons l w ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact congrArg PlaneBraidGroup.mk (planeBraid_trans _ _)

/-- The class of the braid of the inverse word. -/
theorem mk_ofWord_reverse (w : List (Fin (n - 1) × Bool)) (hw : ∀ l ∈ w, l.2 = true) :
    PlaneBraidGroup.mk (ofWord (w.reverse.map fun l => (l.1, false))).planeBraid =
      (PlaneBraidGroup.mk (ofWord w).planeBraid)⁻¹ := by
  rw [mk_ofWord, mk_ofWord, List.prod_inv_reverse, List.map_map, List.map_map, List.map_reverse]
  refine congrArg (fun L : List (PlaneBraidGroup n) => L.reverse.prod)
    (List.map_congr_left fun l hl => ?_)
  simp only [Function.comp_apply, hw l hl]
  exact congrArg PlaneBraidGroup.mk (planeBraid_eq_reverse (strand_generator_symm l.1))

/-- **The cable of a braid word.**  The word in which every strand is replaced by `r` parallel
strands represents the `r`-cable of the braid of the word: the braid in which every strand of the
braid is replaced by `r` parallel copies. -/
theorem homotopic_cableWord (r : ℕ) (w : List (Fin (n - 1) × Bool)) :
    (ofWord (cableWord r w)).planeBraid.Homotopic
      (cableBraid (ofWord w) (hasDisjointBands_ofWord w) r).planeBraid := by
  rw [← PlaneBraidGroup.mk_eq_mk_iff]
  induction w with
  | nil =>
    refine congrArg PlaneBraidGroup.mk (PlaneBraid.ext (congrArg strandGraph
      (funext fun x => funext fun t => planeStrand_eq_iff.2 ?_)))
    rw [strand_cableBraid]
    refine Prod.ext ?_ (mul_zero _).symm
    change ((x : ℕ) : ℝ) = r * ((x / r : ℕ) : ℝ) + ((x % r : ℕ) : ℝ)
    exact_mod_cast (Nat.div_add_mod _ _).symm
  | cons l w ih =>
    have e : cableWord r (l :: w) = cableWord r [l] ++ cableWord r w := by simp [cableWord]
    have hl : PlaneBraidGroup.mk
        (cableBraid (ofWord (l :: w)) (hasDisjointBands_ofWord (l :: w)) r).planeBraid =
        PlaneBraidGroup.mk
          (cableBraid (generator l.1 l.2) (hasDisjointBands_generator l.1 l.2) r).planeBraid *
        PlaneBraidGroup.mk (cableBraid (ofWord w) (hasDisjointBands_ofWord w) r).planeBraid :=
      congrArg PlaneBraidGroup.mk (planeBraid_cableBraid_trans _ _ _ r)
    rw [e, mk_ofWord, List.map_append, List.prod_append, ← mk_ofWord, ← mk_ofWord, ih, hl]
    refine congrArg (· * _) ?_
    have hi := PlaneBraidGroup.mk_eq_mk_iff.2
      (homotopic_cableLetter r l.1 (hasDisjointBands_generator l.1 true))
    obtain ⟨i, _ | _⟩ := l
    · have e : cableWord r [(i, false)] =
          (cableLetter r n i).reverse.map fun l => (l.1, false) := by simp [cableWord]
      rw [planeBraid_cableBraid_reverse, e, mk_ofWord_reverse _ (snd_of_mem_cableLetter r i), hi]
      rfl
    · simpa [cableWord] using hi

end KnotsQuivers
