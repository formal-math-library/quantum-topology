/-
The windows of a piece in the states of a doubled diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RefinedStates

/-!
# Windows of pieces

Two states of a doubled diagram that differ in the block of one layer, or in the further layers,
have items that differ in one window: the block with the junctions on its two sides, or the stages
of the further layers with the junctions around them.  The places of the window in the cut state
and in the cable are those of the layer and of its block.

## Main results

* `FoamCat.exists_refinedPairs_window`: items that differ at one layer.
* `FoamCat.IsPushedState.exists_window_lower`, `FoamCat.IsPushedState.exists_window_upper`:
  **states that differ in one block**.
* `FoamCat.IsPushedState.exists_window_cut`: states that differ in the further layers.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

section Pairs

variable {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {μ μ' : ℕ × ℕ → ℕ}
  {P P' : ℕ → List (ℕ × List PlanarPiece)} {q q' : ℕ → ℤ} {Bk Bk' : ℕ → List TowerStage}

/-- Pairs that see the same stages are the same. -/
theorem refinedPairs_congr {j d : ℕ}
    (h : ∀ l, j ≤ l → l < j + d →
      stateStage ls base P q (l + 1) = stateStage ls base P' q' (l + 1) ∧ Bk l = Bk' l ∧
        ∀ t, μ (l, t) = μ' (l, t)) :
    refinedPairs ls base μ P q Bk j d = refinedPairs ls base μ' P' q' Bk' j d := by
  refine List.flatMap_congr fun l hl => ?_
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
  obtain ⟨e₁, e₂, e₃⟩ := h l h₁ h₂
  cases ls[l]? with
  | none => simp only [Option.elim_none]
  | some L =>
    simp only [Option.elim_some, e₁, e₂]
    rw [layerStage_moved (μ := μ) (μ' := μ') L (j := l) (j' := l) e₃]

/-- The items up to a level, less the last junction, from the lower stages alone. -/
theorem exists_refinedPairs_last {j : ℕ} : ∀ {d : ℕ}, j + d ≤ ls.length →
    (∀ l, j ≤ l → l < j + d → stateStage ls base P q l = stateStage ls base P' q' l ∧
      Bk l = Bk' l ∧ ∀ t, μ (l, t) = μ' (l, t)) →
    (∀ l, j ≤ l → l < j + d → IsSide (P l) ∧ ∀ hl : l < ls.length,
      IsStageBlock (sideTops (P l)).sum (sideBottoms (P (l + 1))).sum [layerStage μ ls[l] l]
        (Bk l)) →
    ∃ A, .inl (stateStage ls base P q j) :: refinedPairs ls base μ P q Bk j d =
        A ++ [.inl (stateStage ls base P q (j + d))] ∧
      .inl (stateStage ls base P' q' j) :: refinedPairs ls base μ' P' q' Bk' j d =
        A ++ [.inl (stateStage ls base P' q' (j + d))] ∧
      (itemsCoarse A).length = 2 * d ∧
      (∀ o : ℕ → ℕ, (∀ l, j ≤ l → l < j + d → 2 * o l + ((Bk l).length + 1) = 2 * o (l + 1)) →
        2 * o j + (itemsFine A).length = 2 * o (j + d)) ∧
      IsRefinable (sideBottoms (P j)).sum A (sideBottoms (P (j + d))).sum
  | 0, _, _, _ => ⟨[], by simp [refinedPairs], by simp [refinedPairs], rfl,
      fun _ _ => by simp [itemsFine], rfl⟩
  | d + 1, hd, h, hfit => by
    obtain ⟨A, e, e', hc, hf, hA⟩ := exists_refinedPairs_last (j := j) (d := d) (by omega)
      (fun l a b => h l a (by omega)) fun l a b => hfit l a (by omega)
    obtain ⟨hs, hb, hμ⟩ := h (j + d) (by omega) (by omega)
    obtain ⟨hside, hblock⟩ := hfit (j + d) (by omega) (by omega)
    have hl : j + d < ls.length := by omega
    refine ⟨A ++ [.inl (stateStage ls base P q (j + d)),
      .inr ([layerStage μ ls[j + d] (j + d)], Bk (j + d))], ?_, ?_, ?_, fun o ho => ?_, ?_⟩
    · rw [refinedPairs_succ hl, ← List.cons_append, e]
      simp [Nat.add_assoc]
    · rw [refinedPairs_succ hl, ← List.cons_append, e', hs, hb,
        layerStage_moved (μ := μ) (μ' := μ') ls[j + d] (j := j + d) (j' := j + d) hμ]
      simp [Nat.add_assoc]
    · rw [itemsCoarse_append, List.length_append, hc]
      simp [itemsCoarse, Nat.mul_add]
    · have := hf o fun l a b => ho l a (by omega)
      have := ho (j + d) (by omega) (by omega)
      rw [itemsFine_append, List.length_append]
      simp [itemsFine, ← Nat.add_assoc] at *
      omega
    · rw [isRefinable_append]
      refine ⟨_, hA, ?_⟩
      have e₀ : towerAfter (sideBottoms (P (j + d))).sum
          [stateStage ls base P q (j + d)] = (sideTops (P (j + d))).sum := by
        simp only [towerAfter, stateStage]
        exact (fits_sideWord hside).2
      show IsStageBlock _ (towerAfter _ _) _ _ ∧ towerAfter _ _ = _
      rw [e₀, (hblock hl).coarse]
      exact ⟨hblock hl, rfl⟩

/-- **Items that differ at one layer**, their junctions at the levels around it. -/
theorem exists_refinedPairs_window {j i e : ℕ} (hji : j ≤ i) (he : i + 1 + e ≤ ls.length)
    (hstage : ∀ l, j ≤ l → l ≤ i + 1 + e → l ≠ i → l ≠ i + 1 →
      stateStage ls base P q l = stateStage ls base P' q' l)
    (hlayer : ∀ l, j ≤ l → l < i + 1 + e → l ≠ i → Bk l = Bk' l ∧ ∀ t, μ (l, t) = μ' (l, t))
    (hside : ∀ l, j ≤ l → l ≤ i + 1 + e → IsSide (P l))
    (hblock : ∀ l, j ≤ l → l < i + 1 + e → ∀ hl : l < ls.length,
      IsStageBlock (sideTops (P l)).sum (sideBottoms (P (l + 1))).sum [layerStage μ ls[l] l]
        (Bk l)) :
    ∃ A B, .inl (stateStage ls base P q j) :: refinedPairs ls base μ P q Bk j (i + 1 + e - j) =
        A ++ .inl (stateStage ls base P q i) ::
          .inr ([layerStage μ (ls[i]'(by omega)) i], Bk i) ::
            .inl (stateStage ls base P q (i + 1)) :: B ∧
      .inl (stateStage ls base P' q' j) :: refinedPairs ls base μ' P' q' Bk' j (i + 1 + e - j) =
        A ++ .inl (stateStage ls base P' q' i) ::
          .inr ([layerStage μ' (ls[i]'(by omega)) i], Bk' i) ::
            .inl (stateStage ls base P' q' (i + 1)) :: B ∧
      2 * j + (itemsCoarse A).length = 2 * i ∧
      (∀ o : ℕ → ℕ, (∀ l, j ≤ l → l < i → 2 * o l + ((Bk l).length + 1) = 2 * o (l + 1)) →
        2 * o j + (itemsFine A).length = 2 * o i) ∧
      IsRefinable (sideBottoms (P j)).sum A (sideBottoms (P i)).sum ∧
      IsRefinable (sideTops (P (i + 1))).sum B (sideTops (P (i + 1 + e))).sum := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by omega⟩
  obtain ⟨A, e₁, e₁', hc, hf, hA⟩ := exists_refinedPairs_last (μ := μ) (μ' := μ') (P := P)
    (P' := P') (q := q) (q' := q') (Bk := Bk) (Bk' := Bk') (j := j) (d := d) (by omega)
    (fun l a b => ⟨hstage l a (by omega) (by omega) (by omega), hlayer l a (by omega) (by omega)⟩)
    fun l a b => ⟨hside l a (by omega), hblock l a (by omega)⟩
  have hB := isRefinable_refinedPairs (ls := ls) (base := base) (μ := μ) (P := P) (q := q)
    (Bk := Bk) (j := j + d + 1) (d := e) (by omega)
    fun l a b hl => ⟨hblock l (by omega) (by omega) hl, hside (l + 1) (by omega) (by omega)⟩
  have split : ∀ (ν : ℕ × ℕ → ℕ) (R : ℕ → List (ℕ × List PlanarPiece)) (s : ℕ → ℤ)
      (Ck : ℕ → List TowerStage),
      refinedPairs ls base ν R s Ck j (j + d + 1 + e - j) =
        refinedPairs ls base ν R s Ck j d ++ [.inr ([layerStage ν (ls[j + d]'(by omega)) (j + d)],
          Ck (j + d)), .inl (stateStage ls base R s (j + d + 1))] ++
          refinedPairs ls base ν R s Ck (j + d + 1) e := fun ν R s Ck => by
    rw [show j + d + 1 + e - j = d + 1 + e by omega, refinedPairs_add, refinedPairs_succ (by omega),
      ← Nat.add_assoc]
  have hrest : refinedPairs ls base μ' P' q' Bk' (j + d + 1) e =
      refinedPairs ls base μ P q Bk (j + d + 1) e :=
    (refinedPairs_congr fun l a b => ⟨hstage (l + 1) (by omega) (by omega) (by omega) (by omega),
      hlayer l (by omega) (by omega) (by omega)⟩).symm
  refine ⟨A, refinedPairs ls base μ P q Bk (j + d + 1) e, ?_, ?_, by omega,
    fun o ho => hf o fun l a b => ho l a b, hA, hB⟩
  · rw [split, ← List.cons_append, ← List.cons_append, e₁]
    simp
  · rw [split, ← List.cons_append, ← List.cons_append, e₁', hrest]
    simp

end Pairs

variable {D : TangleStrand r → List (TangleStrand r)} {u v : List Bool}
  {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
  {base base' : Option (Fin r) → ℕ} {a : ℕ} {μ' μ'' : ℕ × ℕ → ℕ} {qf qf' : ℕ → ℤ}
  {f f' : ℕ × ℕ → ℕ → ℕ} {ν ν' : ℕ × ℕ → ℕ} {q q' s s' : ℕ → ℤ} {Ml Mu Ml' Mu' : List (List ℕ)}

/-- Inner pairs see their layers and inner shifts. -/
theorem innerPairs_congr {ls : List (TangleLayer r)} {o d : ℕ} (ho : o + d ≤ ls.length)
    (hμ : ∀ k < d, ∀ t, μ' (o + k, t) = μ'' (o + k, t))
    (hq : ∀ k, 0 < k → k < d → qf (o + k) = qf' (o + k)) :
    innerPairs u ls base' μ' a qf o d = innerPairs u ls base' μ'' a qf' o d := by
  rcases d with _ | d
  · simp only [innerPairs, stagePairs, List.range'_zero, List.flatMap_nil]
  have hl : o + d < ls.length := by omega
  have e : ∀ (μ₀ : ℕ × ℕ → ℕ) (q₀ : ℕ → ℤ), innerPairs u ls base' μ₀ a q₀ o (d + 1) =
      stagePairs u ls base' μ₀ a q₀ o d ++ [layerStage μ₀ ls[o + d] (o + d)] := fun μ₀ q₀ => by
    rw [innerPairs, stagePairs_add]
    simp [stagePairs, List.getElem?_eq_getElem hl, List.dropLast_append_of_ne_nil]
  rw [e, e, layerStage_moved (μ := μ') (μ' := μ'') ls[o + d] (hμ d (by omega))]
  congr 1
  refine stagePairs_congr (fun k _ => rfl) (fun k hk => hμ k (by omega)) (fun k hk => ?_)
    fun k hk => by simpa [Nat.add_assoc] using hq (k + 1) (by omega) (by omega)
  exact aboveMultiplicities_congr_level fun t => by
    simpa [Nat.add_assoc] using hμ (k + 1) (by omega) t

/-- The number of the inner pairs. -/
theorem length_innerPairs {ls : List (TangleLayer r)} {o d : ℕ} (hd : 0 < d)
    (ho : o + d ≤ ls.length) : (innerPairs u ls base' μ' a qf o d).length + 1 = 2 * d := by
  rw [innerPairs, List.length_dropLast, length_stagePairs u ls base' μ' a qf ho]
  omega

namespace IsPushedState

variable (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu)
include h

/-- The number of the stages of a block. -/
theorem length_block {i : ℕ} (hi : i < T.layers.length) :
    2 * blockBottom D T.layers i + ((h.block i).length + 1) =
      2 * blockBottom D T.layers (i + 1) := by
  have hK := List.length_pos_iff.2 (isPath_laneBlock h.doubling T.layers[i]).1
  have e := length_innerPairs (u := u) (base' := base') (μ' := μ') (a := a) (qf := qf) hK
    (h.pushedBottom_add_le hi)
  simp only [block, List.getElem?_eq_getElem hi, Option.elim_some] at e ⊢
  rw [e, blockBottom_succ (List.getElem?_eq_getElem hi)]
  omega

variable (h' : IsPushedState D T T' mid j₀ base base' μ'' a qf' f' ν' s s' Ml' Mu')
include h'

/-- The same block. -/
theorem block_congr {i : ℕ}
    (hμ : ∀ l, T.layers[i]? = some l → ∀ k < (laneBlock D l).length, ∀ t,
      μ' (pushedBottom D T.layers j₀ mid.length i + k, t) =
        μ'' (pushedBottom D T.layers j₀ mid.length i + k, t)) :
    h.block i = h'.block i := by
  rcases hl : T.layers[i]? with _ | l
  · simp [block, hl, innerPairs, stagePairs]
  · simp only [block, hl, Option.elim_some]
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    exact innerPairs_congr (h.pushedBottom_add_le hi) (fun k hk => hμ _ hl k hk) fun k h₀ h₁ => by
      rw [h.inside i _ hl k h₀ h₁, h'.inside i _ hl k h₀ h₁]

/-- The same junction below the further layers. -/
theorem lowerBundles_congr {l : ℕ} (hb : ∀ i t, i + 1 = l → f (i, t) = f' (i, t))
    (ha : ∀ t, f (l, t) = f' (l, t)) (hM : l = j₀ → Ml = Ml') :
    h.lowerBundles l = h'.lowerBundles l := by
  have e₁ : belowRows D u T.layers base' f l = belowRows D u T.layers base' f' l := by
    rcases l with _ | i
    · rfl
    · have hf : (fun t => f (i, t)) = fun t => f' (i, t) := funext fun t => hb i t rfl
      simp only [belowRows, fun t => congrFun hf t]
  simp only [lowerBundles, e₁, aboveRows, ha]
  split
  · next hl => rw [hM hl]
  · rfl

/-- The same junction above the further layers. -/
theorem upperBundles_congr {l : ℕ} (hb : ∀ i t, i + 1 = l → f (i, t) = f' (i, t))
    (ha : ∀ t, f (l, t) = f' (l, t)) (hM : l = j₀ → Mu = Mu') :
    h.upperBundles l = h'.upperBundles l := by
  have e₁ : belowRows D u T.layers base' f l = belowRows D u T.layers base' f' l := by
    rcases l with _ | i
    · rfl
    · have hf : (fun t => f (i, t)) = fun t => f' (i, t) := funext fun t => hb i t rfl
      simp only [belowRows, fun t => congrFun hf t]
  simp only [upperBundles, e₁, aboveRows, ha]
  split
  · next hl => rw [hM hl]
  · rfl

omit h' in
/-- The two halves fit. -/
theorem fits_halves :
    (∀ l ≤ j₀, IsSide (h.lowerBundles l)) ∧
    (∀ l, j₀ ≤ l → l ≤ T.layers.length → IsSide (h.upperBundles l)) ∧
    (∀ l < j₀, ∀ hl : l < T.layers.length,
      IsStageBlock (sideTops (h.lowerBundles l)).sum (sideBottoms (h.lowerBundles (l + 1))).sum
        [layerStage ν T.layers[l] l] (h.block l)) ∧
    ∀ l, j₀ ≤ l → ∀ hl : l < T.layers.length,
      IsStageBlock (sideTops (h.upperBundles l)).sum (sideBottoms (h.upperBundles (l + 1))).sum
        [layerStage ν T.layers[l] l] (h.block l) := by
  refine ⟨fun l hl => (h.lowerBundles_spec hl).2.1,
    fun l hl hl' => (h.upperBundles_spec hl hl').2.1,
    fun l hlj hl => ?_, fun l hlj hl => ?_⟩
  · have e := h.layerSides_lower hlj hl
    rw [e.tops_eq, e.bottoms_eq]
    exact h.isStageBlock_block hl
  · have e := h.layerSides_upper hlj hl
    rw [e.tops_eq, e.bottoms_eq]
    exact h.isStageBlock_block hl

omit h' in
/-- The strands below and above the lowest junction and at the top. -/
theorem strands_ends :
    (sideBottoms (h.lowerBundles 0)).sum = u.length ∧
      towerAfter u.length [stateStage T.layers base h.lowerBundles q 0] =
        (sideTops (h.lowerBundles 0)).sum ∧
      (sideTops (h.upperBundles T.layers.length)).sum = v.length := by
  obtain ⟨-, hs, hb, -, -⟩ := h.lowerBundles_spec (l := 0) (Nat.zero_le _)
  have e : (sideBottoms (h.lowerBundles 0)).sum = u.length := by
    simp [hb, belowRows, levelWord, List.map_map, Function.comp_def, h.ends, h.base_none.2]
  refine ⟨e, ?_, ?_⟩
  · rw [← e]
    simp only [towerAfter, stateStage]
    exact (fits_sideWord hs).2
  · rw [(h.upperBundles_spec h.lt.le le_rfl).2.2.2.1]
    simp [aboveRows, (levelWord_eq T.isPath).2, List.map_map, Function.comp_def, h.ends,
      h.base_none.2]

omit h' in
/-- The two halves of the items fit. -/
theorem isRefinable_halves :
    IsRefinable (sideTops (h.lowerBundles 0)).sum
      (refinedPairs T.layers base ν h.lowerBundles q h.block 0 j₀)
      (sideTops (h.lowerBundles j₀)).sum ∧
    IsRefinable (sideTops (h.upperBundles j₀)).sum
      (refinedPairs T.layers base ν h.upperBundles q' h.block j₀ (T.layers.length - j₀))
      v.length := by
  obtain ⟨sL, sU, bL, bU⟩ := h.fits_halves
  have hlt := h.lt
  refine ⟨?_, ?_⟩
  · simpa using isRefinable_refinedPairs (base := base) (q := q) (j := 0) (d := j₀)
      (P := h.lowerBundles) (μ := ν) (Bk := h.block) (by omega)
      fun l _ b hl => ⟨bL l (by omega) hl, sL (l + 1) (by omega)⟩
  · have := isRefinable_refinedPairs (base := base) (q := q') (j := j₀)
      (d := T.layers.length - j₀) (P := h.upperBundles) (μ := ν) (Bk := h.block) (by omega)
      fun l a b hl => ⟨bU l a hl, sU (l + 1) (by omega) hl⟩
    rwa [show j₀ + (T.layers.length - j₀) = T.layers.length by omega, h.strands_ends.2.2] at this

omit h' in
/-- The band and what stands above it fit. -/
theorem isRefinable_above {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle) :
    IsRefinable (sideTops (h.lowerBundles j₀)).sum
      (.inr ([γ], h.middle) :: .inl (stateStage T.layers base h.upperBundles q' j₀) ::
        refinedPairs T.layers base ν h.upperBundles q' h.block j₀ (T.layers.length - j₀))
      v.length := by
  have hj : towerAfter (sideBottoms (h.upperBundles j₀)).sum
      [stateStage T.layers base h.upperBundles q' j₀] = (sideTops (h.upperBundles j₀)).sum := by
    simp only [towerAfter, stateStage, TowerStage.word]
    exact (fits_sideWord (h.fits_halves.2.1 j₀ le_rfl h.lt.le)).2
  show IsStageBlock _ (towerAfter _ [γ]) [γ] h.middle ∧ IsRefinable (towerAfter
    (towerAfter _ [γ]) [_]) _ _
  rw [hγ.coarse, hj]
  exact ⟨hγ, h.isRefinable_halves.2⟩

omit h' in
/-- The items below the stage over the band fit. -/
theorem isRefinable_below {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle) :
    IsRefinable (sideTops (h.lowerBundles 0)).sum
      (refinedPairs T.layers base ν h.lowerBundles q h.block 0 j₀ ++ [.inr ([γ], h.middle)])
      (sideBottoms (h.upperBundles j₀)).sum := by
  rw [isRefinable_append]
  refine ⟨_, h.isRefinable_halves.1, ?_⟩
  show IsStageBlock _ (towerAfter _ [γ]) [γ] h.middle ∧ towerAfter _ [γ] = _
  rw [hγ.coarse]
  exact ⟨hγ, rfl⟩

/-- The shifts of a block do not depend on the state. -/
theorem blockShift_block {i : ℕ} (hi : i < T.layers.length) :
    blockShift [layerStage ν T.layers[i] i] (h.block i) =
      blockShift [layerStage ν' T.layers[i] i] (h'.block i) := by
  have e₁ := (h.block_spec hi).2.2.1
  have e₂ := (h'.block_spec hi).2.2.1
  omega

/-- **States that differ in a block below the further layers** have items that differ in the
window of that block. -/
theorem exists_window_lower {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    {i : ℕ} (hi : i < j₀) (hit : i < T.layers.length)
    (hf : ∀ l t, l ≠ i → f (l, t) = f' (l, t)) (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hμ : ∀ l t, (l < blockBottom D T.layers i ∨ blockBottom D T.layers (i + 1) ≤ l) →
      μ' (l, t) = μ'' (l, t))
    (hM : Ml = Ml' ∧ Mu = Mu') (hq : ∀ l, l ≠ i → l ≠ i + 1 → q l = s l) (hq' : q' = s')
    (hmid : h.middle = h'.middle)
    (h0 : stateStage T.layers base h.lowerBundles q 0 =
      stateStage T.layers base h'.lowerBundles s 0)
    (hp : (sideBottoms (h.lowerBundles i)).sum = (sideBottoms (h'.lowerBundles i)).sum)
    (ht : (sideTops (h.lowerBundles (i + 1))).sum = (sideTops (h'.lowerBundles (i + 1))).sum) :
    ∃ (A B : List RefinedItem) (X X' : List TowerStage) (p c m e m' e' : ℕ),
      X = (if i = 0 then [] else [stateStage T.layers base h.lowerBundles q i]) ∧
      X' = (if i = 0 then [] else [stateStage T.layers base h'.lowerBundles s i]) ∧
      h.items γ = A ++ (X.map Sum.inl ++ .inr ([layerStage ν T.layers[i] i], h.block i) ::
        ([stateStage T.layers base h.lowerBundles q (i + 1)].map Sum.inl ++ B)) ∧
      h'.items γ = A ++ (X'.map Sum.inl ++ .inr ([layerStage ν' T.layers[i] i], h'.block i) ::
        ([stateStage T.layers base h'.lowerBundles s (i + 1)].map Sum.inl ++ B)) ∧
      1 + (itemsCoarse A).length = max (2 * i) 1 ∧
      1 + (itemsFine A).length = max (2 * blockBottom D T.layers i) 1 ∧
      IsWindowPair u.length v.length p c m e m' e' (stateStage T.layers base h.lowerBundles q 0) A B
        X [stateStage T.layers base h.lowerBundles q (i + 1)] [layerStage ν T.layers[i] i]
        (h.block i)
        X' [stateStage T.layers base h'.lowerBundles s (i + 1)] [layerStage ν' T.layers[i] i]
        (h'.block i) := by
  obtain ⟨sL, -, bL, -⟩ := h.fits_halves
  obtain ⟨sL', -, bL', -⟩ := h'.fits_halves
  have hlt := h.lt
  have hblock : ∀ l, l < T.layers.length → l ≠ i → h.block l = h'.block l := fun l hl hli => by
    refine h.block_congr h' fun L hL k hk t => hμ _ t ?_
    have e₁ := blockBottom_succ (D := D) hL
    rcases lt_or_gt_of_ne hli with hlt' | hgt
    · have := blockBottom_mono (D := D) T.layers (show l + 1 ≤ i by omega)
      simp only [pushedBottom]
      left
      split <;> omega
    · have := blockBottom_mono (D := D) T.layers (show i + 1 ≤ l by omega)
      simp only [pushedBottom]
      right
      omega
  have hlow : ∀ l, l ≤ j₀ → l ≠ i → l ≠ i + 1 →
      stateStage T.layers base h.lowerBundles q l =
        stateStage T.layers base h'.lowerBundles s l := fun l hl h₁ h₂ => by
    simp only [stateStage, hq l h₁ h₂, h.lowerBundles_congr h' (l := l)
      (fun i' t e => hf i' t (by omega)) (fun t => hf l t h₁) fun _ => hM.1]
  have hupper : Sum.inr (([γ], h.middle) : List TowerStage × List TowerStage) ::
      .inl (stateStage T.layers base h.upperBundles q' j₀) ::
        refinedPairs T.layers base ν h.upperBundles q' h.block j₀ (T.layers.length - j₀) =
      .inr ([γ], h'.middle) :: .inl (stateStage T.layers base h'.upperBundles s' j₀) ::
        refinedPairs T.layers base ν' h'.upperBundles s' h'.block j₀ (T.layers.length - j₀) := by
    have hup : ∀ l, j₀ ≤ l → h.upperBundles l = h'.upperBundles l := fun l hl => by
      by_cases hl' : l = j₀
      · subst hl'
        simp only [upperBundles, if_pos, hM.2, aboveRows, fun t => hf l t (by omega)]
      · exact h.upperBundles_congr h' (fun i' t e => hf i' t (by omega))
          (fun t => hf l t (by omega)) fun _ => hM.2
    rw [hmid]
    congr 2
    · simp only [stateStage, hup j₀ le_rfl, congrFun hq' j₀]
    · refine refinedPairs_congr fun l a b => ⟨?_, hblock l (by omega) (by omega),
        fun t => hν l t (by omega)⟩
      simp only [stateStage, hup (l + 1) (by omega), congrFun hq' (l + 1)]
  obtain ⟨A, B, eA, eA', hc, hfine, hA, hB⟩ := exists_refinedPairs_window (ls := T.layers)
    (base := base) (μ := ν) (μ' := ν') (P := h.lowerBundles) (P' := h'.lowerBundles) (q := q)
    (q' := s) (Bk := h.block) (Bk' := h'.block) (j := 0) (i := i) (e := j₀ - (i + 1))
    (Nat.zero_le _) (by omega) (fun l _ hl h₁ h₂ => hlow l (by omega) h₁ h₂)
    (fun l _ hl hli => ⟨hblock l (by omega) hli, fun t => hν l t hli⟩)
    (fun l _ hl => sL l (by omega)) fun l _ hl hl' => bL l (by omega) hl'
  rw [show i + 1 + (j₀ - (i + 1)) - 0 = j₀ by omega] at eA eA'
  rw [show i + 1 + (j₀ - (i + 1)) = j₀ by omega] at hB
  have hfine' := hfine (blockBottom D T.layers) fun l _ hl => h.length_block (by omega)
  simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil, Nat.mul_zero,
    Nat.zero_add] at hfine'
  have hB' : IsRefinable (sideTops (h.lowerBundles (i + 1))).sum
      (B ++ (.inr ([γ], h.middle) :: .inl (stateStage T.layers base h.upperBundles q' j₀) ::
        refinedPairs T.layers base ν h.upperBundles q' h.block j₀ (T.layers.length - j₀)))
      v.length :=
    isRefinable_append.2 ⟨_, hB, h.isRefinable_above hγ⟩
  have habove : towerAfter (sideBottoms (h.lowerBundles (i + 1))).sum
      [stateStage T.layers base h.lowerBundles q (i + 1)] =
        (sideTops (h.lowerBundles (i + 1))).sum := (fits_sideWord (sL (i + 1) hi)).2
  have habove' : towerAfter (sideBottoms (h'.lowerBundles (i + 1))).sum
      [stateStage T.layers base h'.lowerBundles s (i + 1)] =
        (sideTops (h.lowerBundles (i + 1))).sum :=
    ((fits_sideWord (sL' (i + 1) hi)).2).trans ht.symm
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · obtain rfl : A = [] := by
      rcases A with _ | ⟨x, A⟩
      · rfl
      · cases x with
        | inl x => simp [itemsCoarse] at hc
        | inr x =>
          have := congrArg List.head? eA
          simp at this
    simp only [List.nil_append, List.cons.injEq, true_and] at eA eA'
    have e₀ : (sideTops (h.lowerBundles 0)).sum = (sideTops (h'.lowerBundles 0)).sum := by
      have e₁ := h.strands_ends.2.1
      have e₂ := h'.strands_ends.2.1
      rw [← h0, e₁] at e₂
      exact e₂
    refine ⟨[], _, [], [], _, _, _, _, _, _, rfl, rfl, ?_, ?_, by simp [itemsCoarse],
      by simp [itemsFine, blockBottom],
      ⟨⟨rfl, e₀⟩, ⟨bL 0 hi hit, bL' 0 hi hit⟩, ⟨habove, habove'⟩, h.blockShift_block h' hit,
        h.strands_ends.2.1, hB'⟩⟩
    · simp [items, eA]
    · simp [items, eA', hupper]
  · obtain ⟨x, A', rfl⟩ : ∃ x A', A = x :: A' := by
      rcases A with _ | ⟨x, A'⟩
      · simp [itemsCoarse] at hc
        omega
      · exact ⟨x, A', rfl⟩
    simp only [List.cons_append, List.cons.injEq] at eA eA'
    obtain ⟨rfl, eA⟩ := eA
    refine ⟨A', _, _, _, (sideBottoms (h.lowerBundles i)).sum, _, _, _, _, _,
      (if_neg hpos.ne').symm, (if_neg hpos.ne').symm, ?_, ?_,
      ?_, ?_, ⟨⟨rfl, ?_⟩, ⟨?_, bL' i hi hit⟩, ⟨habove, habove'⟩, h.blockShift_block h' hit,
        ?_, hB'⟩⟩
    · simp [items, eA]
    · simp [items, eA'.2, hupper]
    · simp [itemsCoarse] at hc ⊢
      omega
    · simp [itemsFine, blockBottom] at hfine' ⊢
      omega
    · exact hp ▸ (fits_sideWord (sL' i hi.le)).2
    · change IsStageBlock (wordAfter _ (sideWord _)) _ _ _
      rw [(fits_sideWord (sL i hi.le)).2]
      exact bL i hi hit
    · rw [h.strands_ends.2.1]
      change IsRefinable (towerAfter (sideBottoms (h.lowerBundles 0)).sum [_]) A' _ at hA
      rwa [h.strands_ends.1, h.strands_ends.2.1] at hA

/-- **States that differ in a block above the further layers** have items that differ in the
window of that block. -/
theorem exists_window_upper {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    {i : ℕ} (hi : j₀ ≤ i) (hit : i < T.layers.length)
    (hf : ∀ l t, l ≠ i → f (l, t) = f' (l, t)) (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hμ : ∀ l t, (l < blockBottom D T.layers i + mid.length ∨
      blockBottom D T.layers (i + 1) + mid.length ≤ l) → μ' (l, t) = μ'' (l, t))
    (hM : Ml = Ml' ∧ Mu = Mu') (hq : q = s) (hq' : ∀ l, l ≠ i → l ≠ i + 1 → q' l = s' l)
    (hmid : h.middle = h'.middle)
    (hp : (sideBottoms (h.upperBundles i)).sum = (sideBottoms (h'.upperBundles i)).sum)
    (ht : (sideTops (h.upperBundles (i + 1))).sum = (sideTops (h'.upperBundles (i + 1))).sum) :
    ∃ (A B : List RefinedItem) (p c m e m' e' : ℕ),
      stateStage T.layers base h.lowerBundles q 0 = stateStage T.layers base h'.lowerBundles s 0 ∧
      h.items γ = A ++ ([stateStage T.layers base h.upperBundles q' i].map Sum.inl ++
        .inr ([layerStage ν T.layers[i] i], h.block i) ::
          ([stateStage T.layers base h.upperBundles q' (i + 1)].map Sum.inl ++ B)) ∧
      h'.items γ = A ++ ([stateStage T.layers base h'.upperBundles s' i].map Sum.inl ++
        .inr ([layerStage ν' T.layers[i] i], h'.block i) ::
          ([stateStage T.layers base h'.upperBundles s' (i + 1)].map Sum.inl ++ B)) ∧
      1 + (itemsCoarse A).length = 2 * i + 2 ∧
      1 + (itemsFine A).length = 2 * (blockBottom D T.layers i + mid.length) ∧
      IsWindowPair u.length v.length p c m e m' e' (stateStage T.layers base h.lowerBundles q 0) A B
        [stateStage T.layers base h.upperBundles q' i]
        [stateStage T.layers base h.upperBundles q' (i + 1)] [layerStage ν T.layers[i] i]
        (h.block i)
        [stateStage T.layers base h'.upperBundles s' i]
        [stateStage T.layers base h'.upperBundles s' (i + 1)] [layerStage ν' T.layers[i] i]
        (h'.block i) := by
  obtain ⟨-, sU, -, bU⟩ := h.fits_halves
  obtain ⟨-, sU', -, bU'⟩ := h'.fits_halves
  have hlt := h.lt
  have hblock : ∀ l, l < T.layers.length → l ≠ i → h.block l = h'.block l := fun l hl hli => by
    refine h.block_congr h' fun L hL k hk t => hμ _ t ?_
    have e₁ := blockBottom_succ (D := D) hL
    rcases lt_or_gt_of_ne hli with hlt' | hgt
    · have := blockBottom_mono (D := D) T.layers (show l + 1 ≤ i by omega)
      simp only [pushedBottom]
      left
      split <;> omega
    · have := blockBottom_mono (D := D) T.layers (show i + 1 ≤ l by omega)
      simp only [pushedBottom]
      right
      rw [if_neg (by omega)]
      omega
  have hlow : ∀ l, l ≤ j₀ → stateStage T.layers base h.lowerBundles q l =
      stateStage T.layers base h'.lowerBundles s l := fun l hl => by
    by_cases hl' : l = j₀
    · subst hl'
      simp only [stateStage, ← hq, lowerBundles, if_pos, hM.1]
      rcases l with _ | l
      · rfl
      · simp only [belowRows, fun t => hf l t (by omega)]
    · simp only [stateStage, ← hq, h.lowerBundles_congr h' (l := l)
        (fun i' t e => hf i' t (by omega)) (fun t => hf l t (by omega)) fun _ => hM.1]
  have hbelow : refinedPairs T.layers base ν h.lowerBundles q h.block 0 j₀ =
      refinedPairs T.layers base ν' h'.lowerBundles s h'.block 0 j₀ :=
    refinedPairs_congr fun l a b => ⟨hlow (l + 1) (by omega), hblock l (by omega) (by omega),
      fun t => hν l t (by omega)⟩
  obtain ⟨A, B, eA, eA', hc, hfine, hA, hB⟩ := exists_refinedPairs_window (ls := T.layers)
    (base := base) (μ := ν) (μ' := ν') (P := h.upperBundles) (P' := h'.upperBundles) (q := q')
    (q' := s') (Bk := h.block) (Bk' := h'.block) (j := j₀) (i := i)
    (e := T.layers.length - (i + 1)) hi (by omega)
    (fun l a hl h₁ h₂ => by
      simp only [stateStage, hq' l h₁ h₂, h.upperBundles_congr h' (l := l)
        (fun i' t e => hf i' t (by omega)) (fun t => hf l t h₁) fun _ => hM.2])
    (fun l a hl hli => ⟨hblock l (by omega) hli, fun t => hν l t hli⟩)
    (fun l a hl => sU l a (by omega)) fun l a hl hl' => bU l a hl'
  rw [show i + 1 + (T.layers.length - (i + 1)) - j₀ = T.layers.length - j₀ by omega] at eA eA'
  rw [show i + 1 + (T.layers.length - (i + 1)) = T.layers.length by omega, h.strands_ends.2.2] at hB
  have hpre : ∀ l ≤ j₀,
      (itemsCoarse (refinedPairs T.layers base ν h.lowerBundles q h.block 0 l)).length = 2 * l ∧
      (itemsFine (refinedPairs T.layers base ν h.lowerBundles q h.block 0 l)).length =
        2 * blockBottom D T.layers l := by
    intro l hl
    induction l with
    | zero => simp [refinedPairs, itemsCoarse, itemsFine, blockBottom]
    | succ l ih =>
      obtain ⟨i₁, i₂⟩ := ih (by omega)
      have := h.length_block (show l < T.layers.length by omega)
      rw [refinedPairs_succ (by omega), itemsCoarse_append, itemsFine_append, List.length_append,
        List.length_append, i₁, i₂]
      simp only [Nat.zero_add, itemsCoarse, itemsFine, List.flatMap_cons, List.flatMap_nil,
        Sum.elim_inl, Sum.elim_inr, List.length_append, List.length_singleton, List.length_nil]
      omega
  refine ⟨refinedPairs T.layers base ν h.lowerBundles q h.block 0 j₀ ++ .inr ([γ], h.middle) :: A,
    B, (sideBottoms (h.upperBundles i)).sum, _, _, (sideBottoms (h.upperBundles (i + 1))).sum, _, _,
    hlow 0 (Nat.zero_le _), ?_, ?_, ?_, ?_,
    ⟨⟨rfl, ?_⟩, ⟨?_, bU' i hi hit⟩, ⟨?_, ?_⟩, h.blockShift_block h' hit, ?_, hB⟩⟩
  · simp [items, eA]
  · simp [items, hbelow, ← hmid, eA']
  · simp only [itemsCoarse_append, List.length_append, (hpre j₀ le_rfl).1]
    rw [← List.singleton_append (l := A), itemsCoarse_append, List.length_append]
    simp [itemsCoarse] at hc ⊢
    omega
  · have hf' := hfine (fun l => blockBottom D T.layers l) fun l a b => h.length_block (by omega)
    have hm := length_innerPairs (u := u) (base' := base') (μ' := μ') (a := a) (qf := qf)
      (List.length_pos_iff.2 h.mid_ne) (ls := T'.layers) (o := blockBottom D T.layers j₀) (by
        have := blockBottom_mono (D := D) T.layers hlt.le
        have := h.length_layers
        omega)
    simp only [itemsFine_append, List.length_append, (hpre j₀ le_rfl).2]
    rw [← List.singleton_append (l := A), itemsFine_append, List.length_append]
    simp [itemsFine, middle] at hf' hm ⊢
    omega
  · exact hp ▸ (fits_sideWord (sU' i hi hit.le)).2
  · change IsStageBlock (wordAfter _ (sideWord _)) _ _ _
    rw [(fits_sideWord (sU i hi hit.le)).2]
    exact bU i hi hit
  · exact (fits_sideWord (sU (i + 1) (by omega) hit)).2
  · exact ((fits_sideWord (sU' (i + 1) (by omega) hit)).2).trans ht.symm
  · rw [h.strands_ends.2.1]
    have e := h.isRefinable_below hγ
    obtain ⟨l, h₁, h₂⟩ := isRefinable_append.1 e
    refine isRefinable_append.2 ⟨l, h₁, ?_⟩
    obtain ⟨hb, h₃⟩ := h₂
    exact ⟨hb, by rw [h₃]; exact hA⟩

/-- **States that differ in the further layers** have items that differ in the window of these. -/
theorem exists_window_cut {γ γ' : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hγ' : IsStageBlock (sideTops (h'.lowerBundles j₀)).sum (sideBottoms (h'.upperBundles j₀)).sum
      [γ'] h'.middle)
    (hd : blockShift [γ] h.middle = blockShift [γ'] h'.middle)
    (hf : ∀ l t, f (l, t) = f' (l, t)) (hν : ∀ l t, ν (l, t) = ν' (l, t))
    (hμ : ∀ l t, (l < blockBottom D T.layers j₀ ∨
      blockBottom D T.layers j₀ + mid.length ≤ l) → μ' (l, t) = μ'' (l, t))
    (hq : ∀ l, l ≠ j₀ → q l = s l) (hq' : ∀ l, l ≠ j₀ → q' l = s' l) :
    ∃ (A B : List RefinedItem) (p c m e m' e' : ℕ),
      stateStage T.layers base h.lowerBundles q 0 = stateStage T.layers base h'.lowerBundles s 0 ∧
      h.items γ = A ++ ([stateStage T.layers base h.lowerBundles q j₀].map Sum.inl ++
        .inr ([γ], h.middle) ::
          ([stateStage T.layers base h.upperBundles q' j₀].map Sum.inl ++ B)) ∧
      h'.items γ' = A ++ ([stateStage T.layers base h'.lowerBundles s j₀].map Sum.inl ++
        .inr ([γ'], h'.middle) ::
          ([stateStage T.layers base h'.upperBundles s' j₀].map Sum.inl ++ B)) ∧
      1 + (itemsCoarse A).length = 2 * j₀ ∧
      1 + (itemsFine A).length = 2 * blockBottom D T.layers j₀ ∧
      IsWindowPair u.length v.length p c m e m' e' (stateStage T.layers base h.lowerBundles q 0) A B
        [stateStage T.layers base h.lowerBundles q j₀]
        [stateStage T.layers base h.upperBundles q' j₀] [γ] h.middle
        [stateStage T.layers base h'.lowerBundles s j₀]
        [stateStage T.layers base h'.upperBundles s' j₀] [γ'] h'.middle := by
  obtain ⟨sL, sU, bL, -⟩ := h.fits_halves
  obtain ⟨sL', sU', -, -⟩ := h'.fits_halves
  have hlt := h.lt
  have hblock : ∀ l, l < T.layers.length → h.block l = h'.block l := fun l hl => by
    refine h.block_congr h' fun L hL k hk t => hμ _ t ?_
    have e₁ := blockBottom_succ (D := D) hL
    simp only [pushedBottom]
    by_cases hlj : l < j₀
    · have := blockBottom_mono (D := D) T.layers (show l + 1 ≤ j₀ by omega)
      left
      rw [if_pos hlj]
      omega
    · have := blockBottom_mono (D := D) T.layers (show j₀ ≤ l by omega)
      right
      rw [if_neg hlj]
      omega
  have hb : belowRows D u T.layers base' f = belowRows D u T.layers base' f' := by
    rw [show f = f' from funext fun p => hf p.1 p.2]
  have ha : aboveRows D u T.layers base' f = aboveRows D u T.layers base' f' := by
    rw [show f = f' from funext fun p => hf p.1 p.2]
  obtain ⟨A, eA, eA', hc, hfine, hA⟩ := exists_refinedPairs_last (ls := T.layers) (base := base)
    (μ := ν) (μ' := ν') (P := h.lowerBundles) (P' := h'.lowerBundles) (q := q) (q' := s)
    (Bk := h.block) (Bk' := h'.block) (j := 0) (d := j₀) (by omega)
    (fun l _ hl => ⟨by
      simp only [stateStage, hq l (by omega), h.lowerBundles_congr h' (l := l)
        (fun i' t _ => hf i' t) (hf l) fun e => absurd e (by omega)],
      hblock l (by omega), hν l⟩)
    fun l _ hl => ⟨sL l (by omega), bL l (by omega)⟩
  have hupper : refinedPairs T.layers base ν h.upperBundles q' h.block j₀
      (T.layers.length - j₀) =
      refinedPairs T.layers base ν' h'.upperBundles s' h'.block j₀ (T.layers.length - j₀) :=
    refinedPairs_congr fun l a b => ⟨by
      simp only [stateStage, hq' (l + 1) (by omega), h.upperBundles_congr h' (l := l + 1)
        (fun i' t _ => hf i' t) (hf (l + 1)) fun e => absurd e (by omega)],
      hblock l (by omega), hν l⟩
  rw [Nat.zero_add] at eA eA' hA
  obtain ⟨x, A', rfl⟩ : ∃ x A', A = x :: A' := by
    rcases A with _ | ⟨x, A'⟩
    · have := h.pos
      simp [itemsCoarse] at hc
      omega
    · exact ⟨x, A', rfl⟩
  simp only [List.cons_append, List.cons.injEq] at eA eA'
  obtain ⟨rfl, eA⟩ := eA
  refine ⟨A', _, (sideBottoms (h.lowerBundles j₀)).sum, (sideTops (h.upperBundles j₀)).sum,
    _, (sideBottoms (h.upperBundles j₀)).sum, _, _, Sum.inl_injective eA'.1.symm, ?_, ?_, ?_, ?_,
    ⟨⟨rfl, ?_⟩, ⟨?_, hγ'⟩, ⟨?_, ?_⟩, hd, ?_, h.isRefinable_halves.2⟩⟩
  · simp [items, eA]
  · simp [items, eA'.2, hupper]
  · simp [itemsCoarse] at hc ⊢
    omega
  · have := hfine (blockBottom D T.layers) fun l _ hl => h.length_block (by omega)
    simp [blockBottom, itemsFine] at this ⊢
    omega
  · rw [show (sideBottoms (h.lowerBundles j₀)).sum = (sideBottoms (h'.lowerBundles j₀)).sum by
      rw [(h.lowerBundles_spec le_rfl).2.2.1, (h'.lowerBundles_spec le_rfl).2.2.1, hb]]
    exact (fits_sideWord (sL' j₀ le_rfl)).2
  · change IsStageBlock (wordAfter _ (sideWord _)) _ _ _
    rw [(fits_sideWord (sL j₀ le_rfl)).2]
    exact hγ
  · exact (fits_sideWord (sU j₀ le_rfl hlt.le)).2
  · rw [show (sideTops (h.upperBundles j₀)).sum = (sideTops (h'.upperBundles j₀)).sum by
      rw [(h.upperBundles_spec le_rfl hlt.le).2.2.2.1, (h'.upperBundles_spec le_rfl hlt.le).2.2.2.1,
        ha]]
    exact (fits_sideWord (sU' j₀ le_rfl hlt.le)).2
  · rw [h.strands_ends.2.1]
    change IsRefinable (towerAfter (sideBottoms (h.lowerBundles 0)).sum [_]) A' _ at hA
    rwa [h.strands_ends.1, h.strands_ends.2.1] at hA

end IsPushedState

end FoamCat

end
