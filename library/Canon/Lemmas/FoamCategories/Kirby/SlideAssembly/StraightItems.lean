/-
Straight states with other names for the same data.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayStates

/-!
# Straight states compared

A state in which every segment carries the colour of its component has no turnback, so the place
of the turnbacks does not matter, and its refinement sees of the multiplicities of the components
only their parities.  Two such states with the same parallels and shifts therefore have the same
lowest stage and the same items.

## Main results

* `FoamCat.IsPushedState.below_eq_above`: straight states turn nowhere.
* `FoamCat.IsPushedState.items_congr`: **straight states with the same parallels and shifts**.
* `FoamCat.IsPushedState.exists_straight`, `FoamCat.levelTower_straight`: a straight state and
  its cable at other colours of the components and other places of turnbacks.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {D : TangleStrand r → List (TangleStrand r)}
  {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
  {base base₁ base' base₁' : Option (Fin r) → ℕ} {μ' : ℕ × ℕ → ℕ} {a a₁ : ℕ} {qf : ℕ → ℤ}
  {f f₁ : ℕ × ℕ → ℕ → ℕ} {ν ν₁ : ℕ × ℕ → ℕ} {q q' q₁ q₁' : ℕ → ℤ}
  {Ml Mu Ml₁ Mu₁ : List (List ℕ)}

namespace IsPushedState

/-- The rows at the points of a level see the multiplicities of the components at open ends only,
one strand each. -/
theorem rows_congr_base (hends : ∀ b : Bool, D (none, b) = [(none, b)])
    (h₀ : base' none = base₁' none) (f : ℕ × ℕ → ℕ → ℕ) {l : ℕ} (hl : l ≤ T.layers.length) :
    belowRows D u T.layers base' f l = belowRows D u T.layers base₁' f l ∧
      aboveRows D u T.layers base' f l = aboveRows D u T.layers base₁' f l := by
  constructor
  · rcases l with _ | l
    · simp [belowRows, levelWord, hends, h₀, Function.comp_def]
    · rfl
  · rcases hl.lt_or_eq with hlt | rfl
    · simp [aboveRows, List.getElem?_eq_getElem hlt]
    · simp [aboveRows, (levelWord_eq T.isPath).2, hends, h₀, Function.comp_def]

variable (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu) {m : Fin r → ℕ}
  (hμ : μ' = segmentBase T'.layers m)

include h hμ

/-- **A straight state turns nowhere**: at every level the multiplicities below and above are
equal, and so the rows at the points. -/
theorem below_eq_above :
    (∀ j ≤ T'.layers.length, belowMultiplicities u T'.layers base' μ' j =
        aboveMultiplicities u T'.layers base' μ' j) ∧
      (∀ l ≤ j₀, (if l = j₀ then Ml else aboveRows D u T.layers base' f l) =
        belowRows D u T.layers base' f l) ∧
      ∀ l, j₀ ≤ l → l ≤ T.layers.length →
        (if l = j₀ then Mu else belowRows D u T.layers base' f l) =
          aboveRows D u T.layers base' f l := by
  have str : ∀ j ≤ T'.layers.length, belowMultiplicities u T'.layers base' μ' j =
      aboveMultiplicities u T'.layers base' μ' j := fun j hj => by
    obtain ⟨e₁, e₂⟩ := multiplicities_straight T' h.base_none.2 m hj
    rw [hμ, e₁, e₂]
  have hlen := h.length_layers
  refine ⟨str, fun l hl => ?_, fun l hl hlT => ?_⟩
  · have hlT : l ≤ T.layers.length := hl.trans h.lt.le
    have hle : blockBottom D T.layers l ≤ T'.layers.length := by
      have := blockBottom_mono (D := D) T.layers hlT
      omega
    obtain ⟨r₁, r₂⟩ := forall₂_rows (D := D) T.isPath base' f hlT
    have hbelow : belowMultiplicities u T'.layers base' μ' (blockBottom D T.layers l) =
        (belowRows D u T.layers base' f l).flatten := by
      rcases l with _ | i
      · simpa [blockBottom] using h.rows_bottom
      · have hi : i < T.layers.length := hlT
        have e := (h.block_spec hi).2.2.2.2.1
        rwa [pushedBottom_add hi, if_pos (by omega), Nat.add_zero] at e
    split
    · subst l
      refine split_rows_unique h.above_lower.1 r₁ ?_
      rw [← hbelow, str _ hle, h.above_lower.2]
    · have e := (h.block_spec (show l < T.layers.length by have := h.lt; omega)).2.2.2.1
      rw [pushedBottom, if_pos (by omega), Nat.add_zero] at e
      refine split_rows_unique r₂ r₁ ?_
      rw [← hbelow, str _ hle, e]
  · have hle : blockBottom D T.layers l + mid.length ≤ T'.layers.length := by
      have := blockBottom_mono (D := D) T.layers hlT
      omega
    obtain ⟨r₁, r₂⟩ := forall₂_rows (D := D) T.isPath base' f hlT
    have habove : aboveMultiplicities u T'.layers base' μ'
        (blockBottom D T.layers l + mid.length) = (aboveRows D u T.layers base' f l).flatten := by
      rcases hlT.lt_or_eq with hlt | rfl
      · have e := (h.block_spec hlt).2.2.2.1
        rwa [pushedBottom, if_neg (by omega)] at e
      · rw [← h.length_layers]
        exact h.rows_top
    split
    · subst l
      refine split_rows_unique h.below_upper.1 r₂ ?_
      rw [← habove, ← str _ hle, h.below_upper.2]
    · obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
      have hi : i < T.layers.length := hlT
      have e := (h.block_spec hi).2.2.2.2.1
      rw [pushedBottom_add hi, if_neg (by omega)] at e
      refine split_rows_unique r₁ r₂ ?_
      rw [← habove, ← str _ hle, e]

/-- **Straight states with the same parallels and shifts are alike**: the same rows next to the
further layers, the same lowest stage and the same items. -/
theorem items_congr
    (h₁ : IsPushedState D T T' mid j₀ base₁ base₁' μ' a₁ qf f₁ ν₁ q₁ q₁' Ml₁ Mu₁)
    (hp : ∀ c, Odd (base c) ↔ Odd (base₁ c))
    (hf : ∀ s σ, segmentAt T.layers s = some σ → ∀ k < (D σ.strand).length, f s k = f₁ s k)
    (hq : ∀ l ≤ j₀, q l = q₁ l) (hq' : ∀ l, j₀ ≤ l → l ≤ T.layers.length → q' l = q₁' l)
    (γ : TowerStage) :
    Ml = Ml₁ ∧ Mu = Mu₁ ∧
      stateStage T.layers base h.lowerBundles q 0 = stateStage T.layers base₁ h₁.lowerBundles q₁ 0 ∧
      h.items γ = h₁.items γ := by
  have h₀ : base' none = base₁' none := h.base_none.2.trans h₁.base_none.2.symm
  obtain ⟨str, low, upp⟩ := h.below_eq_above hμ
  obtain ⟨str₁, low₁, upp₁⟩ := h₁.below_eq_above hμ
  have rows : ∀ l ≤ T.layers.length,
      belowRows D u T.layers base' f l = belowRows D u T.layers base₁' f₁ l ∧
        aboveRows D u T.layers base' f l = aboveRows D u T.layers base₁' f₁ l := fun l hl => by
    obtain ⟨e₁, e₂⟩ := rows_congr_valid (base' := base') h.doubling hf hl
    obtain ⟨e₃, e₄⟩ := rows_congr_base (D := D) (u := u) (T := T) h.ends h₀ f₁ hl
    exact ⟨e₁.trans e₃, e₂.trans e₄⟩
  have nil : ∀ (w : List (TangleStrand r)) (A : List (List ℕ)),
      bundleLevel D a w A A = bundleLevel D a₁ w A A := fun w A => by
    refine List.ext_getElem (by simp [bundleLevel]) fun P h₁ h₂ => ?_
    simp only [bundleLevel, List.getElem_zipWith, List.getElem_zip, rowWord]
    rw [junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz,
      junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]
  have eL : ∀ l ≤ j₀, h.lowerBundles l = h₁.lowerBundles l := fun l hl => by
    simp only [lowerBundles, low l hl, low₁ l hl, (rows l (hl.trans h.lt.le)).1, nil]
  have eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length → h.upperBundles l = h₁.upperBundles l :=
    fun l hl hlT => by
      simp only [upperBundles, upp l hl hlT, upp₁ l hl hlT, (rows l hlT).2, nil]
  have eMl : Ml = Ml₁ := by
    have e := low j₀ le_rfl
    have e₁ := low₁ j₀ le_rfl
    simp only [if_true] at e e₁
    rw [e, e₁, (rows j₀ h.lt.le).1]
  have eMu : Mu = Mu₁ := by
    have e := upp j₀ le_rfl h.lt.le
    have e₁ := upp₁ j₀ le_rfl h.lt.le
    simp only [if_true] at e e₁
    rw [e, e₁, (rows j₀ h.lt.le).2]
  have eJ : ∀ j < T'.layers.length, junctionStage u T'.layers base' μ' a qf (j + 1) =
      junctionStage u T'.layers base₁' μ' a₁ qf (j + 1) := fun j hj => by
    refine Prod.ext (by simp [junctionStage, junctionBalance])
      (Prod.ext (by simp [junctionStage, junctionBalance]) ?_)
    simp only [junctionStage]
    rw [str _ hj, str₁ _ hj, junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz,
      junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]
  have eP : ∀ o d, innerPairs u T'.layers base' μ' a qf o d =
      innerPairs u T'.layers base₁' μ' a₁ qf o d := fun o d => by
    refine congrArg List.dropLast (List.flatMap_congr fun j _ => ?_)
    rcases hj : T'.layers[j]? with _ | l
    · simp only [Option.elim_none]
    · simp [eJ j (List.getElem?_eq_some_iff.1 hj).1]
  have eS : ∀ (P P₁ : ℕ → List (ℕ × List PlanarPiece)) (s s₁ : ℕ → ℤ) (l : ℕ),
      P l = P₁ l → s l = s₁ l →
      stateStage T.layers base P s l = stateStage T.layers base₁ P₁ s₁ l :=
    fun P P₁ s s₁ l eP es => by
      simp [stateStage, eP, es, junctionBalance, oddCrossings_congr hp]
  have eB : ∀ i, h.block i = h₁.block i := fun i => eP _ _
  have eν : ∀ (i : ℕ) (l : TangleLayer r), T.layers[i]? = some l →
      layerStage ν l i = layerStage ν₁ l i := fun i l hl => by
    simp only [layerStage]
    have e : (fun s => ((layerSegments l i)[s]?).elim [] fun σ =>
          parallelStrands (ν (i, s)) σ.strand) =
        fun s => ((layerSegments l i)[s]?).elim [] fun σ =>
          parallelStrands (ν₁ (i, s)) σ.strand := funext fun s => by
      rcases hσ : (layerSegments l i)[s]? with _ | σ
      · rfl
      · have hg : segmentAt T.layers (i, s) = some σ := segmentAt_eq_some.2 ⟨_, hl, hσ⟩
        simp only [Option.elim_some]
        rw [h.total _ σ hg, h₁.total _ σ hg,
          List.map_congr_left fun k hk => hf _ σ hg k (List.mem_range.1 hk)]
    rw [e]
  refine ⟨eMl, eMu, eS _ _ _ _ 0 (eL 0 (Nat.zero_le _)) (hq 0 (Nat.zero_le _)), ?_⟩
  have hlt := h.lt
  simp only [items, refinedPairs, middle, eP]
  rw [eS _ _ _ _ j₀ (eU j₀ le_rfl hlt.le) (hq' j₀ le_rfl hlt.le)]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    obtain ⟨h₂, h₃⟩ := List.mem_range'_1.1 hi
    rcases hl : T.layers[i]? with _ | l
    · simp only [Option.elim_none]
    · simp only [Option.elim_some, eB, eν i l hl]
      rw [eS _ _ _ _ (i + 1) (eL _ (by omega)) (hq _ (by omega))]
  · congr 2
    refine List.flatMap_congr fun i hi => ?_
    obtain ⟨h₂, h₃⟩ := List.mem_range'_1.1 hi
    rcases hl : T.layers[i]? with _ | l
    · simp only [Option.elim_none]
    · simp only [Option.elim_some, eB, eν i l hl]
      rw [eS _ _ _ _ (i + 1) (eU _ (by omega) (by omega)) (hq' _ (by omega) (by omega))]

omit h hμ in
/-- Straight rows are rows at every place. -/
theorem isRow_self :
    ∀ {w : List (TangleStrand r)} {A : List ℕ}, IsTurnRow a w A A → IsTurnRow a₁ w A A
  | [], [], e => e
  | _ :: _, _ :: _, e => ⟨Or.inl rfl, isRow_self e.2⟩

/-- **A straight state at other colours and places** is a state. -/
theorem exists_straight (a₁ : ℕ) (hn : base₁ none = 1 ∧ base₁' none = 1)
    (hp : ∀ c, Odd (base₁ c) ↔ Odd (base c)) (hp' : ∀ c, Odd (base₁' c) ↔ Odd (base' c)) :
    IsPushedState D T T' mid j₀ base₁ base₁' μ' a₁ qf f ν q q' Ml Mu := by
  have hlen := h.length_layers
  have hmono := blockBottom_mono (D := D) T.layers h.lt.le
  have e : ∀ j ≤ T'.layers.length,
      belowMultiplicities u T'.layers base₁' μ' j = belowMultiplicities u T'.layers base' μ' j ∧
        aboveMultiplicities u T'.layers base₁' μ' j =
          aboveMultiplicities u T'.layers base' μ' j := fun j hj => by
    obtain ⟨e₁, e₂⟩ := multiplicities_straight T' h.base_none.2 m hj
    obtain ⟨e₃, e₄⟩ := multiplicities_straight T' hn.2 m hj
    rw [hμ, e₁, e₂, e₃, e₄]
    exact ⟨rfl, rfl⟩
  exact { h with
    mid_even := (oddCrossings_congr hp').trans h.mid_even
    base_none := hn
    parity := fun x => (hp x.1).trans ((h.parity x).trans
      (odd_sum_iff_of_forall₂ (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (List.forall₂_same.2 fun z _ => (hp' z.1).symm)))))
    lane_parity := fun s σ hσ k z hk hz => (hp' z.1).trans (h.lane_parity s σ hσ k z hk hz)
    rows := fun j hj => by
      have str := (h.below_eq_above hμ).1 j hj
      rw [(e j hj).1, (e j hj).2, str]
      exact isRow_self (str ▸ h.rows j hj)
    above_lower := by rw [(e _ (by omega)).2]; exact h.above_lower
    below_upper := by rw [(e _ (by omega)).1]; exact h.below_upper }

end IsPushedState

/-- **A straight cable** sees neither the place of turnbacks nor more of the colours than their
parities. -/
theorem levelTower_straight (T : FramedTangle r u v) (hn : base none = 1) (hn₁ : base₁ none = 1)
    (hp : ∀ c, Odd (base₁ c) ↔ Odd (base c)) (m : Fin r → ℕ) (a a₁ : ℕ) (q : ℕ → ℤ) :
    levelTower u T.layers base₁ (segmentBase T.layers m) a₁ q =
      levelTower u T.layers base (segmentBase T.layers m) a q := by
  simp only [levelTower]
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨e₁, e₂⟩ := multiplicities_straight T hn m
    (show j ≤ T.layers.length by simpa [Nat.lt_succ_iff] using hj)
  obtain ⟨e₃, e₄⟩ := multiplicities_straight T hn₁ m
    (show j ≤ T.layers.length by simpa [Nat.lt_succ_iff] using hj)
  simp only [levelStages, junctionStage, junctionBalance, oddCrossings_congr hp, e₁, e₂, e₃, e₄,
    junctionWord_eq_nil _ _ _ fun _ hz => eq_of_mem_zip_zip hz]

end FoamCat

end
