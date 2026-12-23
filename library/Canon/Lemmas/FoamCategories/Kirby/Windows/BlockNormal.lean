/-
The parts of a block of a configuration below equal crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.CrossingCancel
import Canon.Lemmas.FoamCategories.Kirby.States.LayerUpper
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlockDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkMove
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide

/-!
# Parts of blocks

If a block of a configuration moves to a smoothing below the crossings of its normal form, so
does its lowest stage with the layer and the highest stage moved to a crossingless word.  The
word alone has no circle over a crossing of layers whose highest words close none.

## Main results

* `FoamCat.IsConfig.isCapsCups_configPieces`: levels of caps and then cups.
* `FoamCat.IsState.exists_lowerParts`: the parts of a block.
* `FoamCat.IsState.exists_upperSmoothing`: the upper part alone over a crossing.
-/

open Diagram.Layered BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)
open PlanarPiece (cap cup)

variable {K : Type} [CommRing K] {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ}

/-- **Levels of caps and then cups** close no circle at any point. -/
theorem IsConfig.isCapsCups_configPieces {W : ℕ × ℕ → List PlanarPiece}
    (h : IsConfig u ls base μ W)
    (hW : ∀ Q, ∃ a b, W Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i) {i : ℕ}
    (hi : i ≤ ls.length) :
    ∀ p ∈ configPieces u ls base μ W i, IsCapsCups p.1 p.2 := by
  intro p hp
  obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hp
  have hlt := (List.getElem?_eq_some_iff.1 hP).1
  rw [configPieces, (h i hi).length_levelPieces] at hlt
  obtain ⟨x, a, b, -, -, -, e, hw⟩ := (h i hi).getElem hlt
  obtain rfl := Option.some_injective _ (hP.symm.trans e)
  obtain ⟨A, B, eW, hA, hB⟩ := hW (i, P)
  exact isCapsCups_pointPiece hw eW hA hB

/-- **A level of caps and then cups** has a smoothing without circles. -/
theorem IsConfig.exists_sideSmoothing {W : ℕ × ℕ → List PlanarPiece} {n c : ℕ}
    (h : IsConfig u ls base μ W)
    (hW : ∀ Q, ∃ a b, W Q = a ++ b ∧ (∀ p ∈ a, ∃ i, p = cap i) ∧ ∀ p ∈ b, ∃ i, p = cup i) {i : ℕ}
    (hi : i ≤ ls.length) (hn : (sideBottoms (configPieces u ls base μ W i)).sum = n)
    (px : IsPlanarWord n c (sideWord (configPieces u ls base μ W i))) :
    ∃ D : Diagram n c, HasSmoothing K n (sideWord (configPieces u ls base μ W i)) D 0 := by
  have hc := isCapsCups_sideWord (h.isCapsCups_configPieces hW hi)
  rw [hn] at hc
  obtain ⟨b, D, hD⟩ := hc.exists_hasSmoothing K
  obtain rfl := hD.wordAfter_eq.symm.trans px.after
  exact ⟨D, hD⟩

variable {P : ℕ → List (ℕ × List PlanarPiece)} {j c m : ℕ} {l : TangleLayer r}
  {U C : List PlanarPiece}

/-- **The parts of a block** that moves to a smoothing and the crossings of its normal form. -/
theorem IsState.exists_lowerParts (hst : IsState u ls base μ P) (hl : ls[j]? = some l)
    (hm : (sideBottoms (P j)).sum = m) (hC : IsCrossingWord c C)
    (eC : C = normalCrossings l (layerThrough l (P j) (P (j + 1)))) {D : Diagram m c} {d : ℕ}
    (hU : HasSmoothing K m U D d)
    (hmU : WordMove m (sideWord (P j) ++ layerWord μ l j ++ sideWord (P (j + 1))) (U ++ C)) :
    IsPlanarWord m (sideTops (P j)).sum (sideWord (P j)) ∧ IsPlanarWord m c U ∧
      ∃ V, IsPlanarWord (sideTops (P j)).sum c V ∧
        WordMove (sideTops (P j)).sum (layerWord μ l j ++ sideWord (P (j + 1))) (V ++ C) ∧
        HasSmoothing K m (sideWord (P j) ++ V) D d := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨V, fV, cV, mV⟩ := exists_upperPair_normal (hst.layerSides hj)
    (e := fun s => ((layerSegments ls[j] j)[s]?).elim [] fun σ =>
      parallelStrands (μ (j, s)) σ.strand)
    fun s hs => length_layerParallels (μ := μ) (segmentCount_eq ls[j] j ▸ hs)
  rw [← eC] at mV
  obtain ⟨fA, aA⟩ := fits_sideWord (hst.fits j hj.le)
  rw [hm] at fA aA
  have cA := wordCrossings_sideWord (hst.planar j hj.le)
  have hmove : WordMove m (sideWord (P j) ++ V ++ C) (U ++ C) := by
    rw [List.append_assoc]
    refine (WordMove.append_left fA (aA.symm ▸ mV.symm)).trans ?_
    rw [← List.append_assoc]
    exact hmU
  have hCa : ∀ x, wordAfter x C = x := fun x => wordAfter_of_crossings x C fun p hp =>
    let ⟨i, o, _, e⟩ := hC p hp
    ⟨i, o, e⟩
  have aV : wordAfter (sideTops (P j)).sum V = c := by
    have e := hmove.wordAfter_eq
    simp only [wordAfter_append, hCa, hU.wordAfter_eq, aA] at e
    exact e.symm
  have hall : Fits m (sideWord (P j) ++ V ++ C) :=
    fits_append.2 ⟨fits_append.2 ⟨fA, aA.symm ▸ fV⟩, by
      rw [wordAfter_append, aA, aV]
      exact hC.fits⟩
  refine ⟨⟨fA, cA, aA⟩, ⟨(fits_append.1 (hmove.fits_iff.1 hall)).1, hU.1, hU.wordAfter_eq⟩, V,
    ⟨fV, cV, aV⟩, mV, hU.of_wordMove_append ?_ ?_ hC hmove⟩
  · rw [wordCrossings_append, cA, cV]
  · rw [wordAfter_append, aA, aV]

/-- **The upper part alone over a crossing** has no circle if the words above close none. -/
theorem IsState.exists_upperSmoothing (hst : IsState u ls base μ P) (hl : ls[j]? = some l)
    {pw qw : List (TangleStrand r)} {x y : TangleStrand r} {o : Bool}
    (hx : l = (pw, .inr (.inr (.inr (x, y, o))), qw))
    (hfree : ∀ p ∈ P (j + 1), IsCapsCups p.1 p.2) (hC : IsCrossingWord c C)
    (eC : C = normalCrossings l (layerThrough l (P j) (P (j + 1)))) {V : List PlanarPiece}
    (pV : IsPlanarWord (sideTops (P j)).sum c V)
    (mV : WordMove (sideTops (P j)).sum (layerWord μ l j ++ sideWord (P (j + 1))) (V ++ C)) :
    ∃ D : Diagram (sideTops (P j)).sum c, HasSmoothing K (sideTops (P j)).sum V D 0 := by
  obtain ⟨hj, el⟩ := List.getElem?_eq_some_iff.1 hl
  subst hx
  have h := hst.layerSides hj
  rw [el] at h
  set L := (sideTops (P j)).map fun m => ((m, []) : ℕ × List PlanarPiece) with hL
  have hs := h.straight_below
  rw [← hL] at hs
  obtain ⟨hmv, hS, hN⟩ := wordMove_layerNormal (e := fun s =>
      ((layerSegments (pw, .inr (.inr (.inr (x, y, o))), qw) j)[s]?).elim [] fun σ =>
        parallelStrands (μ (j, s)) σ.strand) hs
    fun s hs => length_layerParallels (μ := μ) (segmentCount_eq _ j ▸ hs)
  have hbot : sideBottoms L = sideTops (P j) := by simp [hL, sideBottoms, Function.comp_def]
  rw [sideBlock, hL, sideWord_straight, List.nil_append, ← hL, hbot, layerNormal,
    normalCrossings_eq_of_tops hs h rfl, ← eC] at hmv
  rw [normalBottom, hbot] at hN
  set T := layerThrough ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) L (P (j + 1))
    with hT
  have hT' : ∀ p ∈ T, IsCapsCups p.1 p.2 := by
    obtain ⟨hT₀, hB₀, -, -, -, -⟩ := hs
    simp only [bottomSlots, topSlots] at hT₀ hB₀
    obtain ⟨A₁, A₂, A₃, hA, hA₁, hA₂, hA₃⟩ := exists_three_parts (L := L) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_tops hT₀]; simp; omega)
    obtain ⟨C₁, C₂, C₃, hC', hC₁, hC₂, hC₃⟩ := exists_three_parts (L := P (j + 1))
      (a := pw.length) (b := 2) (c := qw.length) (by rw [length_eq_of_bottoms hB₀]; simp; omega)
    obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.1 hA₂
    obtain ⟨c₁, c₂, rfl⟩ := List.length_eq_two.1 hC₂
    have nil : ∀ p ∈ A₁ ++ [a₁, a₂] ++ A₃, p.2 = [] := fun p hp => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (show p ∈ L from hA ▸ hp)
      rfl
    rw [hA] at hT₀
    rw [hC'] at hB₀
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append, sideTops, sideBottoms] at hT₀ hB₀
    obtain ⟨k₁, f₂⟩ := List.append_inj hT₀ (by simp [hA₁])
    obtain ⟨g₁, e₂⟩ := List.append_inj hB₀ (by simp [hC₁])
    simp only [List.cons.injEq] at f₂ e₂
    obtain ⟨k₂, k₃, k₄⟩ := f₂
    obtain ⟨g₂, g₃, g₄⟩ := e₂
    have stack : ∀ {A B : List (ℕ × List PlanarPiece)}, (∀ z ∈ A, z.2 = []) →
        sideBottoms B = sideTops A → ∀ z ∈ stackPieces A B, z ∈ B := by
      intro A B hn hb z hz
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      simp only [stackPieces, List.getElem?_zipWith] at hi
      have hb' := congrArg (·[i]?) hb
      simp only [sideBottoms, sideTops, List.getElem?_map] at hb'
      rcases hv : A[i]? with _ | v <;> rcases hw : B[i]? with _ | w <;> simp [hv, hw] at hi hb'
      subst hi
      have he := hn v (List.mem_of_getElem? hv)
      simp [he] at hb'
      rw [show v.1 = w.1 from hb'.symm, he]
      exact List.mem_of_getElem? hw
    intro p hp
    rw [hT, hA, hC', layerThrough_cross hA₁ hC₁ hA₃ hC₃] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | rfl | rfl) | hp
    · exact hfree p (hC' ▸ by simp [stack (fun z hz => nil z (by simp [hz]))
        (g₁.trans k₁.symm) p hp])
    · have ha := nil a₁ (by simp)
      have := hfree c₂ (hC' ▸ by simp)
      rw [ha] at k₂ ⊢
      simpa [show a₁.1 = c₂.1 by simpa [wordAfter] using k₂.trans g₃.symm] using this
    · have ha := nil a₂ (by simp)
      have := hfree c₁ (hC' ▸ by simp)
      rw [ha] at k₃ ⊢
      simpa [show a₂.1 = c₁.1 by simpa [wordAfter] using k₃.trans g₂.symm] using this
    · exact hfree p (hC' ▸ by simp [stack (fun z hz => nil z (by simp [hz]))
        (g₄.trans k₄.symm) p hp])
  obtain ⟨c₀, hv⟩ := normalPieces_spec
    (l := ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r)) (T := T)
    (by simp [T, layerThrough]) hT' hS
  rw [normalBottom, ← show _ = (sideBottoms (normalPieces _ T)).sum from hN.symm] at c₀
  obtain ⟨b, D, hD⟩ := c₀.exists_hasSmoothing K
  have hVC := mV.symm.trans hmv
  obtain rfl : b = c := by
    have e := hVC.wordAfter_eq
    rw [wordAfter_append, wordAfter_append, pV.after, hD.wordAfter_eq, hC.wordAfter_eq,
      wordAfter_of_crossings _ C fun p hp => let ⟨i, o, _, e⟩ := hC p hp; ⟨i, o, e⟩] at e
    exact e
  exact ⟨D, hD.of_wordMove_append pV.crossings pV.after hC hVC⟩

end FoamCat

end
