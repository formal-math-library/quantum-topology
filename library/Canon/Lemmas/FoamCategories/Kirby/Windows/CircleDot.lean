/-
A dot on a born circle, between a birth and a death in one window.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.LayerUpper
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlockDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleSeam
import Canon.Lemmas.FoamCategories.Kirby.Windows.DotAlgebra
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide

/-!
# Birth, dot and death in a window

In the window of a circle born in a segment let a set of points of one junction be closed under
the slides of the stages below and of those above.  Then a dot at one of them does not kill the
composite of a nonzero birth and a nonzero death, and two successive such dots compose to zero.

## Main results

* `FoamCat.IsWindowChange.birth_lowerDot_death_ne_zero`: a dot above the lower junction.
* `FoamCat.IsWindowChange.birth_upperDot_death_ne_zero`,
  `FoamCat.IsWindowChange.birth_passedDot_death_ne_zero`: a dot below the upper junction.
* `FoamCat.IsWindowChange.exists_blockDots_ne_zero_below`,
  `FoamCat.IsWindowChange.exists_blockDots_ne_zero_above`: dots of the levels as such maps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {K : Type} [Field K] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ}

/-- A layer of a state with the words above it moves to a crossingless word and the crossings of
the normal form, and fits. -/
theorem IsState.exists_upperPair {μ : ℕ × ℕ → ℕ} {P : ℕ → List (ℕ × List PlanarPiece)}
    (hst : IsState u ls base μ P) {j : ℕ} {l : TangleLayer r} (hl : ls[j]? = some l) :
    ∃ w, Fits (sideTops (P j)).sum w ∧ wordCrossings w = 0 ∧
      WordMove (sideTops (P j)).sum (layerWord μ l j ++ sideWord (P (j + 1)))
        (w ++ normalCrossings l (layerThrough l (P j) (P (j + 1)))) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  exact exists_upperPair_normal (hst.layerSides hj) fun s hs =>
    length_layerParallels (μ := μ) (segmentCount_eq ls[j] j ▸ hs)

/-- Windows with equal stages have the same dots that survive between nonzero maps from and
to the windows without the circle. -/
theorem exists_lifts_congr_between {n b m m' c c' pos : ℕ}
    {B₀ B₁ B₂ C₀ C₁ C₂ S₀ S₁ S₂ : List TowerStage} (X : (ℕ → ℤ) → List TowerStage)
    (d₁ d₂ : ℤ) (j : ℕ)
    {hS₀ : towerAfter n S₀ = b} {hS₁ : towerAfter n S₁ = b} {hS₂ : towerAfter n S₂ = b}
    {hB₀ : towerAfter m B₀ = c} {hB₁ : towerAfter m B₁ = c} {hB₂ : towerAfter m B₂ = c}
    {hC₀ : towerAfter m' C₀ = c'} {hC₁ : towerAfter m' C₁ = c'} {hC₂ : towerAfter m' C₂ = c'}
    {g : towerArrow K m B₀ hB₀ ⟶ towerArrow K m B₁ hB₁}
    {g' : towerArrow K m B₁ hB₁ ⟶ towerArrow K m B₂ hB₂}
    {f : towerArrow K n S₀ hS₀ ⟶ towerArrow K n S₁ hS₁}
    {f' : towerArrow K n S₁ hS₁ ⟶ towerArrow K n S₂ hS₂}
    (em : m = m') (e₀ : B₀ = C₀) (e₁ : B₁ = C₁) (e₂ : B₂ = C₂) (hg : IsLift pos g f)
    (hg' : IsLift pos g' f') (h0 : g ≫ g' = 0)
    (n₁ : ∀ (q : ℕ → ℤ), q j + q (j + 1) = d₁ → ∀ (hX : towerAfter m (X q) = c)
      (a : towerArrow K m (X q) hX ⟶ towerArrow K m B₀ hB₀)
      (e : towerArrow K m B₁ hB₁ ⟶ towerArrow K m (X q) hX), a ≠ 0 → e ≠ 0 → a ≫ g ≫ e ≠ 0)
    (n₂ : ∀ (q : ℕ → ℤ), q j + q (j + 1) = d₂ → ∀ (hX : towerAfter m (X q) = c)
      (a : towerArrow K m (X q) hX ⟶ towerArrow K m B₁ hB₁)
      (e : towerArrow K m B₂ hB₂ ⟶ towerArrow K m (X q) hX), a ≠ 0 → e ≠ 0 → a ≫ g' ≫ e ≠ 0) :
    ∃ (G : towerArrow K m' C₀ hC₀ ⟶ towerArrow K m' C₁ hC₁)
      (G' : towerArrow K m' C₁ hC₁ ⟶ towerArrow K m' C₂ hC₂),
      IsLift pos G f ∧ IsLift pos G' f' ∧ G ≫ G' = 0 ∧
      (∀ (q : ℕ → ℤ), q j + q (j + 1) = d₁ → ∀ (hX : towerAfter m' (X q) = c')
        (a : towerArrow K m' (X q) hX ⟶ towerArrow K m' C₀ hC₀)
        (e : towerArrow K m' C₁ hC₁ ⟶ towerArrow K m' (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ G ≫ e ≠ 0) ∧
      (∀ (q : ℕ → ℤ), q j + q (j + 1) = d₂ → ∀ (hX : towerAfter m' (X q) = c')
        (a : towerArrow K m' (X q) hX ⟶ towerArrow K m' C₁ hC₁)
        (e : towerArrow K m' C₂ hC₂ ⟶ towerArrow K m' (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ G' ≫ e ≠ 0) := by
  subst em e₀ e₁ e₂
  obtain rfl : c = c' := hB₀.symm.trans hC₀
  exact ⟨g, g', hg, hg', h0, n₁, n₂⟩

variable {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {q₀ q : ℕ → ℤ}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) {j t : ℕ} {l : TangleLayer r} {σ : Segment r} {m c : ℕ}

variable (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q₀ q) (hl : ls[j]? = some l)
  (hm : (belowMultiplicities u ls base ν j).sum = m)
  {w' : List PlanarPiece} (hmove : WordMove (startMultiplicity j
    (belowMultiplicities u ls base ν j) (aboveMultiplicities u ls base ν (j + 1)) σ)
    (W' σ.tail ++ W' σ.head) w')
  (hcirc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) w' 1)
  (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
    (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)

include hp h hl hm hmove hcirc hfree

/-- **The window of a born circle in normal form**: below equal crossings the window without
the circle has a smoothing, and the window with it, cut above its lowest stage, the same with
one circle. -/
theorem IsWindowChange.exists_circle_normal {p : ℕ → ℤ}
    (hb : towerAfter m (configBlock u ls base ν W p l j) = c) :
    let P := configPieces u ls base ν W
    let P' := configPieces u ls base ν' W'
    ∃ (U V C : List PlanarPiece) (D : TemperleyLiebB.Diagram m c),
      C = normalCrossings l (layerThrough l (P j) (P (j + 1))) ∧ IsCrossingWord c C ∧
      IsPlanarWord m c U ∧ IsPlanarWord (sideTops (P' j)).sum c V ∧
      WordMove m (stagesWord (configBlock u ls base ν W p l j)) (U ++ C) ∧
      WordMove (sideTops (P' j)).sum (layerWord ν' l j ++ sideWord (P' (j + 1))) (V ++ C) ∧
      HasSmoothing K m U D 0 ∧ HasSmoothing K m (sideWord (P' j) ++ V) D 1 := by
  intro P P'
  obtain ⟨b, U, U', C, D, eC, hC, m₁, m₂, hU, hU'⟩ :=
    exists_circles_birth hp h hl (k := K) hm hmove hcirc hfree
  obtain ⟨w, fw, cw, mw⟩ := h.config.isState.exists_upperPair hl
  obtain ⟨V, fV, cV, mV⟩ := h.config'.isState.exists_upperPair hl
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have hcr : normalCrossings ls[j] (layerThrough ls[j] (P' j) (P' (j + 1))) = C :=
    (normalCrossings_eq_of_tops (h.config'.isState.layerSides hj) (h.config.isState.layerSides hj)
      (by rw [h.config'.isState.tops_eq _ hj, h.config.isState.tops_eq _ hj, h.outside_eq.2])).trans
      eC.symm
  rw [hcr] at mV
  rw [← eC] at mw
  have em : (sideBottoms (P j)).sum = m := (sum_sideBottoms_config h.config hj).trans hm
  have em' : (sideBottoms (P' j)).sum = m :=
    (sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)
  obtain ⟨fA, aA⟩ := fits_sideWord (h.config.isState.fits j hj.le)
  obtain ⟨fA', aA'⟩ := fits_sideWord (h.config'.isState.fits j hj.le)
  rw [em] at fA aA
  rw [em'] at fA' aA'
  have m₁' : WordMove m (sideWord (P j) ++ (w ++ C)) (U ++ C) :=
    (WordMove.append_left fA (aA.symm ▸ mw.symm)).trans
      (by simpa [configBlock, stagesWord, stateStage, TowerStage.word, P] using m₁)
  have m₂' : WordMove m (sideWord (P' j) ++ V ++ C) (U' ++ C) := by
    rw [List.append_assoc]
    exact (WordMove.append_left fA' (aA'.symm ▸ mV.symm)).trans
      (by simpa [configBlock, stagesWord, stateStage, TowerStage.word, P'] using m₂)
  have hbc : b = c := by
    have e := m₁.wordAfter_eq
    rw [wordAfter_append, hU.wordAfter_eq, hC.wordAfter_eq, wordAfter_stagesWord] at e
    exact e.trans hb
  subst hbc
  have hCa : ∀ x, wordAfter x C = x := fun x => wordAfter_of_crossings x C fun p hp =>
    let ⟨i, o, _, e⟩ := hC p hp
    ⟨i, o, e⟩
  have hUf : Fits m U := by
    have e : wordAfter m (U ++ C) = b := by rw [wordAfter_append, hU.wordAfter_eq, hC.wordAfter_eq]
    have eb : wordAfter (wordAfter m (sideWord (P j))) w = b := by
      have e' := m₁'.wordAfter_eq
      rw [e, wordAfter_append, wordAfter_append] at e'
      rw [hCa] at e'
      exact e'.symm
    exact (fits_append.1 (m₁'.fits_iff.1 (fits_append.2 ⟨fA, fits_append.2
      ⟨aA.symm ▸ fw, eb.symm ▸ hC.fits⟩⟩))).1
  have aV : wordAfter (sideTops (P' j)).sum V = b := by
    have e := m₂'.wordAfter_eq
    rw [wordAfter_append, wordAfter_append, hCa, hCa, wordAfter_append, hU'.wordAfter_eq,
      aA'] at e
    exact e.symm
  refine ⟨U, V, C, D, eC, hC, ⟨hUf, hU.1, hU.wordAfter_eq⟩, ⟨fV, cV, aV⟩, m₁, mV, hU,
    hU'.of_wordMove_append ?_ ?_ hC m₂'⟩
  · rw [wordCrossings_append, wordCrossings_sideWord (h.config'.isState.planar j hj.le), cV]
  · rw [wordAfter_append, aA', aV]

/-- **A dot above the lower junction** at a point of a set closed under the slides of the two
sides, between a birth and a death that are not zero. -/
theorem IsWindowChange.birth_lowerDot_death_ne_zero (S : Finset ℕ)
    (hS : let P' := configPieces u ls base ν' W'
      ∀ i ∈ S, (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex K (sideBottoms (P' j)).sum (sideWord (P' j))) (.inr i) (.inr i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex K (sideTops (P' j)).sum
          (layerWord ν' l j ++ sideWord (P' (j + 1)))) (.inl i) (.inl i') e)
    {p : ℕ → ℤ} {s s' : ℤ}
    (hq : junctionBalance ls base j + junctionBalance ls base (j + 1) + (p j + p (j + 1)) =
      s + s' + 1)
    {hb : towerAfter m (configBlock u ls base ν W p l j) = c}
    (i : Fin (sideTops (configPieces u ls base ν' W' j)).sum) (hi : (i : ℕ) ∈ S)
    (hA : towerAfter m [(junctionBalance ls base j, s, sideWord (configPieces u ls base ν' W' j))] =
      (sideTops (configPieces u ls base ν' W' j)).sum)
    (hA' : towerAfter m
        [(junctionBalance ls base j, s + 2, sideWord (configPieces u ls base ν' W' j))] =
      (sideTops (configPieces u ls base ν' W' j)).sum)
    (hU : towerAfter (sideTops (configPieces u ls base ν' W' j)).sum
      (upperStages s' ls base ν' (configPieces u ls base ν' W') j l) = c)
    {h₀ : towerAfter m (windowStages s s' ls base ν' (configPieces u ls base ν' W') j l) = c}
    {h₁ : towerAfter m
      (windowStages (s + 2) s' ls base ν' (configPieces u ls base ν' W') j l) = c}
    {A : towerArrow K m (configBlock u ls base ν W p l j) hb ⟶ towerArrow K m _ h₀}
    {E : towerArrow K m _ h₁ ⟶ towerArrow K m (configBlock u ls base ν W p l j) hb}
    (hA0 : A ≠ 0) (hE0 : E ≠ 0) :
    A ≫ extendAbove (B := [(junctionBalance ls base j, s,
          sideWord (configPieces u ls base ν' W' j))])
        (B' := [(junctionBalance ls base j, s + 2, sideWord (configPieces u ls base ν' W' j))])
        (upperStages s' ls base ν' (configPieces u ls base ν' W') j l) hA hA' hU h₀ h₁
        (stageDot (junctionBalance ls base j) s (sideWord (configPieces u ls base ν' W' j)) hA
          (boundaryEquiv m _ (.inr i))) ≫ E ≠ 0 := by
  obtain ⟨U, V, C, D, eC, hC, pU, pV, m₁, mV, sU, sD⟩ :=
    h.exists_circle_normal (K := K) hp hl hm hmove hcirc hfree hb
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have hx : IsPlanarWord m (sideTops (configPieces u ls base ν' W' j)).sum
      (sideWord (configPieces u ls base ν' W' j)) := by
    obtain ⟨f, a⟩ := fits_sideWord (h.config'.isState.fits j hj.le)
    rw [(sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)] at f a
    exact ⟨f, wordCrossings_sideWord (h.config'.isState.planar j hj.le), a⟩
  have hmid : wordAfter (sideTops (configPieces u ls base ν' W' j)).sum (layerWord ν' ls[j] j) =
      wordAfter (sideTops (configPieces u ls base ν' W' j)).sum (layerWord ν' ls[j] j) := rfl
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := p)
    (h.config.isState.layerSides hj)
  have cz : wordCrossings (sideWord (configPieces u ls base ν' W' (j + 1))) = 0 :=
    wordCrossings_sideWord (h.config'.isState.planar (j + 1) hj)
  have ew : stagesWord (configBlock u ls base ν W p ls[j] j) =
      (stateStage ls base (configPieces u ls base ν W) p j).word ++ (layerStage ν ls[j] j).word ++
        (stateStage ls base (configPieces u ls base ν W) p (j + 1)).word := by
    simp [stagesWord, configBlock]
  have eh : stagesHShift (configBlock u ls base ν W p ls[j] j) =
      junctionBalance ls base j + junctionBalance ls base (j + 1) -
        (wordCrossings ((stateStage ls base (configPieces u ls base ν W) p j).word ++
          (layerStage ν ls[j] j).word ++
          (stateStage ls base (configPieces u ls base ν W) p (j + 1)).word) / 2 : ℕ) := by
    rw [← sh]
    simp [stagesHShift, configBlock]
    ring
  have eq' : stagesQShift (configBlock u ls base ν W p ls[j] j) =
      junctionBalance ls base j + junctionBalance ls base (j + 1) + (p j + p (j + 1)) -
        (wordCrossings ((stateStage ls base (configPieces u ls base ν W) p j).word ++
          (layerStage ν ls[j] j).word ++
          (stateStage ls base (configPieces u ls base ν W) p (j + 1)).word) / 2 : ℕ) := by
    rw [← sq]
    simp [stagesQShift, configBlock]
    ring
  refine birth_dot_death_ne_zero_crossings (X := configBlock u ls base ν W p ls[j] j)
    (y := ((layerStage ν' ls[j] j).hShift, (layerStage ν' ls[j] j).qShift,
      layerWord ν' ls[j] j))
    (z := (junctionBalance ls base (j + 1), s',
      sideWord (configPieces u ls base ν' W' (j + 1))))
    hx pV pU hC hmid hU hU mV m₁ hb ?_ ?_ sD sU S (fun i hi => ?_) hi hA0 hE0
  · rw [wordCrossings_append, cz, Nat.add_zero, ew, eh]
    have : (layerStage ν' ls[j] j).hShift =
        -((wordCrossings (layerWord ν' ls[j] j) / 2 : ℕ) : ℤ) := rfl
    simp only [TowerStage.hShift, TowerStage.word] at this ⊢
    omega
  · rw [wordCrossings_append, cz, Nat.add_zero, ew, eq']
    have : (layerStage ν' ls[j] j).qShift =
        -((wordCrossings (layerWord ν' ls[j] j) / 2 : ℕ) : ℤ) := rfl
    simp only [TowerStage.qShift, TowerStage.word] at this ⊢
    omega
  · obtain ⟨⟨i₁, h₁, n₁, e₁, d₁⟩, i₂, h₂, n₂, e₂, d₂⟩ := hS i hi
    rw [(sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)] at d₁
    exact ⟨⟨i₁, h₁, n₁, e₁, d₁⟩, i₂, h₂, n₂, e₂,
      (d₂.of_wordMove mV.symm).cancel_crossings pV.after hC⟩

/-- **A dot below the upper junction**, for a segment with both ends there. -/
theorem IsWindowChange.birth_upperDot_death_ne_zero (hT : σ.tail.1 = j + 1)
    (hH : σ.head.1 = j + 1) (S : Finset ℕ)
    (hS : let P' := configPieces u ls base ν' W'
      ∀ i ∈ S, (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex K (sideBottoms (P' (j + 1))).sum (sideWord (P' (j + 1))))
          (.inl i) (.inl i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex K (sideBottoms (P' j)).sum
          (sideWord (P' j) ++ layerWord ν' l j)) (.inr i) (.inr i') e)
    {p : ℕ → ℤ} {s s' : ℤ}
    (hq : junctionBalance ls base j + junctionBalance ls base (j + 1) + (p j + p (j + 1)) =
      s + s' + 1)
    {hb : towerAfter m (configBlock u ls base ν W p l j) = c}
    (i : Fin (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum) (hi : (i : ℕ) ∈ S)
    (hA : towerAfter m (lowerStages s ls base ν' (configPieces u ls base ν' W') j l) =
      (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum)
    (hU : towerAfter (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum
      [(junctionBalance ls base (j + 1), s', sideWord (configPieces u ls base ν' W' (j + 1)))] = c)
    (hU' : towerAfter (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum
      [(junctionBalance ls base (j + 1), s' + 2, sideWord (configPieces u ls base ν' W' (j + 1)))] =
        c)
    {h₀ : towerAfter m (windowStages s s' ls base ν' (configPieces u ls base ν' W') j l) = c}
    {h₁ : towerAfter m
      (windowStages s (s' + 2) ls base ν' (configPieces u ls base ν' W') j l) = c}
    {A : towerArrow K m (configBlock u ls base ν W p l j) hb ⟶ towerArrow K m _ h₀}
    {E : towerArrow K m _ h₁ ⟶ towerArrow K m (configBlock u ls base ν W p l j) hb}
    (hA0 : A ≠ 0) (hE0 : E ≠ 0) :
    A ≫ extendBelow (B := [(junctionBalance ls base (j + 1), s',
          sideWord (configPieces u ls base ν' W' (j + 1)))])
        (B' := [(junctionBalance ls base (j + 1), s' + 2,
          sideWord (configPieces u ls base ν' W' (j + 1)))])
        (lowerStages s ls base ν' (configPieces u ls base ν' W') j l) hA hU hU' h₀ h₁
        (stageDot (junctionBalance ls base (j + 1)) s'
          (sideWord (configPieces u ls base ν' W' (j + 1))) hU
          (boundaryEquiv _ c (.inl i))) ≫ E ≠ 0 := by
  obtain ⟨U, V, C, D, eC, hC, pU, pV, m₁, mV, sU, sD⟩ :=
    h.exists_circle_normal (K := K) hp hl hm hmove hcirc hfree hb
  obtain ⟨l', hl', hσ⟩ := segmentAt_eq_some.1 h.segment
  obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  rw [normalCrossings_of_turn hσ (hT.trans hH.symm)] at eC
  subst eC
  simp only [List.append_nil] at m₁ mV
  have hcl : ∀ μ : ℕ × ℕ → ℕ, wordCrossings (layerWord μ ls[j] j) = 0 := fun μ =>
    wordCrossings_cableLayer_of_turn hσ (hT.trans hH.symm)
  have em' := (sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)
  obtain ⟨fA, aA⟩ := fits_sideWord (h.config'.isState.fits j hj.le)
  rw [em'] at fA aA
  have fxy := mV.fits_iff.2 pV.fits
  rw [fits_append] at fxy
  have hy : towerAfter (sideTops (configPieces u ls base ν' W' j)).sum
      [((layerStage ν' ls[j] j).hShift, (layerStage ν' ls[j] j).qShift,
        layerWord ν' ls[j] j)] = (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum :=
    (congrArg (wordAfter · (layerWord ν' ls[j] j)) aA).symm.trans hA
  have ay : wordAfter m (sideWord (configPieces u ls base ν' W' j) ++ layerWord ν' ls[j] j) =
      (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum := by
    rw [wordAfter_append, aA]
    exact hy
  have hxy : IsPlanarWord m _
      (sideWord (configPieces u ls base ν' W' j) ++ layerWord ν' ls[j] j) :=
    ⟨fits_append.2 ⟨fA, aA.symm ▸ fxy.1⟩, by
      rw [wordCrossings_append, wordCrossings_sideWord (h.config'.isState.planar j hj.le), hcl],
      ay⟩
  have hv : IsPlanarWord _ c (sideWord (configPieces u ls base ν' W' (j + 1))) :=
    ⟨(fits_sideWord (h.config'.isState.fits (j + 1) hj)).1,
      wordCrossings_sideWord (h.config'.isState.planar (j + 1) hj), hU⟩
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := p)
    (h.config.isState.layerSides hj)
  have c₂ := wordCrossings_sideWord (h.config.isState.planar j hj.le)
  have c₃ := wordCrossings_sideWord (h.config.isState.planar (j + 1) hj)
  have hc0 : wordCrossings (stagesWord (configBlock u ls base ν W p ls[j] j)) = 0 := by
    have c₁ := hcl ν
    simp [stagesWord, configBlock, stateStage, TowerStage.word, layerWord] at c₁ c₂ c₃ ⊢
    omega
  have hx0 : wordCrossings ((stateStage ls base (configPieces u ls base ν W) p j).word ++
      (layerStage ν ls[j] j).word ++
      (stateStage ls base (configPieces u ls base ν W) p (j + 1)).word) = 0 := by
    rw [← hc0]
    simp [stagesWord, configBlock]
  simp only [hx0] at sh sq
  have hD : HasSmoothing K m (sideWord (configPieces u ls base ν' W' j) ++
      layerWord ν' ls[j] j ++ sideWord (configPieces u ls base ν' W' (j + 1))) D 1 :=
    sD.of_wordMove_append (C := []) (by rw [wordCrossings_append, hxy.crossings, hv.crossings])
      (by rw [wordAfter_append, ay, hv.after]) hC
      (by simpa using WordMove.append_left fA (aA.symm ▸ mV))
  refine birth_dot_death_ne_zero_planar (X := configBlock u ls base ν W p ls[j] j)
    (x := (junctionBalance ls base j, s, sideWord (configPieces u ls base ν' W' j)))
    (y := ((layerStage ν' ls[j] j).hShift, (layerStage ν' ls[j] j).qShift,
      layerWord ν' ls[j] j)) hxy hv pU aA hy hA
    ((congrArg (towerAfter · _) hy).trans hU) ((congrArg (towerAfter · _) hy).trans hU')
    m₁ hc0 hb ?_ ?_ hD sU S (fun i hi => ?_) hi hA0 hE0
  · have c₁ := hcl ν
    have c₂ := hcl ν'
    simp only [stagesHShift, configBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      TowerStage.hShift, TowerStage.word, layerWord, stateStage, layerStage, TowerStage.balanced,
      wordCrossings]
      at sh c₁ c₂ ⊢
    omega
  · have c₁ := hcl ν
    have c₂ := hcl ν'
    simp only [stagesQShift, configBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      TowerStage.qShift, TowerStage.word, layerWord, stateStage, layerStage, TowerStage.balanced,
      wordCrossings]
      at sq c₁ c₂ ⊢
    omega
  · obtain ⟨d₁, i₂, h₂, n₂, e₂, d₂⟩ := hS i hi
    rw [em'] at d₂
    exact ⟨⟨i₂, h₂, n₂, e₂, d₂⟩, d₁⟩

/-- **A dot below the upper junction that slides through the layer** to a point of such a set
above the lower junction. -/
theorem IsWindowChange.birth_passedDot_death_ne_zero (S : Finset ℕ)
    (hS : let P' := configPieces u ls base ν' W'
      ∀ i ∈ S, (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex K (sideBottoms (P' j)).sum (sideWord (P' j))) (.inr i) (.inr i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex K (sideTops (P' j)).sum
          (layerWord ν' l j ++ sideWord (P' (j + 1)))) (.inl i) (.inl i') e)
    {p : ℕ → ℤ} {s s' : ℤ}
    (hq : junctionBalance ls base j + junctionBalance ls base (j + 1) + (p j + p (j + 1)) =
      s + s' + 1)
    {hb : towerAfter m (configBlock u ls base ν W p l j) = c}
    {i' : ℕ} (hi : i' ∈ S) (i : Fin (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum)
    {e : ℕ} (hd : SlidesPlaces (wordComplex K (sideTops (configPieces u ls base ν' W' j)).sum
      (layerWord ν' l j)) (.inl i') (.inr i) e)
    (hA : towerAfter m (lowerStages s ls base ν' (configPieces u ls base ν' W') j l) =
      (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum)
    (hU : towerAfter (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum
      [(junctionBalance ls base (j + 1), s', sideWord (configPieces u ls base ν' W' (j + 1)))] = c)
    (hU' : towerAfter (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum
      [(junctionBalance ls base (j + 1), s' + 2, sideWord (configPieces u ls base ν' W' (j + 1)))] =
        c)
    {h₀ : towerAfter m (windowStages s s' ls base ν' (configPieces u ls base ν' W') j l) = c}
    {h₁ : towerAfter m
      (windowStages s (s' + 2) ls base ν' (configPieces u ls base ν' W') j l) = c}
    {A : towerArrow K m (configBlock u ls base ν W p l j) hb ⟶ towerArrow K m _ h₀}
    {E : towerArrow K m _ h₁ ⟶ towerArrow K m (configBlock u ls base ν W p l j) hb}
    (hA0 : A ≠ 0) (hE0 : E ≠ 0) :
    A ≫ extendBelow (B := [(junctionBalance ls base (j + 1), s',
          sideWord (configPieces u ls base ν' W' (j + 1)))])
        (B' := [(junctionBalance ls base (j + 1), s' + 2,
          sideWord (configPieces u ls base ν' W' (j + 1)))])
        (lowerStages s ls base ν' (configPieces u ls base ν' W') j l) hA hU hU' h₀ h₁
        (stageDot (junctionBalance ls base (j + 1)) s'
          (sideWord (configPieces u ls base ν' W' (j + 1))) hU
          (boundaryEquiv _ c (.inl i))) ≫ E ≠ 0 := by
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨-, aA⟩ := fits_sideWord (h.config'.isState.fits j hj.le)
  rw [(sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)] at aA
  have hy : towerAfter (sideTops (configPieces u ls base ν' W' j)).sum
      [((layerStage ν' l j).hShift, (layerStage ν' l j).qShift, layerWord ν' l j)] =
        (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum :=
    (congrArg (wordAfter · (layerWord ν' l j)) aA).symm.trans hA
  obtain ⟨z, z', hz, hz', he⟩ := hd.exists_stageDot (h := (layerStage ν' l j).hShift)
    (q := (layerStage ν' l j).qShift) (hw := hy)
  rw [← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  rcases z with z | z <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq] at hz
  obtain rfl : z' = .inr i := place_injective (hz'.trans (by simp))
  have hu : towerAfter (sideTops (configPieces u ls base ν' W' j)).sum
      (upperStages s' ls base ν' (configPieces u ls base ν' W') j l) = c :=
    (congrArg (towerAfter · _) hy).trans hU
  have hs₂ : towerAfter m
      (windowStages (s + 2) s' ls base ν' (configPieces u ls base ν' W') j l) = c :=
    (congrArg (towerAfter · _) aA).trans hu
  have hsum := blockDot_pass (hₓ := junctionBalance ls base j) (qx := s) (qz := s')
    (hz := junctionBalance ls base (j + 1)) aA hy hU
    hu ((congrArg (towerAfter · _) hy).trans hU') hA h₀ hs₂ h₁ he
  intro hzero
  refine h.birth_lowerDot_death_ne_zero hp hl hm hmove hcirc hfree S hS hq z (hz ▸ hi) aA aA
    hu hA0 (E := (blockShiftIso aA hy hU hu ((congrArg (towerAfter · _) hy).trans hU') hs₂ h₁).hom
      ≫ E)
    (fun e => hE0 ((cancel_epi (blockShiftIso aA hy hU hu _ hs₂ h₁).hom).1
      (e.trans Limits.comp_zero.symm))) ?_
  rw [reassoc_of% hsum, Linear.smul_comp, Linear.comp_smul, hzero, smul_zero]

variable {p : ℕ → ℤ} {b : ℕ} {i : ℕ}
  {hT₀ : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') p) = b}

/-- **Two successive dots above the lower junction**, at a point of a set closed under the slides
of the two sides, are lifts of maps of the window that compose to zero and survive between
nonzero births and deaths. -/
theorem IsWindowChange.exists_blockDots_ne_zero_below (hbase : base none = 1) (S : Finset ℕ)
    (hS : let P' := configPieces u ls base ν' W'
      ∀ i ∈ S, (∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces
          (wordComplex K (sideBottoms (P' j)).sum (sideWord (P' j))) (.inr i) (.inr i') e) ∧
        ∃ i' ∈ S, i' ≠ i ∧ ∃ e, SlidesPlaces (wordComplex K (sideTops (P' j)).sum
          (layerWord ν' l j ++ sideWord (P' (j + 1)))) (.inl i) (.inl i') e)
    (hi : i ∈ S)
    {hT₁ : towerAfter u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (bumpShift p j)) = b}
    {hT₂ : towerAfter u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (bumpShift (bumpShift p j) j)) = b}
    (hb₀ : towerAfter m (configBlock u ls base ν' W' p l j) = c)
    (hb₁ : towerAfter m (configBlock u ls base ν' W' (bumpShift p j) l j) = c)
    (hb₂ : towerAfter m (configBlock u ls base ν' W' (bumpShift (bumpShift p j) j) l j) = c)
    {f : towerArrow K u.length _ hT₀ ⟶ towerArrow K u.length _ hT₁}
    {f' : towerArrow K u.length _ hT₁ ⟶ towerArrow K u.length _ hT₂}
    (hf : IsLevelDot j (.inr i) f) (hf' : IsLevelDot j (.inr i) f') :
    let X := fun q => configBlock u ls base ν W q l j
    ∃ (g : towerArrow K m _ hb₀ ⟶ towerArrow K m _ hb₁)
      (g' : towerArrow K m _ hb₁ ⟶ towerArrow K m _ hb₂),
      IsLift (2 * j) g f ∧ IsLift (2 * j) g' f' ∧ g ≫ g' = 0 ∧
      (∀ q, q j + q (j + 1) = p j + p (j + 1) + 1 → ∀ (hX : towerAfter m (X q) = c)
        (a : towerArrow K m (X q) hX ⟶ towerArrow K m _ hb₀)
        (e : towerArrow K m _ hb₁ ⟶ towerArrow K m (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ g ≫ e ≠ 0) ∧
      (∀ q, q j + q (j + 1) = p j + p (j + 1) + 3 → ∀ (hX : towerAfter m (X q) = c)
        (a : towerArrow K m (X q) hX ⟶ towerArrow K m _ hb₁)
        (e : towerArrow K m _ hb₂ ⟶ towerArrow K m (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ g' ≫ e ≠ 0) := by
  intro X
  obtain ⟨pre, post, L⟩ := exists_isLayerWindow hT₀ h.config'.isState hbase hl
  obtain ⟨pre', post', L'⟩ := exists_isLayerWindow hT₁ h.config'.isState hbase hl
  obtain ⟨y, hy, hg⟩ := L.lift_below hf
  obtain ⟨y', hy', hg'⟩ := L'.lift_below hf'
  rcases y with y | y <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inr.injEq] at hy
  obtain rfl : y' = .inr y := place_injective (hy'.trans (by simp [hy]))
  set s := junctionBalance ls base j + p j with hs
  rw [show junctionBalance ls base j + bumpShift p j j = s + 2 by simp [bumpShift, s, add_assoc]]
    at hg'
  rw [show junctionBalance ls base (j + 1) + bumpShift p j (j + 1) =
    junctionBalance ls base (j + 1) + p (j + 1) by simp [bumpShift]] at hg'
  have em : (sideBottoms (configPieces u ls base ν' W' j)).sum = m :=
    (sum_sideBottoms_config h.config' (List.getElem?_eq_some_iff.1 hl).1).trans
      (h.outside_eq.1 ▸ hm)
  subst em
  refine exists_lifts_congr_between X _ _ j rfl ?_ ?_ ?_ hg hg' ?_ ?_ ?_
  · rfl
  · simp [configBlock, stateStage, bumpShift, s, add_assoc]
  · simp [configBlock, stateStage, bumpShift, s, add_assoc]
  · refine (extendAbove_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [stageDot_self]
    simp [extendAbove]
  all_goals
    intro q hq hX a e ha he
    exact h.birth_lowerDot_death_ne_zero hp hl hm hmove hcirc hfree S hS (by omega) y
      (hy ▸ hi) _ _ _ ha he

omit hp hmove hcirc hfree in
/-- **Two successive dots below the upper junction**, at a point whose dot survives between
nonzero births and deaths, as maps of the window. -/
theorem IsWindowChange.exists_blockDots_ne_zero_above (hbase : base none = 1)
    (hdot : ∀ (y : Fin (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum), (y : ℕ) = i →
      ∀ (q : ℕ → ℤ) (s s' : ℤ),
      junctionBalance ls base j + junctionBalance ls base (j + 1) + (q j + q (j + 1)) =
        s + s' + 1 →
      ∀ (hb : towerAfter m (configBlock u ls base ν W q l j) = c)
        (hA : towerAfter m (lowerStages s ls base ν' (configPieces u ls base ν' W') j l) =
          (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum)
        (hU : towerAfter (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum
          [(junctionBalance ls base (j + 1), s',
            sideWord (configPieces u ls base ν' W' (j + 1)))] = c)
        (hU' : towerAfter (sideBottoms (configPieces u ls base ν' W' (j + 1))).sum
          [(junctionBalance ls base (j + 1), s' + 2,
            sideWord (configPieces u ls base ν' W' (j + 1)))] = c)
        (h₀ : towerAfter m (windowStages s s' ls base ν' (configPieces u ls base ν' W') j l) = c)
        (h₁ : towerAfter m
          (windowStages s (s' + 2) ls base ν' (configPieces u ls base ν' W') j l) = c)
        (A : towerArrow K m (configBlock u ls base ν W q l j) hb ⟶ towerArrow K m _ h₀)
        (E : towerArrow K m _ h₁ ⟶ towerArrow K m (configBlock u ls base ν W q l j) hb),
      A ≠ 0 → E ≠ 0 → A ≫ extendBelow (B := [(junctionBalance ls base (j + 1), s',
          sideWord (configPieces u ls base ν' W' (j + 1)))])
        (B' := [(junctionBalance ls base (j + 1), s' + 2,
          sideWord (configPieces u ls base ν' W' (j + 1)))])
        (lowerStages s ls base ν' (configPieces u ls base ν' W') j l) hA hU hU' h₀ h₁
        (stageDot (junctionBalance ls base (j + 1)) s'
          (sideWord (configPieces u ls base ν' W' (j + 1))) hU
          (boundaryEquiv _ c (.inl y))) ≫ E ≠ 0)
    {hT₁ : towerAfter u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (bumpShift p (j + 1))) = b}
    {hT₂ : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W')
      (bumpShift (bumpShift p (j + 1)) (j + 1))) = b}
    (hb₀ : towerAfter m (configBlock u ls base ν' W' p l j) = c)
    (hb₁ : towerAfter m (configBlock u ls base ν' W' (bumpShift p (j + 1)) l j) = c)
    (hb₂ : towerAfter m
      (configBlock u ls base ν' W' (bumpShift (bumpShift p (j + 1)) (j + 1)) l j) = c)
    {f : towerArrow K u.length _ hT₀ ⟶ towerArrow K u.length _ hT₁}
    {f' : towerArrow K u.length _ hT₁ ⟶ towerArrow K u.length _ hT₂}
    (hf : IsLevelDot (j + 1) (.inl i) f) (hf' : IsLevelDot (j + 1) (.inl i) f') :
    let X := fun q => configBlock u ls base ν W q l j
    ∃ (g : towerArrow K m _ hb₀ ⟶ towerArrow K m _ hb₁)
      (g' : towerArrow K m _ hb₁ ⟶ towerArrow K m _ hb₂),
      IsLift (2 * j) g f ∧ IsLift (2 * j) g' f' ∧ g ≫ g' = 0 ∧
      (∀ q, q j + q (j + 1) = p j + p (j + 1) + 1 → ∀ (hX : towerAfter m (X q) = c)
        (a : towerArrow K m (X q) hX ⟶ towerArrow K m _ hb₀)
        (e : towerArrow K m _ hb₁ ⟶ towerArrow K m (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ g ≫ e ≠ 0) ∧
      (∀ q, q j + q (j + 1) = p j + p (j + 1) + 3 → ∀ (hX : towerAfter m (X q) = c)
        (a : towerArrow K m (X q) hX ⟶ towerArrow K m _ hb₁)
        (e : towerArrow K m _ hb₂ ⟶ towerArrow K m (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ g' ≫ e ≠ 0) := by
  intro X
  obtain ⟨pre, post, L⟩ := exists_isLayerWindow hT₀ h.config'.isState hbase hl
  obtain ⟨pre', post', L'⟩ := exists_isLayerWindow hT₁ h.config'.isState hbase hl
  obtain ⟨y, hy, hg⟩ := L.lift_above hf
  obtain ⟨y', hy', hg'⟩ := L'.lift_above hf'
  rcases y with y | y <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq] at hy
  obtain rfl : y' = .inl y := place_injective (hy'.trans (by simp [hy]))
  set s := junctionBalance ls base (j + 1) + p (j + 1) with hs
  rw [show junctionBalance ls base (j + 1) + bumpShift p (j + 1) (j + 1) = s + 2 by
    simp [bumpShift, s, add_assoc]] at hg'
  rw [show junctionBalance ls base j + bumpShift p (j + 1) j =
    junctionBalance ls base j + p j by simp [bumpShift]] at hg'
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
  have em : (sideBottoms (configPieces u ls base ν' W' j)).sum = m :=
    (sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)
  subst em
  obtain rfl : c = (sideTops (configPieces u ls base ν' W' (j + 1))).sum :=
    hb₀.symm.trans (L.towerAfter_window _ _)
  refine exists_lifts_congr_between X _ _ j rfl ?_ ?_ ?_ hg hg' ?_ ?_ ?_
  · rfl
  · simp [configBlock, stateStage, bumpShift, s, add_assoc]
  · simp [configBlock, stateStage, bumpShift, s, add_assoc]
  · refine (extendBelow_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [stageDot_self]
    simp [extendBelow]
  · exact fun q hq hX a e ha he => hdot y hy q (junctionBalance ls base j + p j) s (by omega)
      hX _ _ _ _ _ a e ha he
  · exact fun q hq hX a e ha he => hdot y hy q (junctionBalance ls base j + p j) (s + 2) (by omega)
      hX _ _ _ _ _ a e ha he

end FoamCat

end
