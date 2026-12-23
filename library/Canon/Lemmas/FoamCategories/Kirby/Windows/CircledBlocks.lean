/-
Blocks of a layer with circles in the words through its segments.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.LayerCongr
import Canon.Lemmas.FoamCategories.Kirby.States.StateTower
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleRetraction

/-!
# Circles through the segments of a block

Small circles may be put into the words through several segments of a block, in any words: the
normal form gets as many.  With one circle at most the change is made by a map with a retraction;
with any number it is free on one if the first block has no circle.

## Main definitions

* `FoamCat.CircledSegments`: circles put into the words through segments.

## Main results

* `FoamCat.CircledSegments.normal`: the normal forms.
* `FoamCat.exists_retraction_sideBlocks`: a map with a retraction.
* `FoamCat.hasFreeHom_circledBlocks`: free classes of maps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- Circles put in and then further circles. -/
theorem CirclesIn.trans {n d e : ℕ} {u v w : List PlanarPiece} (h : CirclesIn n u v d)
    (h' : CirclesIn n v w e) : CirclesIn n u w (d + e) := by
  induction h' with
  | refl => exact h
  | insert _ hj ih => exact ih.insert hj

/-- The list `T'` is `T` with `d` small circles put into some of its words. -/
inductive CircledSegments (T : List (ℕ × List PlanarPiece)) :
    List (ℕ × List PlanarPiece) → ℕ → Prop
  | refl : CircledSegments T T 0
  | put {T₁ T₃ : List (ℕ × List PlanarPiece)} {a d e : ℕ} {v w : List PlanarPiece} :
      CircledSegments T (T₁ ++ (a, v) :: T₃) d → CirclesIn a v w e →
        CircledSegments T (T₁ ++ (a, w) :: T₃) (d + e)

variable {r d : ℕ} {T T' : List (ℕ × List PlanarPiece)}

/-- **The normal form gets the circles.** -/
theorem CircledSegments.normal (h : CircledSegments T T' d) (hT : IsSide T) (L : TangleLayer r) :
    IsSide T' ∧ normalBottom L T' = normalBottom L T ∧
      normalCrossings L T' = normalCrossings L T ∧
      CirclesIn (normalBottom L T) (sideWord (normalPieces L T)) (sideWord (normalPieces L T'))
        d := by
  induction h with
  | refl => exact ⟨hT, rfl, rfl, .refl⟩
  | @put T₁ T₃ a d e v w _ hw ih =>
    obtain ⟨hS, hb, hc, hU⟩ := ih
    obtain ⟨b', c', U'⟩ := hw.exists_layerNormal (L := L) hS
    obtain ⟨h₁, h₃⟩ := IsSide.append_iff.1 hS
    refine ⟨IsSide.append_iff.2 ⟨h₁, fun z hz => ?_⟩, b'.trans hb, c'.trans hc,
      hU.trans (hb ▸ U')⟩
    rcases List.mem_cons.1 hz with rfl | hz
    exacts [(hw.spec (h₃ (a, v) List.mem_cons_self)).1, h₃ z (List.mem_cons_of_mem _ hz)]

variable {k : Type} [CommRing k] [Nontrivial k] {n c j : ℕ} {l : TangleLayer r}
  {μ μ' : ℕ × ℕ → ℕ} {A A' C C' : List (ℕ × List PlanarPiece)} {hx qx hz qz hx' qx' hz' qz' : ℤ}

/-- The words of two blocks: their normal forms. -/
theorem exists_circledNormal (h : IsLayerSides l (fun s => μ (j, s)) A C)
    (h' : IsLayerSides l (fun s => μ' (j, s)) A' C') (hn : (sideBottoms A).sum = n)
    (hn' : (sideBottoms A').sum = n) (hc : CircledSegments (layerThrough l A C) T d)
    (hT : SideMove T (layerThrough l A' C')) :
    IsSide (layerThrough l A C) ∧ normalBottom l (layerThrough l A C) = n ∧
      ∃ U' : List PlanarPiece,
      CirclesIn n (sideWord (normalPieces l (layerThrough l A C))) U' d ∧
      WordMove n (sideWord A ++ (layerStage μ l j).word ++ sideWord C)
        (sideWord (normalPieces l (layerThrough l A C)) ++
          normalCrossings l (layerThrough l A C)) ∧
      WordMove n (sideWord A' ++ (layerStage μ' l j).word ++ sideWord C')
        (U' ++ normalCrossings l (layerThrough l A C)) := by
  have he : ∀ ν : ℕ × ℕ → ℕ, ∀ t < segmentCount l, (((layerSegments l j)[t]?).elim [] fun σ =>
      parallelStrands (ν (j, t)) σ.strand).length = ν (j, t) := fun ν t ht =>
    length_layerParallels (μ := ν) (segmentCount_eq l j ▸ ht)
  obtain ⟨m, hs, hb⟩ := wordMove_layerNormal h (he μ)
  obtain ⟨m', hs', -⟩ := wordMove_layerNormal h' (he μ')
  obtain ⟨-, hbot, hcr, hU⟩ := hc.normal hs l
  have hb' := hb.trans hn
  rw [hb'] at hbot hU
  refine ⟨hs, hb', _, hU, ?_, ?_⟩
  · rw [← hn]
    exact m
  · have hc' := (hT.layerNormal (l := l) hs').symm
    rw [hbot] at hc'
    rw [← hcr]
    exact (hn' ▸ m').trans hc'

variable (h : IsLayerSides l (fun s => μ (j, s)) A C)
  (h' : IsLayerSides l (fun s => μ' (j, s)) A' C') (hn : (sideBottoms A).sum = n)
  (hn' : (sideBottoms A').sum = n) (hc : CircledSegments (layerThrough l A C) T d)
  (hT : SideMove T (layerThrough l A' C'))
  (hb : towerAfter n [(hx, qx, sideWord A), layerStage μ l j, (hz, qz, sideWord C)] = c)
  (hb' : towerAfter n [(hx', qx', sideWord A'), layerStage μ' l j, (hz', qz', sideWord C')] = c)
  (hh : hx + hz = hx' + hz') (hq : qx + qz = qx' + qz' + (d : ℤ))

include h h' hn hn' hc hT hb hb' hh hq

omit hb hb' in
/-- The shifts and the crossings of the two blocks. -/
theorem shift_circledBlocks :
    let x : List TowerStage := [(hx, qx, sideWord A), layerStage μ l j, (hz, qz, sideWord C)]
    let y : List TowerStage :=
      [(hx', qx', sideWord A'), layerStage μ' l j, (hz', qz', sideWord C')]
    2 * stagesHShift x + wordCrossings (stagesWord x) =
        2 * stagesHShift y + wordCrossings (stagesWord y) ∧
      stagesQShift x - stagesQShift y - (stagesHShift x - stagesHShift y) = (d : ℤ) := by
  intro x y
  obtain ⟨hs, hN, U', hU, m, m'⟩ := exists_circledNormal h h' hn hn' hc hT
  obtain ⟨-, -, hcr⟩ := hU.spec (hN ▸ (fits_sideWord (isSide_normalPieces hs)).1)
  obtain ⟨e, he, -⟩ := m.exists_isShiftEquiv (k := ℤ)
  obtain ⟨e', he', -⟩ := m'.exists_isShiftEquiv (k := ℤ)
  have hy : ∀ ν : ℕ × ℕ → ℕ,
      (layerStage ν l j).hShift = -((wordCrossings (layerStage ν l j).word / 2 : ℕ) : ℤ) ∧
        (layerStage ν l j).qShift = -((wordCrossings (layerStage ν l j).word / 2 : ℕ) : ℤ) :=
    fun _ => ⟨rfl, rfl⟩
  obtain ⟨y₁, y₂⟩ := hy μ
  obtain ⟨y₃, y₄⟩ := hy μ'
  simp only [TowerStage.hShift, TowerStage.qShift, TowerStage.word] at y₁ y₂ y₃ y₄ he he'
  simp [x, y, stagesWord, stagesHShift, stagesQShift, TowerStage.word, TowerStage.hShift,
    TowerStage.qShift, wordCrossings_sideWord h.planar_below, wordCrossings_sideWord h.planar_above,
    wordCrossings_sideWord h'.planar_below, wordCrossings_sideWord h'.planar_above,
    y₁, y₂, y₃, y₄] at he he' ⊢
  omega

/-- **One circle at most: a map with a retraction.** -/
theorem exists_retraction_sideBlocks (hd : d ≤ 1) :
    ∃ (f : towerArrow k n _ hb ⟶ towerArrow k n _ hb')
      (g : towerArrow k n _ hb' ⟶ towerArrow k n _ hb), f ≫ g = 𝟙 _ := by
  obtain ⟨-, -, U', hU, m, m'⟩ := exists_circledNormal h h' hn hn' hc hT
  obtain ⟨s₁, s₂⟩ := shift_circledBlocks h h' hn hn' hc hT hh hq
  exact exists_retraction_circles hd hU (C := normalCrossings l (layerThrough l A C))
    (IsotopyMove.of_wordMove (by simpa [stagesWord, TowerStage.word] using m))
    (IsotopyMove.of_wordMove (by simpa [stagesWord, TowerStage.word] using m'))
    hb hb' s₁ (Or.inl s₂)

/-- **From a block without circle the classes are free on one.** -/
theorem hasFreeHom_circledBlocks (hfree : ∀ p ∈ layerThrough l A C, IsCapsCups p.1 p.2) :
    HasFreeHom (k := k) (towerArrow k n _ hb) (towerArrow k n _ hb') := by
  obtain ⟨hs, hN, U', hU, m, m'⟩ := exists_circledNormal h h' hn hn' hc hT
  obtain ⟨s₁, s₂⟩ := shift_circledBlocks h h' hn hn' hc hT hh hq
  obtain ⟨c₁, hv⟩ := normalPieces_spec (l := l) (by simp [layerThrough]) hfree hs
  rw [hN] at c₁ hv
  obtain ⟨b, D, hD⟩ := c₁.exists_hasSmoothing k
  rw [hD.wordAfter_eq] at hv
  have hD' := hU.hasSmoothing (hN ▸ (fits_sideWord (isSide_normalPieces hs)).1) hD
  refine hasFreeHom_stages (k := k) (δ := (d : ℤ)) (IsStepWord.isFreePair
    ⟨b, _, U', _, D, D, 0, d, hv, ?_, ?_, hD, by simpa using hD',
      by simpa using isApart_birth D 0 d⟩) hb hb' s₁ s₂
  · simpa [stagesWord, TowerStage.word] using m
  · simpa [stagesWord, TowerStage.word] using m'

end FoamCat

end
