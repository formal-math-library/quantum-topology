/-
Slides beside junctions that hold cups in stages of their own.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledSlides

/-!
# Slides beside stacked junctions

Where the two junctions at a cut are each a junction stacked with a stage of cups or caps, the
tower changes by three isomorphisms of windows into the one with these stages in the middle word.
The changes exist for any such cut, and an isomorphism of windows on either side of the middle,
carried back along them, is one of the stacked towers.  This is how a turnback passes the cup of
another component that waits in a junction at a band.

## Main definitions

* `FoamCat.StackedCut`: the stages.
* `FoamCat.StackedCut.Fits`: their words and shifts agree.
* `FoamCat.StackedCut.IsIso`: the three changes.

## Main results

* `FoamCat.StackedCut.exists_isIso`: the changes exist.
* `FoamCat.StackedCut.exists_slide`: **slides**.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- The stages at a cut whose junctions are stacked with stages of their own. -/
structure StackedCut where
  /-- The junction below. -/
  lower : TowerStage
  /-- The junction below with the stage above it. -/
  lowerStacked : TowerStage
  /-- The stage between the junction below and the middle. -/
  below : TowerStage
  /-- The middle stage. -/
  middle : TowerStage
  /-- The middle stage with the stages beside it. -/
  joined : TowerStage
  /-- The stage between the middle and the junction above. -/
  above : TowerStage
  /-- The junction above with the stage below it. -/
  upperStacked : TowerStage
  /-- The junction above. -/
  upper : TowerStage

namespace StackedCut

variable (C : StackedCut)

/-- The three stages of the stacked tower. -/
def stacked : List TowerStage := [C.lowerStacked, C.middle, C.upperStacked]

/-- The three stages with the middle joined. -/
def merged : List TowerStage := [C.lower, C.joined, C.upper]

/-- **The words and shifts agree**, between `m` and `c` strands. -/
def Fits (m c : ℕ) : Prop :=
  ∃ p p₁ p₂ p₃ : ℕ, IsPlanarWord m p C.lower.word ∧ IsPlanarWord m p₁ C.lowerStacked.word ∧
    IsPlanarWord p p₁ C.below.word ∧ IsPlanarWord p₁ p₂ C.middle.word ∧
    IsPlanarWord p p₃ C.joined.word ∧ IsPlanarWord p₂ p₃ C.above.word ∧
    IsPlanarWord p₂ c C.upperStacked.word ∧ IsPlanarWord p₃ c C.upper.word ∧
    WordMove m C.lowerStacked.word (C.lower.word ++ C.below.word) ∧
    WordMove p₂ C.upperStacked.word (C.above.word ++ C.upper.word) ∧
    WordMove p (C.below.word ++ C.middle.word ++ C.above.word) C.joined.word ∧
    C.lowerStacked.hShift = C.lower.hShift + C.below.hShift ∧
    C.lowerStacked.qShift = C.lower.qShift + C.below.qShift ∧
    C.upperStacked.hShift = C.above.hShift + C.upper.hShift ∧
    C.upperStacked.qShift = C.above.qShift + C.upper.qShift ∧
    C.below.hShift + C.middle.hShift + C.above.hShift = C.joined.hShift ∧
    C.below.qShift + C.middle.qShift + C.above.qShift = C.joined.qShift

variable {k : Type} [CommRing k] {n b : ℕ} {S S' R R' pre post pre' post' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hR : towerAfter n R = b}
  {hR' : towerAfter n R' = b}

/-- **The three changes**: each junction leaves its stage, and the two join the middle. -/
def IsIso (pre post : List TowerStage)
    (κ : towerArrow k n S hS ⟶ towerArrow k n R hR) : Prop :=
  ∃ (h₁ : towerAfter n (pre ++ ([C.lower, C.below, C.middle, C.upperStacked] ++ post)) = b)
    (h₂ : towerAfter n (pre ++ ([C.lower, C.below, C.middle, C.above, C.upper] ++ post)) = b)
    (A : towerArrow k n S hS ⟶ towerArrow k n _ h₁)
    (B : towerArrow k n _ h₁ ⟶ towerArrow k n _ h₂)
    (D : towerArrow k n _ h₂ ⟶ towerArrow k n R hR),
    S = pre ++ (C.stacked ++ post) ∧ R = pre ++ (C.merged ++ post) ∧
    IsWindowIso pre.length 1 2 A ∧ IsWindowIso (pre.length + 3) 1 2 B ∧
    IsWindowIso (pre.length + 1) 3 1 D ∧ κ = A ≫ B ≫ D

/-- The three changes together change the three stages at the cut. -/
theorem IsIso.isWindowIso {κ : towerArrow k n S hS ⟶ towerArrow k n R hR}
    (hκ : C.IsIso pre post κ) : IsWindowIso pre.length 3 3 κ := by
  obtain ⟨h₁, h₂, A, B, D, eS, -, hA, hB, hD, rfl⟩ := hκ
  exact (hA.widen (lo := pre.length) (L := 3) (L' := 4) le_rfl (by omega)
    (by simp [eS, stacked]) (by omega)).comp ((hB.widen (lo := pre.length) (L := 4)
      (L' := 5) (by omega) (by omega) (by simp) (by omega)).comp
      (hD.widen (lo := pre.length) (L := 5) (L' := 3) (by omega) (by omega)
        (by simp) (by omega)))

/-- **The changes exist.** -/
theorem exists_isIso {m c : ℕ} (hC : C.Fits m c) (eS : S = pre ++ (C.stacked ++ post))
    (eR : R = pre ++ (C.merged ++ post)) (hpre : towerAfter n pre = m) :
    ∃ κ : towerArrow k n S hS ⟶ towerArrow k n R hR, C.IsIso pre post κ := by
  obtain ⟨p, p₁, p₂, p₃, pX, pXs, pt₀, pγ, pγ', pt₁, pZs, pZ, w₀, w₁, w₂, a₀, b₀, a₁, b₁, a₂,
    b₂⟩ := hC
  have one : ∀ {x y : ℕ} {s : TowerStage}, IsPlanarWord x y s.word → towerAfter x [s] = y :=
    fun hs => hs.after
  have hlo : towerAfter m [C.lower, C.below] = p₁ :=
    towerAfter_window (B := [C.lower]) (one pX) (post := [C.below]) (one pt₀)
  have hhi : towerAfter p₂ [C.above, C.upper] = c :=
    towerAfter_window (B := [C.above]) (one pt₁) (post := [C.upper]) (one pZ)
  have h4 : towerAfter m [C.lower, C.below, C.middle, C.upperStacked] = c :=
    towerAfter_window (B := [C.lower, C.below]) hlo
      (towerAfter_window (B := [C.middle]) (one pγ) (one pZs))
  have h5 : towerAfter m [C.lower, C.below, C.middle, C.above, C.upper] = c :=
    towerAfter_window (B := [C.lower, C.below]) hlo
      (towerAfter_window (B := [C.middle]) (one pγ) hhi)
  have h3 : towerAfter m [C.lowerStacked, C.middle, C.upperStacked] = c :=
    towerAfter_window (B := [C.lowerStacked]) (one pXs)
      (towerAfter_window (B := [C.middle]) (one pγ) (one pZs))
  have hpost : towerAfter c post = b := by
    have := hS
    rwa [eS, stacked, towerAfter_append, hpre, towerAfter_append, h3] at this
  have h₁ : towerAfter n (pre ++ ([C.lower, C.below, C.middle, C.upperStacked] ++ post)) = b :=
    towerAfter_window hpre (towerAfter_window h4 hpost)
  have h₂ : towerAfter n (pre ++ ([C.lower, C.below, C.middle, C.above, C.upper] ++ post)) = b :=
    towerAfter_window hpre (towerAfter_window h5 hpost)
  have := pXs.crossings; have := pX.crossings; have := pt₀.crossings; have := pγ.crossings
  have := pγ'.crossings; have := pt₁.crossings; have := pZs.crossings; have := pZ.crossings
  obtain ⟨A, hA⟩ := exists_windowIso (k := k) (hS := hS) (hS' := h₁) (B := [C.lowerStacked])
    (B' := [C.lower, C.below]) (one pXs) hlo (.of_wordMove (by simpa [stagesWord] using w₀))
    (by simp [stagesHShift, stagesWord, *])
    (by simp [stagesHShift, stagesQShift, *])
    (pre := pre) (post := [C.middle, C.upperStacked] ++ post) (by simp [eS, stacked]) (by simp)
    hpre (towerAfter_window (B := [C.middle, C.upperStacked])
      (towerAfter_window (B := [C.middle]) (one pγ) (one pZs)) hpost)
  obtain ⟨B, hB⟩ := exists_windowIso (k := k) (hS := h₁) (hS' := h₂) (B := [C.upperStacked])
    (B' := [C.above, C.upper]) (one pZs) hhi (.of_wordMove (by simpa [stagesWord] using w₁))
    (by simp [stagesHShift, stagesWord, *])
    (by simp [stagesHShift, stagesQShift, *])
    (pre := pre ++ [C.lower, C.below, C.middle]) (post := post) (by simp) (by simp)
    (by rw [towerAfter_append, hpre]
        exact towerAfter_window (B := [C.lower, C.below]) hlo (one pγ))
    hpost
  obtain ⟨D, hD⟩ := exists_windowIso (k := k) (hS := h₂) (hS' := hR)
    (B := [C.below, C.middle, C.above]) (B' := [C.joined])
    (towerAfter_window (B := [C.below]) (one pt₀)
      (towerAfter_window (B := [C.middle]) (one pγ) (one pt₁))) (one pγ')
    (.of_wordMove (by simpa [stagesWord] using w₂))
    (by simp [stagesHShift, stagesWord, wordCrossings_append, *]; omega)
    (by simp [stagesHShift, stagesQShift]; omega)
    (pre := pre ++ [C.lower]) (post := [C.upper] ++ post) (by simp) (by simp [eR, merged])
    (by rw [towerAfter_append, hpre]; exact one pX)
    (towerAfter_window (B := [C.upper]) (one pZ) hpost)
  simp only [List.length_cons, List.length_nil, List.length_append] at hA hB hD
  exact ⟨A ≫ B ≫ D, h₁, h₂, A, B, D, eS, eR, hA, hB, hD, rfl⟩

variable {C} {C' : StackedCut}

/-- **Slides**: an isomorphism of three stages on one side of the middle, carried back along the
changes. -/
theorem exists_slide {κ : towerArrow k n S hS ⟶ towerArrow k n R hR}
    {κ₀ : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'}
    (hκ : C.IsIso pre post κ) (hκ₀ : C'.IsIso pre' post' κ₀) (hl : pre'.length = pre.length)
    (hmid : C'.below = C.below ∧ C'.middle = C.middle ∧ C'.above = C.above) {pos : ℕ}
    (hpos : pos + 3 ≤ pre.length + 1 ∨ pre.length + 2 ≤ pos)
    (hlo : pos + 3 ≠ pre.length + 1 → C'.lower = C.lower ∧ C'.lowerStacked = C.lowerStacked)
    (hhi : pos ≠ pre.length + 2 → C'.upper = C.upper ∧ C'.upperStacked = C.upperStacked)
    {φ : towerArrow k n R hR ⟶ towerArrow k n R' hR'} (hφ : IsWindowIso pos 3 3 φ) :
    ∃ (u : towerArrow k n S hS ⟶ towerArrow k n S' hS')
      (κ' : towerArrow k n S' hS' ⟶ towerArrow k n R' hR'),
      IsWindowIso pos 3 3 u ∧ C'.IsIso pre' post' κ' ∧ u ≫ κ' = κ ≫ φ := by
  obtain ⟨h₁', h₂', A₀, B₀, D₀, eS', eR', hA₀, hB₀, hD₀, -⟩ := hκ₀
  obtain ⟨h₁, h₂, A, B, D, eS, eR, hA, hB, hD, rfl⟩ := hκ
  obtain ⟨e₀, eγ, e₁⟩ := hmid
  rw [hl] at hA₀ hB₀ hD₀
  obtain ⟨el, ehi, out⟩ := hφ.outside
  rw [eR, eR'] at el out
  rw [eR] at ehi
  simp only [merged, List.length_append, List.length_cons, List.length_nil, hl] at el ehi
  have key : ∀ {Δ Δ' : List TowerStage} {pos₁ : ℕ}, Δ'.length = Δ.length →
      (pos + 3 ≤ pre.length + 1 ∧ pos₁ = pos ∨
        pre.length + 2 ≤ pos ∧ pos₁ + 3 = pos + Δ.length) →
      pos₁ + 3 ≤ pre.length + Δ.length + post.length →
      (∀ t, t < Δ.length → pre.length + t < pos₁ ∨ pos₁ + 3 ≤ pre.length + t →
        Δ[t]? = Δ'[t]?) →
      ∃ (A₁ Q₁ : List TowerStage) (a₁ b₁ c₁ a₂ b₂ c₂ : TowerStage), A₁.length = pos₁ ∧
        pre ++ (Δ ++ post) = A₁ ++ ([a₁, b₁, c₁] ++ Q₁) ∧
        pre' ++ (Δ' ++ post') = A₁ ++ ([a₂, b₂, c₂] ++ Q₁) := by
    intro Δ Δ' pos₁ hΔ hp hlen hin
    refine exists_threeCut (by simp [hl, hΔ]; omega) (by simp; omega)
      (outside_replace rfl hl (by simp [merged]) (by simp [merged]) hΔ out
        (by simp [merged]; omega) hin)
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ : ∃ p₁ p₂,
      (pos + 3 ≤ pre.length + 1 ∧ p₁ = pos ∨ pre.length + 2 ≤ pos ∧ p₁ = pos + 1) ∧
      (pos + 3 ≤ pre.length + 1 ∧ p₂ = pos ∨ pre.length + 2 ≤ pos ∧ p₂ = pos + 2) := by
    rcases hpos with h | h
    exacts [⟨pos, pos, .inl ⟨h, rfl⟩, .inl ⟨h, rfl⟩⟩,
      ⟨pos + 1, pos + 2, .inr ⟨h, rfl⟩, .inr ⟨h, rfl⟩⟩]
  obtain ⟨P₂, Q₂, x₂, y₂, z₂, x₂', y₂', z₂', hP₂, e₂, e₂'⟩ := key (pos₁ := p₂)
    (Δ := [C.lower, C.below, C.middle, C.above, C.upper])
    (Δ' := [C'.lower, C'.below, C'.middle, C'.above, C'.upper]) (by simp)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (fun t ht ho => by
      rcases t with _ | _ | _ | _ | _ | t
      · simp [(hlo (by omega)).1]
      iterate 3 simp [e₀, eγ, e₁]
      · simp [(hhi (by omega)).1]
      · simp only [List.length_cons, List.length_nil] at ht
        omega)
  obtain ⟨u₂, D₁, hu₂, hD₁, eD⟩ := exists_windowConjugate (pos := p₂) e₂ e₂' hP₂ hD hD₀ hφ
    (by omega)
  obtain ⟨P₁, Q₁, x₁, y₁, z₁, x₁', y₁', z₁', hP₁, f₁, f₁'⟩ := key (pos₁ := p₁)
    (Δ := [C.lower, C.below, C.middle, C.upperStacked])
    (Δ' := [C'.lower, C'.below, C'.middle, C'.upperStacked]) (by simp)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (fun t ht ho => by
      rcases t with _ | _ | _ | _ | t
      · simp [(hlo (by omega)).1]
      iterate 2 simp [e₀, eγ]
      · simp [(hhi (by omega)).2]
      · simp only [List.length_cons, List.length_nil] at ht
        omega)
  obtain ⟨u₁, B₁, hu₁, hB₁, eB⟩ := exists_windowConjugate (pos := p₁) f₁ f₁' hP₁ hB hB₀ hu₂
    (by omega)
  obtain ⟨P₀, Q₀, x₀, y₀, z₀, x₀', y₀', z₀', hP₀, g₀, g₀'⟩ := key (pos₁ := pos)
    (Δ := C.stacked) (Δ' := C'.stacked) (by simp [stacked])
    (hpos.imp (fun h => ⟨h, rfl⟩) fun h => ⟨h, rfl⟩)
    (by simp only [stacked, List.length_cons, List.length_nil]; omega)
    (fun t ht ho => by
      rcases t with _ | _ | _ | t
      · simp [stacked, (hlo (by omega)).2]
      · simp [stacked, eγ]
      · simp [stacked, (hhi (by omega)).2]
      · simp only [stacked, List.length_cons, List.length_nil] at ht
        omega)
  obtain ⟨u, A₁, hu, hA₁, eA⟩ := exists_windowConjugate (pos := pos) (eS.trans g₀)
    (eS'.trans g₀') hP₀ hA hA₀ hu₁ (by omega)
  refine ⟨u, A₁ ≫ B₁ ≫ D₁, hu, ⟨h₁', h₂', A₁, B₁, D₁, eS', eR', ?_, ?_, ?_, rfl⟩, ?_⟩
  · rwa [hl]
  · rwa [hl]
  · rwa [hl]
  rw [reassoc_of% eA, reassoc_of% eB, eD]
  simp

end StackedCut

end FoamCat

end
