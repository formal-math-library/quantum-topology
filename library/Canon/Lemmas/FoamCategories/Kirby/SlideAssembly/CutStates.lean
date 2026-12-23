/-
Configurations cut at a level, and slides in their layers.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MiddleStage
import Canon.Lemmas.FoamCategories.Kirby.Windows.Lift
import Canon.Lemmas.FoamCategories.Kirby.Windows.SquareConfig
import Canon.Lemmas.FoamCategories.Kirby.Windows.Through

/-!
# Configurations cut at a level

A configuration cut at a level has there one word along the components up to the cut and one
after it, with the multiplicities at the cut on both sides of a middle stage.  If in one layer
the words along all segments stay, the windows around it are isomorphic, and the same isomorphism
serves for every middle stage; so it commutes exactly with maps of that stage.

## Main definitions

* `FoamCat.lowerPieces`, `FoamCat.upperPieces`: the junctions below and above the cut.
* `FoamCat.IsCutConfig`: the words fit.

## Main results

* `FoamCat.IsCutConfig.isMiddle`: the tower with a middle stage fits.
* `FoamCat.exists_middleLift`: maps of the middle stage.
* `FoamCat.layerThrough_congr_words`: the words through the segments of a layer.
* `FoamCat.exists_slideBelow`, `FoamCat.exists_slideAbove`: slides.
* `FoamCat.middleTower_surgery_middle`: changes at the cut.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- The junctions up to the level `j`, with the multiplicities `M` above the last. -/
def lowerPieces (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (M : List ℕ) (j l : ℕ) :
    List (ℕ × List PlanarPiece) :=
  levelPieces (levelWord u ls l) (belowMultiplicities u ls base ν l)
    (if l = j then M else aboveMultiplicities u ls base ν l) W l

/-- The junctions from the level `j` on, with the multiplicities `M` below the first. -/
def upperPieces (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (M : List ℕ) (j l : ℕ) :
    List (ℕ × List PlanarPiece) :=
  levelPieces (levelWord u ls l) (if l = j then M else belowMultiplicities u ls base ν l)
    (aboveMultiplicities u ls base ν l) W l

/-- **The words of a configuration cut at the level `j`** fit, `M` below the middle stage and
`M'` above it. -/
structure IsCutConfig (ν : ℕ × ℕ → ℕ) (W W' : ℕ × ℕ → List PlanarPiece) (M M' : List ℕ) (j : ℕ) :
    Prop where
  pos : 0 < j
  lt : j < ls.length
  lower : ∀ l ≤ j, IsLevel (levelWord u ls l) (belowMultiplicities u ls base ν l)
    (if l = j then M else aboveMultiplicities u ls base ν l) W l
  upper : ∀ l, j ≤ l → l ≤ ls.length → IsLevel (levelWord u ls l)
    (if l = j then M' else belowMultiplicities u ls base ν l)
    (aboveMultiplicities u ls base ν l) W' l

variable {u ls base} {v : List Bool} {ν ν' : ℕ × ℕ → ℕ} {W W' V V' : ℕ × ℕ → List PlanarPiece}
  {M M' : List ℕ} {i j : ℕ}

/-- The multiplicities below a level are those of the layer below it. -/
theorem belowMultiplicities_congr {l : ℕ} (h : ∀ i t, i + 1 = l → ν (i, t) = ν' (i, t)) :
    belowMultiplicities u ls base ν l = belowMultiplicities u ls base ν' l := by
  rcases l with _ | l
  · rfl
  · simp only [belowMultiplicities]
    cases ls[l]? with
    | none => rfl
    | some L => exact List.map_congr_left fun t _ => h l t rfl

/-- The multiplicities above a level are those of the layer above it. -/
theorem aboveMultiplicities_congr_level {l : ℕ} (h : ∀ t, ν (l, t) = ν' (l, t)) :
    aboveMultiplicities u ls base ν l = aboveMultiplicities u ls base ν' l := by
  simp only [aboveMultiplicities]
  cases ls[l]? with
  | none => rfl
  | some L => exact List.map_congr_left fun t _ => h t

/-- A junction below the cut sees its words and the layers beside it. -/
theorem lowerPieces_congr {l : ℕ} (hW : ∀ R, W (l, R) = V (l, R))
    (hb : ∀ i t, i + 1 = l → ν (i, t) = ν' (i, t)) (ha : l ≠ j → ∀ t, ν (l, t) = ν' (l, t)) :
    lowerPieces u ls base ν W M j l = lowerPieces u ls base ν' V M j l := by
  have e : (if l = j then M else aboveMultiplicities u ls base ν l) =
      if l = j then M else aboveMultiplicities u ls base ν' l := by
    split
    exacts [rfl, aboveMultiplicities_congr_level (ha ‹_›)]
  simp only [lowerPieces, levelPieces, belowMultiplicities_congr hb, e, hW]

/-- A junction above the cut sees its words and the layers beside it. -/
theorem upperPieces_congr {l : ℕ} (hW : ∀ R, W' (l, R) = V' (l, R))
    (hb : l ≠ j → ∀ i t, i + 1 = l → ν (i, t) = ν' (i, t)) (ha : ∀ t, ν (l, t) = ν' (l, t)) :
    upperPieces u ls base ν W' M' j l = upperPieces u ls base ν' V' M' j l := by
  have e : (if l = j then M' else belowMultiplicities u ls base ν l) =
      if l = j then M' else belowMultiplicities u ls base ν' l := by
    split
    exacts [rfl, belowMultiplicities_congr (hb ‹_›)]
  simp only [upperPieces, levelPieces, aboveMultiplicities_congr_level ha, e, hW]

/-- **A configuration is cut** by words at the level `j` from and to the multiplicities at the
cut. -/
theorem IsConfig.isCutConfig {Ω : ℕ × ℕ → List PlanarPiece} (h : IsConfig u ls base ν Ω) (hpos : 0 < j)
    (hlt : j < ls.length) (hW : ∀ Q : ℕ × ℕ, Q.1 ≠ j → W Q = Ω Q)
    (hW' : ∀ Q : ℕ × ℕ, Q.1 ≠ j → W' Q = Ω Q)
    (hlo : IsLevel (levelWord u ls j) (belowMultiplicities u ls base ν j) M W j)
    (hhi : IsLevel (levelWord u ls j) M' (aboveMultiplicities u ls base ν j) W' j) :
    IsCutConfig u ls base ν W W' M M' j := by
  refine ⟨hpos, hlt, fun l hl => ?_, fun l hl hl' => ?_⟩
  · by_cases e : l = j
    · subst e
      simpa using hlo
    · obtain ⟨a, b, c⟩ := h l (by omega)
      rw [if_neg e]
      exact ⟨a, b, fun P x p q hx hp hq => hW (l, P) e ▸ c P x p q hx hp hq⟩
  · by_cases e : l = j
    · subst e
      simpa using hhi
    · obtain ⟨a, b, c⟩ := h l hl'
      rw [if_neg e]
      exact ⟨a, b, fun P x p q hx hp hq => hW' (l, P) e ▸ c P x p q hx hp hq⟩

theorem IsCutConfig.bottoms_eq (h : IsCutConfig u ls base ν W W' M M' j) :
    sideBottoms (upperPieces u ls base ν W' M' j j) = M' := by
  have := (h.upper j le_rfl h.lt.le).spec.2.1
  simpa [upperPieces] using this

theorem IsCutConfig.tops_eq (h : IsCutConfig u ls base ν W W' M M' j) :
    sideTops (lowerPieces u ls base ν W M j j) = M := by
  have := (h.lower j le_rfl).spec.2.2.1
  simpa [lowerPieces] using this

/-- The two levels of a layer below the cut. -/
theorem IsCutConfig.lowerSides (h : IsCutConfig u ls base ν W W' M M' j) (hi : i < j)
    (hil : i < ls.length) :
    IsLayerSides ls[i] (fun t => ν (i, t)) (lowerPieces u ls base ν W M j i)
      (lowerPieces u ls base ν W M j (i + 1)) := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := (h.lower i hi.le).spec
  obtain ⟨b₁, b₂, b₃, b₄⟩ := (h.lower (i + 1) hi).spec
  refine ⟨?_, ?_, a₁, b₁, b₄, a₄⟩
  · rw [lowerPieces, a₃, if_neg (by omega), aboveMultiplicities, List.getElem?_eq_getElem hil,
      Option.elim_some]
  · rw [lowerPieces, b₂, belowMultiplicities, List.getElem?_eq_getElem hil, Option.elim_some]

/-- The two levels of a layer above the cut. -/
theorem IsCutConfig.upperSides (h : IsCutConfig u ls base ν W W' M M' j) (hi : j ≤ i)
    (hil : i < ls.length) :
    IsLayerSides ls[i] (fun t => ν (i, t)) (upperPieces u ls base ν W' M' j i)
      (upperPieces u ls base ν W' M' j (i + 1)) := by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := (h.upper i hi hil.le).spec
  obtain ⟨b₁, b₂, b₃, b₄⟩ := (h.upper (i + 1) (by omega) hil).spec
  refine ⟨?_, ?_, a₁, b₁, b₄, a₄⟩
  · rw [upperPieces, a₃, aboveMultiplicities, List.getElem?_eq_getElem hil, Option.elim_some]
  · rw [upperPieces, b₂, if_neg (by omega), belowMultiplicities, List.getElem?_eq_getElem hil,
      Option.elim_some]

/-- **A cut configuration with a middle stage** fits. -/
theorem IsCutConfig.isMiddle (h : IsCutConfig u ls base ν W W' M M' j) (hbase : base none = 1)
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) {γ : TowerStage} (hγ : wordAfter M.sum γ.word = M'.sum) :
    IsMiddle ls u.length v.length ν (lowerPieces u ls base ν W M j)
      (upperPieces u ls base ν W' M' j) γ j where
  pos := h.pos
  lt := h.lt
  start := by
    rw [lowerPieces, (h.lower 0 (Nat.zero_le _)).spec.2.1]
    simp [belowMultiplicities, levelWord, Function.comp_def, hbase]
  lower l hl hl' := h.lowerSides hl hl'
  middle := by rw [h.tops_eq, h.bottoms_eq, hγ]
  upper l hl hl' := h.upperSides hl hl'
  finish := by
    rw [upperPieces, (h.upper ls.length h.lt.le le_rfl).spec.2.2.1]
    simp [aboveMultiplicities, (levelWord_eq hp).2, Function.comp_def, hbase]

/-- A layer sees only the words along its segments. -/
theorem layerThrough_congr_words {l : TangleLayer r} {A B : List ℕ} {μ μ' : ℕ → ℕ}
    (hA : IsLevel (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) W i)
    (hC : IsLevel (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B W (i + 1))
    (hA' : IsLevel (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ') V i)
    (hC' : IsLevel (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ') B V (i + 1))
    (hword : ∀ σ ∈ layerSegments l i, W σ.tail ++ W σ.head = V σ.tail ++ V σ.head) :
    layerThrough l (levelPieces (l.dom TangleStrand.reverse PEmpty.elim) A
        ((bottomSlots l).map μ) W i)
        (levelPieces (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B W (i + 1)) =
      layerThrough l (levelPieces (l.dom TangleStrand.reverse PEmpty.elim) A
        ((bottomSlots l).map μ') V i)
        (levelPieces (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ') B V
          (i + 1)) := by
  refine List.ext_getElem? fun t => ?_
  rcases hσ : (layerSegments l i)[t]? with _ | σ
  · have hge := List.getElem?_eq_none_iff.1 hσ
    rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
      simpa [layerThrough, segmentCount_eq l i] using hge
  · rw [(getElem?_layerThrough hA hC hσ).1, (getElem?_layerThrough hA' hC' hσ).1,
      hword σ (List.mem_of_getElem? hσ)]

/-! ### The middle stage -/

variable {k : Type} [CommRing k] {μ : ℕ × ℕ → ℕ} {P P' Q Q' : ℕ → List (ℕ × List PlanarPiece)}
  {q q' s s' : ℕ → ℤ} {γ γ₁ : TowerStage} {n b : ℕ}

/-- **A map of the middle stage lifts to the tower.** -/
theorem exists_middleLift (h : IsMiddle ls n b μ P P' γ j)
    (hγ : towerAfter (sideTops (P j)).sum [γ] = (sideBottoms (P' j)).sum)
    (hγ₁ : towerAfter (sideTops (P j)).sum [γ₁] = (sideBottoms (P' j)).sum)
    (g : towerArrow k _ [γ] hγ ⟶ towerArrow k _ [γ₁] hγ₁)
    (hS : towerAfter n (middleTower ls base μ P q γ P' q' j) = b)
    (hS₁ : towerAfter n (middleTower ls base μ P q γ₁ P' q' j) = b) :
    ∃ F : towerArrow k n _ hS ⟶ towerArrow k n _ hS₁, IsLift (2 * j + 1) g F := by
  have hlen : ((stateTower ls base μ P q).take (2 * j + 1)).length = 2 * j + 1 := by
    rw [take_stateTower h.lt.le, List.length_append, length_flatMap_stateLevel h.lt.le]
    rfl
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := h.pos; omega⟩
  have hs := h.lower i (by omega) (by have := h.lt; omega)
  have hpre : towerAfter n ((stateTower ls base μ P q).take (2 * (i + 1) + 1)) =
      (sideTops (P (i + 1))).sum := by
    rw [take_stateTower h.lt.le, towerAfter_append, h.towerAfter_below le_rfl]
    exact (fits_sideWord hs.fits_above).2
  have hpost : towerAfter (sideBottoms (P' (i + 1))).sum
      ((stateTower ls base μ P' q').drop (2 * (i + 1))) = b := by
    rw [middleTower, towerAfter_append, hpre] at hS
    rwa [towerAfter_stage_cons, hγ] at hS
  obtain ⟨F, hF⟩ := exists_isLift g (S := middleTower ls base μ P q γ P' q' (i + 1))
    (S' := middleTower ls base μ P q γ₁ P' q' (i + 1)) (hS := hS) (hS' := hS₁) rfl rfl hpre hpost
  exact ⟨F, hlen ▸ hF⟩

/-- **A change at the cut** changes three stages. -/
theorem middleTower_surgery_middle (hj : j < ls.length) (hP : ∀ l < j, P l = Q l)
    (hq : ∀ l < j, q l = s l) (hP' : ∀ l, j < l → P' l = Q' l)
    (hq' : ∀ l, j < l → q' l = s' l) :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧
      pre = (List.range j).flatMap (stateLevel ls base μ P q) ∧
      middleTower ls base μ P q γ P' q' j = pre ++
        ([stateStage ls base P q j, γ, stateStage ls base P' q' j] ++ post) ∧
      middleTower ls base μ Q s γ₁ Q' s' j = pre ++
        ([stateStage ls base Q s j, γ₁, stateStage ls base Q' s' j] ++ post) := by
  have e : List.range' j (ls.length + 1 - j) =
      j :: List.range' (j + 1) (ls.length - j) := by
    rw [show ls.length + 1 - j = ls.length - j + 1 by omega, List.range'_succ]
  refine ⟨_, ((ls[j]?).elim [] fun l => [layerStage μ l j]) ++
    (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ P' q'),
    length_flatMap_stateLevel hj.le, rfl, ?_, ?_⟩
  · simp [middleTower, take_stateTower hj.le, drop_stateTower hj.le, e, stateLevel]
  · have hlow : (List.range j).flatMap (stateLevel ls base μ Q s) =
        (List.range j).flatMap (stateLevel ls base μ P q) :=
      List.flatMap_congr fun l hl => (stateLevel_congr (hP l (List.mem_range.1 hl))
        (hq l (List.mem_range.1 hl)) fun _ => rfl).symm
    have hhigh : (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ Q' s') =
        (List.range' (j + 1) (ls.length - j)).flatMap (stateLevel ls base μ P' q') :=
      List.flatMap_congr fun l hl => by
        have : j < l := (List.mem_range'_1.mp hl).1
        exact (stateLevel_congr (hP' l this) (hq' l this) fun _ => rfl).symm
    simp [middleTower, take_stateTower hj.le, drop_stateTower hj.le, e, stateLevel, hlow,
      ← hhigh]

/-! ### Slides -/

variable (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) (hbase : base none = 1)

include hp hbase

/-- **A slide below the cut**: one isomorphism of the windows, for every middle stage. -/
theorem exists_slideBelow (hij : i < j) (hil : i < ls.length)
    (h : IsCutConfig u ls base ν W W' M M' j) (h' : IsCutConfig u ls base ν' V W' M M' j)
    (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hW : ∀ Q : ℕ × ℕ, Q.1 ≠ i → Q.1 ≠ i + 1 → W Q = V Q)
    (hword : ∀ σ ∈ layerSegments ls[i] i, W σ.tail ++ W σ.head = V σ.tail ++ V σ.head)
    (hq : ∀ l, l ≠ i → l ≠ i + 1 → q l = s l) (hsum : q i + q (i + 1) = s i + s (i + 1)) :
    ∃ (B B' : List TowerStage) (m c : ℕ) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
      (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'),
      B.length = 3 ∧ B'.length = 3 ∧ IsIso G ∧
      ∀ (γ : TowerStage) (_ : wordAfter M.sum γ.word = M'.sum)
        (hS : towerAfter u.length (middleTower ls base ν (lowerPieces u ls base ν W M j) q γ
          (upperPieces u ls base ν W' M' j) q' j) = v.length)
        (hS' : towerAfter u.length (middleTower ls base ν' (lowerPieces u ls base ν' V M j) s γ
          (upperPieces u ls base ν' W' M' j) q' j) = v.length),
        ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS', IsLift (2 * i) G f := by
  set P := lowerPieces u ls base ν W M j
  set P₁ := lowerPieces u ls base ν' V M j
  have hl := List.getElem?_eq_getElem hil
  have hb : belowMultiplicities u ls base ν i = belowMultiplicities u ls base ν' i :=
    belowMultiplicities_congr fun i' t e => hν i' t (by omega)
  have ha : (if i + 1 = j then M else aboveMultiplicities u ls base ν (i + 1)) =
      if i + 1 = j then M else aboveMultiplicities u ls base ν' (i + 1) := by
    rw [aboveMultiplicities_congr_level fun t => hν (i + 1) t (by omega)]
  have hoff : ∀ l, l ≠ i → l ≠ i + 1 → P l = P₁ l := fun l h₁ h₂ =>
    lowerPieces_congr (fun R => hW (l, R) h₁ h₂) (fun i' t e => hν i' t (by omega))
      fun _ t => hν l t h₁
  have hup : ∀ l, j ≤ l → upperPieces u ls base ν W' M' j l = upperPieces u ls base ν' W' M' j l :=
    fun l hl => upperPieces_congr (fun _ => rfl) (fun hlj i' t e => hν i' t (by omega))
      fun t => hν l t (by omega)
  have s₁ := h.lowerSides hij hil
  have s₂ := h'.lowerSides hij hil
  set m := (belowMultiplicities u ls base ν i).sum
  have hm : (sideBottoms (P i)).sum = m := by
    simp only [P, lowerPieces, (h.lower i hij.le).spec.2.1, m]
  have hm' : (sideBottoms (P₁ i)).sum = m := by
    simp only [P₁, lowerPieces, (h'.lower i hij.le).spec.2.1, m, hb]
  set c := (if i + 1 = j then M else aboveMultiplicities u ls base ν (i + 1)).sum
  have hc : towerAfter m [stateStage ls base P q i, layerStage ν ls[i] i,
      stateStage ls base P q (i + 1)] = c := by
    rw [towerAfter_three, ← hm, wordAfter_stateBlock s₁]
    simp only [lowerPieces, (h.lower (i + 1) hij).spec.2.2.1, c]
  have hc' : towerAfter m [stateStage ls base P₁ s i, layerStage ν' ls[i] i,
      stateStage ls base P₁ s (i + 1)] = c := by
    rw [towerAfter_three, ← hm', wordAfter_stateBlock s₂]
    simp only [lowerPieces, (h'.lower (i + 1) hij).spec.2.2.1, c, ha]
  have hthru : layerThrough ls[i] (P i) (P (i + 1)) =
      layerThrough ls[i] (P₁ i) (P₁ (i + 1)) := by
    have d := (levelWord_eq hp).1 i _ hl
    have d' : levelWord u ls (i + 1) = ls[i].cod TangleStrand.reverse PEmpty.elim := by
      simp [levelWord, hl]
    have a₀ : ∀ ν₀ : ℕ × ℕ → ℕ, aboveMultiplicities u ls base ν₀ i =
        (bottomSlots ls[i]).map fun t => ν₀ (i, t) := fun ν₀ => by
      simp [aboveMultiplicities, hl]
    have b₀ : ∀ ν₀ : ℕ × ℕ → ℕ, belowMultiplicities u ls base ν₀ (i + 1) =
        (topSlots ls[i]).map fun t => ν₀ (i, t) := fun ν₀ => by
      simp [belowMultiplicities, hl]
    have l₁ := h.lower i hij.le
    have l₂ := h.lower (i + 1) hij
    have l₁' := h'.lower i hij.le
    have l₂' := h'.lower (i + 1) hij
    rw [if_neg (show ¬ i = j by omega), d, a₀] at l₁ l₁'
    rw [d', b₀] at l₂ l₂'
    rw [← hb] at l₁'
    rw [← ha] at l₂'
    simp only [P, P₁, lowerPieces, if_neg (show ¬ i = j by omega), d, d', a₀, b₀, ← hb, ← ha]
    exact layerThrough_congr_words l₁ l₂ l₁' l₂' hword
  obtain ⟨G⟩ := nonempty_iso_stateBlock (k := k) (ls := ls) (base := base) (P := P) (P' := P₁)
    (q := q) (q' := s) s₁ s₂ hm hm' hc hc'
    (hthru ▸ List.forall₂_same.2 fun p _ => ⟨rfl, WordMove.refl _ _⟩) hsum
  let G' : towerArrow k m _ hc ≅ towerArrow k m _ hc' := tangleKomIso G
  refine ⟨_, _, m, c, hc, hc', G'.hom, rfl, rfl, Iso.isIso_hom G', fun γ hγ hS hS' => ?_⟩
  obtain ⟨post, e, e'⟩ := middleTower_surgery_below (base := base) (P := P) (Q := P₁) (q := q)
    (s := s) (μ := ν) (μ' := ν') (γ := γ) (P' := upperPieces u ls base ν W' M' j) (q' := q')
    h.lt.le hij hoff hq hν
  have hU : middleTower ls base ν' P₁ s γ (upperPieces u ls base ν' W' M' j) q' j =
      middleTower ls base ν' P₁ s γ (upperPieces u ls base ν W' M' j) q' j := by
    rw [middleTower, middleTower, drop_stateTower_congr (μ := ν') (μ' := ν') h.lt.le
      (fun l hl => (hup l hl).symm) (fun _ _ => rfl) fun _ _ _ => rfl]
  have hmid := h.isMiddle hbase hp hγ
  have hlen : ((List.range i).flatMap (stateLevel ls base ν P q)).length = 2 * i :=
    length_flatMap_stateLevel hil.le
  have hpre : towerAfter u.length ((List.range i).flatMap (stateLevel ls base ν P q)) = m :=
    (hmid.towerAfter_below hij.le).trans hm
  have hpost : towerAfter c post = v.length := by
    have := hS
    rw [e, towerAfter_append, hpre, towerAfter_append, hc] at this
    exact this
  obtain ⟨f, hf⟩ := exists_isLift G'.hom (hS := hS) (hS' := hS') e (hU.trans e') hpre hpost
  exact ⟨f, hlen ▸ hf⟩

/-- **A slide above the cut**: one isomorphism of the windows, for every middle stage. -/
theorem exists_slideAbove (hij : j ≤ i) (hil : i < ls.length)
    (h : IsCutConfig u ls base ν W W' M M' j) (h' : IsCutConfig u ls base ν' W V' M M' j)
    (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hW : ∀ Q : ℕ × ℕ, Q.1 ≠ i → Q.1 ≠ i + 1 → W' Q = V' Q)
    (hword : ∀ σ ∈ layerSegments ls[i] i, W' σ.tail ++ W' σ.head = V' σ.tail ++ V' σ.head)
    (hq : ∀ l, l ≠ i → l ≠ i + 1 → q' l = s' l) (hsum : q' i + q' (i + 1) = s' i + s' (i + 1)) :
    ∃ (B B' : List TowerStage) (m c : ℕ) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
      (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'),
      B.length = 3 ∧ B'.length = 3 ∧ IsIso G ∧
      ∀ (γ : TowerStage) (_ : wordAfter M.sum γ.word = M'.sum)
        (hS : towerAfter u.length (middleTower ls base ν (lowerPieces u ls base ν W M j) q γ
          (upperPieces u ls base ν W' M' j) q' j) = v.length)
        (hS' : towerAfter u.length (middleTower ls base ν' (lowerPieces u ls base ν' W M j) q γ
          (upperPieces u ls base ν' V' M' j) s' j) = v.length),
        ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
          IsLift (2 * i + 2) G f := by
  set P := upperPieces u ls base ν W' M' j
  set P₁ := upperPieces u ls base ν' V' M' j
  have hl := List.getElem?_eq_getElem hil
  have hb : (if i = j then M' else belowMultiplicities u ls base ν i) =
      if i = j then M' else belowMultiplicities u ls base ν' i := by
    rw [belowMultiplicities_congr fun i' t (e : i' + 1 = i) => hν i' t (by omega)]
  have ha : aboveMultiplicities u ls base ν (i + 1) = aboveMultiplicities u ls base ν' (i + 1) :=
    aboveMultiplicities_congr_level fun t => hν (i + 1) t (by omega)
  have hoff : ∀ l, l ≠ i → l ≠ i + 1 → P l = P₁ l := fun l h₁ h₂ =>
    upperPieces_congr (fun R => hW (l, R) h₁ h₂) (fun _ i' t e => hν i' t (by omega))
      fun t => hν l t h₁
  have hlow : ∀ l ≤ j, lowerPieces u ls base ν W M j l = lowerPieces u ls base ν' W M j l :=
    fun l hl => lowerPieces_congr (fun _ => rfl) (fun i' t e => hν i' t (by omega))
      fun hlj t => hν l t (by omega)
  have s₁ := h.upperSides hij hil
  have s₂ := h'.upperSides hij hil
  set m := (if i = j then M' else belowMultiplicities u ls base ν i).sum
  have hm : (sideBottoms (P i)).sum = m := by
    simp only [P, upperPieces, (h.upper i hij hil.le).spec.2.1, m]
  have hm' : (sideBottoms (P₁ i)).sum = m := by
    simp only [P₁, upperPieces, (h'.upper i hij hil.le).spec.2.1, m, hb]
  set c := (aboveMultiplicities u ls base ν (i + 1)).sum
  have hc : towerAfter m [stateStage ls base P q' i, layerStage ν ls[i] i,
      stateStage ls base P q' (i + 1)] = c := by
    rw [towerAfter_three, ← hm, wordAfter_stateBlock s₁]
    simp only [upperPieces, (h.upper (i + 1) (by omega) hil).spec.2.2.1, c]
  have hc' : towerAfter m [stateStage ls base P₁ s' i, layerStage ν' ls[i] i,
      stateStage ls base P₁ s' (i + 1)] = c := by
    rw [towerAfter_three, ← hm', wordAfter_stateBlock s₂]
    simp only [upperPieces, (h'.upper (i + 1) (by omega) hil).spec.2.2.1, c, ha]
  have hthru : layerThrough ls[i] (P i) (P (i + 1)) =
      layerThrough ls[i] (P₁ i) (P₁ (i + 1)) := by
    have d := (levelWord_eq hp).1 i _ hl
    have d' : levelWord u ls (i + 1) = ls[i].cod TangleStrand.reverse PEmpty.elim := by
      simp [levelWord, hl]
    have a₀ : ∀ ν₀ : ℕ × ℕ → ℕ, aboveMultiplicities u ls base ν₀ i =
        (bottomSlots ls[i]).map fun t => ν₀ (i, t) := fun ν₀ => by
      simp [aboveMultiplicities, hl]
    have b₀ : ∀ ν₀ : ℕ × ℕ → ℕ, belowMultiplicities u ls base ν₀ (i + 1) =
        (topSlots ls[i]).map fun t => ν₀ (i, t) := fun ν₀ => by
      simp [belowMultiplicities, hl]
    have l₁ := h.upper i hij hil.le
    have l₂ := h.upper (i + 1) (by omega) hil
    have l₁' := h'.upper i hij hil.le
    have l₂' := h'.upper (i + 1) (by omega) hil
    rw [d, a₀] at l₁ l₁'
    rw [if_neg (show ¬ i + 1 = j by omega), d', b₀] at l₂ l₂'
    rw [← hb] at l₁'
    rw [← ha] at l₂'
    simp only [P, P₁, upperPieces, if_neg (show ¬ i + 1 = j by omega), d, d', a₀, b₀, ← hb, ← ha]
    exact layerThrough_congr_words l₁ l₂ l₁' l₂' hword
  obtain ⟨G⟩ := nonempty_iso_stateBlock (k := k) (ls := ls) (base := base) (P := P) (P' := P₁)
    (q := q') (q' := s') s₁ s₂ hm hm' hc hc'
    (hthru ▸ List.forall₂_same.2 fun p _ => ⟨rfl, WordMove.refl _ _⟩) hsum
  let G' : towerArrow k m _ hc ≅ towerArrow k m _ hc' := tangleKomIso G
  refine ⟨_, _, m, c, hc, hc', G'.hom, rfl, rfl, Iso.isIso_hom G', fun γ hγ hS hS' => ?_⟩
  obtain ⟨post, e, e'⟩ := middleTower_surgery_above (base := base)
    (P := lowerPieces u ls base ν W M j) (q := q) (P' := P) (Q' := P₁) (q' := q') (s' := s')
    (μ := ν) (μ' := ν') (γ := γ) hij hil hoff hq hν
  have hL : middleTower ls base ν' (lowerPieces u ls base ν' W M j) q γ P₁ s' j =
      middleTower ls base ν' (lowerPieces u ls base ν W M j) q γ P₁ s' j := by
    rw [middleTower, middleTower, take_stateTower_congr (μ := ν') (μ' := ν') h.lt.le
      (fun l hl => (hlow l hl).symm) (fun _ _ => rfl) fun _ _ _ => rfl]
  have hmid := h.isMiddle hbase hp hγ
  set pre := (List.range j).flatMap (stateLevel ls base ν (lowerPieces u ls base ν W M j) q) ++
    [stateStage ls base (lowerPieces u ls base ν W M j) q j, γ] ++
      (List.range' j (i - j)).flatMap (stateLevel ls base ν P q')
  have hlen : pre.length = 2 * i + 2 := by
    have h₁ : ((List.range' j (i - j)).flatMap (stateLevel ls base ν P q')).length =
        2 * (i - j) := by
      have := length_flatMap_stateLevel (μ := ν) (base := base) (P := P) (q := q') hil.le
      rw [List.range_eq_range', show i = j + (i - j) by omega, ← List.range'_append_1,
        List.flatMap_append, List.length_append, ← List.range_eq_range',
        length_flatMap_stateLevel h.lt.le, Nat.zero_add] at this
      omega
    simp only [pre, List.length_append, length_flatMap_stateLevel h.lt.le, h₁,
      List.length_cons, List.length_nil]
    omega
  have hpre : towerAfter u.length pre = m :=
    (hmid.towerAfter_above hij hil.le).trans hm
  have hpost : towerAfter c post = v.length := by
    have := hS
    rw [e, towerAfter_append, hpre, towerAfter_append, hc] at this
    exact this
  obtain ⟨f, hf⟩ := exists_isLift G'.hom (hS := hS) (hS' := hS') e (hL.trans e') hpre hpost
  exact ⟨f, hlen ▸ hf⟩

end FoamCat

end
