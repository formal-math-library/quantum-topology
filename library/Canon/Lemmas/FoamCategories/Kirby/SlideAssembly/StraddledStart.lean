/-
The circle born at the mark, in the window of the first slide.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FreeWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledSlides
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShifts
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkBirth
import Canon.Lemmas.FoamCategories.Kirby.Invariance.WindowSpans
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunExists

/-!
# The start of a turn with the cup at the mark

With the cup at the mark the circle born at the start of the way lies in one junction, at the side
of the first segment.  So the birth beside any word of the two bundles is, after the shift of the
middle stage has been moved to that junction, a map with free classes in the window of the first
segment; there it can be composed with the first slide.

## Main definitions

* `FoamCat.startShift`: the shift of a junction moved by the birth.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_straddleBirth`: **births in the first window**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b pos l : ℕ} {S S' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}

/-- A map with a retraction between windows with free maps is the lift of a free map. -/
theorem IsWindowRetract.isFreeLift {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f' : towerArrow k n S' hS' ⟶ towerArrow k n S hS} (h : IsWindowRetract pos l l f f')
    {pre B B' post : List TowerStage} {m c : ℕ} (eS : S = pre ++ (B ++ post))
    (eS' : S' = pre ++ (B' ++ post)) (hl : pre.length = pos) (hlB : B.length = l)
    (hlB' : B'.length = l) (hpre : towerAfter n pre = m) (hB : towerAfter m B = c)
    (hB' : towerAfter m B' = c)
    (hfree : HasFreeHom (k := k) (towerArrow k m B hB) (towerArrow k m B' hB')) :
    IsFreeLift pos l f := by
  obtain ⟨m₁, c₁, C, C', hC, hC', H, H', hlC, hlC', e, hH, -⟩ := h
  obtain ⟨P, Q, hP, -, eT, eT', hlP, -⟩ := id hH
  obtain ⟨rfl, e₁⟩ := List.append_inj (eT.symm.trans eS) (hlP.trans hl.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hlC.trans hlB.symm)
  obtain ⟨rfl, -⟩ := List.append_inj (List.append_cancel_left (eT'.symm.trans eS'))
    (hlC'.trans hlB'.symm)
  obtain rfl : m₁ = m := hP.symm.trans hpre
  obtain rfl : c₁ = c := hC.symm.trans hB
  exact ⟨_, _, _, _, hC, hC', H, hlC, hlC', hfree, hfree.ne_zero_of_retraction e, hH⟩

/-- In a free window a map with a section is different from zero. -/
theorem HasFreeHom.ne_zero_of_section {a c : ℕ} {X Y : (⟨a⟩ : TangleBicat k) ⟶ ⟨c⟩}
    (h : HasFreeHom (k := k) X Y) {f : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ f = 𝟙 Y) : f ≠ 0 := by
  obtain ⟨G, hG⟩ := h.exists_ne_zero
  obtain ⟨x, rfl⟩ := HasFreeHom.exists_smul_of_ne_zero h (Or.inr (Or.inr ⟨s, hs⟩)) G
  rintro rfl
  simp at hG

/-- The shift at a junction, one more where the birth moves it. -/
def startShift (b : Bool) (j : ℕ) (δ : ℤ) (q : ℕ → ℤ) : ℕ → ℤ :=
  if b then Function.update q j (q j + δ) else q

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}

/-- The cable with a circle at the mark is a configuration. -/
theorem IsBandSite.isConfig_circle (h : M.IsBandSite m i a P₀) :
    IsConfig u T.layers (cableBase m) (segmentBase T.layers m) (M.circleWords i a) := by
  have e : M.turnMultiplicity m (M.soloPairs m i a a 0).1 (M.soloPairs m i a a 0).2 =
      segmentBase T.layers m := by
    funext s
    rw [M.turnMultiplicity_solo (Nat.zero_le _)]
    simp
  exact e ▸ M.isConfig_circleWords h.place_le

/-- The side of the first segment. -/
theorem mark_side (M : TangleMarking T) (i : Fin r) :
    ∃ σ, segmentAt T.layers (M.stepLevel i 0, ((M.path i).getD 0 (0, 0)).2) = some σ ∧
      σ.tail = M.point i ∧ σ.head ≠ M.point i ∧
      (M.runsUp (M.point i) = true → (M.point i).1 = M.stepLevel i 0) ∧
      (M.runsUp (M.point i) = false → (M.point i).1 = M.stepLevel i 0 + 1) := by
  have h0 : 0 < (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
  obtain ⟨σ, hσ, -, tσ, -⟩ := M.exists_pathSegment i h0
  rw [M.pathPoint_zero] at tσ
  have e : (M.stepLevel i 0, ((M.path i).getD 0 (0, 0)).2) = (M.path i)[0] := by
    simp [M.stepLevel_eq h0, List.getElem?_eq_getElem h0]
  obtain ⟨l, -, hσ'⟩ := segmentAt_eq_some.1 hσ
  have hne : σ.tail ≠ σ.head := (isEnd_layerSegments hσ').2
  have hs := strand_of_end T.isPath hσ (Q := M.point i) (Or.inl tσ)
  refine ⟨σ, e ▸ hσ, tσ, fun e' => hne (tσ.trans e'.symm), ?_, ?_⟩ <;>
    intro hu <;> simp only [runsUp, hs, Option.elim_some, M.stepLevel_eq h0] at hu ⊢ <;>
    rcases ((isEnd_layerSegments hσ').1 σ.tail).1 (Or.inl rfl) with ⟨e₁, -⟩ | ⟨e₁, -⟩ <;>
    rw [tσ] at e₁ <;> simp_all

variable (h : M.IsBandSite m i a P₀)
include h

/-- At the start the cup and the cap of the turn make a circle in one junction. -/
theorem IsBandSite.straddle_start :
    let cw := fun up : Bool => if M.runsUp (M.point i) = up then M.circleWords i a else fun _ => []
    (∀ l ≤ (M.point i).1, M.straddleLower m i a 0 true l =
      configPieces u T.layers (cableBase m) (segmentBase T.layers m) (cw false) l) ∧
    (∀ l, (M.point i).1 ≤ l → M.straddleUpper m i a 0 true l =
      configPieces u T.layers (cableBase m) (segmentBase T.layers m) (cw true) l) ∧
    (∀ l ≤ (M.point i).1, lowerPieces u T.layers (cableBase m) (segmentBase T.layers m)
      (fun _ => []) (M.siteLevel m i) (M.point i).1 l =
      configPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => []) l) ∧
    ∀ l, (M.point i).1 ≤ l → upperPieces u T.layers (cableBase m) (segmentBase T.layers m)
      (fun _ => []) (M.siteLevel m i) (M.point i).1 l =
      configPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => []) l := by
  intro cw
  have hmid : M.straddleMid m i 0 true = M.siteLevel m i := by
    obtain ⟨y, hy, -, hu⟩ := M.exists_markStrand i
    refine List.ext_getElem? fun P => ?_
    simp only [straddleMid, midBelow, midAbove, siteLevel, hu]
    cases hb : y.2 <;>
      rcases hP : (levelWord u T.layers (M.point i).1)[P]? with _ | x <;>
      simp [hP, midMultiplicity] <;> rintro rfl <;>
      obtain rfl := Option.some_injective _ (hy.symm.trans hP) <;> simp_all
  obtain ⟨e₁, e₂⟩ := M.multiplicities_siteLevel (m := m) h.pos h.lt
  have hw : M.straddleBelow i a 0 true = cw false ∧ M.straddleAbove i a 0 true = cw true := by
    constructor <;> funext Q <;> by_cases hQ : Q = M.point i <;>
      cases hu : M.runsUp (M.point i) <;>
      simp [cw, straddleBelow, straddleAbove, turnBelow, turnAbove, markCup, circleWords,
        splitPointWord, M.pathPoint_zero, hQ, hu]
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩ <;>
    by_cases e : l = (M.point i).1 <;>
    simp [straddleLower, straddleUpper, lowerPieces, upperPieces, configPieces, e, e₁, e₂, hmid,
      hw.1, hw.2, M.reachedMultiplicity_start]

/-- The circle at the mark is a circle in the word of its junction. -/
theorem IsBandSite.sideWord_circle :
    let j := (M.point i).1
    let ν := segmentBase T.layers m
    ∃ c ≤ (M.siteLevel m i).sum,
      sideWord (configPieces u T.layers (cableBase m) ν (M.circleWords i a) j) =
        [PlanarPiece.cup c, PlanarPiece.cap c] ∧
      sideWord (configPieces u T.layers (cableBase m) ν (fun _ => []) j) = [] := by
  intro j ν
  have hc := h.isConfig_circle j h.lt.le
  obtain ⟨y, hy, -, -⟩ := M.exists_markStrand i
  obtain ⟨e₁, e₂⟩ := M.multiplicities_siteLevel (m := m) h.pos h.lt
  obtain ⟨x, A, B, -, -, -, -, ew⟩ := sideWord_levelPieces_single (p := (M.point i).2) hc
    (List.getElem?_eq_some_iff.1 hy).1 fun P _ hP => if_neg fun e => hP (congrArg Prod.snd e)
  obtain ⟨hs, eb, -, -⟩ := hc.spec
  have hfit := (fits_sideWord hs).1
  rw [eb] at hfit
  have hstraight : sideWord (configPieces u T.layers (cableBase m) ν (fun _ => []) j) = [] := by
    simp only [configPieces, j, ν, e₁, e₂]
    exact (straightLevel _ (by simp [siteLevel])).2
  obtain ⟨c, ec⟩ : ∃ c, sideWord (configPieces u T.layers (cableBase m) ν (M.circleWords i a) j) =
      [PlanarPiece.cup c, PlanarPiece.cap c] := by
    rw [configPieces, ew]
    cases x.2 <;>
      simp [pointPiece, turnWord, turnPiece, circleWords, PlanarPiece.after, PlanarPiece.move, j]
  refine ⟨c, ?_, ec, hstraight⟩
  simp only [configPieces, ν, j] at ec
  rw [ec, e₁] at hfit
  simpa [Fits, PlanarPiece.place, PlanarPiece.ins] using hfit.1

/-- **Births at the mark in towers that agree off a window** around the first segment. -/
theorem IsBandSite.exists_circleBirth {S S' : List TowerStage}
    {hS : towerAfter u.length S = v.length} {hS' : towerAfter u.length S' = v.length}
    {qq : ℕ → ℤ} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) {l : TangleLayer r}
    (hl : T.layers[M.stepLevel i 0]? = some l) {A post A' post' : List TowerStage} {pos pos' : ℕ}
    (hpos : A.length = pos) (hpos' : A'.length = pos')
    (hA : towerAfter u.length A =
      (belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m)
        (M.stepLevel i 0)).sum)
    (hA' : towerAfter u.length A' = (M.siteLevel m i).sum)
    (eS : S = A ++ (configBlock u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (startShift true (M.point i).1 δ qq) l (M.stepLevel i 0) ++ post))
    (eS' : S' = A ++ (configBlock u T.layers (cableBase m) (segmentBase T.layers m)
      (M.circleWords i a) qq l (M.stepLevel i 0) ++ post))
    (eT : S = A' ++ ([stateStage T.layers (cableBase m) (configPieces u T.layers (cableBase m)
      (segmentBase T.layers m) fun _ => []) (startShift true (M.point i).1 δ qq) (M.point i).1] ++
        post'))
    (eT' : S' = A' ++ ([stateStage T.layers (cableBase m) (configPieces u T.layers (cableBase m)
      (segmentBase T.layers m) (M.circleWords i a)) qq (M.point i).1] ++ post')) :
    ∃ (B : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS')
      (R : towerArrow k u.length S' hS' ⟶ towerArrow k u.length S hS),
      IsWindowRetract pos' 1 1 B R ∧ (pos ≤ pos' ∧ pos' ≤ pos + 2 →
        (δ = 1 → IsFreeLift pos 3 B) ∧ (δ = -1 → IsFreeLift pos 3 R)) := by
  set j := (M.point i).1
  set i₀ := M.stepLevel i 0
  set ν := segmentBase T.layers m
  set qq₁ := startShift true j δ qq
  obtain ⟨c, hc, w₁, w₀⟩ : ∃ c ≤ (M.siteLevel m i).sum,
      sideWord (configPieces u T.layers (cableBase m) ν (M.circleWords i a) j) =
        [PlanarPiece.cup c, PlanarPiece.cap c] ∧
      sideWord (configPieces u T.layers (cableBase m) ν (fun _ => []) j) = [] := h.sideWord_circle
  have hb₀ : junctionBalance T.layers (cableBase m) j = 0 := if_neg h.pos.ne'
  set N := (M.siteLevel m i).sum
  have a₀ : towerAfter N [stateStage T.layers (cableBase m) (configPieces u T.layers (cableBase m)
      ν fun _ => []) qq₁ j] = N := by
    simp only [towerAfter, stateStage, w₀]
    rfl
  have a₁ : towerAfter N [stateStage T.layers (cableBase m) (configPieces u T.layers (cableBase m)
      ν (M.circleWords i a)) qq j] = N := by
    simp only [towerAfter, stateStage, w₁]
    exact wordAfter_circle
  obtain ⟨G, G', hG⟩ := exists_retraction_insert (k := k) (n := N) (c := N) (v := []) (x := [])
    (j := c) (.of_eq (by simp [stagesWord, TowerStage.word, stateStage, w₀]))
    (.of_eq (by simp [stagesWord, TowerStage.word, stateStage, w₁])) hc a₀ a₁
    (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift, stateStage, hb₀, w₀,
      w₁, PlanarPiece.crossings])
    hδ (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift, stateStage,
      qq₁, startShift])
  have hpost' : towerAfter N post' = v.length := by
    have := hS
    rwa [eT, towerAfter_append, hA', towerAfter_append, a₀] at this
  obtain ⟨B, hB⟩ := exists_isLift G (hS := hS) (hS' := hS') eT eT' hA' hpost'
  obtain ⟨R, hR⟩ := exists_isLift G' (hS := hS') (hS' := hS) eT' eT hA' hpost'
  have hret : IsWindowRetract pos' 1 1 B R :=
    ⟨N, N, _, _, a₀, a₁, G, G', rfl, rfl, hG, hpos' ▸ hB, hpos' ▸ hR⟩
  refine ⟨B, R, hret, fun hin => ?_⟩
  have hwide : IsWindowRetract pos 3 3 B R :=
    hret.widen hin.1 (by omega) (by rw [eS]; simp [configBlock]; omega) (by omega)
  obtain ⟨σ, hσ, tσ, dσ, hup, hdown⟩ := M.mark_side i
  have hj : j = i₀ ∨ j = i₀ + 1 := by
    cases hu : M.runsUp (M.point i) <;> [right; left] <;> solve_by_elim
  obtain ⟨hi₀, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  have hch : IsWindowChange u T.layers (cableBase m) (i₀, ((M.path i).getD 0 (0, 0)).2) σ ν ν
      (fun _ => []) (M.circleWords i a) qq₁ qq :=
    ⟨M.isConfig_straight m i, h.isConfig_circle, hσ, fun P hP _ => (if_neg (tσ ▸ hP)).symm,
      fun _ _ => rfl, fun l h₁ h₂ => by
        simp only [qq₁, startShift, if_true]
        exact Function.update_of_ne (by rintro rfl; omega) _ _⟩
  obtain ⟨-, -, -, fn'⟩ := hch.layerThrough_eq T.isPath hl
  have hsum : qq₁ i₀ + qq₁ (i₀ + 1) - (qq i₀ + qq (i₀ + 1)) = δ := by
    rcases hj with e | e <;> simp [qq₁, startShift, e]
  obtain ⟨-, -, hA₀, hC₀⟩ := configPieces_layer T.isPath hch.config hl
  have hcaps : ∀ p ∈ layerThrough T.layers[i₀] (configPieces u T.layers (cableBase m) ν
      (fun _ => []) i₀) (configPieces u T.layers (cableBase m) ν (fun _ => []) (i₀ + 1)),
      IsCapsCups p.1 p.2 := by
    obtain ⟨a₁, a₂, -, -⟩ := configPieces_layer T.isPath hch.config hl
    rw [a₁, a₂]
    exact isCapsCups_through hA₀ hC₀ fun τ _ => ⟨[], [], rfl, by simp, by simp⟩
  set n₀ := (belowMultiplicities u T.layers (cableBase m) ν i₀).sum
  have blk : ∀ {W : ℕ × ℕ → List PlanarPiece} (p : ℕ → ℤ),
      IsConfig u T.layers (cableBase m) ν W →
      towerAfter n₀ (configBlock u T.layers (cableBase m) ν W p T.layers[i₀] i₀) =
        (aboveMultiplicities u T.layers (cableBase m) ν (i₀ + 1)).sum := fun {W} p hW => by
    simp only [n₀]
    rw [configBlock, towerAfter_three, ← hW.isState.bottoms_eq i₀ hi₀.le,
      wordAfter_stateBlock (hW.isState.layerSides hi₀), hW.isState.tops_eq _ hi₀]
  have hbirth := hasFreeHom_birth (k := k) (d := 1) T.isPath hch hl rfl (blk qq₁ hch.config)
    (blk qq hch.config') (w' := [PlanarPiece.cup a, PlanarPiece.cap a])
    (.of_eq (by simp [circleWords, tσ, dσ]))
    (by
      simpa using CirclesIn.insert (u := []) (v := []) (x := []) (j := a) CirclesIn.refl (by
        simpa [circleWords, tσ, dσ, Fits, PlanarPiece.place, PlanarPiece.ins, wordAfter,
          PlanarPiece.after] using fn'))
    hcaps
  constructor <;> intro hd
  · exact hwide.isFreeLift eS eS' hpos (by simp [configBlock]) (by simp [configBlock]) hA
      (blk qq₁ hch.config) (blk qq hch.config') (hbirth.1 (by push_cast; omega))
  · obtain ⟨m₁, c₁, C, C', hC, hC', H, H', hlC, hlC', e, hH, hH'⟩ := hwide
    obtain ⟨P, Q, hP, -, e₁, e₁', hlP, -⟩ := id hH
    obtain ⟨rfl, e₂⟩ := List.append_inj (e₁.symm.trans eS) (hlP.trans hpos.symm)
    obtain ⟨rfl, -⟩ := List.append_inj e₂ (by simp [hlC, configBlock])
    obtain ⟨rfl, -⟩ := List.append_inj (List.append_cancel_left (e₁'.symm.trans eS'))
      (by simp [hlC', configBlock])
    obtain rfl : m₁ = n₀ := hP.symm.trans hA
    obtain rfl := hC.symm.trans (blk qq₁ hch.config)
    have hf := hbirth.2 (by push_cast; omega)
    exact ⟨_, _, _, _, hC', hC, H', hlC', hlC, hf,
      hf.ne_zero_of_section e, hH'⟩

/-- **A birth at the mark in the window of the first segment**, for any word of the bundles. -/
theorem IsBandSite.exists_straddleBirth {q q' : ℕ → ℤ} {g δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    {β : List PlanarPiece} {hn : M.IsSiteWord m i P₀ β}
    (hst : IsPassState (M.path i).length 0 true)
    (hβ : IsPlanarWord (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀)
      (M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀) β) :
    let up := M.runsUp (M.point i)
    let j := (M.point i).1
    ∃ (B : h.siteArrow k (startShift (!up) j δ q) (startShift up j δ q') g hn ⟶
        towerArrow k u.length _ (h.towerAfter_straddledTower hst hβ q q' g))
      (R : towerArrow k u.length _ (h.towerAfter_straddledTower hst hβ q q' g) ⟶
        h.siteArrow k (startShift (!up) j δ q) (startShift up j δ q') g hn),
      IsWindowRetract (2 * j) 3 3 B R ∧
      (δ = 1 → IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 B) ∧
      (δ = -1 → IsFreeLift (if M.stepLevel i 0 < j then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2) 3 R) := by
  intro up j
  set ν := segmentBase T.layers m with hν
  set cs := configPieces u T.layers (cableBase m) ν fun _ => [] with hcs
  set cc := configPieces u T.layers (cableBase m) ν (M.circleWords i a) with hcc
  set γ : TowerStage := (0, g, β.map (PlanarPiece.move (M.siteOffset m i P₀))) with hγ
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.straddle_start
  have hmid : (M.passRows m i a P₀ 0 true).middle β =
      β.map (PlanarPiece.move (M.siteOffset m i P₀)) :=
    h.middle_offset hst (fun P hP => by
      have : P ≠ (M.point i).2 := by rcases h.mark with e | e <;> omega
      simp [midBelow, siteLevel, midMultiplicity, this]) β
  have hμ : M.reachedMultiplicity m i 0 = ν := M.reachedMultiplicity_start m i
  have tow : ∀ {P P' : ℕ → List (ℕ × List PlanarPiece)} {Q Q' : ℕ → List (ℕ × List PlanarPiece)}
      (p p' : ℕ → ℤ), (∀ l ≤ j, P l = Q l) → (∀ l, j ≤ l → P' l = Q' l) →
      middleTower T.layers (cableBase m) ν P p γ P' p' j =
        middleTower T.layers (cableBase m) ν Q p γ Q' p' j := fun p p' hP hP' => by
    simp only [middleTower]
    rw [take_stateTower_congr h.lt.le hP (fun _ _ => rfl) (fun _ _ _ => rfl),
      drop_stateTower_congr h.lt.le hP' (fun _ _ => rfl) (fun _ _ _ => rfl)]
  have eS' : M.straddledTower m i a P₀ 0 true q q' g β = middleTower T.layers (cableBase m) ν
      (if up then cs else cc) q γ (if up then cc else cs) q' j := by
    rw [straddledTower, hμ, hmid]
    refine tow q q' (fun l hl => (e₁ l hl).trans ?_) fun l hl => (e₂ l hl).trans ?_ <;>
      cases hu : M.runsUp (M.point i) <;> simp [up, hu, cs, cc, ν]
  have eS : M.siteTower m i P₀ (startShift (!up) j δ q) (startShift up j δ q') g β =
      middleTower T.layers (cableBase m) ν cs (startShift (!up) j δ q) γ cs
        (startShift up j δ q') j :=
    tow _ _ e₃ e₄
  have hstraight : ∀ l, l ≠ j → cs l = cc l := fun l hl =>
    levelPieces_congr_words fun P _ _ => (if_neg fun e => hl (congrArg Prod.fst e)).symm
  obtain ⟨σ, -, -, -, hup, hdown⟩ := M.mark_side i
  have hlt : j < T.layers.length := h.lt
  have hlen : 2 * j + 3 ≤ (M.straddledTower m i a P₀ 0 true q q' g β).length := by
    obtain ⟨pre, post, hl, -, e, -⟩ := middleTower_surgery_middle (γ := γ) (γ₁ := γ)
      (μ := ν) (base := cableBase m) (P := if up then cs else cc) (Q := if up then cs else cc)
      (q := q) (s := q) (P' := if up then cc else cs) (Q' := if up then cc else cs) (q' := q')
      (s' := q') hlt (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    rw [eS', e]
    simp [hl, j]
  have hw₀ : sideWord (cs j) = [] := h.sideWord_circle.choose_spec.2.2
  obtain ⟨b₁, b₂⟩ := M.multiplicities_siteLevel (m := m) h.pos h.lt
  cases hu : up with
  | false =>
    simp only [hu, Bool.not_false, Bool.false_eq_true, if_false] at eS eS' ⊢
    have hi : M.stepLevel i 0 + 1 = j := (hdown hu).symm
    obtain ⟨post, t, t'⟩ := middleTower_surgery_below (μ := ν) (μ' := ν) (base := cableBase m)
      (P := cs) (Q := cc) (q := startShift true j δ q) (s := q) (P' := cs) (q' := q') (γ := γ)
      (i := M.stepLevel i 0) hlt.le (by omega) (fun l _ h₂ => hstraight l (hi ▸ h₂))
      (fun l _ h₂ => by simp [startShift, Function.update_of_ne (hi ▸ h₂)]) fun _ _ _ => rfl
    set i₀ := M.stepLevel i 0
    set A := (List.range i₀).flatMap
      (stateLevel T.layers (cableBase m) ν cs (startShift true j δ q))
    have hi₀ : i₀ < T.layers.length := by omega
    have hA' : (List.range j).flatMap
        (stateLevel T.layers (cableBase m) ν cs (startShift true j δ q)) =
        A ++ [stateStage T.layers (cableBase m) cs (startShift true j δ q) i₀,
          layerStage ν T.layers[i₀] i₀] := by
      simp [← hi, List.range_succ, A, stateLevel, List.getElem?_eq_getElem hi₀]
    have hcc₀ : stateStage T.layers (cableBase m) cc q i₀ =
        stateStage T.layers (cableBase m) cs (startShift true j δ q) i₀ := by
      simp [stateStage, hstraight i₀ (by omega), startShift,
        Function.update_of_ne (show i₀ ≠ j by omega)]
    obtain ⟨B, R, hBR, hfree⟩ := h.exists_circleBirth (k := k)
      (hS := h.towerAfter_siteTower _ _ g hn) (hS' := h.towerAfter_straddledTower hst hβ q q' g)
      (qq := q) hδ (List.getElem?_eq_getElem hi₀) (pos := 2 * i₀) (pos' := 2 * j) (A := A)
      (post := post) (A' := A ++ [stateStage T.layers (cableBase m) cs (startShift true j δ q) i₀,
        layerStage ν T.layers[i₀] i₀]) (post' := post)
      (length_flatMap_stateLevel hi₀.le)
      (by rw [← hA', length_flatMap_stateLevel hlt.le])
      (by rw [towerAfter_stateLevels (M.isConfig_straight m i).isState rfl hi₀.le,
        (M.isConfig_straight m i).isState.bottoms_eq i₀ hi₀.le])
      (by rw [← hA', towerAfter_stateLevels (M.isConfig_straight m i).isState rfl hlt.le,
        (M.isConfig_straight m i).isState.bottoms_eq j hlt.le, b₁])
      (eS.trans t) (eS'.trans t')
      (eS.trans (t.trans (by simp [A, cs, i₀, j, ν, hi])))
      (eS'.trans (t'.trans (by simp [A, hcc₀, cc, i₀, j, ν, hi])))
    exact ⟨B, R, hBR.widen le_rfl (by omega) (by
      rw [eS.trans t]
      rw [eS'.trans t'] at hlen
      simpa using hlen) (by omega), by
      rw [if_pos (show i₀ < j by omega)]
      exact hfree ⟨by omega, by omega⟩⟩
  | true =>
    simp only [hu, Bool.not_true, if_true] at eS eS' ⊢
    simp only [startShift, Bool.false_eq_true, if_false] at eS
    have hi : M.stepLevel i 0 = j := (hup hu).symm
    obtain ⟨post, t, t'⟩ := middleTower_surgery_above (μ := ν) (μ' := ν) (base := cableBase m)
      (P := cs) (q := q) (γ := γ) (P' := cs) (Q' := cc) (q' := startShift true j δ q') (s' := q')
      (i := j) le_rfl hlt (fun l h₁ _ => hstraight l h₁)
      (fun l h₁ _ => by simp [startShift, Function.update_of_ne h₁]) fun _ _ _ => rfl
    simp only [Nat.sub_self, List.range'_zero, List.flatMap_nil, List.append_nil] at t t'
    set A := (List.range j).flatMap (stateLevel T.layers (cableBase m) ν cs q) ++
      [stateStage T.layers (cableBase m) cs q j, γ]
    have hA : towerAfter u.length A = (M.siteLevel m i).sum := by
      rw [towerAfter_append, towerAfter_stateLevels (M.isConfig_straight m i).isState rfl hlt.le,
        (M.isConfig_straight m i).isState.bottoms_eq j hlt.le, b₁]
      simp only [towerAfter, stateStage, hw₀, γ]
      exact hn.after
    have hlA : A.length = 2 * j + 2 := by simp [A, length_flatMap_stateLevel hlt.le]
    obtain ⟨B, R, hBR, hfree⟩ := h.exists_circleBirth (k := k)
      (hS := h.towerAfter_siteTower _ _ g hn) (hS' := h.towerAfter_straddledTower hst hβ q q' g)
      (qq := q') hδ (l := T.layers[j]) (by rw [hi, List.getElem?_eq_getElem hlt])
      (pos := 2 * j + 2) (pos' := 2 * j + 2) (A := A) (post := post) (A' := A)
      (post' := [layerStage ν T.layers[j] j,
        stateStage T.layers (cableBase m) cs (startShift true j δ q') (j + 1)] ++ post)
      hlA hlA (by rw [hi, hA, b₁]) hA
      (eS.trans (by rw [hi]; exact t)) (eS'.trans (by rw [hi]; exact t'))
      (eS.trans (t.trans (by simp [cs, j, ν])))
      (eS'.trans (t'.trans (by
        simp [stateStage, cs, cc, startShift, hstraight (j + 1) (by omega), j, ν])))
    exact ⟨B, R, hBR.widen (by omega) (by omega) (by
      rw [eS.trans t]; simp [hlA]; omega) (by omega), by
      rw [if_neg (show ¬ M.stepLevel i 0 < j by omega), hi]
      exact hfree ⟨le_rfl, by omega⟩⟩

end TangleMarking

end FoamCat

end
