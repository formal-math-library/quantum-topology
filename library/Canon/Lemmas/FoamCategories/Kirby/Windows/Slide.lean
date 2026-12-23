/-
Changes of a configuration at one segment.
-/
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.Windows.PutCircles

/-!
# Slides, births and deaths of configurations

Changing the words at the two ends of one segment and its multiplicity changes the three stages
around the layer of that segment.  If the word along the segment stays up to moves, the two
blocks are isomorphic and, without circles, their maps are the multiples of one: a slide.  If it
gains small circles, the maps in the degree of the circles are free on one: births and deaths.

## Main definitions

* `FoamCat.configBlock`: the three stages around a layer.
* `FoamCat.IsWindowChange`: two configurations that differ at one segment.

## Main results

* `FoamCat.IsWindowChange.exists_window`: the towers differ in one window.
* `FoamCat.IsWindowChange.layerThrough_eq`: the words through the segments of the two blocks.
* `FoamCat.hasFreeHom_slide`, `FoamCat.nonempty_iso_slideBlock`: slides.
* `FoamCat.exists_circles_birth`, `FoamCat.hasFreeHom_birth`: births and deaths of circles.
* `FoamCat.HasFreeHom.spanned_by_iso`: a slide is spanned by any isomorphism.
* `FoamCat.startMultiplicity_of_follows`: the multiplicity before a segment.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- Caps followed by cups, through a segment. -/
theorem isCapsCups_orientWord {n : ℕ} {a b : List PlanarPiece}
    (ha : ∀ p ∈ a, ∃ i, p = PlanarPiece.cap i) (hb : ∀ p ∈ b, ∃ i, p = PlanarPiece.cup i)
    (hf : Fits n (a ++ b)) (fwd : Bool) :
    IsCapsCups (orientWord fwd n (a ++ b)).1 (orientWord fwd n (a ++ b)).2 := by
  cases fwd
  · obtain ⟨g, -, gc⟩ := fits_turnWord hf
    refine ⟨gc.trans (by rw [wordCrossings_append, wordCrossings_of_caps ha,
      wordCrossings_of_cups hb]), turnWord (wordAfter n a) b, turnWord n a,
      turnWord_of_cups hb, turnWord_of_caps ha, ?_, WordMove.of_eq (turnWord_append n a b)⟩
    rw [← turnWord_append]
    exact g
  · exact ⟨by simp [orientWord, wordCrossings_of_caps ha, wordCrossings_of_cups hb],
      a, b, ha, hb, hf, .refl _ _⟩

/-- Moves of the word along a segment move the word through it. -/
theorem orientWord_move {n : ℕ} {w w' : List PlanarPiece} (h : WordMove n w w') (hf : Fits n w)
    (fwd : Bool) : (orientWord fwd n w').1 = (orientWord fwd n w).1 ∧
      WordMove (orientWord fwd n w).1 (orientWord fwd n w).2 (orientWord fwd n w').2 := by
  cases fwd
  · exact ⟨h.wordAfter_eq, h.turn hf⟩
  · exact ⟨rfl, h⟩

/-- A change of one entry up to moves is a move bundle by bundle. -/
theorem sideMove_cut {T₁ T₃ : List (ℕ × List PlanarPiece)} {x y : ℕ × List PlanarPiece}
    (h : y.1 = x.1 ∧ WordMove x.1 x.2 y.2) : SideMove (T₁ ++ x :: T₃) (T₁ ++ y :: T₃) :=
  List.rel_append (List.forall₂_same.2 fun _ _ => ⟨rfl, .refl _ _⟩)
    (.cons h (List.forall₂_same.2 fun _ _ => ⟨rfl, .refl _ _⟩))

/-- An entry of a list cuts it. -/
theorem exists_cut_getElem? {α : Type} {L : List α} {t : ℕ} {x : α} (h : L[t]? = some x) :
    ∃ L₁ L₃, L = L₁ ++ x :: L₃ ∧ ∀ y, L.set t y = L₁ ++ y :: L₃ := by
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨L.take t, L.drop (t + 1), by rw [← List.drop_eq_getElem_cons ht, List.take_append_drop],
    fun y => List.set_eq_take_append_cons_drop.trans (if_pos ht)⟩

variable (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- The three stages of a configuration around the layer above the level `j`. -/
def configBlock (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (q : ℕ → ℤ) (l : TangleLayer r)
    (j : ℕ) : List TowerStage :=
  [stateStage ls base (configPieces u ls base ν W) q j, layerStage ν l j,
    stateStage ls base (configPieces u ls base ν W) q (j + 1)]

/-- Two configurations that differ only at the segment `s`, in its multiplicity, the words at its
ends and the shifts of the levels around it. -/
structure IsWindowChange (s : ℕ × ℕ) (σ : Segment r) (ν ν' : ℕ × ℕ → ℕ)
    (W W' : ℕ × ℕ → List PlanarPiece) (q q' : ℕ → ℤ) : Prop where
  config : IsConfig u ls base ν W
  config' : IsConfig u ls base ν' W'
  segment : segmentAt ls s = some σ
  words_eq : ∀ P, P ≠ σ.tail → P ≠ σ.head → W P = W' P
  mult_eq : ∀ s', s' ≠ s → ν s' = ν' s'
  shift_eq : ∀ i, i ≠ s.1 → i ≠ s.1 + 1 → q i = q' i

variable {u ls base} {v : List Bool}
  {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ}

/-- The two levels of a layer. -/
theorem configPieces_layer
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (h : IsConfig u ls base ν W) {j : ℕ} {l : TangleLayer r}
    (hl : ls[j]? = some l) :
    let A := belowMultiplicities u ls base ν j
    let C := aboveMultiplicities u ls base ν (j + 1)
    configPieces u ls base ν W j = levelPieces (l.dom TangleStrand.reverse PEmpty.elim) A
        ((bottomSlots l).map fun t => ν (j, t)) W j ∧
      configPieces u ls base ν W (j + 1) = levelPieces (l.cod TangleStrand.reverse PEmpty.elim)
        ((topSlots l).map fun t => ν (j, t)) C W (j + 1) ∧
      IsLevel (l.dom TangleStrand.reverse PEmpty.elim) A
        ((bottomSlots l).map fun t => ν (j, t)) W j ∧
      IsLevel (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map fun t => ν (j, t)) C W
        (j + 1) := by
  intro A C
  have hj := (List.getElem?_eq_some_iff.1 hl).1
  have e₁ := (levelWord_eq hp).1 j l hl
  have e₂ : levelWord u ls (j + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  have e₃ : aboveMultiplicities u ls base ν j = (bottomSlots l).map fun t => ν (j, t) := by
    simp [aboveMultiplicities, hl]
  have e₄ : belowMultiplicities u ls base ν (j + 1) = (topSlots l).map fun t => ν (j, t) := by
    simp [belowMultiplicities, hl]
  exact ⟨by simp only [configPieces, A, e₁, e₃], by simp only [configPieces, C, e₂, e₄],
    e₁ ▸ e₃ ▸ h j hj.le, e₂ ▸ e₄ ▸ h (j + 1) hj⟩

/-- A change at a segment leaves the multiplicities outside its block. -/
theorem IsWindowChange.outside_eq {s : ℕ × ℕ} {σ : Segment r}
    (h : IsWindowChange u ls base s σ ν ν' W W' q q') :
    belowMultiplicities u ls base ν s.1 = belowMultiplicities u ls base ν' s.1 ∧
      aboveMultiplicities u ls base ν (s.1 + 1) = aboveMultiplicities u ls base ν' (s.1 + 1) := by
  refine ⟨?_, ?_⟩
  · rcases hj : s.1 with _ | i
    · rfl
    · simp only [belowMultiplicities]
      cases ls[i]? with
      | none => rfl
      | some l =>
        refine List.map_congr_left fun t _ => h.mult_eq _ fun e => ?_
        have := congrArg Prod.fst e
        simp only at this
        omega
  · simp only [aboveMultiplicities]
    cases ls[s.1 + 1]? with
    | none => rfl
    | some l =>
      refine List.map_congr_left fun t _ => h.mult_eq _ fun e => ?_
      have := congrArg Prod.fst e
      simp only at this
      omega

/-- **The towers differ in one window.** -/
theorem IsWindowChange.exists_window {s : ℕ × ℕ} {σ : Segment r}
    (h : IsWindowChange u ls base s σ ν ν' W W' q q') (hbase : base none = 1) {l : TangleLayer r}
    (hl : ls[s.1]? = some l) :
    ∃ pre post : List TowerStage, pre.length = 2 * s.1 ∧
      stateTower ls base ν (configPieces u ls base ν W) q =
        pre ++ (configBlock u ls base ν W q l s.1 ++ post) ∧
      stateTower ls base ν' (configPieces u ls base ν' W') q' =
        pre ++ (configBlock u ls base ν' W' q' l s.1 ++ post) ∧
      towerAfter u.length pre = (belowMultiplicities u ls base ν s.1).sum ∧
      towerAfter (belowMultiplicities u ls base ν s.1).sum (configBlock u ls base ν W q l s.1) =
        (aboveMultiplicities u ls base ν (s.1 + 1)).sum ∧
      towerAfter (belowMultiplicities u ls base ν s.1).sum
          (configBlock u ls base ν' W' q' l s.1) =
        (aboveMultiplicities u ls base ν (s.1 + 1)).sum := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨e₁, e₂⟩ := h.outside_eq
  obtain ⟨l', hl', hσ⟩ := segmentAt_eq_some.1 h.segment
  obtain rfl : ls[s.1] = l' := Option.some_injective _ (hl.symm.trans hl')
  have hend : σ.tail.1 = s.1 ∨ σ.tail.1 = s.1 + 1 := by
    rcases ((isEnd_layerSegments hσ).1 σ.tail).1 (Or.inl rfl) with ⟨e, -⟩ | ⟨e, -⟩
    exacts [Or.inl e, Or.inr e]
  have hend' : σ.head.1 = s.1 ∨ σ.head.1 = s.1 + 1 := by
    rcases ((isEnd_layerSegments hσ).1 σ.head).1 (Or.inr rfl) with ⟨e, -⟩ | ⟨e, -⟩
    exacts [Or.inl e, Or.inr e]
  obtain ⟨pre, post, hlen, hpre, t, t'⟩ := stateTower_surgery_layer
    (μ := ν) (μ' := ν') (P := configPieces u ls base ν W) (P' := configPieces u ls base ν' W')
    (q := q) (q' := q') (base := base) hj
    (fun i hi hi' => configPieces_congr
      (fun P => h.words_eq _
        (fun e => by
          have := congrArg Prod.fst e
          simp only at this
          omega)
        (fun e => by
          have := congrArg Prod.fst e
          simp only at this
          omega))
      fun i' t hi'' => h.mult_eq _ fun e => by
        have := congrArg Prod.fst e
        simp only at this
        omega)
    h.shift_eq (fun i t hi => h.mult_eq _ fun e => hi (congrArg Prod.fst e))
  have hn : towerAfter u.length pre = (belowMultiplicities u ls base ν s.1).sum := by
    rw [hpre, towerAfter_stateLevels h.config.isState hbase hj.le,
      h.config.isState.bottoms_eq s.1 hj.le]
  refine ⟨pre, post, hlen, t.trans (by simp [configBlock]), t'.trans (by simp [configBlock]),
    hn, ?_, ?_⟩
  · rw [configBlock, towerAfter_three, ← h.config.isState.bottoms_eq s.1 hj.le,
      wordAfter_stateBlock (h.config.isState.layerSides hj), h.config.isState.tops_eq _ hj]
  · rw [configBlock, towerAfter_three, e₁, ← h.config'.isState.bottoms_eq s.1 hj.le,
      wordAfter_stateBlock (h.config'.isState.layerSides hj), h.config'.isState.tops_eq _ hj, e₂]

variable (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) {j t : ℕ} {l : TangleLayer r} {σ : Segment r}
  (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q') (hl : ls[j]? = some l)

include hp h hl

/-- **The words through the segments of the two blocks**: they agree off the changed segment. -/
theorem IsWindowChange.layerThrough_eq :
    let T := layerThrough l (configPieces u ls base ν W j) (configPieces u ls base ν W (j + 1))
    let T' := layerThrough l (configPieces u ls base ν' W' j) (configPieces u ls base ν' W' (j + 1))
    let n := startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ
    T[t]? = some (orientWord (segmentForward j σ) n (W σ.tail ++ W σ.head)) ∧
      T' = T.set t (orientWord (segmentForward j σ) n (W' σ.tail ++ W' σ.head)) ∧
      Fits n (W σ.tail ++ W σ.head) ∧ Fits n (W' σ.tail ++ W' σ.head) := by
  intro T T' n
  obtain ⟨e₁, e₂⟩ := h.outside_eq
  obtain ⟨a₁, a₂, hA, hC⟩ := configPieces_layer hp h.config hl
  obtain ⟨b₁, b₂, hA', hC'⟩ := configPieces_layer hp h.config' hl
  obtain ⟨l', hl', hσ⟩ := segmentAt_eq_some.1 h.segment
  obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
  simp only at e₁ e₂ hσ
  rw [← e₁] at b₁ hA'
  rw [← e₂] at b₂ hC'
  obtain ⟨g, fT, fT', fH⟩ := getElem?_layerThrough hA hC hσ
  obtain ⟨g', fT₂, fT₂', fH'⟩ := getElem?_layerThrough hA' hC' hσ
  refine ⟨by simp only [T, a₁, a₂]; exact g, ?_, fits_append.2 ⟨fT, by rw [fT']; exact fH⟩,
    fits_append.2 ⟨fT₂, by rw [fT₂']; exact fH'⟩⟩
  refine List.ext_getElem? fun t' => ?_
  have hlen : t < T.length := by
    simp only [T, layerThrough, List.length_map, List.length_range]
    exact segmentCount_eq l j ▸ (List.getElem?_eq_some_iff.1 hσ).1
  rw [List.getElem?_set]
  split
  · subst t'
    simp only [T', b₁, b₂]
    exact g'
  · rename_i hne
    rcases hs : (layerSegments l j)[t']? with _ | τ
    · have hge := List.getElem?_eq_none_iff.1 hs
      rw [List.getElem?_eq_none, List.getElem?_eq_none] <;>
        simpa [T, T', layerThrough, segmentCount_eq l j] using hge
    · simp only [T, T', a₁, a₂, b₁, b₂]
      rw [(getElem?_layerThrough hA hC hs).1, (getElem?_layerThrough hA' hC' hs).1]
      have hP : ∀ P, (τ.tail = P ∨ τ.head = P) → W P = W' P := fun P hP => by
        refine h.words_eq P (fun e => hne ?_) (fun e => hne ?_)
        all_goals
          have hP' := ((isEnd_layerSegments hs).1 P).1 hP
        · subst e
          rcases ((isEnd_layerSegments hσ).1 σ.tail).1 (Or.inl rfl) with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ <;>
            rcases hP' with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩ <;>
            first
              | omega
              | exact Option.some_injective _ (q₂.symm.trans p₂)
        · subst e
          rcases ((isEnd_layerSegments hσ).1 σ.head).1 (Or.inr rfl) with ⟨q₁, q₂⟩ | ⟨q₁, q₂⟩ <;>
            rcases hP' with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩ <;>
            first
              | omega
              | exact Option.some_injective _ (q₂.symm.trans p₂)
      rw [hP _ (Or.inl rfl), hP _ (Or.inr rfl)]

variable {k : Type} [CommRing k] {m c : ℕ} (hm : (belowMultiplicities u ls base ν j).sum = m)
  (hb : towerAfter m (configBlock u ls base ν W q l j) = c)
  (hb' : towerAfter m (configBlock u ls base ν' W' q' l j) = c)

omit hp h hl in
theorem sum_sideBottoms_config (hW : IsConfig u ls base ν W) (hj : j < ls.length) :
    (sideBottoms (configPieces u ls base ν W j)).sum = (belowMultiplicities u ls base ν j).sum := by
  rw [hW.isState.bottoms_eq j hj.le]

include hm hb hb'

/-- **A slide is an isomorphism.** -/
theorem nonempty_iso_slideBlock
    (hword : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head)
      (W' σ.tail ++ W' σ.head))
    (hq : q j + q (j + 1) = q' j + q' (j + 1)) :
    Nonempty (toHtpy.obj (castTop hb (towerComplex k m (configBlock u ls base ν W q l j))).1 ≅
      toHtpy.obj (castTop hb' (towerComplex k m (configBlock u ls base ν' W' q' l j))).1) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨g, hT, fn, -⟩ := h.layerThrough_eq hp hl
  refine nonempty_iso_stateBlock (h.config.isState.layerSides hj) (h.config'.isState.layerSides hj)
    ((sum_sideBottoms_config h.config hj).trans hm)
    ((sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)) hb hb' ?_ hq
  obtain ⟨T₁, T₃, e, e'⟩ := exists_cut_getElem? g
  rw [hT, e', e]
  exact sideMove_cut (orientWord_move hword fn _)

/-- **The maps of a slide are the multiples of one.** -/
theorem hasFreeHom_slide
    (hword : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head)
      (W' σ.tail ++ W' σ.head))
    (hq : q j + q (j + 1) = q' j + q' (j + 1))
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2) :
    HasFreeHom (castTop hb (towerComplex k m (configBlock u ls base ν W q l j)))
        (castTop hb' (towerComplex k m (configBlock u ls base ν' W' q' l j))) ∧
      HasFreeHom (castTop hb' (towerComplex k m (configBlock u ls base ν' W' q' l j)))
        (castTop hb (towerComplex k m (configBlock u ls base ν W q l j))) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨g, hT, fn, -⟩ := h.layerThrough_eq hp hl
  obtain ⟨T₁, T₃, e, e'⟩ := exists_cut_getElem? g
  rw [e'] at hT
  have hmove := sideMove_cut (T₁ := T₁) (T₃ := T₃)
    (orientWord_move hword fn (segmentForward j σ))
  rw [← e, ← hT] at hmove
  exact hasFreeHom_stateBlock (h.config.isState.layerSides hj) (h.config'.isState.layerSides hj)
    ((sum_sideBottoms_config h.config hj).trans hm)
    ((sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm)) hb hb' hmove hfree hq

variable [Nontrivial k] {d : ℕ} {w' : List PlanarPiece}
  (hmove : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) w')
  (hcirc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) w' d)
  (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
    (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)

include hmove hcirc hfree

omit hb hb' in
/-- **Circles born in a segment**: the two blocks move to crossings on smoothings with one
diagram, the second with the circles; the crossings are those of the normal form. -/
theorem exists_circles_birth : ∃ (b : ℕ) (U U' C : List PlanarPiece)
    (D : TemperleyLiebB.Diagram m b),
    C = normalCrossings l (layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1))) ∧
    IsCrossingWord b C ∧ WordMove m (stagesWord (configBlock u ls base ν W q l j)) (U ++ C) ∧
      WordMove m (stagesWord (configBlock u ls base ν' W' q' l j)) (U' ++ C) ∧
      HasSmoothing k m U D 0 ∧ HasSmoothing k m U' D d := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨g, hT, fn, -⟩ := h.layerThrough_eq hp hl
  obtain ⟨he, n₁, n₂⟩ := stateBlock_normal (q := q) (q' := q') (ls := ls) (base := base)
    (h.config.isState.layerSides hj) (h.config'.isState.layerSides hj)
    ((sum_sideBottoms_config h.config hj).trans hm)
    ((sum_sideBottoms_config h.config' hj).trans (h.outside_eq.1 ▸ hm))
  obtain ⟨-, hS, hN⟩ := wordMove_layerNormal (h.config.isState.layerSides hj) he
  rw [(sum_sideBottoms_config h.config hj).trans hm] at hN
  obtain ⟨T₁, T₃, e, e'⟩ := exists_cut_getElem? g
  rw [e'] at hT
  obtain ⟨c₁, hv⟩ := normalPieces_spec (l := ls[j]) (by simp [layerThrough]) hfree hS
  rw [hN] at c₁ hv
  obtain ⟨ho, ho'⟩ := hcirc.orient fn (segmentForward j σ)
  rw [e] at hS hN c₁ hv n₁
  rw [hT] at n₂
  obtain ⟨z₁, z₂, z₃⟩ := ho'.exists_layerNormal (L := ls[j]) hS
  rw [hN] at z₃ z₁
  have e₀ : orientWord (segmentForward j σ)
      (startMultiplicity j (belowMultiplicities u ls base ν j)
        (aboveMultiplicities u ls base ν (j + 1)) σ) w' =
      ((orientWord (segmentForward j σ)
        (startMultiplicity j (belowMultiplicities u ls base ν j)
          (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head)).1,
      (orientWord (segmentForward j σ)
        (startMultiplicity j (belowMultiplicities u ls base ν j)
          (aboveMultiplicities u ls base ν (j + 1)) σ) w').2) :=
    Prod.ext ho rfl
  have hS' := (wordMove_layerNormal (h.config'.isState.layerSides hj) fun t ht =>
    length_layerParallels (μ := ν') (segmentCount_eq ls[j] j ▸ ht)).2.1
  rw [hT] at hS'
  have hc := (sideMove_cut (T₁ := T₁) (T₃ := T₃)
    (orientWord_move hmove.symm (hcirc.spec fn).1 (segmentForward j σ))).layerNormal
    (l := ls[j]) hS'
  rw [e₀, z₁] at hc
  replace n₂ := n₂.trans hc.symm
  obtain ⟨b, D, hD⟩ := c₁.exists_hasSmoothing k
  rw [hD.wordAfter_eq] at hv
  refine ⟨b, _, _, _, D, (congrArg (normalCrossings ls[j]) e).symm, hv, ?_, ?_, hD, by
    simpa using z₃.hasSmoothing (hN ▸ (fits_sideWord (isSide_normalPieces hS)).1) hD⟩
  · simpa [stagesWord, configBlock, layerNormal] using n₁
  · simpa [stagesWord, configBlock, layerNormal, z₂] using n₂

/-- **Births and deaths**: in the degree of the circles the maps are free on one. -/
theorem hasFreeHom_birth :
    (q j + q (j + 1) - (q' j + q' (j + 1)) = d →
      HasFreeHom (castTop hb (towerComplex k m (configBlock u ls base ν W q l j)))
        (castTop hb' (towerComplex k m (configBlock u ls base ν' W' q' l j)))) ∧
      (q' j + q' (j + 1) - (q j + q (j + 1)) = d →
        HasFreeHom (castTop hb' (towerComplex k m (configBlock u ls base ν' W' q' l j)))
          (castTop hb (towerComplex k m (configBlock u ls base ν W q l j)))) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨b, U, U', C, D, -, hC, m₁, m₂, hU, hU'⟩ :=
    exists_circles_birth hp h hl (k := k) hm hmove hcirc hfree
  simp only [stagesWord, configBlock, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← List.append_assoc] at m₁ m₂
  have hstep : IsStepWord k (d : ℤ) m _ _ :=
    ⟨b, U, U', C, D, D, 0, d, hC, m₁, m₂, hU, hU', by simpa using isApart_birth D 0 d⟩
  obtain ⟨sh, sq⟩ := shift_stateBlock (ls := ls) (base := base) (q := q)
    (h.config.isState.layerSides hj)
  obtain ⟨sh', sq'⟩ := shift_stateBlock (ls := ls) (base := base) (q := q')
    (h.config'.isState.layerSides hj)
  have c₁ := (towerAfter_three _ _ _ _).symm.trans hb
  have c₂ := (towerAfter_three _ _ _ _).symm.trans hb'
  exact ⟨fun hq => hasFreeHom_block hstep hb hb' c₁ c₂ (sh.trans sh'.symm)
      (by rw [sq, sq']; omega),
    fun hq => hasFreeHom_block hstep.symm hb' hb c₂ c₁ (sh'.trans sh.symm)
      (by rw [sq, sq']; omega)⟩

omit hp h hl hm hb hb' hmove hcirc hfree

/-- **The multiplicity before a segment** is that of the segment it follows. -/
theorem startMultiplicity_of_follows {s s' : ℕ × ℕ} {σ : Segment r}
    (hσ : segmentAt ls s = some σ) (hf : Follows ls s' s) (hne : s ≠ s') :
    startMultiplicity s.1 (belowMultiplicities u ls base ν s.1)
      (aboveMultiplicities u ls base ν (s.1 + 1)) σ = ν s' := by
  obtain ⟨τ, σ', hτ, hσ', e⟩ := hf
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  obtain ⟨l₁, l₂, hl₁, hl₂, hc⟩ :=
    exists_slots_of_sharedEnd hne hσ hτ (P := σ.tail) (Or.inl rfl) (Or.inr e)
  rcases hc with ⟨e₁, e₂, -, h₄⟩ | ⟨e₁, e₂, -, h₄⟩
  · simp [startMultiplicity, e₁, e₂, belowMultiplicities, hl₂, h₄, List.getD]
  · have hne' : σ.tail.1 ≠ s.1 := by omega
    simp only [startMultiplicity, if_neg hne', aboveMultiplicities, ← e₂, hl₂, Option.elim_some,
      List.getD, List.getElem?_map, h₄, Option.map_some, Option.getD_some]

omit [Nontrivial k] in
/-- **A free pair with an isomorphism is spanned by it.** -/
theorem HasFreeHom.spanned_by_iso {N : ℕ} {X Y : TangleKom k N} (hXY : HasFreeHom X Y)
    (i : toHtpy.obj X.1 ≅ toHtpy.obj Y.1) :
    (∀ f : toHtpy.obj X.1 ⟶ toHtpy.obj Y.1, ∃ c : k, f = c • i.hom) ∧
      ∀ c : k, c • i.hom = 0 → c = 0 := by
  obtain ⟨D, hs, hz⟩ := hXY
  obtain ⟨c₀, hc₀⟩ := hs i.hom
  obtain ⟨c₁, hc₁⟩ := hs (D ≫ i.inv ≫ D)
  have hcc : c₀ * c₁ = 1 := by
    refine sub_eq_zero.1 (hz (c₀ * c₁ - 1) ?_)
    rw [sub_smul, one_smul, mul_smul, ← hc₁, ← Linear.comp_smul, ← Linear.comp_smul, ← hc₀,
      Iso.inv_hom_id, Category.comp_id, sub_self]
  refine ⟨fun f => ?_, fun c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := hs f
    exact ⟨c * c₁, by rw [hc₀, smul_smul, mul_assoc, mul_comm c₁, hcc, mul_one]⟩
  · have : c * c₀ = 0 := hz _ (by rw [mul_smul, ← hc₀]; exact hc)
    calc c = c * (c₀ * c₁) := by rw [hcc, mul_one]
      _ = 0 := by rw [← mul_assoc, this, zero_mul]

end FoamCat

end
