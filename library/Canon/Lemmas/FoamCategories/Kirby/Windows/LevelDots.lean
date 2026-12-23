/-
Dots at the points of the levels of a state, compared across its layers.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.Exchange
import Canon.Lemmas.FoamCategories.Kirby.Windows.SegmentDot

/-!
# Dots at the levels of a state

A dot at a point below or above a junction raises the shift of that level by two.  The move of
these two degrees from a level to the next takes the dot at an end of a strand of the layer to the
sign times the dot at its other end; ends on one side need no move, and neither do the two sides
of one junction.

## Main definitions

* `FoamCat.bumpShift`: a level raised by two.
* `FoamCat.IsLevelDot`: the dot at a place below or above a junction.
* `FoamCat.IsLevelStep`: two degrees moved to the next level, taking dots along the layer.

## Main results

* `FoamCat.exists_isLevelDot`: level dots exist.
* `FoamCat.exists_isLevelStep`: the move exists and is an isomorphism.
* `FoamCat.IsLevelDot.eq_smul_junction`, `FoamCat.IsLevelDot.eq_smul_turn_below`,
  `FoamCat.IsLevelDot.eq_smul_turn_above`: dots on one level.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The shifts with two more at the level `j`. -/
def bumpShift (q : ℕ → ℤ) (j : ℕ) : ℕ → ℤ := fun i => if i = j then q i + 2 else q i

/-- The word of the layer above the level `j`. -/
abbrev layerWord (μ : ℕ × ℕ → ℕ) (l : TangleLayer r) (j : ℕ) : List PlanarPiece :=
  (layerStage μ l j).word

/-- Windows with equal stages have the same lifts of isomorphisms. -/
theorem exists_iso_lift_congr {R : Type} [CommRing R] {n b m c m' c' pos : ℕ}
    {B B' C C' S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {hB : towerAfter m B = c} {hB' : towerAfter m B' = c} {hC : towerAfter m' C = c'}
    {hC' : towerAfter m' C' = c'} {g : towerArrow R m B hB ⟶ towerArrow R m B' hB'}
    {f : towerArrow R n S hS ⟶ towerArrow R n S' hS'} (em : m = m') (e : B = C) (e' : B' = C')
    (hg : IsIso g) (h : IsLift pos g f) :
    ∃ G : towerArrow R m' C hC ⟶ towerArrow R m' C' hC', IsIso G ∧ IsLift pos G f := by
  subst em e e'
  obtain rfl : c = c' := hB.symm.trans hC
  exact ⟨g, hg, h⟩

variable {k : Type} [CommRing k] {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {P : ℕ → List (ℕ × List PlanarPiece)}
  {q : ℕ → ℤ} {b : ℕ}

/-- The map `f` is the dot at the place `x` of the junction at the level `j`, below it on the left
and above it on the right. -/
def IsLevelDot (j : ℕ) (x : ℕ ⊕ ℕ) {hS : towerAfter u.length (stateTower ls base μ P q) = b}
    {hS' : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
    (f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) hS') : Prop :=
  ∃ (hw : wordAfter (sideBottoms (P j)).sum (sideWord (P j)) = (sideTops (P j)).sum)
    (y : Fin (sideBottoms (P j)).sum ⊕ Fin (sideTops (P j)).sum),
    Sum.map Fin.val Fin.val y = x ∧
      IsLift (2 * j) (stageDot (junctionBalance ls base j) (junctionBalance ls base j + q j)
        (sideWord (P j)) hw (boundaryEquiv _ _ y)) f

variable {hS : towerAfter u.length (stateTower ls base μ P q) = b}

section Levels

variable {j : ℕ} {hS' : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
  {x x' : ℕ ⊕ ℕ} {e : ℕ} {f f' : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
    towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) hS'}

/-- **Level dots exist** at the places with room. -/
theorem exists_isLevelDot (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hj : j ≤ ls.length) (y : Fin (sideBottoms (P j)).sum ⊕ Fin (sideTops (P j)).sum) :
    ∃ f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
        towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) hS',
      IsLevelDot j (Sum.map Fin.val Fin.val y) f := by
  obtain ⟨pre, post, hlen, hpre, e₁, e₂⟩ := stateTower_surgery_junction (μ := μ) (P := P)
    (P' := P) (q := q) (q' := bumpShift q j) (base := base) hj (fun _ _ => rfl)
    fun i hi => (if_neg hi).symm
  have hw := (fits_sideWord (hst.fits j hj)).2
  have hn : towerAfter u.length pre = (sideBottoms (P j)).sum := by
    rw [hpre, towerAfter_stateLevels hst hbase hj]
  have hpost : towerAfter (sideTops (P j)).sum post = b := by
    rw [← hw]
    have := hS
    rw [e₁, show stateStage ls base P q j :: post = [stateStage ls base P q j] ++ post from rfl,
      towerAfter_append, towerAfter_append, hn] at this
    exact this
  obtain ⟨f, hf⟩ := exists_isLift (k := k) (stageDot (junctionBalance ls base j)
    (junctionBalance ls base j + q j) (sideWord (P j)) hw (boundaryEquiv _ _ y))
    (S := stateTower ls base μ P q) (S' := stateTower ls base μ P (bumpShift q j))
    (pre := pre) (post := post) (hS := hS) (hS' := hS') e₁
    (by
      rw [e₂]
      simp [stateStage, bumpShift, add_assoc])
    hn hpost
  exact ⟨f, hw, y, rfl, hlen ▸ hf⟩

/-- **The two sides of a junction**: ends of one strand of its word carry one dot up to sign. -/
theorem IsLevelDot.eq_smul_junction
    (hd : SlidesPlaces (wordComplex k (sideBottoms (P j)).sum (sideWord (P j))) x x' e)
    (h : IsLevelDot j x f) (h' : IsLevelDot j x' f') : f = (-1 : k) ^ e • f' := by
  obtain ⟨hw, y, hy, hf⟩ := h
  obtain ⟨_, y', hy', hf'⟩ := h'
  obtain ⟨z, z', hz, hz', he⟩ := hd.exists_stageDot (h := junctionBalance ls base j)
    (q := junctionBalance ls base j + q j) (hw := hw)
  obtain rfl := place_injective (hy.trans hz.symm)
  obtain rfl := place_injective (hy'.trans hz'.symm)
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  rw [he] at hf
  exact hf.eq (hf'.smul _)

end Levels

variable {j : ℕ} {l : TangleLayer r}

/-- The map `step` moves two degrees from the level `j` to the next and takes the dot at a place on
top of the junction to the sign times the dot where its strand leaves the layer. -/
def IsLevelStep (q : ℕ → ℤ) (j : ℕ) (l : TangleLayer r)
    {h₁ : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
    {h₂ : towerAfter u.length (stateTower ls base μ P (bumpShift q (j + 1))) = b}
    (step : towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁ ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q (j + 1))) h₂) : Prop :=
  ∀ {hS : towerAfter u.length (stateTower ls base μ P q) = b} {i i' e : ℕ}
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁}
    {g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q (j + 1))) h₂},
    SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
        (.inl i) (.inr i') e →
      IsLevelDot j (.inr i) f → IsLevelDot (j + 1) (.inl i') g → f ≫ step = (-1 : k) ^ e • g

/-- The facts of the three stages around a layer. -/
structure IsLayerWindow (q : ℕ → ℤ) (j : ℕ) (l : TangleLayer r) (u : List Bool)
    (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ)
    (P : ℕ → List (ℕ × List PlanarPiece)) (b : ℕ) (pre post : List TowerStage) : Prop where
  length_pre : pre.length = 2 * j
  below : wordAfter (sideBottoms (P j)).sum (sideWord (P j)) = (sideTops (P j)).sum
  middle : wordAfter (sideTops (P j)).sum (layerWord μ l j) = (sideBottoms (P (j + 1))).sum
  above : wordAfter (sideBottoms (P (j + 1))).sum (sideWord (P (j + 1))) =
    (sideTops (P (j + 1))).sum
  width : ((bottomSlots l).map fun s => μ (j, s)).sum = (sideTops (P j)).sum
  pre_eq : towerAfter u.length pre = (sideBottoms (P j)).sum
  post_eq : towerAfter (sideTops (P (j + 1))).sum post = b
  tower_eq : ∀ q' : ℕ → ℤ, (∀ i, i ≠ j → i ≠ j + 1 → q i = q' i) →
    stateTower ls base μ P q' = pre ++ ([stateStage ls base P q' j, layerStage μ l j,
      stateStage ls base P q' (j + 1)] ++ post)

variable {pre post : List TowerStage} (W : IsLayerWindow q j l u ls base μ P b pre post)
  (s t : ℤ)

/-- The layer of the level `j` with the junction above it. -/
abbrev upperStages (q' : ℤ) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) (j : ℕ) (l : TangleLayer r) :
    List TowerStage :=
  [((layerStage μ l j).hShift, (layerStage μ l j).qShift, layerWord μ l j),
    (junctionBalance ls base (j + 1), q', sideWord (P (j + 1)))]

/-- The junction at the level `j` with the layer above it. -/
abbrev lowerStages (q' : ℤ) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) (j : ℕ) (l : TangleLayer r) :
    List TowerStage :=
  [(junctionBalance ls base j, q', sideWord (P j)),
    ((layerStage μ l j).hShift, (layerStage μ l j).qShift, layerWord μ l j)]

/-- The three stages with the shifts `s` and `t` at the junctions. -/
abbrev windowStages (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) (j : ℕ) (l : TangleLayer r) :
    List TowerStage :=
  (junctionBalance ls base j, s, sideWord (P j)) :: upperStages t ls base μ P j l

include W

theorem IsLayerWindow.towerAfter_upper :
    towerAfter (sideTops (P j)).sum (upperStages t ls base μ P j l) =
      (sideTops (P (j + 1))).sum :=
  (congrArg (wordAfter · _) W.middle).trans W.above

theorem IsLayerWindow.towerAfter_lower :
    towerAfter (sideBottoms (P j)).sum (lowerStages s ls base μ P j l) =
      (sideBottoms (P (j + 1))).sum :=
  (congrArg (wordAfter · _) W.below).trans W.middle

theorem IsLayerWindow.towerAfter_window :
    towerAfter (sideBottoms (P j)).sum (windowStages s t ls base μ P j l) =
      (sideTops (P (j + 1))).sum :=
  (congrArg (towerAfter · _) W.below).trans (W.towerAfter_upper t)

omit W in
theorem windowStages_eq (q' : ℕ → ℤ) : [stateStage ls base P q' j, layerStage μ l j,
    stateStage ls base P q' (j + 1)] = windowStages (junctionBalance ls base j + q' j)
      (junctionBalance ls base (j + 1) + q' (j + 1)) ls base μ P j l :=
  rfl

/-- The tower with the window and the raised lower junction. -/
theorem IsLayerWindow.tower_bump : stateTower ls base μ P (bumpShift q j) =
    pre ++ (windowStages (junctionBalance ls base j + q j + 2)
      (junctionBalance ls base (j + 1) + q (j + 1)) ls base μ P j l ++ post) := by
  rw [W.tower_eq (bumpShift q j) fun i hi _ => (if_neg hi).symm, windowStages_eq]
  simp [bumpShift, add_assoc]

/-- The tower with the window and the raised upper junction. -/
theorem IsLayerWindow.tower_bump_succ : stateTower ls base μ P (bumpShift q (j + 1)) =
    pre ++ (windowStages (junctionBalance ls base j + q j)
      (junctionBalance ls base (j + 1) + q (j + 1) + 2) ls base μ P j l ++ post) := by
  rw [W.tower_eq (bumpShift q (j + 1)) fun i _ hi => (if_neg hi).symm, windowStages_eq]
  simp [bumpShift, add_assoc]

variable {h₁ : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
  {h₂ : towerAfter u.length (stateTower ls base μ P (bumpShift q (j + 1))) = b} {x : ℕ ⊕ ℕ}

/-- A dot of the lower junction, lifted from the window. -/
theorem IsLayerWindow.lift_below {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁}
    (hf : IsLevelDot j x f) : ∃ y, Sum.map Fin.val Fin.val y = x ∧
      IsLift (2 * j) (extendAbove
        (B := [(junctionBalance ls base j, junctionBalance ls base j + q j, sideWord (P j))])
        (B' := [(junctionBalance ls base j, junctionBalance ls base j + q j + 2, sideWord (P j))])
        (upperStages (junctionBalance ls base (j + 1) + q (j + 1)) ls base μ P j l) W.below W.below
        (W.towerAfter_upper _) (W.towerAfter_window _ _) (W.towerAfter_window _ _)
        (stageDot (junctionBalance ls base j) (junctionBalance ls base j + q j) (sideWord (P j))
          W.below (boundaryEquiv _ _ y))) f := by
  obtain ⟨hw, y, hy, hf⟩ := hf
  refine ⟨y, hy, ?_⟩
  obtain ⟨f₂, hf₂⟩ := exists_isLift (k := k) (extendAbove
      (B := [(junctionBalance ls base j, junctionBalance ls base j + q j, sideWord (P j))])
      (B' := [(junctionBalance ls base j, junctionBalance ls base j + q j + 2, sideWord (P j))])
      (upperStages (junctionBalance ls base (j + 1) + q (j + 1)) ls base μ P j l) W.below W.below
      (W.towerAfter_upper _) (W.towerAfter_window _ _) (W.towerAfter_window _ _)
      (stageDot (junctionBalance ls base j) (junctionBalance ls base j + q j) (sideWord (P j))
        hw (boundaryEquiv _ _ y)))
    (hS := hS) (hS' := h₁) (W.tower_eq q fun _ _ _ => rfl) W.tower_bump W.pre_eq W.post_eq
  rw [W.length_pre] at hf₂
  have hf' := hf₂.of_extendAbove
    (B := [(junctionBalance ls base j, junctionBalance ls base j + q j, sideWord (P j))])
    (B' := [(junctionBalance ls base j, junctionBalance ls base j + q j + 2, sideWord (P j))])
    (hB := W.below) (hB' := W.below)
    (g := stageDot (junctionBalance ls base j) (junctionBalance ls base j + q j) (sideWord (P j))
      hw (boundaryEquiv _ _ y)) (W.towerAfter_upper _) rfl rfl (by simp)
  rwa [← hf.eq hf'] at hf₂

/-- A dot of the upper junction, lifted from the window. -/
theorem IsLayerWindow.lift_above {g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q (j + 1))) h₂}
    (hg : IsLevelDot (j + 1) x g) : ∃ y, Sum.map Fin.val Fin.val y = x ∧
      IsLift (2 * j) (extendBelow
        (B := [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q (j + 1),
          sideWord (P (j + 1)))])
        (B' := [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q (j + 1) + 2,
          sideWord (P (j + 1)))])
        (lowerStages (junctionBalance ls base j + q j) ls base μ P j l) (W.towerAfter_lower _)
        W.above W.above (W.towerAfter_window _ _) (W.towerAfter_window _ _)
        (stageDot (junctionBalance ls base (j + 1)) (junctionBalance ls base (j + 1) + q (j + 1))
          (sideWord (P (j + 1))) W.above (boundaryEquiv _ _ y))) g := by
  obtain ⟨hw, y, hy, hg⟩ := hg
  refine ⟨y, hy, ?_⟩
  obtain ⟨g₂, hg₂⟩ := exists_isLift (k := k) (extendBelow
      (B := [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q (j + 1),
        sideWord (P (j + 1)))])
      (B' := [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q (j + 1) + 2,
        sideWord (P (j + 1)))])
      (lowerStages (junctionBalance ls base j + q j) ls base μ P j l) (W.towerAfter_lower _)
      W.above W.above (W.towerAfter_window _ _) (W.towerAfter_window _ _)
      (stageDot (junctionBalance ls base (j + 1)) (junctionBalance ls base (j + 1) + q (j + 1))
        (sideWord (P (j + 1))) hw (boundaryEquiv _ _ y)))
    (hS := hS) (hS' := h₂) (W.tower_eq q fun _ _ _ => rfl) W.tower_bump_succ W.pre_eq W.post_eq
  rw [W.length_pre] at hg₂
  have hg' := hg₂.of_extendBelow (W.towerAfter_lower _)
    (B := [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q (j + 1),
      sideWord (P (j + 1)))])
    (B' := [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q (j + 1) + 2,
      sideWord (P (j + 1)))])
    (hB := W.above) (hB' := W.above)
    (g := stageDot (junctionBalance ls base (j + 1))
      (junctionBalance ls base (j + 1) + q (j + 1)) (sideWord (P (j + 1))) hw
      (boundaryEquiv _ _ y)) rfl rfl (by simp)
  rw [show 2 * j + (lowerStages (junctionBalance ls base j + q j) ls base μ P j l).length =
    2 * (j + 1) by simp; omega] at hg'
  rwa [← hg.eq hg'] at hg₂

/-- The slide of the middle stage as dots. -/
theorem IsLayerWindow.exists_middleDot {v v' : ℕ ⊕ ℕ} {e : ℕ}
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum
      (layerWord μ l j)) v v' e) :
    ∃ z z', Sum.map Fin.val Fin.val z = v ∧ Sum.map Fin.val Fin.val z' = v' ∧
      stageDot (k := k) (layerStage μ l j).hShift (layerStage μ l j).qShift (layerWord μ l j)
          W.middle (boundaryEquiv _ _ z) =
        (-1 : k) ^ e • stageDot (layerStage μ l j).hShift (layerStage μ l j).qShift
          (layerWord μ l j) W.middle (boundaryEquiv _ _ z') := by
  rw [W.width] at hd
  obtain ⟨z, z', hz, hz', he⟩ := hd.exists_stageDot (h := (layerStage μ l j).hShift)
    (q := (layerStage μ l j).qShift) (hw := W.middle)
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  exact ⟨z, z', hz, hz', he⟩

omit W

variable (hst : IsState u ls base μ P) (hbase : base none = 1)
  (hl : ls[j]? = some l) (hS)

include hst hbase hl hS

/-- Every layer has such a window. -/
theorem exists_isLayerWindow : ∃ pre post, IsLayerWindow q j l u ls base μ P b pre post := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨pre, post, hlen, hpre, e, -⟩ := stateTower_surgery_layer (μ := μ) (μ' := μ) (P := P)
    (P' := P) (q := q) (q' := q) (base := base) hj (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  have hb := (fits_sideWord (hst.fits j hj.le)).2
  have ha := (fits_sideWord (hst.fits (j + 1) hj)).2
  have hwid : ((bottomSlots ls[j]).map fun s => μ (j, s)).sum = (sideTops (P j)).sum := by
    rw [(hst.layerSides hj).tops_eq]
  have hm : wordAfter (sideTops (P j)).sum (layerWord μ ls[j] j) =
      (sideBottoms (P (j + 1))).sum := by
    have h := wordAfter_cableLayer
      (fun t => ((layerSegments ls[j] j)[t]?).elim [] fun σ =>
        parallelStrands (μ (j, t)) σ.strand) ls[j]
    rw [map_length_layerParallels (map_bottomSlots _ j),
      map_length_layerParallels (map_topSlots _ j), ← (hst.layerSides hj).tops_eq,
      ← (hst.layerSides hj).bottoms_eq] at h
    exact h
  have hn : towerAfter u.length pre = (sideBottoms (P j)).sum := by
    rw [hpre, towerAfter_stateLevels hst hbase hj.le]
  refine ⟨pre, post, hlen, hb, hm, ha, hwid, hn, ?_, fun q' hq' => ?_⟩
  · have h := hS
    rw [e, show stateStage ls base P q j :: layerStage μ ls[j] j ::
        stateStage ls base P q (j + 1) :: post = [stateStage ls base P q j, layerStage μ ls[j] j,
          stateStage ls base P q (j + 1)] ++ post from rfl,
      towerAfter_append, towerAfter_append, hn, towerAfter_three, wordAfter_append,
      wordAfter_append, show (stateStage ls base P q j).word = sideWord (P j) from rfl, hb,
      show (stateStage ls base P q (j + 1)).word = sideWord (P (j + 1)) from rfl, hm, ha] at h
    exact h
  · obtain ⟨pre', post', hlen', -, e', e''⟩ := stateTower_surgery_layer (μ := μ) (μ' := μ) (P := P)
      (P' := P) (q := q) (q' := q') (base := base) hj (fun _ _ _ => rfl) hq' fun _ _ _ => rfl
    obtain ⟨rfl, h₂⟩ := List.append_inj (e.symm.trans e') (hlen.trans hlen'.symm)
    obtain rfl : post = post' := by simpa using h₂
    simpa using e''

/-- **Two degrees move to the next level**, isomorphically in the window of the layer. -/
theorem exists_isLevelStep
    (h₁ : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b)
    (h₂ : towerAfter u.length (stateTower ls base μ P (bumpShift q (j + 1))) = b) :
    ∃ step : towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁ ⟶
        towerArrow k u.length (stateTower ls base μ P (bumpShift q (j + 1))) h₂,
      IsIso step ∧ IsLevelStep q j l step ∧ ∀ {m c : ℕ}
        (hB : towerAfter m [stateStage ls base P (bumpShift q j) j, layerStage μ l j,
          stateStage ls base P (bumpShift q j) (j + 1)] = c)
        (hB' : towerAfter m [stateStage ls base P (bumpShift q (j + 1)) j, layerStage μ l j,
          stateStage ls base P (bumpShift q (j + 1)) (j + 1)] = c),
        (sideBottoms (P j)).sum = m → ∃ G : towerArrow k m _ hB ⟶ towerArrow k m _ hB',
          IsIso G ∧ IsLift (2 * j) G step := by
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  set Θ := blockShiftIso (k := k) (hₓ := junctionBalance ls base j)
    (qx := junctionBalance ls base j + q j) (hy := (layerStage μ l j).hShift)
    (qy := (layerStage μ l j).qShift) (hz := junctionBalance ls base (j + 1))
    (qz := junctionBalance ls base (j + 1) + q (j + 1)) W.below W.middle W.above
    (W.towerAfter_upper _) (W.towerAfter_upper _) (W.towerAfter_window _ _)
    (W.towerAfter_window _ _)
  obtain ⟨step, hstep⟩ := exists_isLift (k := k) Θ.hom (hS := h₁) (hS' := h₂) W.tower_bump
    W.tower_bump_succ W.pre_eq W.post_eq
  rw [W.length_pre] at hstep
  refine ⟨step, hstep.isIso, fun {hS i i' e f g} hd hf hg => ?_, fun {m c} hB hB' hm =>
    exists_iso_lift_congr hm
      (by simp [stateStage, layerWord, bumpShift, add_assoc])
      (by simp [stateStage, layerWord, bumpShift, add_assoc])
      inferInstance hstep⟩
  obtain ⟨z, z', hz, hz', he⟩ := W.exists_middleDot hd
  rcases z with i₀ | i₀
  swap
  · simp at hz
  rcases z' with i₁ | i₁
  · simp at hz'
  obtain ⟨y₁, hy₁, hf⟩ := W.lift_below hf
  obtain ⟨y₂, hy₂, hg⟩ := W.lift_above hg
  obtain rfl : y₁ = Sum.inr i₀ := place_injective (hy₁.trans (congrArg Sum.inr
    (Sum.inl_injective hz).symm))
  obtain rfl : y₂ = Sum.inl i₁ := place_injective (hy₂.trans (congrArg Sum.inl
    (Sum.inr_injective hz').symm))
  exact (blockDot_pass W.below W.middle W.above (W.towerAfter_upper _) (W.towerAfter_upper _)
    (W.towerAfter_lower _) (W.towerAfter_window _ _) (W.towerAfter_window _ _)
    (W.towerAfter_window _ _) he ▸ hf.comp hstep).eq (hg.smul _)

variable {h₁ : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
  {h₂ : towerAfter u.length (stateTower ls base μ P (bumpShift q (j + 1))) = b} {i i' e : ℕ}

/-- **A strand that turns back in the layer above a junction.** -/
theorem IsLevelDot.eq_smul_turn_below
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
      (.inl i) (.inl i') e)
    {f f' : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁}
    (hf : IsLevelDot j (.inr i) f) (hf' : IsLevelDot j (.inr i') f') :
    f = (-1 : k) ^ e • f' := by
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  obtain ⟨z, z', hz, hz', he⟩ := W.exists_middleDot hd
  rcases z with i₀ | i₀
  swap
  · simp at hz
  rcases z' with i₁ | i₁
  swap
  · simp at hz'
  obtain ⟨y, hy, hf⟩ := W.lift_below hf
  obtain ⟨y', hy', hf'⟩ := W.lift_below hf'
  obtain rfl : y = Sum.inr i₀ := place_injective (hy.trans (congrArg Sum.inr
    (Sum.inl_injective hz).symm))
  obtain rfl : y' = Sum.inr i₁ := place_injective (hy'.trans (congrArg Sum.inr
    (Sum.inl_injective hz').symm))
  exact (blockDot_turn_below W.below W.middle W.above (W.towerAfter_upper _)
    (W.towerAfter_window _ _) (W.towerAfter_window _ _) he ▸ hf).eq (hf'.smul _)

/-- **A strand that turns back in the layer below a junction.** -/
theorem IsLevelDot.eq_smul_turn_above
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
      (.inr i) (.inr i') e)
    {g g' : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q (j + 1))) h₂}
    (hg : IsLevelDot (j + 1) (.inl i) g) (hg' : IsLevelDot (j + 1) (.inl i') g') :
    g = (-1 : k) ^ e • g' := by
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  obtain ⟨z, z', hz, hz', he⟩ := W.exists_middleDot hd
  rcases z with i₀ | i₀
  · simp at hz
  rcases z' with i₁ | i₁
  · simp at hz'
  obtain ⟨y, hy, hg⟩ := W.lift_above hg
  obtain ⟨y', hy', hg'⟩ := W.lift_above hg'
  obtain rfl : y = Sum.inl i₀ := place_injective (hy.trans (congrArg Sum.inl
    (Sum.inr_injective hz).symm))
  obtain rfl : y' = Sum.inl i₁ := place_injective (hy'.trans (congrArg Sum.inl
    (Sum.inr_injective hz').symm))
  exact (blockDot_turn_above W.below W.middle W.above (W.towerAfter_upper _)
    (W.towerAfter_upper _) (W.towerAfter_lower _) (W.towerAfter_window _ _)
    (W.towerAfter_window _ _) he ▸ hg).eq (hg'.smul _)

end FoamCat

end
