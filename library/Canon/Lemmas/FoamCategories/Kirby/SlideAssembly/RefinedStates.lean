/-
States of a doubled diagram as refinements of states cut at a level.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedBlocks
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CutStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedWindows
import Canon.Lemmas.FoamCategories.Kirby.TurnRowParts

/-!
# States of a doubled diagram

When the multiplicities are constant along the chains of a doubled diagram and the shifts sit at
the ends of its blocks, its cable is refined from a state of the diagram cut at the level of the
further layers.  A segment of that state carries the parallels of its chains together, a point
the words of its parallels side by side, and the stages of the further layers stand between the
two halves.

## Main definitions

* `FoamCat.belowRows`, `FoamCat.aboveRows`: the multiplicities at a point.
* `FoamCat.bundleLevel`: the pieces at the points of a level.
* `FoamCat.innerPairs`: the stages inside a range of layers.
* `FoamCat.IsPushedState`: multiplicities and shifts of such a cable.
* `FoamCat.IsPushedState.lowerBundles`, `FoamCat.IsPushedState.upperBundles`: the two halves.

## Main results

* `FoamCat.IsPushedState.layerSides_lower`, `FoamCat.IsPushedState.layerSides_upper`: the halves
  fit the layers.
* `FoamCat.IsPushedState.levelTower_eq_items`: **the cable as items**.
* `FoamCat.IsPushedState.exists_isRefinement`: **the refinement**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} (D : TangleStrand r → List (TangleStrand r))

/-- The multiplicities of the parallels below the points of a level, point by point. -/
def belowRows (u : List Bool) (ls : List (TangleLayer r)) (base' : Option (Fin r) → ℕ)
    (f : ℕ × ℕ → ℕ → ℕ) : ℕ → List (List ℕ)
  | 0 => (levelWord u ls 0).map fun x => (D x).map fun z => base' z.1
  | i + 1 => (ls[i]?).elim [] fun l =>
      List.zipWith (fun x t => laneRow D (f (i, t)) x) (levelWord u ls (i + 1)) (topSlots l)

/-- The multiplicities of the parallels above the points of a level, point by point. -/
def aboveRows (u : List Bool) (ls : List (TangleLayer r)) (base' : Option (Fin r) → ℕ)
    (f : ℕ × ℕ → ℕ → ℕ) (j : ℕ) : List (List ℕ) :=
  (ls[j]?).elim ((levelWord u ls j).map fun x => (D x).map fun z => base' z.1) fun l =>
    List.zipWith (fun x t => laneRow D (f (j, t)) x) (levelWord u ls j) (bottomSlots l)

/-- The pieces at the points of a level, each with the turnbacks of its parallels at the place
`a`. -/
def bundleLevel (a : ℕ) (w : List (TangleStrand r)) (A B : List (List ℕ)) :
    List (ℕ × List PlanarPiece) :=
  List.zipWith (fun x p => (p.1.sum, rowWord a (D x) p.1 p.2)) w (A.zip B)

/-- The stages inside the layers from `o` on, `d` of them: the pairs but the last junction. -/
def innerPairs (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ) (o d : ℕ) : List TowerStage :=
  (stagePairs u ls base μ a q o d).dropLast

variable {D}

/-- **A junction of parallels is the junctions of the points side by side.** -/
theorem bundleLevel_spec {a : ℕ} : ∀ {w : List (TangleStrand r)} {A B : List (List ℕ)},
    List.Forall₂ (fun x L => L.length = (D x).length) w A →
    List.Forall₂ (fun x L => L.length = (D x).length) w B →
    IsTurnRow a (w.flatMap D) A.flatten B.flatten →
      rowWord a (w.flatMap D) A.flatten B.flatten = sideWord (bundleLevel D a w A B) ∧
        IsSide (bundleLevel D a w A B) ∧ sideBottoms (bundleLevel D a w A B) = A.map List.sum ∧
        sideTops (bundleLevel D a w A B) = B.map List.sum ∧
        ∀ p ∈ bundleLevel D a w A B, wordCrossings p.2 = 0
  | [], [], [], _, _, _ => by
    simp [bundleLevel, sideWord, sideBottoms, sideTops, rowWord, junctionWord]
  | x :: w, A₀ :: A, B₀ :: B, .cons hA hAs, .cons hB hBs, h => by
    simp only [List.flatMap_cons, List.flatten_cons] at h ⊢
    obtain ⟨h₀, h₁⟩ := h.of_append hA hB
    obtain ⟨e, s₁, s₂, s₃, s₄⟩ := bundleLevel_spec hAs hBs h₁
    obtain ⟨f, f'⟩ := fits_rowWord h₀
    have hc : bundleLevel D a (x :: w) (A₀ :: A) (B₀ :: B) =
        (A₀.sum, rowWord a (D x) A₀ B₀) :: bundleLevel D a w A B := rfl
    simp only [sideBottoms, sideTops] at s₂ s₃ ⊢
    refine ⟨?_, ?_, by simp [hc, s₂], by simp [hc, s₃, f'], ?_⟩
    · rw [rowWord_append h₀, e, hc, sideWord, f']
    · rw [hc]
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      exacts [f, s₁ p hp]
    · rw [hc]
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      exacts [wordCrossings_junctionWord _ _ _, s₄ p hp]

/-- The pairs inside a range and its last junction. -/
theorem stagePairs_eq_innerPairs {u : List Bool} {ls : List (TangleLayer r)}
    {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {a : ℕ} {q : ℕ → ℤ} {o d : ℕ} (hd : 0 < d)
    (ho : o + d ≤ ls.length) :
    stagePairs u ls base μ a q o d =
      innerPairs u ls base μ a q o d ++ [junctionStage u ls base μ a q (o + d)] := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hl : ls[o + e]? = some ls[o + e] := List.getElem?_eq_getElem (by omega)
  rw [innerPairs, stagePairs_add]
  simp [stagePairs, hl, Nat.add_assoc]

/-- Sums of multiplicities of equal parities have equal parities. -/
theorem odd_sum_iff_of_forall₂ : ∀ {L L' : List ℕ},
    List.Forall₂ (fun x y => Odd x ↔ Odd y) L L' → (Odd L.sum ↔ Odd L'.sum)
  | [], [], _ => Iff.rfl
  | x :: L, y :: L', .cons h hs => by
    have := odd_sum_iff_of_forall₂ hs
    simp only [List.sum_cons, Nat.odd_add, ← Nat.not_odd_iff_even]
    tauto

/-- **The strands at the levels around the blocks** of a doubled diagram. -/
theorem levelWord_pushedLevels {D : TangleStrand r → List (TangleStrand r)} (hD : IsDoubling D)
    (hends : ∀ b : Bool, D (none, b) = [(none, b)]) {u v : List Bool} {T T' : FramedTangle r u v}
    {mid : List (TangleLayer r)} {j₀ : ℕ}
    (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock D) ++ mid ++
      (T.layers.drop j₀).flatMap (laneBlock D))
    (hlt : j₀ < T.layers.length) {l : ℕ} :
    (l ≤ j₀ → levelWord u T'.layers (blockBottom D T.layers l) =
      (levelWord u T.layers l).flatMap D) ∧
    (j₀ ≤ l → l ≤ T.layers.length →
      levelWord u T'.layers (blockBottom D T.layers l + mid.length) =
        (levelWord u T.layers l).flatMap D) := by
  have top : ∀ i (hi : i < T.layers.length), levelWord u T'.layers
      (pushedBottom D T.layers j₀ mid.length i + (laneBlock D T.layers[i]).length) =
        (levelWord u T.layers (i + 1)).flatMap D := by
    intro i hi
    obtain ⟨hne, hp⟩ := isPath_laneBlock hD T.layers[i]
    rw [levelWord_add_of_isPath (ρ := id) hne hp fun k hk => by
      rw [show T'.layers[pushedBottom D T.layers j₀ mid.length i + k]? = _ from
        getElem?_pushedLayers hlayers (List.getElem?_eq_getElem hi) hk]
      cases (laneBlock D T.layers[i])[k]? <;> simp [renameLayer_id]]
    simp [levelWord, List.getElem?_eq_getElem hi,
      show renameStrand (id : Option (Fin r) → _) = id from rfl]
  have bottom : ∀ i (hi : i < T.layers.length), levelWord u T'.layers
      (pushedBottom D T.layers j₀ mid.length i) = (levelWord u T.layers i).flatMap D := by
    intro i hi
    obtain ⟨hne, hp⟩ := isPath_laneBlock hD T.layers[i]
    have h0 := getElem?_pushedLayers hlayers (List.getElem?_eq_getElem hi) (k := 0)
      (List.length_pos_iff.2 hne)
    rcases hb : laneBlock D T.layers[i] with _ | ⟨b, L⟩
    · exact absurd hb hne
    · rw [hb] at hp h0
      rw [(levelWord_eq T'.isPath).1 _ b (by simpa [pushedBottom] using h0), ← hp.1,
        (levelWord_eq T.isPath).1 i _ (List.getElem?_eq_getElem hi)]
  have pushedBottom_eq : ∀ {i : ℕ} (hi : i < T.layers.length),
      pushedBottom D T.layers j₀ mid.length i + (laneBlock D T.layers[i]).length =
        blockBottom D T.layers (i + 1) + if i < j₀ then 0 else mid.length := fun hi => by
    simp only [pushedBottom, blockBottom_succ (List.getElem?_eq_getElem hi)]
    omega
  refine ⟨fun hl => ?_, fun hl hl' => ?_⟩
  · rcases l with _ | i
    · simp [blockBottom, levelWord, List.flatMap_map, hends]
      rw [List.map_eq_flatMap]
    · have hi : i < T.layers.length := by omega
      rw [← top i hi, pushedBottom_eq hi, if_pos (by omega)]
      rfl
  · rcases hl.lt_or_eq with hlj | rfl
    · obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
      rw [← top i hl', pushedBottom_eq hl', if_neg (by omega)]
    · rw [← bottom j₀ hlt]
      simp [pushedBottom]

variable (D) {u v : List Bool} (T T' : FramedTangle r u v) (mid : List (TangleLayer r)) (j₀ : ℕ)
  (base base' : Option (Fin r) → ℕ) (μ' : ℕ × ℕ → ℕ) (a : ℕ) (qf : ℕ → ℤ)
  (f : ℕ × ℕ → ℕ → ℕ) (ν : ℕ × ℕ → ℕ) (q q' : ℕ → ℤ) (Ml Mu : List (List ℕ))

/-- **A cable of a doubled diagram over a state of the diagram**: `f s a` parallels on the chain
of the parallel `a` of the segment `s`, `ν s` of them on `s` altogether, shifts only at the ends
of the blocks and in the further layers, and `Ml`, `Mu` the multiplicities next to those. -/
structure IsPushedState : Prop where
  /-- The strands are doubled. -/
  doubling : IsDoubling D
  /-- The open ends stay single. -/
  ends : ∀ b : Bool, D (none, b) = [(none, b)]
  /-- The layers. -/
  layers : T'.layers = (T.layers.take j₀).flatMap (laneBlock D) ++ mid ++
    (T.layers.drop j₀).flatMap (laneBlock D)
  /-- There are further layers. -/
  mid_ne : mid ≠ []
  /-- They cross no odd multiplicities. -/
  mid_even : oddCrossings base' mid = 0
  /-- The cut is not at the bottom. -/
  pos : 0 < j₀
  /-- The cut is below a layer. -/
  lt : j₀ < T.layers.length
  /-- The open ends are single strands. -/
  base_none : base none = 1 ∧ base' none = 1
  /-- The parities of the components. -/
  parity : ∀ x : TangleStrand r, Odd (base x.1) ↔ Odd (cabledWidth base' (D x))
  /-- The multiplicities along the chains. -/
  chains : ∃ path, IsPushedLanes D u T.layers T'.layers j₀ mid.length path ∧
    ∀ s σ, segmentAt T.layers s = some σ → ∀ a < (D σ.strand).length,
      ∀ t ∈ path s a, μ' t = f s a
  /-- The multiplicities of the segments. -/
  total : ∀ s σ, segmentAt T.layers s = some σ →
    ν s = ((List.range (D σ.strand).length).map (f s)).sum
  /-- Their parities. -/
  lane_parity : ∀ s σ, segmentAt T.layers s = some σ → ∀ a z, a < (D σ.strand).length →
    (D σ.strand)[laneIndex (D σ.strand).length σ.strand.2 a]? = some z →
      (Odd (base' z.1) ↔ Odd (f s a))
  /-- Turnbacks stay among the parallels. -/
  rows : ∀ l ≤ T'.layers.length, IsTurnRow a (levelWord u T'.layers l)
    (belowMultiplicities u T'.layers base' μ' l) (aboveMultiplicities u T'.layers base' μ' l)
  /-- No shifts inside the blocks. -/
  inside : ∀ i l, T.layers[i]? = some l → ∀ k, 0 < k → k < (laneBlock D l).length →
    qf (pushedBottom D T.layers j₀ mid.length i + k) = 0
  /-- The shifts below the further layers. -/
  shift_lower : ∀ i ≤ j₀, qf (blockBottom D T.layers i) = q i
  /-- The shifts above them. -/
  shift_upper : ∀ i, j₀ ≤ i → i ≤ T.layers.length →
    qf (blockBottom D T.layers i + mid.length) = q' i
  /-- The parallels below the further layers. -/
  above_lower : List.Forall₂ (fun x A => A.length = (D x).length) (levelWord u T.layers j₀) Ml ∧
    aboveMultiplicities u T'.layers base' μ' (blockBottom D T.layers j₀) = Ml.flatten
  /-- The parallels above them. -/
  below_upper : List.Forall₂ (fun x A => A.length = (D x).length) (levelWord u T.layers j₀) Mu ∧
    belowMultiplicities u T'.layers base' μ' (blockBottom D T.layers j₀ + mid.length) = Mu.flatten

variable {D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu}

namespace IsPushedState

variable (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu)

/-- The junctions below the further layers. -/
def lowerBundles (_ : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu) (l : ℕ) :
    List (ℕ × List PlanarPiece) :=
  bundleLevel D a (levelWord u T.layers l) (belowRows D u T.layers base' f l)
    (if l = j₀ then Ml else aboveRows D u T.layers base' f l)

/-- The junctions above the further layers. -/
def upperBundles (_ : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu) (l : ℕ) :
    List (ℕ × List PlanarPiece) :=
  bundleLevel D a (levelWord u T.layers l) (if l = j₀ then Mu else belowRows D u T.layers base' f l)
    (aboveRows D u T.layers base' f l)

/-- The stages of the block of the layer `i`. -/
def block (_ : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu) (i : ℕ) :
    List TowerStage :=
  innerPairs u T'.layers base' μ' a qf (pushedBottom D T.layers j₀ mid.length i)
    ((T.layers[i]?).elim 0 fun l => (laneBlock D l).length)

/-- The stages of the further layers. -/
def middle (_ : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu) : List TowerStage :=
  innerPairs u T'.layers base' μ' a qf (blockBottom D T.layers j₀) mid.length

/-- The items of the refinement, the stage `γ` of the coarse state replaced by those of the
further layers. -/
def items (γ : TowerStage) : List RefinedItem :=
  refinedPairs T.layers base ν h.lowerBundles q h.block 0 j₀ ++
    .inr ([γ], h.middle) :: .inl (stateStage T.layers base h.upperBundles q' j₀) ::
      refinedPairs T.layers base ν h.upperBundles q' h.block j₀ (T.layers.length - j₀)

include h

omit h in
/-- The rows at a point have one entry for each parallel. -/
theorem forall₂_rows (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
    (u.map fun b => (none, b)) T.layers (v.map fun b => (none, b)))
    (base' : Option (Fin r) → ℕ) (f : ℕ × ℕ → ℕ → ℕ) {l : ℕ} (hl : l ≤ T.layers.length) :
    List.Forall₂ (fun x L => L.length = (D x).length) (levelWord u T.layers l)
        (belowRows D u T.layers base' f l) ∧
      List.Forall₂ (fun x L => L.length = (D x).length) (levelWord u T.layers l)
        (aboveRows D u T.layers base' f l) := by
  have key : ∀ (w : List (TangleStrand r)) (slots : List ℕ) (g : ℕ → ℕ → ℕ),
      slots.length = w.length →
      List.Forall₂ (fun x L => L.length = (D x).length) w
        (List.zipWith (fun x t => laneRow D (g t) x) w slots) := by
    intro w slots g hlen
    refine List.forall₂_iff_get.2 ⟨by simp [hlen], fun i hi hi' => ?_⟩
    simp [laneRow]
  have ends : List.Forall₂ (fun x L => L.length = (D x).length) (levelWord u T.layers l)
      ((levelWord u T.layers l).map fun x => (D x).map fun z => base' z.1) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => by simp)
  constructor
  · rcases l with _ | i
    · exact ends
    · have hi : i < T.layers.length := hl
      simp only [belowRows, List.getElem?_eq_getElem hi, Option.elim_some]
      refine key _ _ _ ?_
      simpa [levelWord, List.getElem?_eq_getElem hi] using
        congrArg List.length (map_topSlots T.layers[i] i)
  · rcases hL : T.layers[l]? with _ | L
    · simp only [aboveRows, hL, Option.elim_none]
      exact ends
    · simp only [aboveRows, hL, Option.elim_some]
      refine key _ _ _ ?_
      rw [(levelWord_eq hp).1 l L hL]
      simpa using congrArg List.length (map_bottomSlots L l)

/-- The number of the layers. -/
theorem length_layers : T'.layers.length = blockBottom D T.layers T.layers.length + mid.length := by
  have e : T.layers.flatMap (laneBlock D) =
      (T.layers.take j₀).flatMap (laneBlock D) ++ (T.layers.drop j₀).flatMap (laneBlock D) := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [h.layers, blockBottom, List.take_of_length_le le_rfl, e]
  simp only [List.length_append]
  omega

/-- The layers of a block. -/
theorem getElem?_block {i k : ℕ} (hi : i < T.layers.length)
    (hk : k < (laneBlock D T.layers[i]).length) :
    T'.layers[pushedBottom D T.layers j₀ mid.length i + k]? = (laneBlock D T.layers[i])[k]? :=
  getElem?_pushedLayers h.layers (List.getElem?_eq_getElem hi) hk

omit h in
/-- The top of a block. -/
theorem pushedBottom_add {i : ℕ} (hi : i < T.layers.length) :
    pushedBottom D T.layers j₀ mid.length i + (laneBlock D T.layers[i]).length =
      blockBottom D T.layers (i + 1) + if i < j₀ then 0 else mid.length := by
  simp only [pushedBottom, blockBottom_succ (List.getElem?_eq_getElem hi)]
  omega

/-- A block lies among the layers. -/
theorem pushedBottom_add_le {i : ℕ} (hi : i < T.layers.length) :
    pushedBottom D T.layers j₀ mid.length i + (laneBlock D T.layers[i]).length ≤
      T'.layers.length := by
  rw [pushedBottom_add hi, h.length_layers]
  have := blockBottom_mono (D := D) T.layers (show i + 1 ≤ T.layers.length from hi)
  split <;> omega

/-- **The strands at the boundaries of the blocks.** -/
theorem levelWord_boundary {l : ℕ} :
    (l ≤ j₀ → levelWord u T'.layers (blockBottom D T.layers l) =
      (levelWord u T.layers l).flatMap D) ∧
    (j₀ ≤ l → l ≤ T.layers.length →
      levelWord u T'.layers (blockBottom D T.layers l + mid.length) =
        (levelWord u T.layers l).flatMap D) :=
  levelWord_pushedLevels h.doubling h.ends h.layers h.lt

/-- The segment at a slot and its parallels. -/
theorem sum_laneRow {i : ℕ} {t : ℕ} {σ : Segment r} {x : TangleStrand r}
    (hσ : segmentAt T.layers (i, t) = some σ) (hx : σ.strand.1 = x.1) :
    (laneRow D (f (i, t)) x).sum = ν (i, t) := by
  rw [laneRow_sum, h.total _ σ hσ]
  rcases eq_or_eq_reverse hx.symm with e | e
  · rw [e]
  · rw [e, h.doubling.length_reverse]

/-- **The facts of a block.** -/
theorem block_spec {i : ℕ} (hi : i < T.layers.length) :
    let o := pushedBottom D T.layers j₀ mid.length i
    let K := (laneBlock D T.layers[i]).length
    stagePairs u T'.layers base' μ' a qf o K =
        h.block i ++ [junctionStage u T'.layers base' μ' a qf (o + K)] ∧
      IsStageBlock ((bottomSlots T.layers[i]).map fun t => ν (i, t)).sum
        ((topSlots T.layers[i]).map fun t => ν (i, t)).sum
        [layerStage ν T.layers[i] i] (h.block i) ∧
      2 * blockShift [layerStage ν T.layers[i] i] (h.block i) =
        (oddCrossings base' (laneBlock D T.layers[i]) : ℤ) - oddCrossings base [T.layers[i]] ∧
      aboveMultiplicities u T'.layers base' μ' o =
        (aboveRows D u T.layers base' f i).flatten ∧
      belowMultiplicities u T'.layers base' μ' (o + K) =
        (belowRows D u T.layers base' f (i + 1)).flatten ∧
      (aboveRows D u T.layers base' f i).map List.sum =
        (bottomSlots T.layers[i]).map (fun t => ν (i, t)) ∧
      (belowRows D u T.layers base' f (i + 1)).map List.sum =
        (topSlots T.layers[i]).map fun t => ν (i, t) := by
  intro o K
  have hl := List.getElem?_eq_getElem hi
  obtain ⟨path, hP, hμ⟩ := h.chains
  have hd := (levelWord_eq T.isPath).1 i _ hl
  obtain ⟨Bk, e, hB, hshift, ha, hb⟩ := exists_pushedBlock (base := base) (base' := base')
    (μ' := μ') (a := a) (qf := qf) (ν := ν) (f := fun t => f (i, t)) h.doubling T.isPath hP hl
    (fun k hk => h.getElem?_block hi hk)
    (fun s σ hσ => hμ (i, s) σ (segmentAt_eq_some.2 ⟨_, hl, hσ⟩))
    (fun s σ hσ => by
      have hg : segmentAt T.layers (i, s) = some σ := segmentAt_eq_some.2 ⟨_, hl, hσ⟩
      refine ⟨h.total _ σ hg, ?_, h.lane_parity _ σ hg⟩
      rw [h.total _ σ hg, h.parity σ.strand, ← laneRow_sum (D := D) (f (i, s)) σ.strand,
        cabledWidth, laneRow]
      refine odd_sum_iff_of_forall₂ (List.forall₂_iff_get.2 ⟨by simp, fun k hk hk' => ?_⟩)
      have hk₀ : k < (D σ.strand).length := by simpa using hk
      have hp := h.lane_parity _ σ hg _ _ (laneIndex_lt σ.strand.2 hk₀)
        (by rw [laneIndex_laneIndex _ hk₀]; exact List.getElem?_eq_getElem hk₀)
      simpa using hp)
    (h.inside i _ hl)
  have hblk : h.block i = Bk := by
    simp only [block, hl, Option.elim_some, innerPairs, e, List.dropLast_concat]
  rw [hblk]
  refine ⟨e, hB, hshift, ?_, ?_, ?_, ?_⟩
  · simp only [aboveRows, hl, Option.elim_some, hd]
    exact ha
  · simp only [belowRows, hl, Option.elim_some, levelWord]
    exact hb
  · simp only [aboveRows, hl, Option.elim_some, hd, List.map_zipWith]
    have hlen : (bottomSlots T.layers[i]).length =
        (T.layers[i].dom TangleStrand.reverse PEmpty.elim).length := by
      simpa using congrArg List.length (map_bottomSlots T.layers[i] i)
    refine List.ext_getElem (by simp [hlen]) fun P h₁ h₂ => ?_
    have hP : P < (bottomSlots T.layers[i]).length := by simpa using h₂
    have hm := List.getElem_of_eq (map_bottomSlots T.layers[i] i) (i := P) (by simpa using hP)
    simp only [List.getElem_map] at hm
    obtain ⟨σ, hσ, hx⟩ := Option.map_eq_some_iff.1 hm
    simp only [List.getElem_zipWith, List.getElem_map]
    exact h.sum_laneRow (segmentAt_eq_some.2 ⟨_, hl, hσ⟩) hx
  · simp only [belowRows, hl, Option.elim_some, levelWord, List.map_zipWith]
    have hlen : (topSlots T.layers[i]).length =
        (T.layers[i].cod TangleStrand.reverse PEmpty.elim).length := by
      simpa using congrArg List.length (map_topSlots T.layers[i] i)
    refine List.ext_getElem (by simp [hlen]) fun P h₁ h₂ => ?_
    have hP : P < (topSlots T.layers[i]).length := by simpa using h₂
    have hm := List.getElem_of_eq (map_topSlots T.layers[i] i) (i := P) (by simpa using hP)
    simp only [List.getElem_map] at hm
    obtain ⟨σ, hσ, hx⟩ := Option.map_eq_some_iff.1 hm
    simp only [List.getElem_zipWith, List.getElem_map]
    exact h.sum_laneRow (segmentAt_eq_some.2 ⟨_, hl, hσ⟩) hx

/-- The bottom of the diagram. -/
theorem rows_bottom :
    belowMultiplicities u T'.layers base' μ' 0 = (belowRows D u T.layers base' f 0).flatten := by
  simp [belowMultiplicities, levelWord, belowRows, List.map_map, Function.comp_def, h.ends]

/-- **A junction below the further layers** is the pieces of its points side by side. -/
theorem lowerBundles_spec {l : ℕ} (hl : l ≤ j₀) :
    (junctionStage u T'.layers base' μ' a qf (blockBottom D T.layers l)).word =
        sideWord (h.lowerBundles l) ∧
      IsSide (h.lowerBundles l) ∧
      sideBottoms (h.lowerBundles l) = (belowRows D u T.layers base' f l).map List.sum ∧
      sideTops (h.lowerBundles l) =
        (if l = j₀ then Ml else aboveRows D u T.layers base' f l).map List.sum ∧
      ∀ p ∈ h.lowerBundles l, wordCrossings p.2 = 0 := by
  have hlT : l ≤ T.layers.length := hl.trans h.lt.le
  have hle : blockBottom D T.layers l ≤ T'.layers.length := by
    have := blockBottom_mono (D := D) T.layers hlT
    have := h.length_layers
    omega
  have hbelow : belowMultiplicities u T'.layers base' μ' (blockBottom D T.layers l) =
      (belowRows D u T.layers base' f l).flatten := by
    rcases l with _ | i
    · simpa [blockBottom] using h.rows_bottom
    · have hi : i < T.layers.length := hlT
      have e := (h.block_spec hi).2.2.2.2.1
      rwa [pushedBottom_add hi, if_pos (by omega), Nat.add_zero] at e
  have habove : aboveMultiplicities u T'.layers base' μ' (blockBottom D T.layers l) =
      (if l = j₀ then Ml else aboveRows D u T.layers base' f l).flatten := by
    split
    · subst l
      exact h.above_lower.2
    · have e := (h.block_spec (show l < T.layers.length by have := h.lt; omega)).2.2.2.1
      rwa [pushedBottom, if_pos (by omega), Nat.add_zero] at e
  have hrows := h.rows _ hle
  rw [h.levelWord_boundary.1 hl, hbelow, habove] at hrows
  obtain ⟨r₁, r₂⟩ := forall₂_rows (D := D) T.isPath base' f hlT
  have r₃ : List.Forall₂ (fun x L => L.length = (D x).length) (levelWord u T.layers l)
      (if l = j₀ then Ml else aboveRows D u T.layers base' f l) := by
    split
    · subst l
      exact h.above_lower.1
    · exact r₂
  obtain ⟨e, s⟩ := bundleLevel_spec r₁ r₃ hrows
  refine ⟨?_, s⟩
  rw [lowerBundles, ← e, rowWord, ← hbelow, ← habove, ← h.levelWord_boundary.1 hl]
  rfl

/-- The top of the diagram. -/
theorem rows_top :
    aboveMultiplicities u T'.layers base' μ' T'.layers.length =
      (aboveRows D u T.layers base' f T.layers.length).flatten := by
  have e := (levelWord_eq T'.isPath).2
  have e' := (levelWord_eq T.isPath).2
  simp [aboveMultiplicities, aboveRows, e, e', List.map_map, Function.comp_def, h.ends]

/-- **A junction above the further layers** is the pieces of its points side by side. -/
theorem upperBundles_spec {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length) :
    (junctionStage u T'.layers base' μ' a qf (blockBottom D T.layers l + mid.length)).word =
        sideWord (h.upperBundles l) ∧
      IsSide (h.upperBundles l) ∧
      sideBottoms (h.upperBundles l) =
        (if l = j₀ then Mu else belowRows D u T.layers base' f l).map List.sum ∧
      sideTops (h.upperBundles l) = (aboveRows D u T.layers base' f l).map List.sum ∧
      ∀ p ∈ h.upperBundles l, wordCrossings p.2 = 0 := by
  have hle : blockBottom D T.layers l + mid.length ≤ T'.layers.length := by
    have := blockBottom_mono (D := D) T.layers hlT
    have := h.length_layers
    omega
  have hbelow : belowMultiplicities u T'.layers base' μ'
      (blockBottom D T.layers l + mid.length) =
      (if l = j₀ then Mu else belowRows D u T.layers base' f l).flatten := by
    split
    · subst l
      exact h.below_upper.2
    · obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
      have hi : i < T.layers.length := hlT
      have e := (h.block_spec hi).2.2.2.2.1
      rwa [pushedBottom_add hi, if_neg (by omega)] at e
  have habove : aboveMultiplicities u T'.layers base' μ'
      (blockBottom D T.layers l + mid.length) = (aboveRows D u T.layers base' f l).flatten := by
    rcases hlT.lt_or_eq with hlt | rfl
    · have e := (h.block_spec hlt).2.2.2.1
      rwa [pushedBottom, if_neg (by omega)] at e
    · rw [← h.length_layers]
      exact h.rows_top
  have hrows := h.rows _ hle
  rw [h.levelWord_boundary.2 hl hlT, hbelow, habove] at hrows
  obtain ⟨r₁, r₂⟩ := forall₂_rows (D := D) T.isPath base' f hlT
  have r₃ : List.Forall₂ (fun x L => L.length = (D x).length) (levelWord u T.layers l)
      (if l = j₀ then Mu else belowRows D u T.layers base' f l) := by
    split
    · subst l
      exact h.below_upper.1
    · exact r₁
  obtain ⟨e, s⟩ := bundleLevel_spec r₃ r₂ hrows
  refine ⟨?_, s⟩
  rw [upperBundles, ← e, rowWord, ← hbelow, ← habove, ← h.levelWord_boundary.2 hl hlT]
  rfl

/-- The junctions at the boundaries are stages of the state. -/
theorem junctionStage_boundary :
    (∀ l, 0 < l → l ≤ j₀ → junctionStage u T'.layers base' μ' a qf (blockBottom D T.layers l) =
      stateStage T.layers base h.lowerBundles q l) ∧
    ∀ l, j₀ ≤ l → l ≤ T.layers.length →
      junctionStage u T'.layers base' μ' a qf (blockBottom D T.layers l + mid.length) =
        stateStage T.layers base h.upperBundles q' l := by
  have bal : ∀ o l, 0 < o → 0 < l →
      junctionBalance T'.layers base' o = junctionBalance T.layers base l := fun o l ho hl => by
    simp [junctionBalance, ho.ne', hl.ne']
  refine ⟨fun l hl hl' => ?_, fun l hl hl' => ?_⟩
  · have ho : 0 < blockBottom D T.layers l := by
      have h1 := blockBottom_succ (D := D)
        (List.getElem?_eq_getElem (show 0 < T.layers.length by have := h.lt; omega))
      have := blockBottom_mono (D := D) T.layers (show 0 + 1 ≤ l from hl)
      have := List.length_pos_iff.2
        (isPath_laneBlock h.doubling (T.layers[0]'(by have := h.lt; omega))).1
      omega
    refine Prod.ext (bal _ _ ho hl) (Prod.ext ?_ (h.lowerBundles_spec hl').1)
    simp [junctionStage, stateStage, bal _ _ ho hl, h.shift_lower l hl']
  · have ho : 0 < blockBottom D T.layers l + mid.length := by
      have := List.length_pos_iff.2 h.mid_ne
      omega
    have hl₀ : 0 < l := Nat.lt_of_lt_of_le h.pos hl
    refine Prod.ext (bal _ _ ho hl₀) (Prod.ext ?_ (h.upperBundles_spec hl hl').1)
    simp [junctionStage, stateStage, bal _ _ ho hl₀, h.shift_upper l hl hl']

/-- The lower half fits the layers. -/
theorem layerSides_lower {i : ℕ} (hi : i < j₀) (hl : i < T.layers.length) :
    IsLayerSides T.layers[i] (fun t => ν (i, t)) (h.lowerBundles i) (h.lowerBundles (i + 1)) := by
  obtain ⟨-, s₁, -, t₁, c₁⟩ := h.lowerBundles_spec hi.le
  obtain ⟨-, s₂, b₂, -, c₂⟩ := h.lowerBundles_spec (show i + 1 ≤ j₀ from hi)
  obtain ⟨-, -, -, -, -, a₁, a₂⟩ := h.block_spec hl
  exact ⟨by rw [t₁, if_neg hi.ne, a₁], by rw [b₂, a₂], s₁, s₂, c₂, c₁⟩

/-- The upper half fits the layers. -/
theorem layerSides_upper {i : ℕ} (hi : j₀ ≤ i) (hl : i < T.layers.length) :
    IsLayerSides T.layers[i] (fun t => ν (i, t)) (h.upperBundles i) (h.upperBundles (i + 1)) := by
  obtain ⟨-, s₁, -, t₁, c₁⟩ := h.upperBundles_spec hi hl.le
  obtain ⟨-, s₂, b₂, -, c₂⟩ := h.upperBundles_spec (show j₀ ≤ i + 1 by omega) hl
  obtain ⟨-, -, -, -, -, a₁, a₂⟩ := h.block_spec hl
  exact ⟨by rw [t₁, a₁], by rw [b₂, if_neg (by omega), a₂], s₁, s₂, c₂, c₁⟩

/-- **The blocks.** -/
theorem isStageBlock_block {i : ℕ} (hl : i < T.layers.length) :
    IsStageBlock ((bottomSlots T.layers[i]).map fun t => ν (i, t)).sum
      ((topSlots T.layers[i]).map fun t => ν (i, t)).sum
      [layerStage ν T.layers[i] i] (h.block i) := by
  exact (h.block_spec hl).2.1

/-- **The items fit** and give the lowest junction the shift of the blocks. -/
theorem isRefinable_items {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle) :
    IsRefinable (sideTops (h.lowerBundles 0)).sum (h.items γ) v.length ∧
      (blockShift [γ] h.middle = 0 →
        2 * itemsShift (h.items γ) =
          (oddCrossings base' T'.layers : ℤ) - oddCrossings base T.layers) := by
  have hlt := h.lt
  have low := isRefinable_refinedPairs (ls := T.layers) (base := base) (μ := ν)
    (P := h.lowerBundles) (q := q) (Bk := h.block) (j := 0) (d := j₀) (by omega)
    fun i _ hi' hi => by
      have e := h.layerSides_lower (by omega : i < j₀) hi
      rw [e.tops_eq, e.bottoms_eq]
      exact ⟨h.isStageBlock_block hi, e.fits_above⟩
  have upp := isRefinable_refinedPairs (ls := T.layers) (base := base) (μ := ν)
    (P := h.upperBundles) (q := q') (Bk := h.block) (j := j₀) (d := T.layers.length - j₀) (by omega)
    fun i hi _ hil => by
      have e := h.layerSides_upper hi hil
      rw [e.tops_eq, e.bottoms_eq]
      exact ⟨h.isStageBlock_block hil, e.fits_above⟩
  rw [Nat.zero_add] at low
  rw [Nat.add_sub_cancel' hlt.le] at upp
  have hend : (sideTops (h.upperBundles T.layers.length)).sum = v.length := by
    rw [(h.upperBundles_spec hlt.le le_rfl).2.2.2.1]
    simp [aboveRows, (levelWord_eq T.isPath).2, List.map_map, Function.comp_def, h.ends,
      h.base_none.2]
  have hjunction : towerAfter (sideBottoms (h.upperBundles j₀)).sum
      [stateStage T.layers base h.upperBundles q' j₀] = (sideTops (h.upperBundles j₀)).sum := by
    simp only [towerAfter, stateStage, TowerStage.word]
    exact (fits_sideWord (h.upperBundles_spec le_rfl hlt.le).2.1).2
  refine ⟨?_, fun hd => ?_⟩
  · rw [items, isRefinable_append]
    refine ⟨_, low, ?_⟩
    show IsStageBlock _ (towerAfter _ [γ]) [γ] h.middle ∧ IsRefinable (towerAfter
      (towerAfter _ [γ]) [_]) _ _
    rw [hγ.coarse, hjunction, ← hend]
    exact ⟨hγ, upp⟩
  · have C : ∀ j d, (List.range' j d).flatMap
        (fun i => (T.layers[i]?).elim [] (laneBlock D)) =
          ((T.layers.drop j).take d).flatMap (laneBlock D) := by
      intro j d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [List.range'_1_concat, List.flatMap_append, ih, List.take_add_one, List.flatMap_append,
          List.getElem?_drop, List.flatMap_singleton]
        cases T.layers[j + d]? <;> simp
    have e₁ := two_mul_itemsShift_refinedPairs (ls := T.layers) (base := base) (base' := base')
      (μ := ν) (P := h.lowerBundles) (q := q) (Bk := h.block)
      (fun i => (T.layers[i]?).elim [] (laneBlock D)) (j := 0) (d := j₀) (by omega)
      fun i _ _ hi => by
        rw [List.getElem?_eq_getElem hi, Option.elim_some]
        exact (h.block_spec hi).2.2.1
    have e₂ := two_mul_itemsShift_refinedPairs (ls := T.layers) (base := base) (base' := base')
      (μ := ν) (P := h.upperBundles) (q := q') (Bk := h.block)
      (fun i => (T.layers[i]?).elim [] (laneBlock D)) (j := j₀) (d := T.layers.length - j₀)
      (by omega)
      fun i _ _ hi => by
        rw [List.getElem?_eq_getElem hi, Option.elim_some]
        exact (h.block_spec hi).2.2.1
    rw [C, List.drop_zero] at e₁
    rw [C, List.take_of_length_le (show (T.layers.drop j₀).length ≤ T.layers.length - j₀ by simp)]
      at e₂
    have eT : oddCrossings base T.layers =
        oddCrossings base (T.layers.take j₀) + oddCrossings base (T.layers.drop j₀) := by
      rw [← oddCrossings_append, List.take_append_drop]
    rw [items, itemsShift_append, mul_add, e₁, h.layers, oddCrossings_append, oddCrossings_append,
      h.mid_even, eT]
    simp only [itemsShift, List.map_cons, Sum.elim_inr, Sum.elim_inl, hd, List.sum_cons] at e₂ ⊢
    push_cast
    omega

/-- **The cable as items.** -/
theorem levelTower_eq_items {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hd : blockShift [γ] h.middle = 0) :
    middleTower T.layers base ν h.lowerBundles q γ h.upperBundles q' j₀ =
        stateStage T.layers base h.lowerBundles q 0 :: itemsCoarse (h.items γ) ∧
      levelTower u T'.layers base' μ' a qf =
        loweredStage (stateStage T.layers base h.lowerBundles q 0) (itemsShift (h.items γ)) ::
          itemsFine (h.items γ) := by
  have hlt := h.lt
  obtain ⟨hlow, hupp⟩ := h.junctionStage_boundary
  refine ⟨?_, ?_⟩
  · rw [middleTower_eq_refinedPairs (Bk := h.block) hlt.le]
    simp [items, itemsCoarse]
  · have hmid := stagePairs_eq_innerPairs (u := u) (base := base') (μ := μ') (a := a) (q := qf)
      (o := blockBottom D T.layers j₀) (List.length_pos_iff.2 h.mid_ne) (ls := T'.layers) (by
        have := blockBottom_mono (D := D) T.layers hlt.le
        have := h.length_layers
        omega)
    rw [hupp j₀ le_rfl hlt.le] at hmid
    have h0 := junctionStage_zero_eq_lowered (u := u) (ls := T.layers) (base := base)
      (P := h.lowerBundles) (q := q) (ls' := T'.layers) (base' := base') (μ' := μ') (a := a)
      (qf := qf) ((h.isRefinable_items hγ).2 hd)
      (by simpa [blockBottom] using h.shift_lower 0 (Nat.zero_le _))
      (by simpa [stateStage, TowerStage.word, blockBottom] using
        (h.lowerBundles_spec (l := 0) (Nat.zero_le _)).1)
    rw [levelTower_eq_refined (ls := T.layers) (base := base) (μ := ν) (P := h.lowerBundles)
      (q := q) (P' := h.upperBundles) (q' := q') (Bk := h.block) hlt.le
      (o := blockBottom D T.layers) (o' := fun i => blockBottom D T.layers i + mid.length)
      (by simp [blockBottom]) (Nat.le_add_right _ _) h.length_layers.symm h0
      (fun i hi => ?_) fun i hi hil => ?_]
    · rw [Nat.add_sub_cancel_left, hmid]
      simp [items, itemsFine, middle]
    · have hiT : i < T.layers.length := hi.trans hlt
      have e := blockBottom_succ (D := D) (List.getElem?_eq_getElem hiT)
      refine ⟨by omega, ?_⟩
      have e' := (h.block_spec hiT).1
      rw [pushedBottom_add hiT, if_pos hi, Nat.add_zero, hlow (i + 1) (by omega) hi,
        pushedBottom, if_pos hi, Nat.add_zero] at e'
      rw [e, Nat.add_sub_cancel_left]
      exact e'
    · have e := blockBottom_succ (D := D) (List.getElem?_eq_getElem hil)
      refine ⟨by omega, ?_⟩
      have e' := (h.block_spec hil).1
      rw [pushedBottom_add hil, if_neg (by omega), hupp (i + 1) (by omega) hil,
        pushedBottom, if_neg (by omega)] at e'
      rw [show blockBottom D T.layers (i + 1) + mid.length - (blockBottom D T.layers i + mid.length)
        = (laneBlock D T.layers[i]).length by omega]
      exact e'

/-- **The cable is refined from the cut state.** -/
theorem exists_isRefinement {k : Type} [CommRing k] {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hd : blockShift [γ] h.middle = 0)
    (hS : towerAfter u.length
      (middleTower T.layers base ν h.lowerBundles q γ h.upperBundles q' j₀) = v.length)
    (hT : towerAfter u.length (levelTower u T'.layers base' μ' a qf) = v.length) :
    ∃ θ : towerArrow k u.length _ hS ≅ towerArrow k u.length _ hT,
      IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ.hom := by
  obtain ⟨eS, eT⟩ := h.levelTower_eq_items hγ hd
  refine FoamCat.exists_isRefinement (R := h.items γ) (pre := []) ?_ eS eT
  have e : towerAfter (towerAfter u.length [stateStage T.layers base h.lowerBundles q 0]) [] =
      (sideTops (h.lowerBundles 0)).sum := by
    obtain ⟨-, s, b, -, -⟩ := h.lowerBundles_spec (l := 0) (Nat.zero_le _)
    have := (fits_sideWord s).2
    rw [b] at this
    simpa [towerAfter, stateStage, TowerStage.word, belowRows, levelWord, List.map_map,
      Function.comp_def, h.ends, h.base_none.2] using this
  rw [e]
  exact (h.isRefinable_items hγ).1

/-- The multiplicities below a level are the sums of the rows. -/
theorem map_sum_belowRows {l : ℕ} (hl : l ≤ T.layers.length) :
    belowMultiplicities u T.layers base ν l =
      (belowRows D u T.layers base' f l).map List.sum := by
  rcases l with _ | i
  · simp [belowMultiplicities, belowRows, levelWord, List.map_map, Function.comp_def, h.ends,
      h.base_none.1, h.base_none.2]
  · rw [(h.block_spec hl).2.2.2.2.2.2]
    simp [belowMultiplicities, List.getElem?_eq_getElem (show i < T.layers.length from hl)]

/-- The multiplicities above a level are the sums of the rows. -/
theorem map_sum_aboveRows {l : ℕ} (hl : l ≤ T.layers.length) :
    aboveMultiplicities u T.layers base ν l =
      (aboveRows D u T.layers base' f l).map List.sum := by
  rcases hl.lt_or_eq with hlt | rfl
  · rw [(h.block_spec hlt).2.2.2.2.2.1]
    simp [aboveMultiplicities, List.getElem?_eq_getElem hlt]
  · simp [aboveMultiplicities, aboveRows, (levelWord_eq T.isPath).2, List.map_map,
      Function.comp_def, h.ends, h.base_none.1, h.base_none.2]

omit h in
/-- Bundles are pieces of a level when the words say so point by point. -/
theorem bundleLevel_eq_levelPieces {w : List (TangleStrand r)} {A B : List (List ℕ)} {l : ℕ}
    {W : ℕ × ℕ → List PlanarPiece}
    (hW : ∀ P x A' B', w[P]? = some x → A[P]? = some A' → B[P]? = some B' →
      pointPiece x.2 A'.sum B'.sum (W (l, P)) = (A'.sum, rowWord a (D x) A' B')) :
    bundleLevel D a w A B = levelPieces w (A.map List.sum) (B.map List.sum) W l := by
  refine List.ext_getElem? fun P => ?_
  simp only [bundleLevel, getElem?_levelPieces, List.getElem?_map, List.zip_eq_zipWith,
    List.getElem?_zipWith]
  rcases hw : w[P]? with _ | x <;> rcases hA : A[P]? with _ | A' <;>
    rcases hB : B[P]? with _ | B' <;> try rfl
  simp [hW P x A' B' hw hA hB]

/-- **The two halves in terms of words along the components.** -/
theorem lowerBundles_eq_lowerPieces {W : ℕ × ℕ → List PlanarPiece} {l : ℕ} (hl : l ≤ j₀)
    (hW : ∀ P x A B, (levelWord u T.layers l)[P]? = some x →
      (belowRows D u T.layers base' f l)[P]? = some A →
      (if l = j₀ then Ml else aboveRows D u T.layers base' f l)[P]? = some B →
        pointPiece x.2 A.sum B.sum (W (l, P)) = (A.sum, rowWord a (D x) A B)) :
    h.lowerBundles l = lowerPieces u T.layers base ν W (Ml.map List.sum) j₀ l := by
  have hlt := h.lt
  have eA : belowMultiplicities u T.layers base ν l =
      (belowRows D u T.layers base' f l).map List.sum := h.map_sum_belowRows (hl.trans hlt.le)
  have eB : (if l = j₀ then Ml.map List.sum else aboveMultiplicities u T.layers base ν l) =
      (if l = j₀ then Ml else aboveRows D u T.layers base' f l).map List.sum := by
    split
    · rfl
    · exact h.map_sum_aboveRows (hl.trans hlt.le)
  rw [lowerPieces, eA, eB, lowerBundles]
  exact bundleLevel_eq_levelPieces hW

/-- The same above the further layers. -/
theorem upperBundles_eq_upperPieces {W : ℕ × ℕ → List PlanarPiece} {l : ℕ}
    (hl' : l ≤ T.layers.length)
    (hW : ∀ P x A B, (levelWord u T.layers l)[P]? = some x →
      (if l = j₀ then Mu else belowRows D u T.layers base' f l)[P]? = some A →
      (aboveRows D u T.layers base' f l)[P]? = some B →
        pointPiece x.2 A.sum B.sum (W (l, P)) = (A.sum, rowWord a (D x) A B)) :
    h.upperBundles l = upperPieces u T.layers base ν W (Mu.map List.sum) j₀ l := by
  have eA : (if l = j₀ then Mu.map List.sum else belowMultiplicities u T.layers base ν l) =
      (if l = j₀ then Mu else belowRows D u T.layers base' f l).map List.sum := by
    split
    · rfl
    · exact h.map_sum_belowRows hl'
  rw [upperPieces, eA, h.map_sum_aboveRows hl', upperBundles]
  exact bundleLevel_eq_levelPieces hW

end IsPushedState

end FoamCat

end
