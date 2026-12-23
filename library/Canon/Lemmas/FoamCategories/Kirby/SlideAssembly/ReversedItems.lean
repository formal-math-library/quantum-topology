/-
States without turnbacks read in the reversed diagrams.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedFrame

/-!
# The state of a band sum in the reversed diagrams

The stages of a straight cable do not see directions.  So the state of a band sum without
turnbacks is, for the band read in the reversed diagrams, a state with the same lowest stage and
the same items.

## Main results

* `FoamCat.innerPairs_straight_reverse`: the stages inside a range of layers.
* `FoamCat.BandFrame.exists_reversedState`: **the state read in the reversed diagrams**.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- **The stages inside a straight cable do not see directions.** -/
theorem innerPairs_straight_reverse (T : FramedTangle r u v) (i : Fin r)
    {base : Option (Fin r) → ℕ} (hbase : base none = 1) (m : Fin r → ℕ) (a : ℕ) (q : ℕ → ℤ)
    (o d : ℕ) :
    innerPairs u (T.reverseComponent i).layers base
        (segmentBase (T.reverseComponent i).layers m) a q o d =
      innerPairs u T.layers base (segmentBase T.layers m) a q o d := by
  have hμ : segmentBase (T.reverseComponent i).layers m = segmentBase T.layers m :=
    segmentBase_reverseLayerOn i _ _
  refine congrArg List.dropLast (List.flatMap_congr fun l _ => ?_)
  simp only [FramedTangle.reverseComponent, List.getElem?_map]
  rcases hl : T.layers[l]? with _ | L
  · simp only [Option.map_none, Option.elim_none]
  have hlt : l + 1 ≤ T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨e₁, e₂⟩ := multiplicities_straight T hbase m hlt
  obtain ⟨e₃, e₄⟩ := multiplicities_straight (T.reverseComponent i) hbase m
    (show l + 1 ≤ (T.reverseComponent i).layers.length by
      simpa [FramedTangle.reverseComponent] using hlt)
  simp only [FramedTangle.reverseComponent] at hμ e₃ e₄
  simp only [hμ] at e₃ e₄
  simp only [Option.map_some, Option.elim_some, hμ, layerStage_reverseLayerOn, junctionStage,
    junctionBalance, oddCrossings_reverseLayerOn, e₁, e₂, e₃, e₄,
    junctionWord_eq_nil _ _ _ fun _ hz => eq_of_mem_zip_zip hz]

/-- The items of a range of layers in a reversed diagram. -/
theorem refinedPairs_reverse {i : Fin r} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {μ μ' : ℕ × ℕ → ℕ} {P P' : ℕ → List (ℕ × List PlanarPiece)} {q q' : ℕ → ℤ}
    {B : ℕ → List TowerStage} {j d : ℕ}
    (hμ : ∀ l L, layerStage μ' (reverseLayerOn i L) l = layerStage μ L l)
    (hP : ∀ l, j ≤ l → l < j + d →
      stateStage (ls.map (reverseLayerOn i)) base P' q' (l + 1) = stateStage ls base P q (l + 1)) :
    refinedPairs (ls.map (reverseLayerOn i)) base μ' P' q' B j d =
      refinedPairs ls base μ P q B j d := by
  refine List.flatMap_congr fun l hl => ?_
  obtain ⟨h₂, h₃⟩ := List.mem_range'_1.1 hl
  rw [List.getElem?_map]
  rcases ls[l]? with _ | L
  · simp only [Option.map_none, Option.elim_none]
  · simp only [Option.map_some, Option.elim_some, hμ, hP l h₂ h₃]

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  {m : Fin r → ℕ} {n : ℕ} {mid : List (TangleLayer r)} {qf q q' q₁ q₁' : ℕ → ℤ}
  {Ml Mu : List (List ℕ)}

include F hi hJ

/-- **The state read in the reversed diagrams**: the same lowest stage and the same items, also
for other shifts that agree on the levels it sees. -/
theorem exists_reversedState (hmid : mid.length = 2)
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
      (cableBase (Function.update m i (n + cableBase m J))) (cableBase (Function.update m i n))
      (grownMultiplicity T'.layers (Function.update m i n) []) 0 qf
      (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
      (chainTotal (pushOffStrands i J side flip) T.layers path
        (grownMultiplicity T'.layers (Function.update m i n) [])) q q' Ml Mu)
    (hq : ∀ l ≤ j₀, q₁ l = q l) (hq' : ∀ l, j₀ ≤ l → l ≤ T.layers.length → q₁' l = q' l)
    (γ : TowerStage) :
    ∃ (mid₁ : List (TangleLayer r)) (Ml₁ Mu₁ : List (List ℕ)) (hs₁ : IsPushedState (pushOffStrands i J (!side) (!flip))
      (T.reverseComponent i) (T'.reverseComponent i) mid₁ j₀
      (cableBase (Function.update m i (n + cableBase m J))) (cableBase (Function.update m i n))
      (grownMultiplicity (T'.reverseComponent i).layers (Function.update m i n) []) 0 qf
      (chainMultiplicity (reversedLanes i (pushOffStrands i J side flip) T.layers path)
        (grownMultiplicity (T'.reverseComponent i).layers (Function.update m i n) []))
      (chainTotal (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers
        (reversedLanes i (pushOffStrands i J side flip) T.layers path)
        (grownMultiplicity (T'.reverseComponent i).layers (Function.update m i n) []))
      q₁ q₁' Ml₁ Mu₁),
      mid₁.length = 2 ∧
      stateStage (T.reverseComponent i).layers
          (cableBase (Function.update m i (n + cableBase m J))) hs₁.lowerBundles q₁ 0 =
        stateStage T.layers (cableBase (Function.update m i (n + cableBase m J)))
          hs.lowerBundles q 0 ∧
      hs₁.items γ = hs.items γ ∧ hs₁.middle = hs.middle ∧
      hs₁.lowerBundles j₀ = hs.lowerBundles j₀ ∧ hs₁.upperBundles j₀ = hs.upperBundles j₀ := by
  have F' := F.reverseComponent
  have hB := blockBottom_pushOff_reverse (side := side) (flip := flip) F.slid_ne T.layers
  have hlen₁ : (T.reverseComponent i).layers.length = T.layers.length := by
    simp [FramedTangle.reverseComponent]
  have hblock : ∀ (l : ℕ) (L : TangleLayer r), T.layers[l]? = some L →
      (laneBlock (pushOffStrands i J (!side) (!flip)) (reverseLayerOn i L)).length =
        (laneBlock (pushOffStrands i J side flip) L).length := fun l L _ => by
    rw [laneBlock_pushOff_reverse F.slid_ne, List.length_map]
  obtain ⟨mid₁, hmid₁, heven, hlayers⟩ := F'.layers
  have hbottom : ∀ l, pushedBottom (pushOffStrands i J (!side) (!flip))
      (T.reverseComponent i).layers j₀ mid₁.length l =
        pushedBottom (pushOffStrands i J side flip) T.layers j₀ mid.length l := fun l => by
    simp only [pushedBottom, hmid, hmid₁, FramedTangle.reverseComponent, hB]
  have hP : IsPushedLanes (pushOffStrands i J (!side) (!flip)) u (T.reverseComponent i).layers
      (T'.reverseComponent i).layers j₀ mid₁.length
      (reversedLanes i (pushOffStrands i J side flip) T.layers path) := hmid₁ ▸ F'.lanes
  have hcol := F'.cabledWidth_update m n
  obtain ⟨Ml₁, Mu₁, hs₁⟩ := hP.exists_isPushedState (T := T.reverseComponent i)
    (T' := T'.reverseComponent i) (a := 0) (qf := qf) (q := q₁) (q' := q₁')
    (m := Function.update m i (n + cableBase m J)) (m' := Function.update m i n) (J := [])
    (isDoubling_pushOffStrands i J (!side) (!flip))
    (fun b => by simp [pushOffStrands]) hlayers (List.ne_nil_of_length_pos (by omega))
    (heven _) hs.pos (hlen₁.symm ▸ hs.lt) (fun y => by rw [hcol]) (by simp [CarriesPairs])
    (fun _ _ _ _ _ _ _ _ _ => by simp)
    (fun l L hL x hx hx' => by
      simp only [FramedTangle.reverseComponent, List.getElem?_map,
        Option.map_eq_some_iff] at hL
      obtain ⟨L, hL, rfl⟩ := hL
      rw [hblock l L hL] at hx'
      rw [hbottom]
      exact hs.inside l L hL x hx hx')
    (fun l hl => by
      simp only [FramedTangle.reverseComponent, hB]
      rw [hq l hl]
      exact hs.shift_lower l hl)
    (fun l hl hlT => by
      rw [hlen₁] at hlT
      simp only [FramedTangle.reverseComponent, hB, hmid₁]
      rw [hq' l hl hlT, ← hmid]
      exact hs.shift_upper l hl hlT)
  refine ⟨mid₁, Ml₁, Mu₁, hs₁, hmid₁, ?_⟩
  have hi' : (M.reverseComponent i).point i = (j₀, posW) :=
    (M.point_reverseComponent i i).trans hi
  have hJ' : ∀ c, J = some c → (M.reverseComponent i).point c = (j₀, posZ) := fun c hc =>
    (M.point_reverseComponent i c).trans (hJ c hc)
  have eν : chainTotal (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers
      (reversedLanes i (pushOffStrands i J side flip) T.layers path)
      (grownMultiplicity (T'.reverseComponent i).layers (Function.update m i n) []) =
    chainTotal (pushOffStrands i J side flip) T.layers path
      (grownMultiplicity T'.layers (Function.update m i n) []) := by
    rw [F'.chainTotal_straight hcol, F.chainTotal_straight (F.cabledWidth_update m n)]
    exact segmentBase_reverseLayerOn i _ _
  have eseg : segmentBase (T.reverseComponent i).layers
      (Function.update m i (n + cableBase m J)) =
    segmentBase T.layers (Function.update m i (n + cableBase m J)) :=
    segmentBase_reverseLayerOn i _ _
  have eL : ∀ l ≤ j₀, hs₁.lowerBundles l = hs.lowerBundles l := fun l hl => by
    rw [F'.lowerBundles_straight (M.reverseComponent i) hi' hJ' hs₁ hl,
      F.lowerBundles_straight M hi hJ hs hl, eseg, TangleMarking.siteLevel_reverseComponent]
    simp only [FramedTangle.reverseComponent, lowerPieces_reverseLayerOn]
  have eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length → hs₁.upperBundles l = hs.upperBundles l :=
    fun l hl hlT => by
      rw [F'.upperBundles_straight (M.reverseComponent i) hi' hJ' hs₁ hl (hlen₁.symm ▸ hlT),
        F.upperBundles_straight M hi hJ hs hl hlT, eseg, TangleMarking.siteLevel_reverseComponent]
      simp only [FramedTangle.reverseComponent, upperPieces_reverseLayerOn]
  have eμ : ∀ (T₀ : FramedTangle r u v),
      grownMultiplicity T₀.layers (Function.update m i n) [] =
        segmentBase T₀.layers (Function.update m i n) := fun T₀ => funext fun s => by simp
  have eP : ∀ o e, innerPairs u (T'.reverseComponent i).layers
      (cableBase (Function.update m i n))
      (grownMultiplicity (T'.reverseComponent i).layers (Function.update m i n) []) 0 qf o e =
    innerPairs u T'.layers (cableBase (Function.update m i n))
      (grownMultiplicity T'.layers (Function.update m i n) []) 0 qf o e := fun o e => by
    rw [eμ, eμ]
    exact innerPairs_straight_reverse T' i rfl _ _ _ _ _
  have eS : ∀ (P P₁ : ℕ → List (ℕ × List PlanarPiece)) (s s₁ : ℕ → ℤ) (l : ℕ),
      P₁ l = P l → s₁ l = s l →
      stateStage (T.reverseComponent i).layers
          (cableBase (Function.update m i (n + cableBase m J))) P₁ s₁ l =
        stateStage T.layers (cableBase (Function.update m i (n + cableBase m J))) P s l :=
    fun P P₁ s s₁ l e₁ e₂ => by
      simp [stateStage, junctionBalance, e₁, e₂, FramedTangle.reverseComponent,
        oddCrossings_reverseLayerOn]
  refine ⟨eS _ _ _ _ 0 (eL 0 (Nat.zero_le _)) (hq 0 (Nat.zero_le _)), ?_, ?_, eL j₀ le_rfl,
    eU j₀ le_rfl hs.lt.le⟩
  swap
  · simp only [IsPushedState.middle, hmid₁, hmid, eP]
    rw [show blockBottom (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers j₀ =
      blockBottom (pushOffStrands i J side flip) T.layers j₀ from hB j₀]
  have eB : ∀ l, hs₁.block l = hs.block l := fun l => by
    simp only [IsPushedState.block, eP, hbottom]
    simp only [FramedTangle.reverseComponent, List.getElem?_map]
    rcases hl : T.layers[l]? with _ | L
    · simp only [Option.map_none, Option.elim_none, innerPairs, stagePairs, List.range'_zero,
        List.flatMap_nil]
    · simp [hblock l L hl]
  have hB₀ : blockBottom (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers j₀ =
      blockBottom (pushOffStrands i J side flip) T.layers j₀ := hB j₀
  have hlt := hs.lt
  have eT : ∀ (l : ℕ) (L : TangleLayer r),
      layerStage (chainTotal (pushOffStrands i J (!side) (!flip)) (T.reverseComponent i).layers
          (reversedLanes i (pushOffStrands i J side flip) T.layers path)
          (grownMultiplicity (T'.reverseComponent i).layers (Function.update m i n) []))
          (reverseLayerOn i L) l =
        layerStage (chainTotal (pushOffStrands i J side flip) T.layers path
          (grownMultiplicity T'.layers (Function.update m i n) [])) L l := fun l L => by
    rw [eν, layerStage_reverseLayerOn]
  unfold IsPushedState.items
  rw [show hs₁.block = hs.block from funext eB, hlen₁]
  simp only [IsPushedState.middle, eP, hB₀, hmid₁, hmid]
  rw [eS _ _ _ _ j₀ (eU j₀ le_rfl hlt.le) (hq' j₀ le_rfl hlt.le)]
  refine congrArg₂ (· ++ ·) (refinedPairs_reverse eT fun l _ hl =>
    eS _ _ _ _ (l + 1) (eL _ (by omega)) (hq _ (by omega))) ?_
  refine congrArg (List.cons _ ∘ List.cons _) (refinedPairs_reverse eT fun l hl hl' =>
    eS _ _ _ _ (l + 1) (eU _ (by omega) (by omega)) (hq' _ (by omega) (by omega)))

end BandFrame

end FoamCat

end
