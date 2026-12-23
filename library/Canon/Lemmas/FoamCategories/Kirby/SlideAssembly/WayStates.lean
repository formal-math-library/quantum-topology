/-
The states of a band sum on the way of a turnback, at their straddled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBlock
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledBundles
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledWay
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut

/-!
# States on the way through a band sum

While the turnback of the component travels through the band sum, the cable at the end of each
chain and after each crossing of the band is refined from the straddled state of the diagram: a
segment carries the parallels of its chains together, a point at the band the bundle of its
strand.

## Main definitions

* `FoamCat.wayChains`, `FoamCat.wayRows`: the parallels of these states.
* `FoamCat.BandFrame.IsWayCut`: the refinement of such a state.

## Main results

* `FoamCat.BandFrame.isPushedState_way`: **the states**.
* `FoamCat.BandFrame.lowerBundles_way`, `FoamCat.BandFrame.upperBundles_way`: their junctions.
* `FoamCat.BandFrame.isStageBlock_way`: their band.
* `FoamCat.BandFrame.exists_isWayCut`: **the refinements exist**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- States that agree at the parallels of the segments are states alike. -/
theorem IsPushedState.congr_valid {D : TangleStrand r → List (TangleStrand r)}
    {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
    {base base' : Option (Fin r) → ℕ} {μ' : ℕ × ℕ → ℕ} {a : ℕ} {qf : ℕ → ℤ}
    {f g : ℕ × ℕ → ℕ → ℕ} {ν ν' : ℕ × ℕ → ℕ} {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu)
    (hf : ∀ s σ, segmentAt T.layers s = some σ → ∀ k < (D σ.strand).length, f s k = g s k)
    (hν : ∀ s σ, segmentAt T.layers s = some σ → ν s = ν' s) :
    IsPushedState D T T' mid j₀ base base' μ' a qf g ν' q q' Ml Mu :=
  { h with
    chains := by
      obtain ⟨path, hP, hμ⟩ := h.chains
      exact ⟨path, hP, fun s σ hσ k hk t ht => (hμ s σ hσ k hk t ht).trans (hf s σ hσ k hk)⟩
    total := fun s σ hσ => by
      rw [← hν s σ hσ, h.total s σ hσ]
      exact congrArg List.sum (List.map_congr_left fun k hk => hf s σ hσ k (List.mem_range.1 hk))
    lane_parity := fun s σ hσ k z hk hz => by
      rw [← hf s σ hσ k hk]
      exact h.lane_parity s σ hσ k z hk hz }

/-- The same parallels give the same bundles. -/
theorem IsPushedState.rows_congr_valid {D : TangleStrand r → List (TangleStrand r)}
    (hD : IsDoubling D) {T : FramedTangle r u v} {base' : Option (Fin r) → ℕ}
    {f g : ℕ × ℕ → ℕ → ℕ}
    (hf : ∀ s σ, segmentAt T.layers s = some σ → ∀ k < (D σ.strand).length, f s k = g s k)
    {l : ℕ} (hl : l ≤ T.layers.length) :
    belowRows D u T.layers base' f l = belowRows D u T.layers base' g l ∧
      aboveRows D u T.layers base' f l = aboveRows D u T.layers base' g l := by
  have key : ∀ {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r},
      segmentAt T.layers s = some σ → σ.strand.1 = y.1 →
      laneRow D (f s) y = laneRow D (g s) y := by
    intro s σ y hσ hy
    refine List.map_congr_left fun k hk => hf s σ hσ _ ?_
    have hk' : k < (D y).length := List.mem_range.1 hk
    rcases eq_or_eq_reverse hy.symm with e | e
    · rw [← e]; exact laneIndex_lt _ hk'
    · have := laneIndex_lt y.2 hk'
      rw [e, hD.length_reverse] at this ⊢
      exact this
  constructor
  · rcases l with _ | l
    · rfl
    have hll := List.getElem?_eq_getElem (show l < T.layers.length from hl)
    simp only [belowRows, hll, Option.elim_some]
    refine List.ext_getElem? fun P => ?_
    simp only [List.getElem?_zipWith]
    rcases hy : (levelWord u T.layers (l + 1))[P]? with _ | y
    · rfl
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).2 _ rfl y
      (by simpa [levelWord, hll] using hy)
    simp [ht, key hσ ec]
  · rcases hl.lt_or_eq with hlt | rfl
    · have hll := List.getElem?_eq_getElem hlt
      simp only [aboveRows, hll, Option.elim_some]
      refine List.ext_getElem? fun P => ?_
      simp only [List.getElem?_zipWith]
      rcases hy : (levelWord u T.layers l)[P]? with _ | y
      · rfl
      obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).1 _ rfl y
        (by rw [← (levelWord_eq T.isPath).1 l _ hll]; exact hy)
      simp [ht, key hσ ec]
    · simp [aboveRows]

/-- The parallels of a segment when the turnback of `i` has passed its first `x` segments. -/
def wayChains {T : FramedTangle r u v} (M : TangleMarking T) (m' : Fin r → ℕ) (i : Fin r)
    (J : Option (Fin r)) (side flip : Bool) (x : ℕ) (s : ℕ × ℕ) (k : ℕ) : ℕ :=
  (segmentAt T.layers s).elim 0 fun σ =>
    let D := pushOffStrands i J side flip σ.strand
    (D[laneIndex D.length σ.strand.2 k]?).elim 0 fun z => cableBase m' z.1 +
      if σ.strand.1 = some i ∧ k = originalLane i side i ∧ s ∈ (M.path i).take x then 2 else 0

/-- The bundles next to the band on the way. -/
def wayRows {T : FramedTangle r u v} (M : TangleMarking T) (m m' : Fin r → ℕ) (i : Fin r)
    (J : Option (Fin r)) (side : Bool) (x : ℕ) (e : Bool) : List (List ℕ) :=
  List.zipWith (bundleRow m' i J side) (levelWord u T.layers (M.point i).1)
    (M.straddleMid m i x e)

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  {a x : ℕ} {e : Bool} (hx : 1 ≤ x) (hst : IsPassState (M.path i).length x e) (ha : a ≤ m' i)
  {mid : List (TangleLayer r)}
  (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock (pushOffStrands i J side flip)) ++
    mid ++ (T.layers.drop j₀).flatMap (laneBlock (pushOffStrands i J side flip)))
  {qf : ℕ → ℤ}
  (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k →
    k < (laneBlock (pushOffStrands i J side flip) L).length →
    qf (pushedBottom (pushOffStrands i J side flip) T.layers j₀ mid.length l + k) = 0)

include F hlayers in
/-- There are two further layers, without crossings. -/
theorem mid_spec : mid.length = 2 ∧ ∀ β, oddCrossings β mid = 0 := by
  obtain ⟨mid₂, h₂, hev, hT'⟩ := F.layers
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hlayers.symm.trans hT'))
  exact ⟨h₂, hev⟩

include F hcol hx hst

omit hcol in
/-- The parallels at the end of a chain. -/
theorem chainMultiplicity_eq_wayChains {s : ℕ × ℕ} {σ : Segment r}
    (hσ : segmentAt T.layers s = some σ) {k : ℕ} (hk : k < ((pushOffStrands i J side flip)
      σ.strand).length) :
    chainMultiplicity path (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path
      z w x e)) s k = wayChains M m' i J side flip x s k := by
  have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hk)
  rw [F.chainMultiplicity_reached M hx hst hσ (y := σ.strand) rfl k _ hk hz]
  simp only [wayChains, hσ, Option.elim_some, hz]

include hi ha hlayers hinside

/-- **The states on the way.** -/
theorem isPushedState_way :
    IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase m) (cableBase m')
      (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e)) a qf
      (wayChains M m' i J side flip x) (M.reachedMultiplicity m i x) (fun l => qf (blockBottom
        (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) (wayRows M m m' i J
        side x e) (wayRows M m m' i J side x e) := by
  obtain ⟨hmid, heven⟩ := F.mid_spec hlayers
  obtain ⟨hpos, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  obtain ⟨Ml, Mu, hs⟩ := (hmid ▸ F.lanes : IsPushedLanes (pushOffStrands i J side flip) u T.layers
    T'.layers j₀ mid.length
      path).exists_isPushedState (T := T) (T' := T') (a := a) (qf := qf) (q := fun l => qf
        (blockBottom (pushOffStrands i J side flip) T.layers l))
    (q' := fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) (m := m) (m' :=
      m') (J := (reachedPieces M i J side flip j₀ d path z w x e))
    (isDoubling_pushOffStrands i J side flip) (fun b => by simp [pushOffStrands]) hlayers
    (List.ne_nil_of_length_pos (by omega)) (heven _) hpos hlt (fun y => by rw [hcol])
    (F.carriesPairs_reached M (ha := ha)) (F.chain_reached M hx hst) hinside (fun _ _ => rfl)
    fun l _ _ => by rw [hmid]
  obtain ⟨hsum, hMu⟩ := F.middle_reached M hi hcol hx hst hs
  have hMl : Ml = wayRows M m m' i J side x e := by
    refine List.ext_getElem? fun P => ?_
    have hl := hs.above_lower.1.length_eq
    rw [wayRows, hi, List.getElem?_zipWith]
    rcases hy : (levelWord u T.layers j₀)[P]? with _ | y
    · rw [List.getElem?_eq_none_iff] at hy
      simp [List.getElem?_eq_none (show Ml.length ≤ P by omega)]
    · obtain ⟨S, h₁, h₂, -, -⟩ := F.middleRows_reached M hi hcol hx hst hs hy
      simp [h₁, h₂]
  subst hMl
  rw [hMu] at hs
  refine hs.congr_valid (fun s σ hσ k hk => F.chainMultiplicity_eq_wayChains M hx hst hσ hk)
    fun s σ hσ => F.chainTotal_reached M hcol hx hst hσ

variable {a' : ℕ} (ha' : a' = (bif side then cableBase m' J else 0) + a)

include ha'

/-- **The junctions below the band** are those of the straddled state. -/
theorem lowerBundles_way {l : ℕ} (hl : l ≤ j₀) :
    (F.isPushedState_way M hi hcol hx hst ha hlayers hinside).lowerBundles l =
      M.straddleLower m i a' x e l := by
  subst ha'
  have hs := F.isPushedState_way M hi hcol hx hst ha hlayers hinside
  have hag := fun s σ hσ k hk => (F.chainMultiplicity_eq_wayChains (m' := m') M hx hst
    (s := s) (σ := σ) hσ (k := k) hk).symm
  have h₀ := hs.congr_valid hag fun s σ hσ => (F.chainTotal_reached M hcol hx hst hσ).symm
  rw [← F.lowerBundles_reached M hi hcol hx hst h₀ ha hl]
  obtain ⟨e₁, e₂⟩ := IsPushedState.rows_congr_valid (base' := cableBase m') hs.doubling hag
    (hl.trans hs.lt.le)
  simp only [IsPushedState.lowerBundles, e₁, e₂]

/-- **The junctions above the band.** -/
theorem upperBundles_way {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length) :
    (F.isPushedState_way M hi hcol hx hst ha hlayers hinside).upperBundles l =
      M.straddleUpper m i a' x e l := by
  subst ha'
  have hs := F.isPushedState_way M hi hcol hx hst ha hlayers hinside
  have hag := fun s σ hσ k hk => (F.chainMultiplicity_eq_wayChains (m' := m') M hx hst
    (s := s) (σ := σ) hσ (k := k) hk).symm
  have h₀ := hs.congr_valid hag fun s σ hσ => (F.chainTotal_reached M hcol hx hst hσ).symm
  rw [← F.upperBundles_reached M hi hcol hx hst h₀ ha hl hlT]
  obtain ⟨e₁, e₂⟩ := IsPushedState.rows_congr_valid (base' := cableBase m') hs.doubling hag hlT
  simp only [IsPushedState.upperBundles, e₁, e₂]

omit hcol hi ha hlayers hinside ha' hx hst in
/-- **No chain lies in the band.** -/
theorem not_mem_band {p : ℕ} (hp : p < (M.path i).length) {b t : ℕ}
    (ht : (b, t) ∈ path (M.path i)[p] (originalLane i side i)) :
    b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨ blockBottom (pushOffStrands i J
      side flip) T.layers j₀ + 2 ≤ b := by
  obtain ⟨τ, hτ, hc, -, -⟩ := M.exists_pathSegment i hp
  obtain ⟨h1, h2⟩ := F.lanes.level _ τ _ hτ (originalLane_lt hc) _ ht
  by_cases hlt : (M.path i)[p].1 < j₀
  · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (show (M.path i)[p].1 +
    1 ≤ j₀ by omega)
    simp only [hlt, if_true] at h2
    omega
  · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (Nat.le_of_not_lt hlt)
    simp only [hlt, if_false] at h1
    omega

omit hcol hi ha hlayers hinside ha' in
/-- The two layers of the band are passed together. -/
theorem grown_bridge (t : ℕ) : grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d
  path z w x e) (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, t) = grownMultiplicity
    T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e) (blockBottom (pushOffStrands i J
      side flip) T.layers j₀, t) := by
  obtain ⟨pre, post, y₁, y₂, hd, h₁, h₂, l₁, l₂⟩ := F.exists_bandLayers
  have hbase : segmentBase T'.layers m' (blockBottom (pushOffStrands i J side flip) T.layers j₀ +
    1, t) = segmentBase T'.layers m' (blockBottom (pushOffStrands i J side flip) T.layers j₀, t) :=
      by
    simp only [segmentBase, segmentAt, l₁, l₂, layerSegments, Option.bind_some]
    rcases Nat.lt_trichotomy t pre.length with g | rfl | g
    · simp [List.getElem?_append, g, strand_ofUpward]
    · simp [h₁, h₂, strand_ofUpward, Piece.cap, Piece.cup]
    · obtain ⟨k, rfl⟩ : ∃ k, t = pre.length + 1 + k := ⟨t - pre.length - 1, by omega⟩
      simp [List.getElem?_append, Nat.add_assoc, Nat.add_comm 1 k, Piece.cap,
        Piece.cup]
      cases post[k]? <;> simp [Function.comp, strand_ofUpward]
  simp only [grownMultiplicity, hbase]
  congr 1
  refine if_congr ?_ rfl rfl
  simp only [mem_reachedPieces J side flip j₀ d path z w hx hst]
  constructor <;> rintro ⟨p, hp, ⟨hpx, g⟩ | ⟨hpx, g⟩⟩
  · have := F.not_mem_band M hp g
    omega
  · refine ⟨p, hp, .inr ⟨hpx, ?_⟩⟩
    obtain ⟨τ, hτ, hj, hcol'⟩ := mem_laneBridge g
    simp only [laneBridge, hτ, Option.elim_some, hj, if_true, bandColumn] at g ⊢
    split at g <;> (try simp at g) <;> split <;> simp_all
  · have := F.not_mem_band M hp g
    omega
  · refine ⟨p, hp, .inr ⟨hpx, ?_⟩⟩
    obtain ⟨τ, hτ, hj, hcol'⟩ := mem_laneBridge g
    simp only [laneBridge, hτ, Option.elim_some, hj, if_true, bandColumn] at g ⊢
    split at g <;> (try simp at g) <;> split <;> simp_all

/-- **The band** is the middle stage of the straddled state. -/
theorem isStageBlock_way (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
  :
    let K := cableBase m J
    let γ : TowerStage := (0, 0, (M.passRows m i a' (min posZ posW) x e).middle
      (M.levelBand i (min posZ posW) (m i) K K))
    let hs := F.isPushedState_way M hi hcol hx hst ha hlayers hinside
    IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
        [γ] hs.middle ∧ blockShift [γ] hs.middle = 0 := by
  intro K γ hs
  have hm : a' ≤ m i := by
    have := hcol (some i, true)
    cases side <;> simp [ha', pushOffStrands, cabledWidth, cableBase] at this ⊢ <;> omega
  obtain ⟨h₁, h₂, -⟩ := F.isStageBlock_band_straddled hs (F.grown_bridge M hx hst) hi
    (F.isBandSite M hi hm) hst (by
      have h₀ := hs.congr_valid (fun s σ hσ k hk =>
        (F.chainMultiplicity_eq_wayChains (m' := m') M hx hst hσ (k := k) hk).symm)
        fun s σ hσ => (F.chainTotal_reached M hcol hx hst hσ).symm
      exact (F.middle_reached M hi hcol hx hst h₀).1)
  rw [hB] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The tower of the state is the straddled tower. -/
theorem middleTower_way :
    let K := cableBase m J
    let β := M.levelBand i (min posZ posW) (m i) K K
    let hs := F.isPushedState_way M hi hcol hx hst ha hlayers hinside
    middleTower T.layers (cableBase m) (M.reachedMultiplicity m i x) hs.lowerBundles
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) (0, 0, (M.passRows m
          i a' (min posZ posW) x e).middle β)
        hs.upperBundles (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
          j₀ =
      M.straddledTower m i a' (min posZ posW) x e (fun l => qf (blockBottom (pushOffStrands i J
        side flip) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l
          + 2)) 0
        β := by
  intro K β hs
  have hlt := hs.lt
  simp only [TangleMarking.straddledTower, middleTower, hi]
  congr 1
  · exact take_stateTower_congr hlt.le
      (fun l hl => F.lowerBundles_way M hi hcol hx hst ha hlayers hinside ha' hl)
      (fun _ _ => rfl) fun _ _ _ => rfl
  · congr 1
    rw [drop_stateTower hlt.le, drop_stateTower hlt.le]
    refine List.flatMap_congr fun l hl => stateLevel_congr ?_ rfl fun _ => rfl
    obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
    exact F.upperBundles_way M hi hcol hx hst ha hlayers hinside ha' h₁ (by omega)

end BandFrame

/-! ### Refinements -/

namespace BandFrame

variable {k : Type} [Field k] {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) {m m' : Fin r → ℕ} {a a' : ℕ}

/-- **The refinement of a state on the way**: from the straddled state to the cable of the band
sum with the segments passed grown. -/
def IsWayCut (_ : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
    (qf : ℕ → ℤ) (m' : Fin r → ℕ) (a : ℕ) (x : ℕ) (e : Bool)
    (h : M.IsBandSite m i a' (min posZ posW))
    {hβ : IsPlanarWord (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
      (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
      (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))}
    (hst : IsPassState (M.path i).length x e) {S : List TowerStage}
    {hS : towerAfter u.length S = v.length}
    (θ : h.straddledArrow k hst
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      towerArrow k u.length S hS) : Prop :=
  ∃ (mid : List (TangleLayer r))
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase m) (cableBase m')
      (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e)) a qf
      (wayChains M m' i J side flip x) (M.reachedMultiplicity m i x)
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2))
      (wayRows M m m' i J side x e) (wayRows M m m' i J side x e)),
    IsRefinement u.length (stateStage T.layers (cableBase m) hs.lowerBundles
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
      (hs.items ((0, 0, (M.passRows m i a' (min posZ posW) x e).middle
        (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))) : TowerStage)) θ

include F in
/-- **The refinements exist.** -/
theorem exists_isWayCut (hi : M.point i = (j₀, posW))
    (hcol : ∀ y : TangleStrand r,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {x : ℕ} {e : Bool} (hx : 1 ≤ x) (hst : IsPassState (M.path i).length x e) (ha : a ≤ m' i)
    {qf : ℕ → ℤ}
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k →
      k < (laneBlock (pushOffStrands i J side flip) L).length →
      qf (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + k) = 0)
    (hB : qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
    (ha' : a' = (bif side then cableBase m' J else 0) + a)
    (h : M.IsBandSite m i a' (min posZ posW))
    (hβ : IsPlanarWord (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
      (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
      (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J)))
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    (hSeq : S = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e)) a qf) :
    ∃ θ : h.straddledArrow k hst
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
        (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
      towerArrow k u.length S hS, IsIso θ ∧ F.IsWayCut M qf m' a x e h hst θ := by
  subst hSeq
  obtain ⟨mid, hmid, -, hlayers⟩ := F.layers
  rw [← hmid] at hinside
  have hs := F.isPushedState_way M hi hcol hx hst ha hlayers hinside
  obtain ⟨hγ, hd⟩ := F.isStageBlock_way M hi hcol hx hst ha hlayers hinside ha' hB
  have et := F.middleTower_way M hi hcol hx hst ha hlayers hinside ha'
  obtain ⟨θ, hθ⟩ := hs.exists_isRefinement (k := k) hγ hd
    (et.symm ▸ h.towerAfter_straddledTower hst hβ _ _ _) hS
  obtain ⟨θ', h₁, h₂⟩ := hθ.exists_of_eq (hS' := h.towerAfter_straddledTower hst hβ _ _ _)
    (hT' := hS) et rfl
  exact ⟨θ', h₁, mid, hs, h₂⟩

end BandFrame

end FoamCat

end
