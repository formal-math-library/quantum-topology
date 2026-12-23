/-
The further layers of a band sum as one stage on two bundles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteLevels
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledStates

/-!
# The block of a band

The two layers of a band are a cap and a cup at one place.  When a state carries the same
multiplicities on them, its stages there read as the band with as many caps as the turning
segments carry, moved past the bundles to its left, so one stage on the two bundles at the band
is replaced by them with no shift.

## Main results

* `FoamCat.innerPairs_capCup`: the stages of a cap and a cup at one place.
* `FoamCat.BandFrame.exists_bandLayers`: the layers of a band.
* `FoamCat.BandFrame.isStageBlock_turns`: **the block**, cap and cup of any two multiplicities.
* `FoamCat.BandFrame.isStageBlock_band`: the block of one band.
* `FoamCat.BandFrame.isStageBlock_band_offSite`, `FoamCat.BandFrame.isStageBlock_band_straddled`:
  at the states of annuli off the band and of a turn kept at the mark.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}

/-- A curve of one segment has its ends at the ends of the segment. -/
theorem Joins.exists_single {c : Option (Fin r)} {b : Bool} {s A B : ℕ × ℕ}
    (h : Joins ls c b [s] A B) :
    ∃ σ, segmentAt ls s = some σ ∧ σ.strand.1 = c ∧ (σ.tail = A ∨ σ.head = A) ∧
      (σ.tail = B ∨ σ.head = B) := by
  obtain ⟨P, Q, hrun, hA, hB⟩ : ∃ P Q, IsSegmentRun ls c [s] P Q ∧
      (A = P ∨ A = Q) ∧ (B = P ∨ B = Q) := by
    cases b
    · exact ⟨B, A, by simpa [Joins] using h, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨A, B, by simpa [Joins] using h, Or.inl rfl, Or.inr rfl⟩
  cases hrun with
  | single h₁ h₂ => exact ⟨_, h₁, h₂, hA.imp Eq.symm Eq.symm, hB.imp Eq.symm Eq.symm⟩
  | cons _ _ h₃ => exact absurd rfl h₃.ne_nil

/-- The rows point by point and their flat list. -/
theorem getElem?_flatten_flatPlace {D : TangleStrand r → List (TangleStrand r)} :
    ∀ {w : List (TangleStrand r)} {Ms : List (List ℕ)} {t : ℕ} {x : TangleStrand r},
      List.Forall₂ (fun y L => L.length = (D y).length) w Ms → w[t]? = some x →
      ∃ L, Ms[t]? = some L ∧ L.length = (D x).length ∧ ∀ a < (D x).length,
        Ms.flatten[flatPlace D w t a]? = L[a]? ∧
          (Ms.flatten.take (flatPlace D w t a)).sum =
            ((Ms.map List.sum).take t).sum + (L.take a).sum
  | [], _, _, _, _, h => by simp at h
  | y :: w, L₀ :: Ms, 0, x, .cons hL _, h => by
    obtain rfl : y = x := by simpa using h
    refine ⟨L₀, rfl, hL, fun a ha => ?_⟩
    have hta : (L₀ ++ Ms.flatten).take a = L₀.take a := by
      rw [List.take_append, Nat.sub_eq_zero_of_le (by omega), List.take_zero, List.append_nil]
    simp [flatPlace, List.getElem?_append_left (hL ▸ ha), hta]
  | y :: w, L₀ :: Ms, t + 1, x, .cons hL hs, h => by
    obtain ⟨L, h₁, h₂, h₃⟩ := getElem?_flatten_flatPlace hs (t := t) (by simpa using h)
    refine ⟨L, by simpa using h₁, h₂, fun a ha => ?_⟩
    obtain ⟨e₁, e₂⟩ := h₃ a ha
    rw [flatPlace_succ, List.flatten_cons, ← hL]
    refine ⟨by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, e₁], ?_⟩
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.sum_append, e₂]
    simp [Nat.add_assoc]

section CapCup

variable {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {a : ℕ} {q : ℕ → ℤ} {B : ℕ}
  {pre post : List (TangleStrand r)} {x y : TangleStrand r}

/-- **The stages of a cap and a cup at one place**, with the same multiplicities on both layers
away from the turns: nested caps and nested cups at that place, shifted by the level between. -/
theorem innerPairs_capCup (h₁ : ls[B]? = some (pre, .cap x, post))
    (h₂ : ls[B + 1]? = some (pre, .cup y, post))
    (hμ : ∀ t, t ≠ pre.length → μ (B + 1, t) = μ (B, t)) :
    let S := innerPairs u ls base μ a q B 2
    stagesWord S = (nestedCaps (μ (B, pre.length)) ++ nestedCups (μ (B + 1, pre.length))).map
        (PlanarPiece.move ((List.range pre.length).map fun t => μ (B, t)).sum) ∧
      stagesHShift S = 0 ∧ stagesQShift S = q (B + 1) ∧
      aboveMultiplicities u ls base μ B = (List.range pre.length ++ [pre.length, pre.length] ++
        List.range' (pre.length + 1) post.length).map (fun t => μ (B, t)) ∧
      belowMultiplicities u ls base μ (B + 2) =
        (List.range pre.length ++ [pre.length, pre.length] ++
          List.range' (pre.length + 1) post.length).map (fun t => μ (B + 1, t)) := by
  intro S
  have hlen : ∀ (l : TangleLayer r) (j t : ℕ), t < (layerSegments l j).length →
      (((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand).length =
        μ (j, t) := fun l j t ht => by
    rw [List.getElem?_eq_getElem ht, Option.elim_some, length_parallelStrands]
  have eJ : junctionStage u ls base μ a q (B + 1) = (0, q (B + 1), []) := by
    have e : belowMultiplicities u ls base μ (B + 1) =
        aboveMultiplicities u ls base μ (B + 1) := by
      simp only [belowMultiplicities, aboveMultiplicities, h₁, h₂, Option.elim_some, topSlots,
        bottomSlots, Piece.cap, Piece.cup]
      refine List.map_congr_left fun t ht => (hμ t ?_).symm
      simp at ht
      omega
    rw [junctionStage, e, junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]
    simp [junctionBalance]
  have hc : ∀ (l : TangleLayer r) (j : ℕ), pre.length < (layerSegments l j).length →
      leftCount (fun t => ((layerSegments l j)[t]?).elim [] fun σ =>
          parallelStrands (μ (j, t)) σ.strand) pre.length =
        ((List.range pre.length).map fun t => μ (j, t)).sum := fun l j hl =>
    congrArg List.sum <| List.map_congr_left fun t ht =>
      hlen l j t (Nat.lt_trans (List.mem_range.1 ht) hl)
  have l₁ : pre.length <
      (layerSegments ((pre, .inr (.inl x), post) : TangleLayer r) B).length := by
    simp [layerSegments]
  have l₂ : pre.length <
      (layerSegments ((pre, .inr (.inr (.inl y)), post) : TangleLayer r) (B + 1)).length := by
    simp [layerSegments]
  have eA : layerStage μ ((pre, .cap x, post) : TangleLayer r) B = ((0, 0,
      (nestedCaps (μ (B, pre.length))).map (PlanarPiece.move
        ((List.range pre.length).map fun t => μ (B, t)).sum)) : TowerStage) := by
    rw [layerStage,
      show ((pre, .cap x, post) : TangleLayer r) = (pre, .inr (.inl x), post) from rfl,
      map_ofLayer_cableLayer_cap, hlen _ _ _ l₁, hc _ _ l₁, TowerStage.balanced]
    rw [show (List.map PlanarPiece.crossings _).sum = wordCrossings _ from rfl,
      wordCrossings_move, wordCrossings_of_caps (forall_cap_nestedCaps _)]
    rfl
  have eC : layerStage μ ((pre, .cup y, post) : TangleLayer r) (B + 1) = ((0, 0,
      (nestedCups (μ (B + 1, pre.length))).map (PlanarPiece.move
        ((List.range pre.length).map fun t => μ (B, t)).sum)) : TowerStage) := by
    rw [layerStage,
      show ((pre, .cup y, post) : TangleLayer r) = (pre, .inr (.inr (.inl y)), post) from rfl,
      map_ofLayer_cableLayer_cup, hlen _ _ _ l₂, hc _ _ l₂, TowerStage.balanced]
    rw [show (List.map PlanarPiece.crossings _).sum = wordCrossings _ from rfl,
      wordCrossings_move, wordCrossings_of_cups (forall_cup_nestedCups _)]
    rw [List.map_congr_left fun t ht => hμ t (List.mem_range.1 ht).ne]
    rfl
  have eS : S = [layerStage μ ((pre, .cap x, post) : TangleLayer r) B,
      junctionStage u ls base μ a q (B + 1),
      layerStage μ ((pre, .cup y, post) : TangleLayer r) (B + 1)] := by
    simp [S, innerPairs, stagePairs, List.range'_succ, h₁, h₂]
  rw [eS, eA, eJ, eC]
  refine ⟨by simp [stagesWord, TowerStage.word],
    by simp [stagesHShift, TowerStage.hShift],
    by simp [stagesQShift, TowerStage.qShift],
    by simp [aboveMultiplicities, h₁, bottomSlots, Piece.cap], ?_⟩
  simp [belowMultiplicities, h₂, topSlots, Piece.cup]

end CapCup

namespace BandFrame

variable {v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)

include F

/-- **The layers of a band**: a cap and a cup of the slid component at the place `d`. -/
theorem exists_bandLayers :
    ∃ (pre post : List (TangleStrand r)) (x y : TangleStrand r), pre.length = d ∧
      x.1 = J ∧ y.1 = J ∧
      T'.layers[blockBottom (pushOffStrands i J side flip) T.layers j₀]? =
        some (pre, .cap x, post) ∧
      T'.layers[blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1]? =
        some (pre, .cup y, post) := by
  set B := blockBottom (pushOffStrands i J side flip) T.layers j₀
  have ends : ∀ {k L : ℕ} {b : Bool} {P Q : ℕ}, Joins T'.layers J b [(k, d)] (L, P) (L, Q) →
      (P = d ∧ Q = d + 1 ∨ Q = d ∧ P = d + 1) → (L = k ∨ L = k + 1) →
      ∃ (pre post : List (TangleStrand r)) (x : TangleStrand r), pre.length = d ∧ x.1 = J ∧
        T'.layers[k]? =
          some (if L = k then (pre, .cap x, post) else (pre, .cup x, post)) := by
    intro k L b P Q h hPQ hL
    obtain ⟨σ, hσ, hname, hP, hQ⟩ := h.exists_single
    obtain ⟨⟨pre, g, post⟩, hl, hs⟩ := segmentAt_eq_some.1 hσ
    obtain ⟨h₁, h₂⟩ : (σ.tail = (L, d) ∨ σ.head = (L, d)) ∧
        (σ.tail = (L, d + 1) ∨ σ.head = (L, d + 1)) := by
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hP, hQ⟩, ⟨hQ, hP⟩]
    have e₁ := ((isEnd_layerSegments hs).1 _).1 h₁
    have e₂ := ((isEnd_layerSegments hs).1 _).1 h₂
    rcases g with f | x | x | ⟨x, y, o⟩
    · exact f.elim
    all_goals simp only [bottomSlots, topSlots, getElem?_doubleSlots, getElem?_straightSlots,
      getElem?_crossBottom, getElem?_crossTop] at e₁ e₂
    · obtain ⟨hd, hk⟩ : pre.length = d ∧ L = k := by split_ifs at e₁ e₂ <;> omega
      refine ⟨pre, post, x, hd, ?_, by rw [hl, if_pos hk]; rfl⟩
      simp [layerSegments, hd] at hs
      rw [← hname, ← hs, strand_ofUpward]
    · obtain ⟨hd, hk⟩ : pre.length = d ∧ L ≠ k := by split_ifs at e₁ e₂ <;> omega
      refine ⟨pre, post, x, hd, ?_, by rw [hl, if_neg hk]; rfl⟩
      simp [layerSegments, hd] at hs
      rw [← hname, ← hs, strand_ofUpward]
    · split_ifs at e₁ e₂ <;> omega
  obtain ⟨pre, post, x, hd, hx, h₁⟩ := ends (L := B) F.cap F.places (Or.inl rfl)
  obtain ⟨pre', post', y, hd', hy, h₂⟩ :=
    ends (k := B + 1) (L := B + 2) F.cup F.places.symm (Or.inr rfl)
  rw [if_pos rfl] at h₁
  rw [if_neg (by omega)] at h₂
  have e := (levelWord_eq T'.isPath).1 _ _ h₂
  simp only [levelWord] at e
  rw [h₁] at e
  simp only [Option.elim_some, Layer.cod, Layer.dom, Piece.cap, Piece.cup, Piece.cod, Piece.dom,
    List.append_nil] at e
  obtain ⟨rfl, rfl⟩ := List.append_inj e (hd.trans hd'.symm)
  exact ⟨pre, post, x, y, hd, hx, hy, h₁, h₂⟩

/-- **The block of two turns at a band.**  At a state with the same multiplicities on the columns
of the band, `K` on the cap and `K'` on the cup, one stage of nested caps and cups at the band is
replaced by the stages of the layers with no shift. -/
theorem isStageBlock_turns {mid : List (TangleLayer r)} {base base' : Option (Fin r) → ℕ}
    {μ' : ℕ × ℕ → ℕ} {a : ℕ} {qf : ℕ → ℤ} {f : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ}
    {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (h : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a qf f ν q q'
      Ml Mu)
    (hμ : ∀ t, t ≠ d → μ' (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, t) =
      μ' (blockBottom (pushOffStrands i J side flip) T.layers j₀, t))
    (M : TangleMarking T) (hi : M.point i = (j₀, posW)) {N : ℕ}
    (hN : (Ml.map List.sum)[posW]? = some N) :
    let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
    let K := μ' (B, d)
    let K' := μ' (B + 1, d)
    let γ : TowerStage := (0, qf (B + 1), (nestedCaps K ++ nestedCups K').map
      (PlanarPiece.move (((Ml.map List.sum).take (min posZ posW)).sum +
        M.bandStart i (min posZ posW) N K K)))
    IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
        [γ] h.middle ∧
      blockShift [γ] h.middle = 0 ∧ (Ml.map List.sum)[posZ]? = some K ∧ K ≤ N ∧
      (K' = K → Mu = Ml) := by
  intro B K K' γ
  obtain ⟨pre, post, x, y, hd, -, -, h₁, h₂⟩ := F.exists_bandLayers
  have hmid : mid.length = 2 := by
    obtain ⟨mid', hl', -, e⟩ := F.layers
    rw [h.layers] at e
    rw [List.append_cancel_left (List.append_cancel_right e), hl']
  subst hd
  obtain ⟨hw, hh, hq, habove, hbelow⟩ := innerPairs_capCup (u := u) (base := base') (μ := μ')
    (a := a) (q := qf) h₁ h₂ hμ
  obtain ⟨hMl, eMl⟩ := h.above_lower
  obtain ⟨hMu, eMu⟩ := h.below_upper
  rw [hmid, hbelow] at eMu
  rw [habove] at eMl
  -- the bundles of the two points at the band
  obtain ⟨Lz, gz, lz, fz⟩ := getElem?_flatten_flatPlace hMl F.z_at
  obtain ⟨Lw, gw, lw, fw⟩ := getElem?_flatten_flatPlace hMl F.w_at
  have hzi : z.1 ≠ some i := F.z_eq ▸ F.slid_ne
  have nz : (pushOffStrands i J side flip z).length = 1 := by simp [pushOffStrands, hzi]
  have nw : (pushOffStrands i J side flip w).length = 2 := by
    simp only [pushOffStrands, F.w_eq, if_true]
    split_ifs <;> rfl
  rw [nz] at lz
  rw [nw] at lw
  obtain ⟨kz, rfl⟩ := List.length_eq_one_iff.1 lz
  obtain ⟨k₀, k₁, rfl⟩ := List.length_eq_two.1 lw
  obtain rfl : N = k₀ + k₁ := by simpa [gw, eq_comm] using hN
  obtain ⟨o, ho, eY⟩ : ∃ o < 2,
      placeY = flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW o := by
    refine ⟨_, ?_, F.placeY_eq.symm.trans (lanePlace_eq F.w_at _)⟩
    rw [nw]
    exact laneIndex_lt _ (by cases side <;> simp)
  have eZ : placeZ =
      flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posZ 0 := by
    rw [← F.placeZ_eq, lanePlace_eq F.z_at, nz]
    simp [laneIndex]
  have hnext : ∀ {t n : ℕ} {x : TangleStrand r}, (levelWord u T.layers j₀)[t]? = some x →
      (pushOffStrands i J side flip x).length = n →
      flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) (t + 1) 0 =
        flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) t 0 + n :=
    fun hx hn => by simp [flatPlace, List.take_add_one, hx, hn]
  have sz := hnext F.z_at nz
  have sw := hnext F.w_at nw
  have eo : ∀ o, flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW o =
      flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW 0 + o :=
    fun o => by simp [flatPlace]
  -- the turning segments
  have hK : ∀ n, n = pre.length ∨ n = pre.length + 1 → Ml.flatten[n]? = some K := by
    intro n hn
    rw [← eMl, List.getElem?_map,
      (getElem?_doubleSlots pre.length post.length n pre.length).2 ⟨by omega, by
        split_ifs <;> omega⟩]
    rfl
  obtain rfl : kz = K := by
    have := (fz 0 (by omega)).1
    rw [← eZ, hK _ (by rcases F.places with ⟨e, -⟩ | ⟨-, e⟩ <;> omega)] at this
    simpa [eq_comm] using this
  have hKo : [k₀, k₁][o]? = some K := by
    have := (fw o (by omega)).1
    rw [← eY, hK _ (by rcases F.places with ⟨-, e⟩ | ⟨e, -⟩ <;> omega)] at this
    exact this.symm
  -- the place of the band
  set S := Ml.map List.sum
  set P₀ := min posZ posW
  have hSz : S[posZ]? = some K := by simp [S, gz]
  have hstart : (S.take P₀).sum + M.bandStart i P₀ (k₀ + k₁) K K =
      (Ml.flatten.take pre.length).sum := by
    have hp := F.places
    rcases F.positions with ⟨e, -⟩ | ⟨e, -⟩ <;> subst e <;>
      rw [eo o] at eY
    · have hP : P₀ = posZ := by simp [P₀]
      have hd₀ : pre.length =
          flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posZ 0 := by
        omega
      rw [hP, hd₀, (fz 0 (by omega)).2, TangleMarking.bandStart, hi, if_neg (by simp)]
      simp [S]
    · have hP : P₀ = posW := by simp [P₀]
      have hd₀ : pre.length =
          flatPlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW 1 := by
        rw [eo 1]
        omega
      obtain rfl : o = 1 := by omega
      obtain rfl : k₁ = K := by simpa using hKo
      rw [hP, hd₀, (fw 1 (by omega)).2, TangleMarking.bandStart, hi, if_pos rfl]
      simp [S]
  have hKN : K ≤ k₀ + k₁ := by
    rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl <;> simp at hKo <;> omega
  set c := ((List.range pre.length).map fun t => μ' (B, t)).sum
  have ec : c = (Ml.flatten.take pre.length).sum := by
    rw [← eMl, ← List.map_take, List.append_assoc, List.take_left' (List.length_range)]
  have eγ : γ.word = (nestedCaps K ++ nestedCups K').map (PlanarPiece.move c) := by
    simp only [γ, TowerStage.word]
    rw [hstart, ec]
  -- the strands at the two sides
  set R := ((List.range' (pre.length + 1) post.length).map fun t => μ' (B, t)).sum
  have hl : S.sum = c + 2 * K + R := by
    rw [← List.sum_flatten, ← eMl]
    simp [c, R, K, B]
    omega
  have hu : (Mu.map List.sum).sum = c + 2 * K' + R := by
    rw [← List.sum_flatten, ← eMu]
    simp [c, R, K', B]
    rw [List.map_congr_left fun t ht => hμ t (List.mem_range.1 ht).ne,
      List.map_congr_left (l := List.range' _ _) fun t ht => hμ t (by
        simp at ht; omega)]
    omega
  have hafter : wordAfter S.sum γ.word = (Mu.map List.sum).sum := by
    rw [eγ, hl, hu, List.map_append, wordAfter_append,
      wordAfter_map_move_nestedCaps (by omega), wordAfter_map_move_nestedCups (by omega)]
    omega
  have eT : sideTops (h.lowerBundles j₀) = S := by
    rw [(h.lowerBundles_spec le_rfl).2.2.2.1, if_pos rfl]
  have eB : sideBottoms (h.upperBundles j₀) = Mu.map List.sum := by
    rw [(h.upperBundles_spec le_rfl h.lt.le).2.2.1, if_pos rfl]
  have em : h.middle = innerPairs u T'.layers base' μ' a qf B 2 := by
    simp only [IsPushedState.middle, hmid, B]
  have ew : stagesWord [γ] = stagesWord h.middle := by
    rw [em, hw]
    simpa [stagesWord] using eγ
  have eh : stagesHShift [γ] = stagesHShift h.middle ∧
      stagesQShift [γ] = stagesQShift h.middle := by
    rw [em, hh, hq]
    simp [γ, stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift, B]
  refine ⟨⟨?_, ?_, IsotopyMove.of_eq ew, by rw [ew, eh.1]; simp, by rw [eh.1, eh.2]⟩, ?_,
    hSz, hKN, fun hKK => split_rows_unique hMu hMl ?_⟩
  · rw [eT, eB]
    exact hafter
  · rw [eT, eB, ← wordAfter_stagesWord, ← ew, wordAfter_stagesWord]
    exact hafter
  · simp [blockShift, ew, eh.1]
  · rw [← eMu, ← eMl]
    refine List.map_congr_left fun t _ => ?_
    by_cases ht : t = pre.length
    exacts [ht ▸ hKK, hμ t ht]

/-- **The block of a band.**  At a state with the same multiplicities on the two layers of the
band, the stage of the band with as many caps as the turning segments carry on the two bundles
is replaced by the stages of the layers, with no shift, and the rows on both sides of them are
the same. -/
theorem isStageBlock_band {mid : List (TangleLayer r)} {base base' : Option (Fin r) → ℕ}
    {μ' : ℕ × ℕ → ℕ} {a : ℕ} {qf : ℕ → ℤ} {f : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ}
    {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (h : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a qf f ν q q'
      Ml Mu)
    (hμ : ∀ t, μ' (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, t) =
      μ' (blockBottom (pushOffStrands i J side flip) T.layers j₀, t))
    (M : TangleMarking T) (hi : M.point i = (j₀, posW)) {N : ℕ}
    (hN : (Ml.map List.sum)[posW]? = some N) :
    let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
    let K := μ' (B, d)
    let γ : TowerStage := (0, qf (B + 1), (M.levelBand i (min posZ posW) N K K).map
      (PlanarPiece.move ((Ml.map List.sum).take (min posZ posW)).sum))
    IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
        [γ] h.middle ∧
      blockShift [γ] h.middle = 0 ∧ Mu = Ml ∧ (Ml.map List.sum)[posZ]? = some K := by
  intro B K γ
  obtain ⟨hB, hb, hz, hKN, hM⟩ := F.isStageBlock_turns h (fun t _ => hμ t) M hi hN
  have e : γ = ((0, qf (B + 1), (nestedCaps K ++ nestedCups (μ' (B + 1, d))).map
      (PlanarPiece.move (((Ml.map List.sum).take (min posZ posW)).sum +
        M.bandStart i (min posZ posW) N K K))) : TowerStage) := by
    simp [γ, hμ, B, K, TangleMarking.levelBand, bandWord, hKN, List.map_map, Function.comp_def]
  rw [e]
  exact ⟨hB, hb, hM (hμ d), hz⟩

/-- **The block of a band off two components**: with pairs only on other components the two
bundles at the band have the parallels of the cable, the push-off those of the slid component. -/
theorem isStageBlock_band_offSite {mid : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
    {m' : Fin r → ℕ} {Jc : List (ℕ × ℕ)} {a : ℕ} {qf : ℕ → ℤ} {f : ℕ × ℕ → ℕ → ℕ}
    {ν : ℕ × ℕ → ℕ} {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (h : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base (cableBase m')
      (grownMultiplicity T'.layers m' Jc) a qf f ν q q' Ml Mu)
    (hoff : ∀ s ∈ Jc, ∀ σ, segmentAt T'.layers s = some σ →
      σ.strand.1 ≠ some i ∧ σ.strand.1 ≠ J)
    (hcol : ∀ t, (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, t) ∈ Jc ↔
      (blockBottom (pushOffStrands i J side flip) T.layers j₀, t) ∈ Jc)
    (M : TangleMarking T) (hi : M.point i = (j₀, posW)) :
    let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
    let K := cableBase m' J
    let γ : TowerStage := (0, qf (B + 1),
      (M.levelBand i (min posZ posW) (m' i + K) K K).map
        (PlanarPiece.move ((Ml.map List.sum).take (min posZ posW)).sum))
    IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
        [γ] h.middle ∧
      blockShift [γ] h.middle = 0 ∧ Mu = Ml ∧ (Ml.map List.sum)[posZ]? = some K ∧
      (Ml.map List.sum)[posW]? = some (m' i + K) := by
  intro B K γ
  obtain ⟨pre, post, x, y, hd, hx, hy, h₁, h₂⟩ := F.exists_bandLayers
  set D := pushOffStrands i J side flip
  set μ' := grownMultiplicity T'.layers m' Jc
  have hμ : ∀ t, μ' (B + 1, t) = μ' (B, t) := by
    intro t
    have hs : ∀ (l : TangleLayer r) (j : ℕ), ((layerSegments l j)[t]?).map (fun σ => σ.strand.1) =
        (((layerSegments l j).map Segment.strand).map Prod.fst)[t]? := fun l j => by
      simp [List.getElem?_map, Function.comp_def]
    have e : ((segmentAt T'.layers (B, t)).map fun σ => σ.strand.1) =
        (segmentAt T'.layers (B + 1, t)).map fun σ => σ.strand.1 := by
      simp only [segmentAt, show T'.layers[B]? = _ from h₁,
        show T'.layers[B + 1]? = _ from h₂, Option.bind_some, hs]
      rw [map_strand_layerSegments, map_strand_layerSegments]
      simp [Piece.cap, Piece.cup, hx, hy]
    have hb : ∀ s, segmentBase T'.layers m' s =
        ((segmentAt T'.layers s).map fun σ => σ.strand.1).elim 0 (cableBase m') := fun s => by
      rw [segmentBase]
      cases segmentAt T'.layers s <;> rfl
    have hc : (B + 1, t) ∈ Jc ↔ (B, t) ∈ Jc := hcol t
    simp only [μ', grownMultiplicity, hb, e, hc]
  -- at the two points no lane carries a pair
  obtain ⟨hMl, eMl⟩ := h.above_lower
  have hlanes : ∀ {p : ℕ} {y : TangleStrand r}, (levelWord u T.layers j₀)[p]? = some y →
      (∀ x ∈ D y, x.1 = some i ∨ x.1 = J) →
      (Ml.map List.sum)[p]? = some (cabledWidth (cableBase m') (D y)) := by
    intro p y hp hnames
    obtain ⟨L, gL, lL, fL⟩ := getElem?_flatten_flatPlace hMl hp
    have : L = (D y).map fun x => cableBase m' x.1 := by
      refine List.ext_getElem (by simpa using lL) fun o ho _ => ?_
      have hoD : o < (D y).length := lL ▸ ho
      have hn : (levelWord u T'.layers B)[flatPlace D (levelWord u T.layers j₀) p o]? =
          some (D y)[o] := by
        rw [show levelWord u T'.layers B = _ from h.levelWord_boundary.1 le_rfl,
          getElem?_flatMap_flatPlace hp hoD, List.getElem?_eq_getElem hoD]
      rw [(levelWord_eq T'.isPath).1 B _ h₁] at hn
      obtain ⟨t, σ, ht, hσ, hc, -⟩ := (exists_segment_of_slots h₁).1 _ rfl _ hn
      have := (fL o hoD).1
      rw [← eMl, aboveMultiplicities, show T'.layers[blockBottom D T.layers j₀]? = _ from h₁,
        Option.elim_some, List.getElem?_map, ht, Option.map_some,
        List.getElem?_eq_getElem ho, Option.some.injEq,
        show μ' _ = _ from grownMultiplicity_eq hσ, hc, if_neg] at this
      · simpa using this.symm
      · intro hJ
        obtain ⟨ne₁, ne₂⟩ := hoff _ hJ σ hσ
        rcases hnames _ (List.getElem_mem hoD) with e | e
        exacts [ne₁ (hc.trans e), ne₂ (hc.trans e)]
    rw [List.getElem?_map, gL, this]
    rfl
  have hW : (Ml.map List.sum)[posW]? = some (m' i + K) := by
    rw [hlanes F.w_at fun x hx => ?_]
    · simp only [D, pushOffStrands, F.w_eq, if_true]
      split_ifs <;> simp [cabledWidth, F.w_eq, cableBase, K, Nat.add_comm]
    · simp only [D, pushOffStrands, F.w_eq, if_true] at hx
      split_ifs at hx <;> simp at hx <;> rcases hx with rfl | rfl <;> simp [F.w_eq]
  have hZ : (Ml.map List.sum)[posZ]? = some K := by
    rw [hlanes F.z_at fun x hx => ?_]
    · simp [D, pushOffStrands, F.z_eq, F.slid_ne, cabledWidth, K]
    · simp [D, pushOffStrands, F.z_eq, F.slid_ne] at hx
      simp [hx, F.z_eq]
  obtain ⟨hB, hb, hMu, hZ'⟩ := F.isStageBlock_band h hμ M hi hW
  have eK : μ' (blockBottom D T.layers j₀, d) = K :=
    Option.some_injective _ (hZ'.symm.trans hZ)
  rw [eK] at hB hb
  exact ⟨hB, hb, hMu, hZ, hW⟩

/-- **The block of a band at a state with the cup at the mark**: the band with all parallels of
the slid component on the two bundles of such a state. -/
theorem isStageBlock_band_straddled
    {mid : List (TangleLayer r)} {base base' : Option (Fin r) → ℕ} {μ' : ℕ × ℕ → ℕ} {a : ℕ}
    {qf : ℕ → ℤ} {f : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ} {q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
    (h : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a qf f ν q q'
      Ml Mu)
    (hμ : ∀ t, μ' (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1, t) =
      μ' (blockBottom (pushOffStrands i J side flip) T.layers j₀, t))
    {M : TangleMarking T} (hi : M.point i = (j₀, posW)) {m : Fin r → ℕ} {a' x : ℕ} {e : Bool}
    (hM : M.IsBandSite m i a' (min posZ posW)) (hst : IsPassState (M.path i).length x e)
    (hMl : Ml.map List.sum = M.straddleMid m i x e) :
    let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
    let K := cableBase m J
    let γ : TowerStage := (0, qf (B + 1), (M.passRows m i a' (min posZ posW) x e).middle
      (M.levelBand i (min posZ posW) (m i) K K))
    IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
        [γ] h.middle ∧
      blockShift [γ] h.middle = 0 ∧ Mu = Ml := by
  intro B K γ
  set P₀ := min posZ posW
  obtain ⟨el, -⟩ := hM.midBelow_eq_midAbove (x := x) (e := e)
  have hsite : ∀ {P : ℕ} {y : TangleStrand r}, (P = P₀ ∨ P = P₀ + 1) →
      (levelWord u T.layers j₀)[P]? = some y →
      (M.straddleMid m i x e)[P]? = some (cableBase m y.1) := by
    intro P y hP hy
    obtain ⟨y', hy', b, c⟩ := hM.siteBelow_eq hP
    rw [hi] at hy'
    obtain rfl := Option.some_injective _ (hy.symm.trans hy')
    cases hu : M.runsUp (M.point i)
    · rw [TangleMarking.straddleMid, hu, cond_false, hM.getElem?_midAbove hst hP, c, if_neg]
      · simp
      · rintro ⟨rfl, hy₂⟩
        rw [hi] at hy
        simp [TangleMarking.runsUp, hi, hy, hy₂] at hu
    · rw [TangleMarking.straddleMid, hu, cond_true, hM.getElem?_midBelow hst hP, b, if_neg]
      · simp
      · rintro ⟨rfl, hy₂⟩
        rw [hi] at hy
        simp [TangleMarking.runsUp, hi, hy, hy₂] at hu
  have hpos : (posZ = P₀ ∨ posZ = P₀ + 1) ∧ (posW = P₀ ∨ posW = P₀ + 1) := by
    have := F.positions
    omega
  have hW : (Ml.map List.sum)[posW]? = some (m i) := by
    rw [hMl, hsite hpos.2 F.w_at, F.w_eq]
    rfl
  obtain ⟨hB, hd, hMu, hZ⟩ := F.isStageBlock_band h hμ M hi hW
  have eK : μ' (B, d) = K := by
    rw [hMl, hsite hpos.1 F.z_at, F.z_eq] at hZ
    exact (Option.some_injective _ hZ).symm
  have eo : ((Ml.map List.sum).take P₀).sum =
      (sideTops (M.passRows m i a' P₀ x e).lowLeft).sum := by
    rw [show (sideTops (M.passRows m i a' P₀ x e).lowLeft).sum =
      ((M.midBelow m i x e).take P₀).sum by
        rw [← hM.tops_passLower hst]
        simp [TangleMarking.passRows, List.map_take], hMl]
    cases hu : M.runsUp (M.point i) <;> simp [TangleMarking.straddleMid, hu, el]
  rw [eK, eo] at hB hd
  exact ⟨hB, hd, hMu⟩

end BandFrame

end FoamCat

end
