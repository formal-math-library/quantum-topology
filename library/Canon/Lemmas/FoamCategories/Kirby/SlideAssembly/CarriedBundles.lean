/-
The bundles of states of a doubled diagram in which one component carries an annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledBundles

/-!
# Bundles of an annulus of a slid component

A slid component consists of the single parallels of one component and of one of the two parallels
of another, running with it.  While an annulus travels along it the other parallels keep their
colours, so the bundle of a point is known from its total, and its junction is the turnback of the
parallel that carries.  So the junctions of such a state are those of any single turnbacks that
fit the totals.

## Main definitions

* `FoamCat.IsSlidDoubling`: the doublings.
* `FoamCat.carriedRow`: the bundle of a point with a given total.

## Main results

* `FoamCat.IsPushedState.lowerBundles_carried`, `FoamCat.IsPushedState.upperBundles_carried`:
  **the junctions**.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- Strands doubled with a parallel of `i` that belongs to `c` and runs with `i`; the parallel of
`i` itself runs against `i` if `back`. -/
structure IsSlidDoubling (D : TangleStrand r → List (TangleStrand r)) (i c : Fin r)
    (side back : Bool) : Prop where
  /-- The components are different. -/
  ne : c ≠ i
  /-- Other strands stay single. -/
  single : ∀ y : TangleStrand r, y.1 ≠ some i → D y = [y]
  /-- The parallels of `i`. -/
  pair : ∀ y : TangleStrand r, y.1 = some i → D y = if side = y.2 then
    [(some c, y.2), (some i, y.2 != back)] else [(some i, y.2 != back), (some c, y.2)]

/-- The bundle of a point with `S` strands: the parallel of `i` keeps its colour. -/
def carriedRow (m' : Fin r → ℕ) (i : Fin r) (side : Bool) (y : TangleStrand r) (S : ℕ) :
    List ℕ :=
  if y.1 = some i then if side = y.2 then [S - m' i, m' i] else [m' i, S - m' i] else [S]

/-- The place of a turnback of the annulus in the bundle of a point. -/
def carriedPlace (m' : Fin r → ℕ) (i : Fin r) (side : Bool) (a : ℕ) (y : TangleStrand r) : ℕ :=
  (if y.1 = some i then bif side then 0 else m' i else 0) + a

/-- The totals that a point can have. -/
def IsCarriedSum (m : Fin r → ℕ) (i c : Fin r) (y : TangleStrand r) (S : ℕ) : Prop :=
  S = cableBase m y.1 ∨ (y.1 = some c ∨ y.1 = some i) ∧ S = cableBase m y.1 + 2

variable {D : TangleStrand r → List (TangleStrand r)} {i c : Fin r} {side back : Bool}
  {m m' : Fin r → ℕ} (hD : IsSlidDoubling D i c side back)
  (hcol : ∀ y : TangleStrand r, cableBase m y.1 = cabledWidth (cableBase m') (D y))

include hD hcol

/-- **A row in which only the parallels of `c` grow, by two at most,** is a bundle. -/
theorem laneRow_eq_carriedRow {g : ℕ → ℕ} {y : TangleStrand r}
    (hg : ∀ k z, k < (D y).length → (D y)[laneIndex (D y).length y.2 k]? = some z →
      g k = cableBase m' z.1 ∨ z.1 = some c ∧ g k = cableBase m' z.1 + 2) :
    laneRow D g y = carriedRow m' i side y (laneRow D g y).sum ∧
      IsCarriedSum m i c y (laneRow D g y).sum := by
  have g' : ∀ k (hk : k < (D y).length),
      g k = cableBase m' ((D y)[laneIndex (D y).length y.2 k]'(laneIndex_lt _ hk)).1 ∨
        ((D y)[laneIndex (D y).length y.2 k]'(laneIndex_lt _ hk)).1 = some c ∧
          g k = cableBase m' ((D y)[laneIndex (D y).length y.2 k]'(laneIndex_lt _ hk)).1 + 2 :=
    fun k hk => hg k _ hk (List.getElem?_eq_getElem _)
  clear hg
  have hm := hcol y
  have hne : (some c : Option (Fin r)) ≠ some i := fun e => hD.ne (Option.some.inj e)
  obtain ⟨n, b⟩ := y
  by_cases h : n = some i
  · subst h
    cases b <;> cases side <;>
      (have g0 := g' 0 (by simp [hD.pair])
       have g1 := g' 1 (by simp [hD.pair])
       simp [hD.pair, cabledWidth, laneRow, carriedRow, IsCarriedSum, laneIndex, List.range_succ,
         cableBase, Ne.symm hD.ne] at g0 g1 hm ⊢
       omega)
  · cases b <;>
      (have g0 := g' 0 (by simp [hD.single, h])
       simp [hD.single, cabledWidth, laneRow, carriedRow, IsCarriedSum, laneIndex, h] at g0 hm ⊢
       rcases g0 with g0 | ⟨e, g0⟩
       · omega
       · simp [e] at g0 hm ⊢
         omega)

/-- **A single turnback on a bundle** is the turnback of the parallel of `c`. -/
theorem pointPiece_carriedRow {a : ℕ} {y : TangleStrand r} {S₁ S₂ : ℕ} {W : List PlanarPiece}
    (ha : a ≤ m' c) (h₁ : IsCarriedSum m i c y S₁) (h₂ : IsCarriedSum m i c y S₂)
    (hW : W = [] ∨ (y.1 = some c ∨ y.1 = some i) ∧
      (W = [.cap (carriedPlace m' i side a y)] ∨ W = [.cup (carriedPlace m' i side a y)]))
    (hfit : IsPointWord y.2 S₁ S₂ W) :
    pointPiece y.2 S₁ S₂ W =
      (S₁, rowWord a (D y) (carriedRow m' i side y S₁) (carriedRow m' i side y S₂)) := by
  have hm := hcol y
  obtain ⟨n, b⟩ := y
  have hne : (some c : Option (Fin r)) ≠ some i := fun e => hD.ne (Option.some.inj e)
  by_cases h : n = some i
  · subst h
    cases b <;> cases side <;>
      simp [hD.pair, cabledWidth, carriedRow, carriedPlace, IsCarriedSum, cableBase, pointPiece,
        rowWord, junctionWord, turnbackPlace, IsPointWord, Ne.symm hD.ne] at hm h₁ h₂ hW hfit ⊢ <;>
      rcases hW with rfl | rfl | rfl <;>
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp [turnWord, turnPiece, wordAfter, Fits, PlanarPiece.after, PlanarPiece.place,
        PlanarPiece.ins] at hfit ⊢ <;>
      (try split_ifs) <;> first | omega | simp <;> omega
  · by_cases hc : n = some c
    · subst hc
      cases b <;>
        simp [hD.single, cabledWidth, carriedRow, carriedPlace, IsCarriedSum, cableBase, h,
          pointPiece, rowWord, junctionWord, turnbackPlace, IsPointWord] at hm h₁ h₂ hW hfit ⊢ <;>
        rcases hW with rfl | rfl | rfl <;>
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        simp [turnWord, turnPiece, wordAfter, Fits, PlanarPiece.after, PlanarPiece.place,
          PlanarPiece.ins] at hfit ⊢ <;>
        (try split_ifs) <;> first | omega | simp <;> omega
    · obtain rfl : W = [] := by simpa [h, hc] using hW
      obtain rfl : S₁ = cableBase m n := by simpa [IsCarriedSum, h, hc] using h₁
      obtain rfl : S₂ = cableBase m n := by simpa [IsCarriedSum, h, hc] using h₂
      cases b <;> simp [hD.single, h, carriedRow, pointPiece, rowWord, junctionWord, turnWord]

omit hcol in
/-- The parallel `k` of two strands of one component has one name. -/
theorem IsSlidDoubling.lane_name {y y' : TangleStrand r} (he : y.1 = y'.1) {k : ℕ}
    {z : TangleStrand r} (hk : k < (D y).length)
    (hz : (D y)[laneIndex (D y).length y.2 k]? = some z) :
    ∃ z', k < (D y').length ∧ (D y')[laneIndex (D y').length y'.2 k]? = some z' ∧ z'.1 = z.1 := by
  obtain ⟨n, b⟩ := y
  obtain ⟨n', b'⟩ := y'
  obtain rfl : n = n' := he
  by_cases h : n = some i
  · subst h
    have hk' : k = 0 ∨ k = 1 := by
      cases b <;> cases side <;> simp [hD.pair] at hk <;> omega
    rcases hk' with rfl | rfl <;> cases b <;> cases b' <;> cases side <;>
      simp [hD.pair, laneIndex] at hz ⊢ <;> simp [← hz]
  · have hk' : k = 0 := by simp [hD.single, h] at hk; omega
    subst hk'
    cases b <;> cases b' <;> simp [hD.single, laneIndex, h] at hz ⊢ <;> simp [← hz]

variable {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ a : ℕ}
  {Js : List (ℕ × ℕ)} {qf q q' : ℕ → ℤ} {f : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ}
  {Ml Mu : List (List ℕ)}
  (hs : IsPushedState D T T' mid j₀ (cableBase m) (cableBase m')
    (grownMultiplicity T'.layers m' Js) a qf f ν q q' Ml Mu)
  (hJ : ∀ t ∈ Js, ∀ τ, segmentAt T'.layers t = some τ → τ.strand.1 = some c)

include hs hJ

omit hD hcol hs in
/-- Only segments of `c` carry. -/
theorem grownMultiplicity_carried {t : ℕ × ℕ} {τ : Segment r}
    (hτ : segmentAt T'.layers t = some τ) {n : Option (Fin r)} (hn : τ.strand.1 = n) :
    grownMultiplicity T'.layers m' Js t = cableBase m' n ∨
      n = some c ∧ grownMultiplicity T'.layers m' Js t = cableBase m' n + 2 := by
  rw [grownMultiplicity_eq hτ, hn]
  split_ifs with h
  · exact .inr ⟨hn ▸ hJ t h τ hτ, rfl⟩
  · exact .inl rfl

namespace IsPushedState

/-- The chains of a segment at a strand of its component. -/
theorem laneRow_chains_carried {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r}
    (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) :
    laneRow D (f s) y = carriedRow m' i side y (laneRow D (f s) y).sum ∧
      IsCarriedSum m i c y (laneRow D (f s) y).sum := by
  refine laneRow_eq_carriedRow hD hcol fun k z hk hz => ?_
  obtain ⟨path, hP, hμ⟩ := hs.chains
  obtain ⟨z', hk', hz', ez⟩ := hD.lane_name hy hk hz
  have hj := hP.joins s σ hσ k z' hk' hz'
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hj.ne_nil
  obtain ⟨τ, hτ, hc⟩ := hj.exists_segmentAt ht
  rw [← hμ s σ hσ k hk' t ht]
  exact grownMultiplicity_carried hJ hτ (hc.trans ez)

/-- The bundles below a point. -/
theorem belowRows_carried {l P : ℕ} {y : TangleStrand r} {A : List ℕ} (hl : l ≤ T.layers.length)
    (hy : (levelWord u T.layers l)[P]? = some y)
    (hA : (belowRows D u T.layers (cableBase m') f l)[P]? = some A) :
    A = carriedRow m' i side y A.sum ∧ IsCarriedSum m i c y A.sum := by
  rcases l with _ | l
  · simp only [belowRows, List.getElem?_map, hy, Option.map_some, Option.some.injEq] at hA
    have hy' : y.1 = none := by
      simp only [levelWord, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨b, -, rfl⟩ := hy
      rfl
    subst hA
    simp [hD.single, hy', carriedRow, IsCarriedSum, cableBase]
  · have hll := List.getElem?_eq_getElem (show l < T.layers.length by omega)
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).2 _ rfl y
      (by simpa [levelWord, hll] using hy)
    simp [belowRows, hll, List.getElem?_zipWith, hy, ht] at hA
    subst hA
    exact laneRow_chains_carried hD hcol hs hJ hσ ec.symm

/-- The bundles above a point. -/
theorem aboveRows_carried {l P : ℕ} {y : TangleStrand r} {A : List ℕ} (hl : l ≤ T.layers.length)
    (hy : (levelWord u T.layers l)[P]? = some y)
    (hA : (aboveRows D u T.layers (cableBase m') f l)[P]? = some A) :
    A = carriedRow m' i side y A.sum ∧ IsCarriedSum m i c y A.sum := by
  rcases hl.lt_or_eq with hlt | rfl
  · have hll := List.getElem?_eq_getElem hlt
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).1 _ rfl y
      (by rw [← (levelWord_eq T.isPath).1 l _ hll]; exact hy)
    simp [aboveRows, hll, List.getElem?_zipWith, hy, ht] at hA
    subst hA
    exact laneRow_chains_carried hD hcol hs hJ hσ ec.symm
  · simp only [aboveRows, List.getElem?_eq_none le_rfl, Option.elim_none, List.getElem?_map, hy,
      Option.map_some, Option.some.injEq] at hA
    have hy' : y.1 = none := by
      rw [(levelWord_eq T.isPath).2, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨b, -, rfl⟩ := hy
      rfl
    subst hA
    simp [hD.single, hy', carriedRow, IsCarriedSum, cableBase]

/-- The bundles next to the further layers. -/
theorem middleRows_carried {P : ℕ} {y : TangleStrand r} {A : List ℕ}
    (hy : (levelWord u T.layers j₀)[P]? = some y) (hA : Ml[P]? = some A ∨ Mu[P]? = some A) :
    A = carriedRow m' i side y A.sum ∧ IsCarriedSum m i c y A.sum := by
  obtain ⟨lev₀, lev₂⟩ := levelWord_pushedLevels hs.doubling hs.ends hs.layers hs.lt (l := j₀)
  have hlen := hs.length_layers
  have hmono := blockBottom_mono (D := D) T.layers hs.lt.le
  have hpos := List.length_pos_iff.2 hs.mid_ne
  set B := blockBottom D T.layers j₀
  rcases hA with hA | hA
  · rw [getElem?_rows hs.above_lower.1 hy, Option.some.injEq] at hA
    subst hA
    refine laneRow_eq_carriedRow hD hcol fun k z hk hz => ?_
    have hll := List.getElem?_eq_getElem (show B < T'.layers.length by omega)
    have hn := (getElem?_flatMap_flatPlace (D := D) hy (laneIndex_lt _ hk)).trans hz
    rw [← lanePlace_eq hy, ← lev₀ le_rfl, (levelWord_eq T'.isPath).1 B _ hll] at hn
    obtain ⟨t, τ, ht, hτ, ec, -⟩ := (exists_segment_of_slots hll).1 _ rfl z hn
    rw [← hs.above_lower.2, List.getD, aboveMultiplicities, hll, Option.elim_some,
      List.getElem?_map, ht, Option.map_some, Option.getD_some]
    exact grownMultiplicity_carried hJ hτ ec
  · rw [getElem?_rows hs.below_upper.1 hy, Option.some.injEq] at hA
    subst hA
    refine laneRow_eq_carriedRow hD hcol fun k z hk hz => ?_
    obtain ⟨d, hd⟩ : ∃ d, mid.length = d + 1 := ⟨mid.length - 1, by omega⟩
    have hll := List.getElem?_eq_getElem (show B + d < T'.layers.length by omega)
    have hn := (getElem?_flatMap_flatPlace (D := D) hy (laneIndex_lt _ hk)).trans hz
    rw [← lanePlace_eq hy, ← lev₂ le_rfl hs.lt.le, hd, ← Nat.add_assoc] at hn
    rw [show levelWord u T'.layers (B + d + 1) =
      (T'.layers[B + d]).cod TangleStrand.reverse PEmpty.elim by simp [levelWord, hll]] at hn
    obtain ⟨t, τ, ht, hτ, ec, -⟩ := (exists_segment_of_slots hll).2 _ rfl z hn
    rw [← hs.below_upper.2, hd, ← Nat.add_assoc, List.getD, belowMultiplicities, hll,
      Option.elim_some, List.getElem?_map, ht, Option.map_some, Option.getD_some]
    exact grownMultiplicity_carried hJ hτ ec

variable {W : ℕ × ℕ → List PlanarPiece} (ha : a ≤ m' c)

include ha

/-- **The junctions below the further layers** are those of single turnbacks that fit. -/
theorem lowerBundles_carried {l : ℕ} (hl : l ≤ j₀)
    (hW : ∀ P y A B, (levelWord u T.layers l)[P]? = some y →
      (belowMultiplicities u T.layers (cableBase m) ν l)[P]? = some A →
      (if l = j₀ then Ml.map List.sum
        else aboveMultiplicities u T.layers (cableBase m) ν l)[P]? = some B →
      IsPointWord y.2 A B (W (l, P)) ∧ (W (l, P) = [] ∨ (y.1 = some c ∨ y.1 = some i) ∧
        (W (l, P) = [.cap (carriedPlace m' i side a y)] ∨
          W (l, P) = [.cup (carriedPlace m' i side a y)]))) :
    hs.lowerBundles l = lowerPieces u T.layers (cableBase m) ν W (Ml.map List.sum) j₀ l := by
  have hlT := hl.trans hs.lt.le
  refine hs.lowerBundles_eq_lowerPieces hl fun P y A B hy hA hB => ?_
  obtain ⟨eA, cA⟩ := belowRows_carried hD hcol hs hJ hlT hy hA
  obtain ⟨eB, cB⟩ : B = carriedRow m' i side y B.sum ∧ IsCarriedSum m i c y B.sum := by
    by_cases h : l = j₀
    · subst h
      exact middleRows_carried hD hcol hs hJ hy (.inl (by simpa using hB))
    · rw [if_neg h] at hB
      exact aboveRows_carried hD hcol hs hJ hlT hy hB
  obtain ⟨hfit, hsh⟩ := hW P y A.sum B.sum hy
    (by rw [hs.map_sum_belowRows hlT, List.getElem?_map, hA, Option.map_some]) (by
      by_cases h : l = j₀
      · rw [if_pos h, List.getElem?_map]
        rw [if_pos h] at hB
        rw [hB, Option.map_some]
      · rw [if_neg h, hs.map_sum_aboveRows hlT, List.getElem?_map]
        rw [if_neg h] at hB
        rw [hB, Option.map_some])
  rw [pointPiece_carriedRow hD hcol ha cA cB hsh hfit, ← eA, ← eB]

/-- **The junctions above the further layers** are those of single turnbacks that fit. -/
theorem upperBundles_carried {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length)
    (hW : ∀ P y A B, (levelWord u T.layers l)[P]? = some y →
      (if l = j₀ then Mu.map List.sum
        else belowMultiplicities u T.layers (cableBase m) ν l)[P]? = some A →
      (aboveMultiplicities u T.layers (cableBase m) ν l)[P]? = some B →
      IsPointWord y.2 A B (W (l, P)) ∧ (W (l, P) = [] ∨ (y.1 = some c ∨ y.1 = some i) ∧
        (W (l, P) = [.cap (carriedPlace m' i side a y)] ∨
          W (l, P) = [.cup (carriedPlace m' i side a y)]))) :
    hs.upperBundles l = upperPieces u T.layers (cableBase m) ν W (Mu.map List.sum) j₀ l := by
  refine hs.upperBundles_eq_upperPieces hlT fun P y A B hy hA hB => ?_
  obtain ⟨eB, cB⟩ := aboveRows_carried hD hcol hs hJ hlT hy hB
  obtain ⟨eA, cA⟩ : A = carriedRow m' i side y A.sum ∧ IsCarriedSum m i c y A.sum := by
    by_cases h : l = j₀
    · subst h
      exact middleRows_carried hD hcol hs hJ hy (.inr (by simpa using hA))
    · rw [if_neg h] at hA
      exact belowRows_carried hD hcol hs hJ hlT hy hA
  obtain ⟨hfit, hsh⟩ := hW P y A.sum B.sum hy (by
      by_cases h : l = j₀
      · rw [if_pos h, List.getElem?_map]
        rw [if_pos h] at hA
        rw [hA, Option.map_some]
      · rw [if_neg h, hs.map_sum_belowRows hlT, List.getElem?_map]
        rw [if_neg h] at hA
        rw [hA, Option.map_some])
    (by rw [hs.map_sum_aboveRows hlT, List.getElem?_map, hB, Option.map_some])
  rw [pointPiece_carriedRow hD hcol ha cA cB hsh hfit, ← eA, ← eB]

end IsPushedState

end FoamCat

end
