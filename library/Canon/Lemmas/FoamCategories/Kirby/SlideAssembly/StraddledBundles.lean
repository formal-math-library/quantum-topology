/-
The states of a band sum in which the turnback has passed some pieces, as bundles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraddledStates

/-!
# The bundles of the states of a band sum

While the turnback of `i` travels through a band sum it has passed, at the end of a chain, the
pieces of the first `x` segments of the component, the last bridge among them or not.  The states
of the band sum at these moments are states over the diagram cut at the band: a segment carries
the two parallels together, and the junctions are those of a turnback on its way in the diagram
with the cup of the turn kept at the mark.

## Main definitions

* `FoamCat.bundleRow`: the two parallels of a point of the doubled component.
* `FoamCat.reachedPieces`: the segments passed.

## Main results

* `FoamCat.BandFrame.chainTotal_reached`: the multiplicities of the segments together.
* `FoamCat.BandFrame.middle_reached`: the multiplicities next to the band.
* `FoamCat.BandFrame.lowerBundles_reached`, `FoamCat.BandFrame.upperBundles_reached`:
  **the junctions are those of the straddled way**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The multiplicities of the parallels at a point from left to right, `S` of them altogether:
on `i` the push-off keeps those of `J`. -/
def bundleRow (m' : Fin r → ℕ) (i : Fin r) (J : Option (Fin r)) (side : Bool) (y : TangleStrand r)
    (S : ℕ) : List ℕ :=
  if y.1 = some i then
    if side = y.2 then [cableBase m' J, S - cableBase m' J]
    else [S - cableBase m' J, cableBase m' J]
  else [S]

section Reach

variable {T : FramedTangle r u v} (M : TangleMarking T) (i : Fin r) (J : Option (Fin r))
  (side flip : Bool) (j₀ d : ℕ) (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (z w : TangleStrand r)
  (x : ℕ) (e : Bool)

/-- The number of segments passed in a state of the way: the last bridge is passed if `e`. -/
def laneReach : ℕ :=
  if e then lanePieceStart M i J side flip j₀ d path i x
  else lanePieceStart M i J side flip j₀ d path i (x - 1) +
    ((M.path i)[x - 1]?).elim 0 fun s => (path s (originalLane i side i)).length

/-- The segments passed in a state of the way. -/
abbrev reachedPieces : List (ℕ × ℕ) :=
  (pushedWay M i J side flip j₀ d path z w i).take (laneReach M i J side flip j₀ d path x e)

variable {M i x e}

/-- The segments passed are the chains and the bridges of the first segments. -/
theorem mem_reachedPieces (hx : 1 ≤ x) (hst : IsPassState (M.path i).length x e) {t : ℕ × ℕ} :
    t ∈ reachedPieces M i J side flip j₀ d path z w x e ↔
      ∃ p, ∃ hp : p < (M.path i).length,
        (p < x ∧ t ∈ path (M.path i)[p] (originalLane i side i)) ∨
        (p + 1 < (if e then x + 1 else x) ∧ t ∈ laneBridge T.layers j₀
          (bandColumn (pushOffStrands i J side flip) u T.layers j₀ d (originalLane i side i))
          (M.path i)[p]) := by
  set o := originalLane i side i
  set piece := lanePiece j₀ d path o T (pushOffStrands i J side flip)
  cases e with
  | true =>
    rw [reachedPieces, laneReach, if_pos rfl, BandFrame.take_pushedWay]
    simp only [List.mem_flatMap, List.mem_take_iff_getElem, if_true, lanePiece, List.mem_append]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, h | h⟩
      exacts [⟨p, by omega, .inl ⟨by omega, h⟩⟩, ⟨p, by omega, .inr ⟨by omega, h⟩⟩]
    · rintro ⟨p, hp, ⟨h', h⟩ | ⟨h', h⟩⟩
      exacts [⟨_, ⟨p, by omega, rfl⟩, .inl h⟩, ⟨_, ⟨p, by omega, rfl⟩, .inr h⟩]
  | false =>
    have hxL : x - 1 < (M.path i).length := by simp [IsPassState] at hst; omega
    obtain ⟨B, hB⟩ : ∃ B, pushedWay M i J side flip j₀ d path z w i =
        ((M.path i).take (x - 1)).flatMap piece ++ path (M.path i)[x - 1] o ++ B := by
      refine Exists.intro ?_ ?_
      rotate_left
      · rw [pushedWay]
        conv_lhs =>
          rw [← List.take_append_drop (x - 1) (M.path i), List.drop_eq_getElem_cons hxL]
        simp only [List.flatMap_append, List.flatMap_cons, lanePiece, piece, o,
          List.append_assoc]
        rfl
    rw [reachedPieces, laneReach, if_neg (by simp), hB, List.getElem?_eq_getElem hxL,
      Option.elim_some, lanePieceStart, ← List.length_append, List.take_left' rfl]
    simp only [List.mem_flatMap, List.mem_take_iff_getElem, Bool.false_eq_true, if_false,
      lanePiece, List.mem_append]
    constructor
    · rintro (⟨_, ⟨p, hp, rfl⟩, h | h⟩ | h)
      exacts [⟨p, by omega, .inl ⟨by omega, h⟩⟩, ⟨p, by omega, .inr ⟨by omega, h⟩⟩,
        ⟨x - 1, hxL, .inl ⟨by omega, h⟩⟩]
    · rintro ⟨p, hp, ⟨h', h⟩ | ⟨h', h⟩⟩
      · rcases (show p < x - 1 ∨ p = x - 1 by omega) with hp' | rfl
        exacts [.inl ⟨_, ⟨p, by omega, rfl⟩, .inl h⟩, .inr h]
      · exact .inl ⟨_, ⟨p, by omega, rfl⟩, .inr h⟩

end Reach

/-- The first segment of segments that join two points ends at the first of them. -/
theorem Joins.exists_first {ls : List (TangleLayer r)} {c : Option (Fin r)} {d : Bool}
    {s : ℕ × ℕ} {q : List (ℕ × ℕ)} {A B : ℕ × ℕ} (h : Joins ls c d (s :: q) A B) :
    ∃ σ, segmentAt ls s = some σ ∧ (σ.tail = A ∨ σ.head = A) := by
  cases d
  · obtain ⟨t, q', σ, eq, hσ, eσ⟩ :=
      IsSegmentRun.exists_last (show IsSegmentRun ls c (s :: q).reverse B A from h)
    rw [List.reverse_cons] at eq
    obtain rfl : s = t := List.singleton_inj.1 (List.append_inj' eq rfl).2
    exact ⟨σ, hσ, .inr eσ⟩
  · obtain ⟨t, q', σ, eq, hσ, eσ⟩ :=
      IsSegmentRun.exists_head (show IsSegmentRun ls c (s :: q) A B from h)
    obtain rfl : s = t := (List.cons.inj eq).1
    exact ⟨σ, hσ, .inl eσ⟩

/-- The last segment of segments that join two points ends at the second of them. -/
theorem Joins.exists_final {ls : List (TangleLayer r)} {c : Option (Fin r)} {d : Bool}
    {s : ℕ × ℕ} {q : List (ℕ × ℕ)} {A B : ℕ × ℕ} (h : Joins ls c d (q ++ [s]) A B) :
    ∃ σ, segmentAt ls s = some σ ∧ (σ.tail = B ∨ σ.head = B) := by
  obtain ⟨σ, hσ, e⟩ := Joins.exists_first (q := q.reverse) (A := B) (B := A)
    (by simpa using h.reverse)
  exact ⟨σ, hσ, e⟩

/-- The parallel `k` of two strands of one component has one name. -/
theorem pushOff_lane_name {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
    {y y' : TangleStrand r} (he : y.1 = y'.1) {k : ℕ} {z : TangleStrand r}
    (hz : (pushOffStrands i J side flip y)[laneIndex (pushOffStrands i J side flip y).length
      y.2 k]? = some z) (hk : k < (pushOffStrands i J side flip y).length) :
    ∃ z', k < (pushOffStrands i J side flip y').length ∧
      (pushOffStrands i J side flip y')[laneIndex (pushOffStrands i J side flip y').length
        y'.2 k]? = some z' ∧ z'.1 = z.1 := by
  obtain ⟨c, b⟩ := y
  obtain ⟨c', b'⟩ := y'
  obtain rfl : c = c' := he
  by_cases h : c = some i
  · subst h
    have hk' : k = 0 ∨ k = 1 := by
      cases b <;> cases side <;> simp [pushOffStrands] at hk <;> omega
    rcases hk' with rfl | rfl <;> cases b <;> cases b' <;> cases side <;>
      simp [pushOffStrands, laneIndex] at hz ⊢ <;> simp [← hz]
  · have hk' : k = 0 := by simp [pushOffStrands, h] at hk; omega
    subst hk'
    cases b <;> cases b' <;> simp [pushOffStrands, laneIndex, h] at hz ⊢ <;> simp [← hz]

/-- **Multiplicities of the parallels, two more on the original of `i`**, are a bundle. -/
theorem laneRow_eq_bundleRow {m m' : Fin r → ℕ} {i : Fin r} {J : Option (Fin r)}
    {side flip : Bool}
    (hcol : ∀ y : TangleStrand r,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {y : TangleStrand r} {g : ℕ → ℕ} {p : Prop} [Decidable p]
    (hg : ∀ k z, k < (pushOffStrands i J side flip y).length →
      (pushOffStrands i J side flip y)[laneIndex (pushOffStrands i J side flip y).length y.2 k]? =
        some z →
      g k = cableBase m' z.1 +
        if y.1 = some i ∧ k = originalLane i side i ∧ p then 2 else 0) :
    laneRow (pushOffStrands i J side flip) g y =
      bundleRow m' i J side y (cableBase m y.1 + if y.1 = some i ∧ p then 2 else 0) := by
  have g' : ∀ k (hk : k < (pushOffStrands i J side flip y).length), g k = cableBase m'
      ((pushOffStrands i J side flip y)[laneIndex (pushOffStrands i J side flip y).length y.2 k]'(
        laneIndex_lt _ hk)).1 + if y.1 = some i ∧ k = originalLane i side i ∧ p then 2 else 0 :=
    fun k hk => hg k _ hk (List.getElem?_eq_getElem _)
  clear hg
  obtain ⟨c, b⟩ := y
  have hm := hcol (c, b)
  by_cases h : c = some i
  · subst h
    cases b <;> cases side <;>
      (have g0 := g' 0 (by simp [pushOffStrands])
       have g1 := g' 1 (by simp [pushOffStrands])
       simp [pushOffStrands, cabledWidth, laneRow, bundleRow, originalLane, laneIndex,
         List.range_succ, cableBase] at g0 g1 hm ⊢
       rw [g0, g1]
       constructor <;> omega)
  · cases b <;>
      (have g0 := g' 0 (by simp [pushOffStrands, h])
       simp [pushOffStrands, cabledWidth, laneRow, bundleRow, laneIndex, h] at g0 hm ⊢
       omega)

theorem sum_bundleRow {m m' : Fin r → ℕ} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
    (hcol : ∀ y : TangleStrand r,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {y : TangleStrand r} {S : ℕ} (hS : cableBase m y.1 ≤ S) :
    (bundleRow m' i J side y S).sum = S := by
  obtain ⟨c, b⟩ := y
  have hm := hcol (c, b)
  by_cases h : c = some i
  · subst h
    cases b <;> cases side <;>
      simp [pushOffStrands, cabledWidth, bundleRow, cableBase] at hm hS ⊢ <;> omega
  · simp [bundleRow, h]

/-- **A turnback on a bundle is the turnback of the original of `i`**, past the push-off if that
is on the left. -/
theorem pointPiece_bundleRow {m m' : Fin r → ℕ} {i : Fin r} {J : Option (Fin r)}
    {side flip : Bool}
    (hcol : ∀ y : TangleStrand r,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {a : ℕ} (ha : a ≤ m' i) {y : TangleStrand r} {S₁ S₂ : ℕ} {W : List PlanarPiece}
    (h₁ : S₁ = cableBase m y.1 ∨ y.1 = some i ∧ S₁ = cableBase m y.1 + 2)
    (h₂ : S₂ = cableBase m y.1 ∨ y.1 = some i ∧ S₂ = cableBase m y.1 + 2)
    (hW : W = [] ∨ y.1 = some i ∧
      (W = [.cap ((bif side then cableBase m' J else 0) + a)] ∨
        W = [.cup ((bif side then cableBase m' J else 0) + a)]))
    (hfit : IsPointWord y.2 S₁ S₂ W) :
    pointPiece y.2 S₁ S₂ W = (S₁, rowWord a (pushOffStrands i J side flip y)
      (bundleRow m' i J side y S₁) (bundleRow m' i J side y S₂)) := by
  obtain ⟨c, b⟩ := y
  by_cases h : c = some i
  · subst h
    have hm := hcol (some i, b)
    cases b <;> cases side <;>
      simp [pushOffStrands, cabledWidth, bundleRow, cableBase, pointPiece, rowWord, junctionWord,
        turnbackPlace, IsPointWord] at hm h₁ h₂ hW hfit ⊢ <;>
      rcases hW with rfl | rfl | rfl <;>
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      simp [turnWord, turnPiece, wordAfter, Fits, PlanarPiece.after, PlanarPiece.place,
        PlanarPiece.ins] at hfit ⊢ <;>
      (try split_ifs) <;> first | omega | simp <;> omega
  · obtain rfl : S₁ = cableBase m c := by simpa [h] using h₁
    obtain rfl : S₂ = cableBase m c := by simpa [h] using h₂
    obtain rfl : W = [] := by simpa [h] using hW
    cases b <;> simp [pushOffStrands, bundleRow, h, pointPiece, rowWord, junctionWord,
      turnWord]

/-- Rows are read off their lists at the places of their points. -/
theorem getElem?_rows {D : TangleStrand r → List (TangleStrand r)} :
    ∀ {w : List (TangleStrand r)} {L : List (List ℕ)},
      List.Forall₂ (fun y A => A.length = (D y).length) w L → ∀ {P : ℕ} {y : TangleStrand r},
        w[P]? = some y → L[P]? =
          some (laneRow D (fun k => L.flatten.getD (lanePlace D w P k) 0) y)
  | [], [], .nil, P, y, h => by simp at h
  | x :: w, A :: L, .cons hA hL, 0, y, h => by
    obtain rfl : x = y := by simpa using h
    simp only [List.getElem?_cons_zero, Option.some.injEq]
    refine List.ext_getElem (by simp [laneRow, hA]) fun k h₁ h₂ => ?_
    have hk : k < (D x).length := hA ▸ h₁
    simp [laneRow, lanePlace, flatPlace, laneIndex_laneIndex _ hk, List.getD,
      List.getElem?_append_left h₁, List.getElem?_eq_getElem h₁]
  | x :: w, A :: L, .cons hA hL, P + 1, y, h => by
    have hP : w[P]? = some y := by simpa using h
    rw [List.getElem?_cons_succ, getElem?_rows hL hP]
    simp only [laneRow, Option.some.injEq]
    refine List.map_congr_left fun k _ => ?_
    simp [lanePlace, hP, flatPlace_succ, List.getD, List.getElem?_append_right, hA]

/-- The original of `i` is one of its parallels. -/
theorem originalLane_lt {i : Fin r} {J : Option (Fin r)} {side flip : Bool} {y : TangleStrand r}
    (hy : y.1 = some i) : originalLane i side i < (pushOffStrands i J side flip y).length := by
  simpa [originalLane] using (pushOff_original (c := J) (side := side) (flip := flip) hy).1

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  {a x : ℕ} {e : Bool} (hx : 1 ≤ x) (hst : IsPassState (M.path i).length x e)


include F

include hx hst

/-- **A chain is passed** if it is the original of `i` on one of the first segments. -/
theorem chain_mem_reached {s t : ℕ × ℕ} {σ : Segment r} {k : ℕ}
    (hσ : segmentAt T.layers s = some σ) (hk : k < ((pushOffStrands i J side flip) σ.strand).length)
      (ht : t ∈ path s k) :
    t ∈ (reachedPieces M i J side flip j₀ d path z w x e) ↔ σ.strand.1 = some i ∧ k = originalLane i
      side i ∧ s ∈ (M.path i).take x := by
  rw [mem_reachedPieces J side flip j₀ d path z w hx hst]
  constructor
  · rintro ⟨p, hp, ⟨hpx, h⟩ | ⟨-, h⟩⟩
    · obtain ⟨τ, hτ, hc, -, -⟩ := M.exists_pathSegment i hp
      obtain ⟨rfl, rfl⟩ := F.lanes.unique _ _ _ _ _ _ hσ hk hτ (originalLane_lt hc) t ht h
      obtain rfl := Option.some.inj (hσ.symm.trans hτ)
      exact ⟨hc, rfl, List.mem_take_iff_getElem.2 ⟨p, by omega, rfl⟩⟩
    · exfalso
      obtain ⟨_, -, -, h⟩ := mem_laneBridge h
      obtain ⟨-, -, h, -⟩ := mem_bandColumn h
      obtain ⟨h1, h2⟩ := F.lanes.level s σ k hσ hk t ht
      by_cases hlt : s.1 < j₀
      · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (show s.1 + 1 ≤ j₀
          by omega)
        simp only [hlt, if_true] at h2
        omega
      · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (Nat.le_of_not_lt
          hlt)
        simp only [hlt, if_false] at h1
        omega
  · rintro ⟨-, rfl, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_take_iff_getElem.1 h
    exact ⟨p, by omega, .inl ⟨by omega, ht⟩⟩

/-- **The chains stay together.** -/
theorem chain_reached (s : ℕ × ℕ) (σ : Segment r) (k : ℕ)
    (hσ : segmentAt T.layers s = some σ) (hk : k < ((pushOffStrands i J side flip) σ.strand).length)
      :
    ∀ t ∈ path s k, ∀ t' ∈ path s k,
      t ∈ reachedPieces M i J side flip j₀ d path z w x e →
        t' ∈ reachedPieces M i J side flip j₀ d path z w x e := fun _ ht _ ht' h =>
  (F.chain_mem_reached M hx hst hσ hk ht').2 ((F.chain_mem_reached M hx hst hσ hk ht).1 h)

omit hx hst in
/-- **The segments passed have room for the turnback.** -/
theorem carriesPairs_reached (ha : a ≤ m' i) : CarriesPairs T'.layers m' a (reachedPieces M i J side
  flip j₀ d path z w x e) := by
  have hne : ¬ some i = J := fun h => F.slid_ne h.symm
  have hc := F.isCircuit_lanePieces hne (M.isCircuit i)
  refine carriesPairs_of_name ha fun t ht τ hτ => ?_
  have ht' := List.mem_of_mem_take ht
  simp only [pushedWay, hne, if_false, List.append_nil, originalLane] at ht'
  simp only [if_true] at ht' hc
  obtain ⟨τ', hτ', e'⟩ := hc.1.2.2.1 t ht'
  rwa [Option.some.inj (hτ.symm.trans hτ')]

/-- The multiplicity of a chain, seen at a strand of its component. -/
theorem chainMultiplicity_reached {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r}
    (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) (k : ℕ) (z₀ : TangleStrand r)
    (hk : k < ((pushOffStrands i J side flip) y).length) (hz : ((pushOffStrands i J side flip)
      y)[laneIndex ((pushOffStrands i J side flip) y).length y.2 k]? = some z₀) :
    chainMultiplicity path (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path
      z w x e)) s k = cableBase m' z₀.1 +
      if y.1 = some i ∧ k = originalLane i side i ∧ s ∈ (M.path i).take x then 2 else 0 := by
  obtain ⟨z', hk', hz', ez⟩ := pushOff_lane_name hy hz hk
  have hj := F.lanes.joins s σ hσ k z' hk' hz'
  obtain ⟨t, q, et⟩ := List.exists_cons_of_ne_nil hj.ne_nil
  have ht : t ∈ path s k := by simp [et]
  obtain ⟨τ, hτ, hc⟩ := hj.exists_segmentAt ht
  simp only [chainMultiplicity, et, List.head?_cons, Option.elim_some, grownMultiplicity_eq hτ,
    hc, ez, F.chain_mem_reached M hx hst hσ hk' ht, hy]

include hcol

/-- The parallels of a point on one side of it are a bundle of the multiplicity there. -/
theorem laneRow_chains {s : ℕ × ℕ} {σ : Segment r} {y : TangleStrand r}
    (hσ : segmentAt T.layers s = some σ) (hy : y.1 = σ.strand.1) :
    laneRow (pushOffStrands i J side flip) (chainMultiplicity path (grownMultiplicity T'.layers m'
      (reachedPieces M i J side flip j₀ d path z w x e)) s) y =
        bundleRow m' i J side y (M.reachedMultiplicity m i x s) ∧
      (M.reachedMultiplicity m i x s = cableBase m y.1 ∨
        y.1 = some i ∧ M.reachedMultiplicity m i x s = cableBase m y.1 + 2) := by
  have hin : s ∈ (M.path i).take x → y.1 = some i := fun h => by
    obtain ⟨σ', hσ', hc⟩ := (M.isCircuit i).1.2.2.1 _ (List.mem_of_mem_take h)
    rw [hy, Option.some.inj (hσ.symm.trans hσ'), hc]
  have eS : M.reachedMultiplicity m i x s =
      cableBase m y.1 + if y.1 = some i ∧ s ∈ (M.path i).take x then 2 else 0 := by
    simp only [TangleMarking.reachedMultiplicity, segmentBase, hσ, Option.elim_some, hy]
    by_cases h : s ∈ (M.path i).take x <;> simp [h]
    exact hy ▸ hin h
  refine ⟨?_, ?_⟩
  · rw [eS]
    exact laneRow_eq_bundleRow hcol fun k z₀ hk hz =>
      F.chainMultiplicity_reached M hx hst hσ hy k z₀ hk hz
  · rw [eS]
    split_ifs with h
    exacts [.inr ⟨h.1, rfl⟩, .inl rfl]

/-- **The multiplicities of the segments together.** -/
theorem chainTotal_reached {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers s = some σ) :
    chainTotal (pushOffStrands i J side flip) T.layers path (grownMultiplicity T'.layers m'
      (reachedPieces M i J side flip j₀ d path z w x e)) s = M.reachedMultiplicity m i x s := by
  obtain ⟨h, hS⟩ := F.laneRow_chains M hcol hx hst hσ (y := σ.strand) rfl
  rw [chainTotal, hσ, Option.elim_some, ← laneRow_sum, h, sum_bundleRow hcol]
  rcases hS with h' | ⟨-, h'⟩ <;> omega

/-- The bundles below a point. -/
theorem belowRows_reached {l P : ℕ} {y : TangleStrand r} (hl : l ≤ T.layers.length)
    (hy : (levelWord u T.layers l)[P]? = some y) :
    ∃ S, (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) l)[P]? =
        some S ∧
      (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m') (chainMultiplicity path
        (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e))) l)[P]? =
        some (bundleRow m' i J side y S) ∧
      (S = cableBase m y.1 ∨ y.1 = some i ∧ S = cableBase m y.1 + 2) := by
  rcases l with _ | l
  · refine ⟨cableBase m y.1, by simp [belowMultiplicities, hy], ?_, .inl rfl⟩
    have hy' : y.1 = none := by
      simp only [levelWord, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨b, -, rfl⟩ := hy
      rfl
    simp [belowRows, hy, bundleRow, pushOffStrands, hy', cableBase]
  · have hll := List.getElem?_eq_getElem (show l < T.layers.length by omega)
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).2 _ rfl y
      (by simpa [levelWord, hll] using hy)
    obtain ⟨h, hS⟩ := F.laneRow_chains M hcol hx hst hσ (y := y) ec.symm
    refine ⟨_, by simp [belowMultiplicities, hll, ht], ?_, hS⟩
    simp [belowRows, hll, List.getElem?_zipWith, hy, ht, ← h]

/-- The bundles above a point. -/
theorem aboveRows_reached {l P : ℕ} {y : TangleStrand r} (hl : l ≤ T.layers.length)
    (hy : (levelWord u T.layers l)[P]? = some y) :
    ∃ S, (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) l)[P]? =
        some S ∧
      (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m') (chainMultiplicity path
        (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e))) l)[P]? =
        some (bundleRow m' i J side y S) ∧
      (S = cableBase m y.1 ∨ y.1 = some i ∧ S = cableBase m y.1 + 2) := by
  rcases hl.lt_or_eq with hlt | rfl
  · have hll := List.getElem?_eq_getElem hlt
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).1 _ rfl y
      (by rw [← (levelWord_eq T.isPath).1 l _ hll]; exact hy)
    obtain ⟨h, hS⟩ := F.laneRow_chains M hcol hx hst hσ (y := y) ec.symm
    refine ⟨_, by simp [aboveMultiplicities, hll, ht], ?_, hS⟩
    simp [aboveRows, hll, List.getElem?_zipWith, hy, ht, ← h]
  · refine ⟨cableBase m y.1, by simp [aboveMultiplicities, hy], ?_, .inl rfl⟩
    have hy' : y.1 = none := by
      rw [(levelWord_eq T.isPath).2, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨b, -, rfl⟩ := hy
      rfl
    simp [aboveRows, hy, bundleRow, pushOffStrands, hy', cableBase]

omit hcol

/-- The segment below or above a place next to the band has the strand there, and is passed if it
is the bridge of the original of `i` at a point passed. -/
theorem band_slot {mid : List (TangleLayer r)}
    (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock (pushOffStrands i J side flip)) ++
      mid ++
      (T.layers.drop j₀).flatMap (laneBlock (pushOffStrands i J side flip)))
    (hmid : mid.length = 2) {P k : ℕ} {y z₀ : TangleStrand r}
    (hy : (levelWord u T.layers j₀)[P]? = some y) (hk : k < ((pushOffStrands i J side flip)
      y).length)
    (hz : ((pushOffStrands i J side flip) y)[laneIndex ((pushOffStrands i J side flip) y).length y.2
      k]? = some z₀) :
    let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
    let n := lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) P k
    let S := cableBase m' z₀.1 + if y.1 = some i ∧ k = originalLane i side i ∧
      (j₀, P) ∈ (List.range' 1 ((if e then x + 1 else x) - 1)).map (M.pathPoint i) then 2 else 0
    (aboveMultiplicities u T'.layers (cableBase m') (grownMultiplicity T'.layers m' (reachedPieces M
      i J side flip j₀ d path z w x e)) B)[n]? = some S ∧
      (belowMultiplicities u T'.layers (cableBase m') (grownMultiplicity T'.layers m' (reachedPieces
        M i J side flip j₀ d path z w x e)) (B + 2))[n]? = some S := by
  intro B n S
  have hj₀ : j₀ < T.layers.length := (levelWord_name_inner T F.w_at F.w_eq).2
  have hends : ∀ b : Bool, (pushOffStrands i J side flip) (none, b) = [(none, b)] := fun b => by
    simp [pushOffStrands]
  obtain ⟨lev₀, lev₂⟩ := levelWord_pushedLevels (isDoubling_pushOffStrands i J side flip) hends
    hlayers hj₀ (l := j₀)
  have hn : ((levelWord u T.layers j₀).flatMap (pushOffStrands i J side flip))[n]? = some z₀ := by
    simp only [n, lanePlace_eq hy]
    exact (getElem?_flatMap_flatPlace hy (laneIndex_lt _ hk)).trans hz
  have hlen : B + 2 ≤ T'.layers.length := by simp [B, hlayers, blockBottom, hmid]
  -- the segments of the two layers with ends at the place
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c, c = (if n < d then n else if n ≤ d + 1 then d else n - 1) ∧
      (∃ σ, segmentAt T'.layers (B, c) = some σ ∧ (σ.tail = (B, n) ∨ σ.head = (B, n))) ∧
      ∃ σ, segmentAt T'.layers (B + 1, c) = some σ ∧
        (σ.tail = (B + 2, n) ∨ σ.head = (B + 2, n)) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hd : n = d ∨ n = d + 1
    · rw [show (if n < d then n else if n ≤ d + 1 then d else n - 1) = d by split_ifs <;> omega]
      have hn' : n = placeZ ∨ n = placeY := by rcases F.places with h | h <;> omega
      rcases hn' with hn' | hn' <;> rw [hn']
      · exact ⟨Joins.exists_first F.cap, Joins.exists_final (q := []) F.cup⟩
      · exact ⟨Joins.exists_final (q := []) F.cap, Joins.exists_first F.cup⟩
    · have hcol' := F.columns n z₀ hn (fun h => hd (.inl h)) fun h => hd (.inr h)
      rw [show (if n < d then n else if n ≤ d + 1 then d else n - 1) =
        if n < d then n else n - 1 by split_ifs <;> omega]
      exact ⟨Joins.exists_first hcol', Joins.exists_final (q := [_]) hcol'⟩
  -- the bridges passed
  have key : ∀ b, b = B ∨ b = B + 1 →
      ((b, c) ∈ (reachedPieces M i J side flip j₀ d path z w x e) ↔ y.1 = some i ∧ k = originalLane
        i side i ∧
        (j₀, P) ∈ (List.range' 1 ((if e then x + 1 else x) - 1)).map (M.pathPoint i)) := by
    intro b hb
    rw [mem_reachedPieces J side flip j₀ d path z w hx hst]
    constructor
    · rintro ⟨p, hp, ⟨-, h⟩ | ⟨hpx, h⟩⟩
      · exfalso
        obtain ⟨τ, hτ, hcτ, -, -⟩ := M.exists_pathSegment i hp
        obtain ⟨h1, h2⟩ := F.lanes.level _ τ _ hτ (originalLane_lt hcτ) _ h
        by_cases hlt : (M.path i)[p].1 < j₀
        · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (show (M.path
            i)[p].1 + 1 ≤ j₀ by omega)
          simp only [hlt, if_true] at h2
          omega
        · have := blockBottom_mono (D := (pushOffStrands i J side flip)) T.layers (Nat.le_of_not_lt
            hlt)
          simp only [hlt, if_false] at h1
          omega
      · obtain ⟨τ, hτ, hj, hcol'⟩ := mem_laneBridge h
        obtain ⟨τ', hτ', hcτ, -, eh⟩ := M.exists_pathSegment i hp
        obtain rfl := Option.some.inj (hτ.symm.trans hτ')
        obtain ⟨n₁, n₂, -, n₃⟩ := mem_bandColumn hcol'
        obtain ⟨-, b', hb', -⟩ := endStrand_level T.isPath hτ
        rw [hj, hcτ] at hb'
        have hen : n = lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) τ.head.2
          (originalLane i side i) := by
          simp only [hc] at n₃
          split_ifs at n₃ <;> omega
        simp only [n, lanePlace_eq hy, lanePlace_eq hb'] at hen
        obtain ⟨eP, ek⟩ := flatPlace_inj hy (laneIndex_lt _ hk) hb'
          (laneIndex_lt _ (originalLane_lt (y := (some i, b')) rfl)) hen
        rw [← eP, hy, Option.some.injEq] at hb'
        subst hb'
        refine ⟨rfl, ?_, List.mem_map.2 ⟨p + 1, List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩⟩
        · rw [← laneIndex_laneIndex b' hk, ek,
            laneIndex_laneIndex _ (originalLane_lt (y := (some i, b')) rfl)]
        · rw [← eh, eP, ← hj]
    · rintro ⟨hyi, rfl, hq⟩
      obtain ⟨q, hq, eq⟩ := List.mem_map.1 hq
      rw [List.mem_range'_1] at hq
      have hqL : q - 1 < (M.path i).length := by
        unfold IsPassState at hst
        cases e <;> simp at hst hq <;> omega
      refine ⟨q - 1, hqL, .inr ⟨by omega, ?_⟩⟩
      obtain ⟨τ, hτ, -, -, eh⟩ := M.exists_pathSegment i hqL
      rw [show q - 1 + 1 = q by omega, eq] at eh
      obtain ⟨y₁, y₂⟩ := y
      obtain rfl : y₁ = some i := hyi
      obtain ⟨n₁, n₂⟩ := F.lanePlace_ne (a := originalLane i side i) (c := some i) (f := false)
        (fun _ h => by simpa [originalLane] using pushOff_original (c := J) h) hy
        (fun h => by
          rw [h.1, F.z_at] at hy
          exact F.slid_ne (by rw [← F.z_eq, Option.some.inj hy]))
        (fun h => by cases side <;> simp [originalLane] at h)
      simp only [laneBridge, hτ, Option.elim_some, eh, if_true, bandColumn]
      rw [if_neg (not_or.2 ⟨n₁, n₂⟩)]
      simp only [n, hc] at hc0 ⊢
      split_ifs <;> simp <;> rcases hb with rfl | rfl <;> simp [B] <;> omega
  have value : ∀ {b t : ℕ} {τ : Segment r}, segmentAt T'.layers (b, t) = some τ →
      τ.strand.1 = z₀.1 → b = B ∨ b = B + 1 → t = c → (grownMultiplicity T'.layers m' (reachedPieces
        M i J side flip j₀ d path z w x e)) (b, t) = S := by
    rintro b t τ hτ hn' hb rfl
    simp only [grownMultiplicity_eq hτ, hn', key b hb, S]
  obtain ⟨l₀, hl₀⟩ : ∃ l, T'.layers[B]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l, T'.layers[B + 1]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have slot : ∀ {b s : ℕ} {l : TangleLayer r} {σ : Segment r} {Q : ℕ × ℕ},
      T'.layers[b]? = some l → segmentAt T'.layers (b, s) = some σ →
      (σ.tail = Q ∨ σ.head = Q) →
      (Q.1 = b → (bottomSlots l)[Q.2]? = some s) ∧
        (Q.1 = b + 1 → (topSlots l)[Q.2]? = some s) := by
    intro b s l σ Q hl hσ hQ
    obtain ⟨l', hl', hσ'⟩ := segmentAt_eq_some.1 hσ
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    rcases ((isEnd_layerSegments hσ').1 Q).1 hQ with h | h <;>
      exact ⟨fun _ => by first | exact h.2 | omega, fun _ => by first | exact h.2 | omega⟩
  obtain ⟨t₀, σ₀, ht₀, hσ₀, e₀, -⟩ := (exists_segment_of_slots (k := n) hl₀).1 _ rfl z₀
    (by rw [← (levelWord_eq T'.isPath).1 B _ hl₀, lev₀ le_rfl]; exact hn)
  obtain ⟨t₁, σ₁, ht₁, hσ₁, e₁, -⟩ := (exists_segment_of_slots (k := n) hl₁).2 _ rfl z₀
    (by
      have h2 := lev₂ le_rfl hj₀.le
      rw [hmid] at h2
      rw [← h2] at hn
      simpa [levelWord, hl₁, B] using hn)
  obtain ⟨_, g₀, q₀⟩ := hc0
  obtain ⟨_, g₁, q₁⟩ := hc1
  have u₀ := (slot hl₀ g₀ q₀).1 rfl
  have u₁ := (slot hl₁ g₁ q₁).2 rfl
  constructor
  · simp only [aboveMultiplicities, hl₀, Option.elim_some, List.getElem?_map, ht₀, Option.map_some,
      value hσ₀ e₀ (.inl rfl) (Option.some.inj (ht₀.symm.trans u₀))]
  · simp only [belowMultiplicities, hl₁, Option.elim_some, List.getElem?_map, ht₁, Option.map_some,
      value hσ₁ e₁ (.inr rfl) (Option.some.inj (ht₁.symm.trans u₁))]

omit F hx hst in
/-- The multiplicities next to the middle stage do not see the mark. -/
theorem getElem?_straddleMid {P : ℕ} {y : TangleStrand r}
    (hy : (levelWord u T.layers (M.point i).1)[P]? = some y) :
    (M.straddleMid m i x e)[P]? =
      some (M.midMultiplicity m i x e ((M.point i).1, P) y.1) := by
  have hr : P = (M.point i).2 → y.2 = M.runsUp (M.point i) := fun h => by
    simp [TangleMarking.runsUp, ← h, hy]
  cases hu : M.runsUp (M.point i) <;>
    simp [TangleMarking.straddleMid, hu, TangleMarking.midBelow, TangleMarking.midAbove, hy] <;>
    intro h <;> simp [hr h, hu]

variable {mid : List (TangleLayer r)} {qf q q' : ℕ → ℤ} {Ml Mu : List (List ℕ)}
  (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase m) (cableBase m')
    (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e)) a qf
    (chainMultiplicity path
      (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e)))
    (chainTotal (pushOffStrands i J side flip) T.layers path
      (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e)))
    q q' Ml Mu)

include hcol hi hs

/-- The bundles next to the band. -/
theorem middleRows_reached {P : ℕ} {y : TangleStrand r}
    (hy : (levelWord u T.layers j₀)[P]? = some y) :
    ∃ S, (M.straddleMid m i x e)[P]? = some S ∧ Ml[P]? = some (bundleRow m' i J side y S) ∧
      Mu[P]? = some (bundleRow m' i J side y S) ∧
      (S = cableBase m y.1 ∨ y.1 = some i ∧ S = cableBase m y.1 + 2) := by
  obtain ⟨mid₂, h2, -, hT'⟩ := F.layers
  have hmid : mid.length = 2 := by
    have := congrArg List.length (hs.layers.symm.trans hT')
    simp only [List.length_append, h2] at this
    omega
  let mem : Prop := (j₀, P) ∈ (List.range' 1 ((if e then x + 1 else x) - 1)).map (M.pathPoint i)
  have hin : mem → y.1 = some i := fun h => by
    obtain ⟨q, -, eq⟩ := List.mem_map.1 h
    obtain ⟨τ, hτ, hc, et, -⟩ := M.exists_pathSegment i (Nat.mod_lt q (show 0 < (M.path i).length by
      have := M.one_lt_length_path i; omega))
    rw [TangleMarking.pathPoint_mod, eq] at et
    rw [Option.some.inj (hy.symm.trans (strand_of_end T.isPath hτ (.inl et))), hc]
  have eS : M.midMultiplicity m i x e (j₀, P) y.1 =
      cableBase m y.1 + if y.1 = some i ∧ mem then 2 else 0 := by
    simp only [TangleMarking.midMultiplicity]
    by_cases h : mem
    · rw [if_pos h, if_pos ⟨hin h, h⟩]
    · rw [if_neg h, if_neg fun h' => h h'.2]
  have hmid' := getElem?_straddleMid M (m := m) (i := i) (x := x) (e := e)
    (show (levelWord u T.layers (M.point i).1)[P]? = some y by rw [hi]; exact hy)
  rw [hi] at hmid'
  refine ⟨_, hmid', ?_, ?_, ?_⟩
  · rw [getElem?_rows hs.above_lower.1 hy, eS, ← hs.above_lower.2]
    refine congrArg some (laneRow_eq_bundleRow hcol fun k z₀ hk hz => ?_)
    simp [List.getD, (F.band_slot M hx hst hs.layers hmid hy hk hz).1, mem]
  · rw [getElem?_rows hs.below_upper.1 hy, eS, ← hs.below_upper.2, hmid]
    refine congrArg some (laneRow_eq_bundleRow hcol fun k z₀ hk hz => ?_)
    simp [List.getD, (F.band_slot M hx hst hs.layers hmid hy hk hz).2, mem]
  · rw [eS]
    split_ifs with h
    exacts [.inr ⟨h.1, rfl⟩, .inl rfl]

/-- **The multiplicities next to the band.** -/
theorem middle_reached : Ml.map List.sum = M.straddleMid m i x e ∧ Mu = Ml := by
  have hl := hs.above_lower.1.length_eq
  have hu := hs.below_upper.1.length_eq
  have hlen : (M.straddleMid m i x e).length = (levelWord u T.layers j₀).length := by
    cases h : M.runsUp (M.point i) <;>
      simp only [TangleMarking.straddleMid, h, cond_true, cond_false] <;>
      simp [TangleMarking.midBelow, TangleMarking.midAbove, hi]
  constructor <;> refine List.ext_getElem? fun P => ?_ <;>
    rcases hy : (levelWord u T.layers j₀)[P]? with _ | y
  · rw [List.getElem?_eq_none_iff] at hy
    simp [List.getElem?_eq_none (show Ml.length ≤ P by omega),
      List.getElem?_eq_none (show (M.straddleMid m i x e).length ≤ P by omega)]
  · obtain ⟨S, h₁, h₂, -, h₄⟩ := F.middleRows_reached M hi hcol hx hst hs hy
    rw [List.getElem?_map, h₁, h₂, Option.map_some, sum_bundleRow hcol]
    rcases h₄ with h | ⟨-, h⟩ <;> omega
  · rw [List.getElem?_eq_none_iff] at hy
    simp [List.getElem?_eq_none (show Ml.length ≤ P by omega),
      List.getElem?_eq_none (show Mu.length ≤ P by omega)]
  · obtain ⟨S, -, h₂, h₃, -⟩ := F.middleRows_reached M hi hcol hx hst hs hy
    rw [h₂, h₃]

omit hi in
/-- The multiplicities at the levels in the diagram. -/
theorem levelMultiplicities_reached {l : ℕ} (hl : l ≤ T.layers.length) :
    belowMultiplicities u T.layers (cableBase m) (chainTotal (pushOffStrands i J side flip) T.layers
      path (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x e))) l =
        belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) l ∧
      aboveMultiplicities u T.layers (cableBase m) (chainTotal (pushOffStrands i J side flip)
        T.layers path (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x
        e))) l =
        aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) l := by
  obtain ⟨e₁, e₂⟩ := length_levelMultiplicities (μ := chainTotal (pushOffStrands i J side flip)
    T.layers path (grownMultiplicity T'.layers m' (reachedPieces M i J side flip j₀ d path z w x
    e)))
    (base := cableBase m) T.isPath hl
  obtain ⟨f₁, f₂⟩ := length_levelMultiplicities (μ := M.reachedMultiplicity m i x)
    (base := cableBase m) T.isPath hl
  constructor <;> refine List.ext_getElem? fun P => ?_ <;>
    rcases hy : (levelWord u T.layers l)[P]? with _ | y
  · rw [List.getElem?_eq_none_iff] at hy
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · obtain ⟨S, h₁, h₂, h₃⟩ := F.belowRows_reached M hcol hx hst hl hy
    rw [h₁, hs.map_sum_belowRows hl, List.getElem?_map, h₂, Option.map_some, sum_bundleRow hcol]
    rcases h₃ with h | ⟨-, h⟩ <;> omega
  · rw [List.getElem?_eq_none_iff] at hy
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · obtain ⟨S, h₁, h₂, h₃⟩ := F.aboveRows_reached M hcol hx hst hl hy
    rw [h₁, hs.map_sum_aboveRows hl, List.getElem?_map, h₂, Option.map_some, sum_bundleRow hcol]
    rcases h₃ with h | ⟨-, h⟩ <;> omega

omit hcol hs

omit F hi in
/-- The words of the straddled way at a point are single turnbacks. -/
theorem straddle_word {l P : ℕ} {y : TangleStrand r}
    (hy : (levelWord u T.layers l)[P]? = some y) (a' : ℕ) :
    (M.straddleBelow i a' x e (l, P) = [] ∨ y.1 = some i ∧
      (M.straddleBelow i a' x e (l, P) = [.cap a'] ∨
        M.straddleBelow i a' x e (l, P) = [.cup a'])) ∧
    (M.straddleAbove i a' x e (l, P) = [] ∨ y.1 = some i ∧
      (M.straddleAbove i a' x e (l, P) = [.cap a'] ∨
        M.straddleAbove i a' x e (l, P) = [.cup a'])) := by
  have hL := M.one_lt_length_path i
  have name : ∀ q, (l, P) = M.pathPoint i q → y.1 = some i := fun q h => by
    obtain ⟨τ, hτ, hc, et, -⟩ := M.exists_pathSegment i
      (Nat.mod_lt q (show 0 < (M.path i).length by omega))
    rw [TangleMarking.pathPoint_mod, ← h] at et
    rw [Option.some.inj (hy.symm.trans (strand_of_end T.isPath hτ (.inl et))), hc]
  -- the turnback at the mark has passed all segments
  have atMark : M.pathPoint i x = M.point i → e = false := fun h => by
    rcases Bool.eq_false_or_eq_true e with he | he
    · subst he
      simp only [IsPassState, if_true] at hst
      rw [← M.pathPoint_zero i] at h
      have := (M.pathPoint_inj i (i' := i) hst (y := 0) (by omega) h).2
      omega
    · exact he
  by_cases hm : (l, P) = M.point i
  · have hyi := name 0 (hm.trans (M.pathPoint_zero i).symm)
    rw [hm]
    by_cases ht : M.point i = M.pathPoint i x
    · have he := atMark ht.symm
      subst he
      cases hu : M.runsUp (M.point i) <;>
        simp [TangleMarking.straddleBelow, TangleMarking.straddleAbove, TangleMarking.markCup,
          TangleMarking.turnBelow, TangleMarking.turnAbove, splitPointWord, hu, ← ht, hyi]
    · cases hu : M.runsUp (M.point i) <;>
        simp [TangleMarking.straddleBelow, TangleMarking.straddleAbove, TangleMarking.markCup,
          TangleMarking.turnBelow, TangleMarking.turnAbove, splitPointWord, hu, ht, hyi]
  · constructor <;>
      cases hu : M.runsUp (l, P) <;>
      simp only [TangleMarking.straddleBelow, TangleMarking.straddleAbove, TangleMarking.markCup,
        TangleMarking.turnBelow, TangleMarking.turnAbove, splitPointWord, hu, hm, false_and,
        if_false, if_true, List.append_nil, List.nil_append, Bool.false_eq_true] <;>
      split_ifs with h <;> first | (simp; done) | simp [name x h.1]

variable (ha : a ≤ m' i)
include hcol hs ha

/-- **The junctions below the band are those of the straddled way.** -/
theorem lowerBundles_reached {l : ℕ} (hl : l ≤ j₀) :
    hs.lowerBundles l =
      M.straddleLower m i ((bif side then cableBase m' J else 0) + a) x e l := by
  set a' := (bif side then cableBase m' J else 0) + a
  have ha' : a' ≤ m i := by
    have := hcol (some i, true)
    cases side <;> simp [a', pushOffStrands, cabledWidth, cableBase] at this ⊢ <;> omega
  have hsite := F.isBandSite M hi ha'
  have hcfg := hsite.isCutConfig_straddle hst
  have hlT : l ≤ T.layers.length := hl.trans hs.lt.le
  rw [hs.lowerBundles_eq_lowerPieces (W := M.straddleBelow i a' x e) hl fun P y A B hy hA hB => ?_,
    (F.middle_reached M hi hcol hx hst hs).1]
  · simp only [TangleMarking.straddleLower, lowerPieces, hi,
      F.levelMultiplicities_reached M hcol hx hst hs hlT]
  obtain ⟨S₁, b₁, b₂, c₁⟩ := F.belowRows_reached M hcol hx hst hlT hy
  obtain ⟨S₂, g₁, g₂, c₂⟩ : ∃ S₂, (if l = j₀ then M.straddleMid m i x e else
      aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) l)[P]? = some S₂ ∧
      B = bundleRow m' i J side y S₂ ∧
      (S₂ = cableBase m y.1 ∨ y.1 = some i ∧ S₂ = cableBase m y.1 + 2) := by
    by_cases h : l = j₀
    · subst h
      obtain ⟨S, h₁, h₂, -, h₄⟩ := F.middleRows_reached M hi hcol hx hst hs hy
      rw [if_pos rfl] at hB
      exact ⟨S, by rw [if_pos rfl]; exact h₁, Option.some.inj (hB.symm.trans h₂), h₄⟩
    · obtain ⟨S, h₁, h₂, h₃⟩ := F.aboveRows_reached M hcol hx hst hlT hy
      rw [if_neg h] at hB
      exact ⟨S, by rw [if_neg h]; exact h₁, Option.some.inj (hB.symm.trans h₂), h₃⟩
  obtain rfl := Option.some.inj (hA.symm.trans b₂)
  subst g₂
  have e₁ : cableBase m y.1 ≤ S₁ := by rcases c₁ with h | ⟨-, h⟩ <;> omega
  have e₂ : cableBase m y.1 ≤ S₂ := by rcases c₂ with h | ⟨-, h⟩ <;> omega
  rw [sum_bundleRow hcol e₁, sum_bundleRow hcol e₂]
  refine pointPiece_bundleRow hcol ha c₁ c₂ (straddle_word M hx hst hy a').1 ?_
  exact (hcfg.lower l (by rw [hi]; exact hl)).2.2 P y S₁ S₂ hy b₁ (by rw [hi]; exact g₁)

/-- **The junctions above the band are those of the straddled way.** -/
theorem upperBundles_reached {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length) :
    hs.upperBundles l =
      M.straddleUpper m i ((bif side then cableBase m' J else 0) + a) x e l := by
  set a' := (bif side then cableBase m' J else 0) + a
  have ha' : a' ≤ m i := by
    have := hcol (some i, true)
    cases side <;> simp [a', pushOffStrands, cabledWidth, cableBase] at this ⊢ <;> omega
  have hsite := F.isBandSite M hi ha'
  have hcfg := hsite.isCutConfig_straddle hst
  obtain ⟨hmid, hMu⟩ := F.middle_reached M hi hcol hx hst hs
  rw [hs.upperBundles_eq_upperPieces (W := M.straddleAbove i a' x e) hlT
    fun P y A B hy hA hB => ?_, hMu, hmid]
  · simp only [TangleMarking.straddleUpper, upperPieces, hi,
      F.levelMultiplicities_reached M hcol hx hst hs hlT]
  obtain ⟨S₂, b₁, b₂, c₂⟩ := F.aboveRows_reached M hcol hx hst hlT hy
  obtain ⟨S₁, g₁, g₂, c₁⟩ : ∃ S₁, (if l = j₀ then M.straddleMid m i x e else
      belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i x) l)[P]? = some S₁ ∧
      A = bundleRow m' i J side y S₁ ∧
      (S₁ = cableBase m y.1 ∨ y.1 = some i ∧ S₁ = cableBase m y.1 + 2) := by
    by_cases h : l = j₀
    · subst h
      obtain ⟨S, h₁, -, h₃, h₄⟩ := F.middleRows_reached M hi hcol hx hst hs hy
      rw [if_pos rfl] at hA
      exact ⟨S, by rw [if_pos rfl]; exact h₁, Option.some.inj (hA.symm.trans h₃), h₄⟩
    · obtain ⟨S, h₁, h₂, h₃⟩ := F.belowRows_reached M hcol hx hst hlT hy
      rw [if_neg h] at hA
      exact ⟨S, by rw [if_neg h]; exact h₁, Option.some.inj (hA.symm.trans h₂), h₃⟩
  obtain rfl := Option.some.inj (hB.symm.trans b₂)
  subst g₂
  have e₁ : cableBase m y.1 ≤ S₁ := by rcases c₁ with h | ⟨-, h⟩ <;> omega
  have e₂ : cableBase m y.1 ≤ S₂ := by rcases c₂ with h | ⟨-, h⟩ <;> omega
  rw [sum_bundleRow hcol e₁, sum_bundleRow hcol e₂]
  refine pointPiece_bundleRow hcol ha c₁ c₂ (straddle_word M hx hst hy a').2 ?_
  exact (hcfg.upper l (by rw [hi]; exact hl) hlT).2.2 P y S₁ S₂ hy (by rw [hi]; exact g₁) b₁

end BandFrame

end FoamCat

end
