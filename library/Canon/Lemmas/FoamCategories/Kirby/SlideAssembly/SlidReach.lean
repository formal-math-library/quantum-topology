/-
The segments of a band sum that an annulus of the slid component has reached.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBlock
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedSteps

/-!
# The segments reached on the slid component

An annulus of the slid component `c` of a band sum goes over the pieces of `c`, over one turn of
the band, over the pieces of the parallel of `i` and over the other turn.  When it stands at the
end of a chain or of a bridge it has reached the chains of some segments of the diagram, the
bridges at some points of the level of the band and some of the two turns, and this determines
the multiplicities of the state below it.

## Main definitions

* `FoamCat.slidLane`: the parallel that belongs to the slid component.
* `FoamCat.passedPieces`: the pieces passed.
* `FoamCat.markPieces`, `FoamCat.detourPieces`: the segments reached in the two phases.
* `FoamCat.BandFrame.IsSlidReach`: what a list of reached segments contains.

## Main results

* `FoamCat.BandFrame.IsSlidReach.exists_state`: **the states**.
* `FoamCat.BandFrame.isSlidReach_mark`, `FoamCat.BandFrame.isSlidReach_detour`: the two phases.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- The parallel of a component that belongs to the slid component. -/
def slidLane (i : Fin r) (side : Bool) (n : Option (Fin r)) : ℕ :=
  if n = some i then bif side then 0 else 1 else 0

/-- The pieces of the first `x` segments of `p`: chains and bridges, the last bridge if `e`. -/
def passedPieces (chain bridge : ℕ × ℕ → List (ℕ × ℕ)) (p : List (ℕ × ℕ)) (x : ℕ) (e : Bool) :
    List (ℕ × ℕ) :=
  if e then (p.take x).flatMap fun s => chain s ++ bridge s
  else (p.take (x - 1)).flatMap (fun s => chain s ++ bridge s) ++ (p[x - 1]?).elim [] chain

section Passed

variable {chain bridge : ℕ × ℕ → List (ℕ × ℕ)} {p : List (ℕ × ℕ)} {x : ℕ} {e : Bool}

/-- The segments of the pieces passed. -/
theorem mem_passedPieces (hst : IsPassState p.length x e) {t : ℕ × ℕ} :
    t ∈ passedPieces chain bridge p x e ↔ ∃ q, ∃ hq : q < p.length,
      (q < x ∧ t ∈ chain p[q]) ∨ (q + 1 < (if e then x + 1 else x) ∧ t ∈ bridge p[q]) := by
  cases e with
  | true =>
    simp only [passedPieces, if_true, List.mem_flatMap, List.mem_take_iff_getElem,
      List.mem_append]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h | h⟩
      exacts [⟨q, by omega, .inl ⟨by omega, h⟩⟩, ⟨q, by omega, .inr ⟨by omega, h⟩⟩]
    · rintro ⟨q, hq, ⟨h', h⟩ | ⟨h', h⟩⟩
      exacts [⟨_, ⟨q, by omega, rfl⟩, .inl h⟩, ⟨_, ⟨q, by omega, rfl⟩, .inr h⟩]
  | false =>
    have hx : x - 1 < p.length := by simp [IsPassState] at hst; omega
    have hx₁ : 1 ≤ x := by simp [IsPassState] at hst; omega
    simp only [passedPieces, Bool.false_eq_true, if_false, List.getElem?_eq_getElem hx,
      Option.elim_some, List.mem_append, List.mem_flatMap, List.mem_take_iff_getElem]
    constructor
    · rintro (⟨_, ⟨q, hq, rfl⟩, h | h⟩ | h)
      exacts [⟨q, by omega, .inl ⟨by omega, h⟩⟩, ⟨q, by omega, .inr ⟨by omega, h⟩⟩,
        ⟨x - 1, hx, .inl ⟨by omega, h⟩⟩]
    · rintro ⟨q, hq, ⟨h', h⟩ | ⟨h', h⟩⟩
      · rcases (show q < x - 1 ∨ q = x - 1 by omega) with hq' | rfl
        exacts [.inl ⟨_, ⟨q, by omega, rfl⟩, .inl h⟩, .inr h]
      · exact .inl ⟨_, ⟨q, by omega, rfl⟩, .inr h⟩

/-- **The pieces grow by a chain and by a bridge.** -/
theorem passedPieces_succ (hx : x < p.length) :
    passedPieces chain bridge p (x + 1) false = passedPieces chain bridge p x true ++ chain p[x] ∧
      passedPieces chain bridge p (x + 1) true =
        passedPieces chain bridge p (x + 1) false ++ bridge p[x] := by
  simp only [passedPieces, Nat.add_sub_cancel, Bool.false_eq_true, if_false, if_true,
    List.getElem?_eq_getElem hx, Option.elim_some]
  refine ⟨trivial, ?_⟩
  rw [List.take_succ_eq_append_getElem hx]
  simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]

/-- The pieces passed begin all pieces. -/
theorem passedPieces_prefix (hst : IsPassState p.length x e) :
    passedPieces chain bridge p x e <+: p.flatMap fun s => chain s ++ bridge s := by
  cases e with
  | true =>
    refine ⟨(p.drop x).flatMap fun s => chain s ++ bridge s, ?_⟩
    simp only [passedPieces, if_true, ← List.flatMap_append, List.take_append_drop]
  | false =>
    have hx : x - 1 < p.length := by simp [IsPassState] at hst; omega
    refine ⟨bridge p[x - 1] ++ (p.drop (x - 1 + 1)).flatMap fun s => chain s ++ bridge s, ?_⟩
    conv_rhs => rw [← List.take_append_drop (x - 1) p, List.drop_eq_getElem_cons hx]
    simp only [passedPieces, Bool.false_eq_true, if_false, List.getElem?_eq_getElem hx,
      Option.elim_some, List.flatMap_append, List.flatMap_cons, List.append_assoc]

end Passed

variable {T T' : FramedTangle r u v}

/-- The points where a turnback of `k` in the state `(x, e)` has crossed a level. -/
def TangleMarking.reachedPoints (M : TangleMarking T) (k : Fin r) (x : ℕ) (e : Bool) :
    List (ℕ × ℕ) :=
  (List.range' 1 ((if e then x + 1 else x) - 1)).map (M.pathPoint k)

/-- The segments reached on the pieces of the slid component. -/
def markPieces (M : TangleMarking T) (i c : Fin r) (side : Bool) (j₀ d : ℕ)
    (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (x : ℕ) (e : Bool) : List (ℕ × ℕ) :=
  passedPieces (fun s => path s 0)
    (laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d 0))
    (M.path c) x e

/-- The segments reached on the pieces of the parallel: all of the slid component, the first turn
of the band, and some pieces. -/
def detourPieces (M : TangleMarking T) (i c : Fin r) (side : Bool) (j₀ d : ℕ)
    (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (z : TangleStrand r) (y : ℕ) (e : Bool) :
    List (ℕ × ℕ) :=
  markPieces M i c side j₀ d path (M.path c).length false ++
    (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + (if z.2 then 0 else 1), d) ::
      passedPieces (fun s => path s (bif side then 0 else 1))
        (laneBridge T.layers j₀
          (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
            (bif side then 0 else 1))) (M.path i) y e

/-- A segment of a layer is known from one of its ends. -/
theorem segment_eq_of_end {ls : List (TangleLayer r)} {b t t' : ℕ} {σ σ' : Segment r}
    (h : segmentAt ls (b, t) = some σ) (h' : segmentAt ls (b, t') = some σ') {Q : ℕ × ℕ}
    (hQ : σ.tail = Q ∨ σ.head = Q) (hQ' : σ'.tail = Q ∨ σ'.head = Q) : t = t' := by
  obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 h
  obtain ⟨l', hl', hσ'⟩ := segmentAt_eq_some.1 h'
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  rcases ((isEnd_layerSegments hσ).1 Q).1 hQ with ⟨e₁, g⟩ | ⟨e₁, g⟩ <;>
    rcases ((isEnd_layerSegments hσ').1 Q).1 hQ' with ⟨e₂, g'⟩ | ⟨e₂, g'⟩ <;>
    first | exact Option.some.inj (g.symm.trans g') | omega

/-- **Every place of the parallels is a place at a point.** -/
theorem exists_flatPlace {D : TangleStrand r → List (TangleStrand r)} :
    ∀ {w : List (TangleStrand r)} {n : ℕ}, n < (w.flatMap D).length →
      ∃ P, ∃ hP : P < w.length, ∃ a < (D w[P]).length, n = flatPlace D w P a
  | [], n, h => by simp at h
  | x :: w, n, h => by
    by_cases hx : n < (D x).length
    · exact ⟨0, by simp, n, hx, by simp [flatPlace]⟩
    · obtain ⟨P, hP, a, ha, e⟩ := exists_flatPlace (D := D) (w := w) (n := n - (D x).length)
        (by simp only [List.flatMap_cons, List.length_append] at h; omega)
      exact ⟨P + 1, by simpa using hP, a, by simpa using ha, by rw [flatPlace_succ, ← e]; omega⟩

namespace BandFrame

variable {i c : Fin r} {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)

/-- **What an annulus of the slid component has reached**: the chains over `S`, the bridges at
`Q`, the lower turn if `α`, the upper if `β`. -/
structure IsSlidReach (_ : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ
    placeY) (Js S Q : List (ℕ × ℕ)) (α β : Bool) : Prop where
  /-- All are segments of the slid component. -/
  name : ∀ t ∈ Js, ∃ τ, segmentAt T'.layers t = some τ ∧ τ.strand.1 = some c
  /-- The chains reached. -/
  chain : ∀ s σ, segmentAt T.layers s = some σ → (σ.strand.1 = some c ∨ σ.strand.1 = some i) →
    ∀ t ∈ path s (slidLane i side σ.strand.1), (t ∈ Js ↔ s ∈ S)
  /-- The bridges reached. -/
  column : ∀ P y, (levelWord u T.layers j₀)[P]? = some y → (y.1 = some c ∨ y.1 = some i) →
    P ≠ posZ → P ≠ posW →
    ∀ t ∈ bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d (slidLane i side y.1)
        (j₀, P), (t ∈ Js ↔ (j₀, P) ∈ Q)
  /-- The lower turn. -/
  cap : ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, d) ∈ Js ↔ α = true
  /-- The upper turn. -/
  cup : ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, d) ∈ Js ↔ β = true

include F

/-- The components are different. -/
theorem slid_ne' : c ≠ i := fun e => F.slid_ne (by rw [e])

/-- **The parallel of the slid component.** -/
theorem slid_lane {y z₀ : TangleStrand r} {k : ℕ} (hk : k < ((pushOffStrands i (some c) side false)
    y).length)
    (hz : ((pushOffStrands i (some c) side false) y)[laneIndex
        ((pushOffStrands i (some c) side false) y).length y.2 k]? = some z₀) :
    z₀.1 = some c ↔ (y.1 = some c ∨ y.1 = some i) ∧ k = slidLane i side y.1 := by
  have hne := F.slid_ne'
  obtain ⟨n, b⟩ := y
  by_cases h : n = some i
  · subst h
    have hk' : k = 0 ∨ k = 1 := by
      cases b <;> cases side <;> simp [pushOffStrands] at hk <;> omega
    rcases hk' with rfl | rfl <;> cases b <;> cases side <;>
      simp [pushOffStrands, laneIndex, slidLane] at hz ⊢ <;> simp [← hz, Ne.symm hne]
  · have hk' : k = 0 := by simp [pushOffStrands, h] at hk; omega
    subst hk'
    cases b <;> simp [pushOffStrands, laneIndex, slidLane, h] at hz ⊢ <;> simp [← hz]

/-- The parallel of the slid component is one of the parallels. -/
theorem slidLane_spec {y : TangleStrand r} (hy : y.1 = some c ∨ y.1 = some i) :
    slidLane i side y.1 < ((pushOffStrands i (some c) side false) y).length ∧
      ((pushOffStrands i (some c) side false) y)[laneIndex ((pushOffStrands i (some c) side false)
          y).length y.2 (slidLane i side y.1)]? = some (some c, y.2) := by
  rcases hy with h | h
  · simpa [slidLane, h, F.slid_ne', Ne.symm F.slid_ne'] using
      pushOff_other (i := i) (c := some c) (side := side) (flip := false)
        (show (some c : Option (Fin r)) ≠ some i from F.slid_ne) h
  · simpa [slidLane, h] using pushOff_push (c := some c) (side := side) (flip := false) h

/-- The place of a parallel at the level of the band is a turn at the two bundles only. -/
theorem lanePlace_slid {P : ℕ} {y : TangleStrand r} (hy : (levelWord u T.layers j₀)[P]? = some y)
    (hyc : y.1 = some c ∨ y.1 = some i) :
    let n := lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P (slidLane
        i side y.1)
    ((P = posZ ∨ P = posW) → n = placeZ ∨ n = placeY) ∧
      (P ≠ posZ → P ≠ posW → n ≠ d ∧ n ≠ d + 1) := by
  intro n
  refine ⟨?_, fun hz hw => ?_⟩
  · rintro (rfl | rfl)
    · obtain rfl := Option.some.inj (hy.symm.trans F.z_at)
      exact .inl (by simp [n, slidLane, F.z_eq, F.slid_ne, F.placeZ_eq])
    · obtain rfl := Option.some.inj (hy.symm.trans F.w_at)
      exact .inr (by simp [n, slidLane, F.w_eq, F.placeY_eq])
  · refine F.lanePlace_ne (c := some c) (c₀ := y.1) (a := slidLane i side y.1) (f := false)
      (fun x hx => ?_) (b := y.2) hy (fun h => hz h.1) fun h => hw h.1
    have := F.slidLane_spec (y := x) (by rw [hx]; exact hyc)
    rw [hx] at this
    simpa using this

/-- The parallels at a point together, the slid one two more if `g`. -/
theorem sum_slid {m m' : Fin r → ℕ} {g : ℕ → ℕ} (hcol : ∀ y : TangleStrand r, cableBase m y.1 =
      cabledWidth (cableBase m') ((pushOffStrands i (some c) side false) y)) {y : TangleStrand r}
          {p : Prop} [Decidable p]
    (hg : ∀ k z₀, k < ((pushOffStrands i (some c) side false) y).length →
        ((pushOffStrands i (some c) side false) y)[laneIndex
        ((pushOffStrands i (some c) side false) y).length y.2 k]? = some z₀ →
      g k = cableBase m' z₀.1 + if z₀.1 = some c ∧ p then 2 else 0) :
    (laneRow (pushOffStrands i (some c) side false) g y).sum =
      cableBase m y.1 + if (y.1 = some c ∨ y.1 = some i) ∧ p then 2 else 0 := by
  have g' : ∀ k (hk : k < ((pushOffStrands i (some c) side false) y).length), g k =
      cableBase m' (((pushOffStrands i (some c) side false) y)[laneIndex
          ((pushOffStrands i (some c) side false) y).length y.2 k]'(laneIndex_lt _ hk)).1 +
        if (((pushOffStrands i (some c) side false) y)[laneIndex
            ((pushOffStrands i (some c) side false) y).length y.2 k]'(laneIndex_lt _ hk)).1 = some
            c ∧ p then 2
        else 0 :=
    fun k hk => hg k _ hk (List.getElem?_eq_getElem _)
  clear hg
  have hne := F.slid_ne'
  have hm := hcol y
  obtain ⟨n, b⟩ := y
  rw [laneRow_sum]
  by_cases h : n = some i
  · subst h
    cases b <;> cases side <;>
      (have g0 := g' 0 (by simp [pushOffStrands])
       have g1 := g' 1 (by simp [pushOffStrands])
       simp [pushOffStrands, cabledWidth, laneIndex, List.range_succ, cableBase,
         Ne.symm hne] at g0 g1 hm ⊢
       rw [g0, g1]
       omega)
  · cases b <;>
      (have g0 := g' 0 (by simp [pushOffStrands, h])
       simp [pushOffStrands, cabledWidth, laneIndex, h] at g0 hm ⊢
       rw [g0]
       omega)

namespace IsSlidReach

variable {F}
variable {Js S Q : List (ℕ × ℕ)} {α β : Bool} (hR : F.IsSlidReach Js S Q α β)
  {m m' : Fin r → ℕ}

include hR

/-- The segments of a chain are reached together. -/
theorem chain_mem {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers s = some σ) {k : ℕ}
    (hk : k < ((pushOffStrands i (some c) side false) σ.strand).length) {t : ℕ × ℕ} (ht : t ∈ path
        s k) :
    t ∈ Js ↔ (σ.strand.1 = some c ∨ σ.strand.1 = some i) ∧ k = slidLane i side σ.strand.1 ∧
      s ∈ S := by
  obtain ⟨z₀, hz⟩ : ∃ z₀, ((pushOffStrands i (some c) side false) σ.strand)[laneIndex
      ((pushOffStrands i (some c) side false) σ.strand).length σ.strand.2 k]? = some z₀ :=
    ⟨_, List.getElem?_eq_getElem (laneIndex_lt _ hk)⟩
  have hj := F.lanes.joins s σ hσ k z₀ hk hz
  obtain ⟨τ, hτ, hc⟩ := hj.exists_segmentAt ht
  constructor
  · intro h
    obtain ⟨τ', hτ', e⟩ := hR.name t h
    obtain rfl := Option.some.inj (hτ.symm.trans hτ')
    obtain ⟨hn, rfl⟩ := (F.slid_lane hk hz).1 (hc.symm.trans e)
    exact ⟨hn, rfl, (hR.chain s σ hσ hn t ht).1 h⟩
  · rintro ⟨hn, rfl, hs⟩
    exact (hR.chain s σ hσ hn t ht).2 hs

/-- The multiplicity of a chain. -/
theorem chainMultiplicity_eq {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers s = some σ)
    {k : ℕ} {z₀ : TangleStrand r} (hk : k < ((pushOffStrands i (some c) side false)
        σ.strand).length)
    (hz : ((pushOffStrands i (some c) side false) σ.strand)[laneIndex
        ((pushOffStrands i (some c) side false) σ.strand).length σ.strand.2 k]? = some z₀) :
    chainMultiplicity path (grownMultiplicity T'.layers m' Js) s k =
      cableBase m' z₀.1 + if z₀.1 = some c ∧ s ∈ S then 2 else 0 := by
  have hj := F.lanes.joins s σ hσ k z₀ hk hz
  obtain ⟨t, q, et⟩ := List.exists_cons_of_ne_nil hj.ne_nil
  have ht : t ∈ path s k := by simp [et]
  obtain ⟨τ, hτ, hc⟩ := hj.exists_segmentAt ht
  simp only [chainMultiplicity, et, List.head?_cons, Option.elim_some, grownMultiplicity_eq hτ,
    hc, hR.chain_mem hσ hk ht, F.slid_lane hk hz, and_assoc]

/-- **The multiplicities at the two sides of the band.** -/
theorem slot {mid : List (TangleLayer r)}
    (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock
        (pushOffStrands i (some c) side false)) ++ mid ++
      (T.layers.drop j₀).flatMap (laneBlock (pushOffStrands i (some c) side false)))
    (hmid : mid.length = 2) {P k : ℕ} {y z₀ : TangleStrand r}
    (hy : (levelWord u T.layers j₀)[P]? = some y) (hk : k < ((pushOffStrands i (some c) side false)
        y).length)
    (hz : ((pushOffStrands i (some c) side false) y)[laneIndex
        ((pushOffStrands i (some c) side false) y).length y.2 k]? = some z₀) :
    let n := lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P k
    (aboveMultiplicities u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Js)
        ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀))[n]? = some (cableBase
            m' z₀.1 +
      if z₀.1 = some c ∧ (if P = posZ ∨ P = posW then α = true else (j₀, P) ∈ Q) then 2 else 0) ∧
    (belowMultiplicities u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Js)
        ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 2))[n]? = some
            (cableBase m' z₀.1 +
      if z₀.1 = some c ∧ (if P = posZ ∨ P = posW then β = true else (j₀, P) ∈ Q) then 2
        else 0) := by
  intro n
  have hj₀ : j₀ < T.layers.length := (levelWord_name_inner T F.w_at F.w_eq).2
  obtain ⟨lev₀, lev₂⟩ := levelWord_pushedLevels (isDoubling_pushOffStrands i (some c) side false)
    (fun b => by simp [pushOffStrands]) hlayers hj₀ (l := j₀)
  have hn : ((levelWord u T.layers j₀).flatMap (pushOffStrands i (some c) side false))[n]? = some
      z₀ := by
    simp only [n, lanePlace_eq hy]
    exact (getElem?_flatMap_flatPlace hy (laneIndex_lt _ hk)).trans hz
  obtain ⟨pre, post, x₁, x₂, -, -, -, h₁, h₂⟩ := F.exists_bandLayers
  obtain ⟨t₀, τ₀, ht₀, hτ₀, e₀, hend₀⟩ := (exists_segment_of_slots (k := n) h₁).1 _ rfl z₀
    (by rw [← (levelWord_eq T'.isPath).1 _ _ h₁, lev₀ le_rfl]; exact hn)
  obtain ⟨t₁, τ₁, ht₁, hτ₁, e₁, hend₁⟩ := (exists_segment_of_slots (k := n) h₂).2 _ rfl z₀
    (by
      have h' := lev₂ le_rfl hj₀.le
      rw [hmid] at h'
      rw [← h'] at hn
      simpa [levelWord, h₂] using hn)
  -- membership at the two segments
  have key : (z₀.1 = some c ∧ (if P = posZ ∨ P = posW then α = true else (j₀, P) ∈ Q) ↔
      ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, t₀) ∈ Js) ∧
      (z₀.1 = some c ∧ (if P = posZ ∨ P = posW then β = true else (j₀, P) ∈ Q) ↔
      ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, t₁) ∈ Js) := by
    by_cases hc : z₀.1 = some c
    swap
    · have off : ∀ {t τ}, segmentAt T'.layers t = some τ → τ.strand.1 = z₀.1 → t ∉ Js :=
        fun {t τ} hτ e ht => by
          obtain ⟨τ', hτ', e'⟩ := hR.name t ht
          exact hc (by rw [← e, Option.some.inj (hτ.symm.trans hτ'), e'])
      simp [hc, off hτ₀ e₀, off hτ₁ e₁]
    obtain ⟨hyc, rfl⟩ := (F.slid_lane hk hz).1 hc
    obtain ⟨hturn, hoff⟩ := F.lanePlace_slid hy hyc
    simp only [hc, true_and]
    by_cases hP : P = posZ ∨ P = posW
    · simp only [hP, if_true]
      obtain ⟨σ, hσ, q⟩ := (show ∃ σ, segmentAt T'.layers
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, d) = some σ ∧
          (σ.tail = ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, n) ∨ σ.head
              = ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, n)) by
        rcases hturn hP with e | e <;> rw [show n = _ from e]
        exacts [Joins.exists_first F.cap, Joins.exists_final (q := []) F.cap])
      obtain ⟨σ', hσ', q'⟩ := (show ∃ σ, segmentAt T'.layers
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, d) = some σ ∧
          (σ.tail = ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 2, n) ∨
              σ.head = ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 2, n)) by
        rcases hturn hP with e | e <;> rw [show n = _ from e]
        exacts [Joins.exists_final (q := []) F.cup, Joins.exists_first F.cup])
      obtain rfl := segment_eq_of_end hτ₀ hσ hend₀ q
      obtain rfl := segment_eq_of_end hτ₁ hσ' hend₁ q'
      exact ⟨hR.cap.symm, hR.cup.symm⟩
    · simp only [hP, if_false]
      rw [not_or] at hP
      obtain ⟨n₁, n₂⟩ := hoff hP.1 hP.2
      have hcol := F.columns n z₀ hn n₁ n₂
      obtain ⟨σ, hσ, q⟩ := Joins.exists_first hcol
      obtain ⟨σ', hσ', q'⟩ := Joins.exists_final (q := [_]) hcol
      obtain rfl := segment_eq_of_end hτ₀ hσ hend₀ q
      obtain rfl := segment_eq_of_end hτ₁ hσ' hend₁ q'
      constructor <;>
        refine (hR.column P y hy hyc hP.1 hP.2 _ ?_).symm <;>
        simp only [bandColumn] <;> rw [if_neg (not_or.2 ⟨n₁, n₂⟩)] <;> simp [n]
  constructor
  · simp only [aboveMultiplicities, h₁, Option.elim_some, List.getElem?_map, ht₀, Option.map_some,
      grownMultiplicity_eq hτ₀, e₀, key.1]
  · simp only [belowMultiplicities, h₂, Option.elim_some, List.getElem?_map, ht₁, Option.map_some,
      grownMultiplicity_eq hτ₁, e₁, key.2]

/-- **The two layers of the band carry alike off the turns.** -/
theorem grown_band (m' : Fin r → ℕ) {t : ℕ} (ht : t ≠ d) :
    grownMultiplicity T'.layers m' Js
        ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, t) =
      grownMultiplicity T'.layers m' Js
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, t) := by
  obtain ⟨mid, hmid, -, hlayers⟩ := F.layers
  obtain ⟨pre, post, x₁, x₂, hd, -, -, h₁, h₂⟩ := F.exists_bandLayers
  subst hd
  have hj₀ : j₀ < T.layers.length := (levelWord_name_inner T F.w_at F.w_eq).2
  obtain ⟨lev₀, -⟩ := levelWord_pushedLevels (isDoubling_pushOffStrands i (some c) side false)
    (fun b => by simp [pushOffStrands]) hlayers hj₀ (l := j₀)
  set n := if t < pre.length then t else t + 1 with hn
  by_cases hlt : t < pre.length + 1 + post.length
  swap
  · have none₁ : segmentAt T'.layers ((blockBottom (pushOffStrands i (some c) side false) T.layers)
      j₀, t) = none ∧
        segmentAt T'.layers ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1,
            t) = none := by
      simp [segmentAt, h₁, h₂, layerSegments, Piece.cap, Piece.cup]
      omega
    have off : ∀ {s}, segmentAt T'.layers s = none → s ∉ Js := fun {s} e h => by
      obtain ⟨τ, hτ, -⟩ := hR.name s h
      simp [e] at hτ
    simp [grownMultiplicity, segmentBase, none₁, off none₁.1, off none₁.2]
  have hlev : ((levelWord u T.layers j₀).flatMap (pushOffStrands i (some c) side false)).length =
      pre.length + 2 + post.length := by
    rw [← lev₀ le_rfl, (levelWord_eq T'.isPath).1 _ _ h₁]
    simp [Layer.dom, Piece.cap, Piece.dom]
    omega
  obtain ⟨P, hP, a, ha, ea⟩ : ∃ P, ∃ hP : P < (levelWord u T.layers j₀).length,
      ∃ a < ((pushOffStrands i (some c) side false) ((levelWord u T.layers j₀)[P])).length,
        n = flatPlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P a :=
    exists_flatPlace (by rw [hlev, hn]; split_ifs <;> omega)
  have hy := List.getElem?_eq_getElem hP
  set y := (levelWord u T.layers j₀)[P]
  obtain ⟨k, hk, rfl⟩ : ∃ k < ((pushOffStrands i (some c) side false) y).length, laneIndex
      ((pushOffStrands i (some c) side false) y).length y.2 k = a :=
    ⟨laneIndex ((pushOffStrands i (some c) side false) y).length y.2 a, laneIndex_lt _ ha,
        laneIndex_laneIndex _ ha⟩
  obtain ⟨s₁, s₂⟩ := hR.slot (m' := m') hlayers hmid hy hk
    (List.getElem?_eq_getElem (laneIndex_lt _ hk))
  rw [← lanePlace_eq hy] at ea
  rw [← ea] at s₁ s₂
  have b₁ : (bottomSlots ((pre, .cap x₁, post) : TangleLayer r))[n]? = some t := by
    simp only [bottomSlots, Piece.cap]
    rw [getElem?_doubleSlots]
    simp only [hn]
    split_ifs <;> omega
  have b₂ : (topSlots ((pre, .cup x₂, post) : TangleLayer r))[n]? = some t := by
    simp only [topSlots, Piece.cup]
    rw [getElem?_doubleSlots]
    simp only [hn]
    split_ifs <;> omega
  simp only [aboveMultiplicities, h₁, Option.elim_some, List.getElem?_map, b₁, Option.map_some,
    Option.some.injEq] at s₁
  simp only [belowMultiplicities, h₂, Option.elim_some, List.getElem?_map, b₂, Option.map_some,
    Option.some.injEq] at s₂
  rw [s₁, s₂]
  congr 1
  refine if_congr ?_ rfl rfl
  refine and_congr_right fun hc => ?_
  obtain ⟨hyc, rfl⟩ := (F.slid_lane hk (List.getElem?_eq_getElem (laneIndex_lt _ hk))).1 hc
  by_cases hP : P = posZ ∨ P = posW
  · have := (F.lanePlace_slid hy hyc).1 hP
    rw [← ea, hn] at this
    rcases F.places with e | e <;> split_ifs at this <;> omega
  · simp only [hP, if_false]

/-- The turns carry. -/
theorem grown_turns (m' : Fin r → ℕ) :
    grownMultiplicity T'.layers m' Js
        ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, d) =
        cableBase m' (some c) + (if α then 2 else 0) ∧
      grownMultiplicity T'.layers m' Js
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, d) =
        cableBase m' (some c) + (if β then 2 else 0) := by
  obtain ⟨pre, post, x₁, x₂, hd, hx₁, hx₂, h₁, h₂⟩ := F.exists_bandLayers
  subst hd
  constructor
  · rw [grownMultiplicity_eq (σ := Segment.ofUpward x₁ _ _)
      (by simp [segmentAt, h₁, layerSegments, Piece.cap, List.getElem?_append]; rfl)]
    simp [strand_ofUpward, hx₁, hR.cap]
  · rw [grownMultiplicity_eq (σ := Segment.ofUpward x₂ _ _)
      (by simp [segmentAt, h₂, layerSegments, Piece.cup, List.getElem?_append]; rfl)]
    simp [strand_ofUpward, hx₂, hR.cup]

/-- **The states**: a segment carries its parallels together, and next to the band the bundles
show the bridges and turns reached. -/
theorem exists_state
    (hcol : ∀ y : TangleStrand r, cableBase m y.1 = cabledWidth (cableBase m')
        ((pushOffStrands i (some c) side false) y))
    {a : ℕ} (ha : a ≤ m' c) {mid : List (TangleLayer r)}
    (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock
        (pushOffStrands i (some c) side false)) ++ mid ++
      (T.layers.drop j₀).flatMap (laneBlock (pushOffStrands i (some c) side false)))
    {qf : ℕ → ℤ}
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k → k < (laneBlock
        (pushOffStrands i (some c) side false) L).length →
      qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ mid.length l + k) = 0)
    {ν : ℕ × ℕ → ℕ}
    (hν : ∀ s σ, segmentAt T.layers s = some σ → ν s = cableBase m σ.strand.1 +
      if (σ.strand.1 = some c ∨ σ.strand.1 = some i) ∧ s ∈ S then 2 else 0) :
    ∃ Ml Mu, IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
        (grownMultiplicity T'.layers m' Js) a qf
        (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path (grownMultiplicity
            T'.layers m' Js)) ν
        (fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l)) (fun l =>
            qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2)) Ml Mu ∧
      ∀ P y, (levelWord u T.layers j₀)[P]? = some y →
        (Ml.map List.sum)[P]? = some (cableBase m y.1 +
          if (y.1 = some c ∨ y.1 = some i) ∧
            (if P = posZ ∨ P = posW then α = true else (j₀, P) ∈ Q) then 2 else 0) ∧
        (Mu.map List.sum)[P]? = some (cableBase m y.1 +
          if (y.1 = some c ∨ y.1 = some i) ∧
            (if P = posZ ∨ P = posW then β = true else (j₀, P) ∈ Q) then 2 else 0) := by
  obtain ⟨mid₂, h2, heven, hT'⟩ := F.layers
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hlayers.symm.trans hT'))
  obtain ⟨hpos, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  obtain ⟨Ml, Mu, hs⟩ := (h2 ▸ F.lanes : IsPushedLanes (pushOffStrands i (some c) side false) u
      T.layers T'.layers j₀ mid.length
      path).exists_laneState (T := T) (T' := T') (m := m) (m' := m') (Js := Js) (a := a)
    (qf := qf) (q := fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l))
        (q' := fun l => qf ((blockBottom (pushOffStrands i (some c) side false) T.layers) l + 2))
        (ν := ν)
    (isDoubling_pushOffStrands i (some c) side false) (fun b => by simp [pushOffStrands]) hlayers
    (List.ne_nil_of_length_pos (by omega)) (heven _) hpos hlt (fun y => by rw [hcol])
    (carriesPairs_of_name ha fun t ht σ hσ => by
      obtain ⟨τ, hτ, e⟩ := hR.name t ht
      rwa [Option.some.inj (hσ.symm.trans hτ)])
    (fun s σ k hσ hk t ht t' ht' h => (hR.chain_mem hσ hk ht').2 ((hR.chain_mem hσ hk ht).1 h))
    hinside (fun _ _ => rfl) (fun l _ _ => by rw [h2]) fun s σ hσ => by
      rw [hν s σ hσ, chainTotal, hσ, Option.elim_some, ← laneRow_sum]
      exact F.sum_slid hcol fun k z₀ hk hz => hR.chainMultiplicity_eq hσ hk hz
  refine ⟨Ml, Mu, hs, fun P y hy => ⟨?_, ?_⟩⟩
  · rw [List.getElem?_map, getElem?_rows hs.above_lower.1 hy, Option.map_some, ← hs.above_lower.2]
    refine congrArg some (F.sum_slid hcol fun k z₀ hk hz => ?_)
    simp [List.getD, (hR.slot (m' := m') hlayers h2 hy hk hz).1]
  · rw [List.getElem?_map, getElem?_rows hs.below_upper.1 hy, Option.map_some, ← hs.below_upper.2,
      h2]
    refine congrArg some (F.sum_slid hcol fun k z₀ hk hz => ?_)
    simp [List.getD, (hR.slot (m' := m') hlayers h2 hy hk hz).2]

end IsSlidReach

/-- The pieces passed of the component `c` or of the parallel of `i`, read by membership. -/
theorem mem_passed_slid (M : TangleMarking T) {k : Fin r} (hk : k = c ∨ k = i) {x : ℕ} {e : Bool}
    (hst : IsPassState (M.path k).length x e) :
    let a := slidLane i side (some k)
    let p := passedPieces (fun s => path s a)
      (laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
          a)) (M.path k) x e
    (∀ t ∈ p, (∃ τ, segmentAt T'.layers t = some τ ∧ τ.strand.1 = some c) ∧
      t ≠ ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀, d) ∧ t ≠
          ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 1, d)) ∧
    (∀ s σ, segmentAt T.layers s = some σ → (σ.strand.1 = some c ∨ σ.strand.1 = some i) →
      ∀ t ∈ path s (slidLane i side σ.strand.1), (t ∈ p ↔ s ∈ (M.path k).take x)) ∧
    ∀ P y, (levelWord u T.layers j₀)[P]? = some y → (y.1 = some c ∨ y.1 = some i) →
      P ≠ posZ → P ≠ posW →
      ∀ t ∈ bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d (slidLane i side y.1)
          (j₀, P),
        (t ∈ p ↔ (j₀, P) ∈ M.reachedPoints k x e) := by
  intro a p
  have hname : ∀ {q : ℕ} (hq : q < (M.path k).length), ∃ σ, segmentAt T.layers (M.path k)[q] =
      some σ ∧ (σ.strand.1 = some c ∨ σ.strand.1 = some i) ∧ slidLane i side σ.strand.1 = a ∧
        σ.head = M.pathPoint k (q + 1) := fun hq => by
    obtain ⟨σ, hσ, hc, -, eh⟩ := M.exists_pathSegment k hq
    exact ⟨σ, hσ, by rcases hk with rfl | rfl <;> simp [hc], by rw [hc], eh⟩
  have level : ∀ {s : ℕ × ℕ} {σ : Segment r}, segmentAt T.layers s = some σ →
      (σ.strand.1 = some c ∨ σ.strand.1 = some i) →
      ∀ t ∈ path s (slidLane i side σ.strand.1), t.1 <
          (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ ∨
          (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 2 ≤ t.1 := by
    intro s σ hσ hn t ht
    obtain ⟨h1, h2⟩ := F.lanes.level s σ _ hσ (F.slidLane_spec hn).1 t ht
    by_cases hlt : s.1 < j₀
    · have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers (show s.1 + 1
        ≤ j₀ by omega)
      simp only [hlt, if_true] at h2
      omega
    · have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers
        (Nat.le_of_not_lt hlt)
      simp only [hlt, if_false] at h1
      omega
  -- a bridge passed
  have bridge : ∀ {q : ℕ} (hq : q < (M.path k).length) {t : ℕ × ℕ},
      t ∈ laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
          a) (M.path k)[q] →
      ∃ P y, M.pathPoint k (q + 1) = (j₀, P) ∧ (levelWord u T.layers j₀)[P]? = some y ∧
        (y.1 = some c ∨ y.1 = some i) ∧ slidLane i side y.1 = a ∧
        t ∈ bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d a (j₀, P) := by
    intro q hq t ht
    obtain ⟨σ, hσ, hn, hla, eh⟩ := hname hq
    obtain ⟨σ', hσ', hj, hcol⟩ := mem_laneBridge ht
    obtain rfl := Option.some.inj (hσ.symm.trans hσ')
    obtain ⟨-, b, hb, -⟩ := endStrand_level T.isPath hσ
    rw [hj] at hb
    have e₀ : σ.head = (j₀, σ.head.2) := Prod.ext hj rfl
    exact ⟨σ.head.2, (σ.strand.1, b), by rw [← eh]; exact e₀, hb, hn, hla, e₀ ▸ hcol⟩
  refine ⟨fun t ht => ?_, fun s σ hσ hn t ht => ?_, fun P y hy hyc hz hw t ht => ?_⟩
  · obtain ⟨q, hq, ⟨-, h⟩ | ⟨-, h⟩⟩ := (mem_passedPieces hst).1 ht
    · obtain ⟨σ, hσ, hn, hla, -⟩ := hname hq
      rw [← hla] at h
      have := level hσ hn t h
      exact ⟨(F.lanes.joins _ σ hσ _ _ (F.slidLane_spec hn).1
        (F.slidLane_spec hn).2).exists_segmentAt h, fun e' => by subst e'; simp at this,
        fun e' => by subst e'; simp at this⟩
    · obtain ⟨P, y, -, hy, hyc, hla, hcol⟩ := bridge hq h
      obtain ⟨n₁, n₂, -, eX⟩ := mem_bandColumn hcol
      have ne : t.2 ≠ d := by rw [eX]; simp only at n₁ n₂ ⊢; split_ifs <;> omega
      obtain ⟨hlt, hz₀⟩ := F.slidLane_spec hyc
      have hn := (getElem?_flatMap_flatPlace hy (laneIndex_lt _ hlt)).trans hz₀
      rw [← lanePlace_eq hy, hla] at hn
      have hj := F.columns _ _ hn n₁ n₂
      exact ⟨hj.exists_segmentAt (by simpa [bandColumn, n₁, n₂] using hcol),
        fun e' => ne (by rw [e']), fun e' => ne (by rw [e'])⟩
  · constructor
    · intro hp
      obtain ⟨q, hq, ⟨hqx, h⟩ | ⟨-, h⟩⟩ := (mem_passedPieces hst).1 hp
      · obtain ⟨σ', hσ', hn', hla, -⟩ := hname hq
        rw [← hla] at h
        obtain ⟨rfl, -⟩ := F.lanes.unique _ _ _ _ _ _ hσ (F.slidLane_spec hn).1 hσ'
          (F.slidLane_spec hn').1 t ht h
        exact List.mem_take_iff_getElem.2 ⟨q, by omega, rfl⟩
      · obtain ⟨P, y, -, -, -, -, hcol⟩ := bridge hq h
        obtain ⟨-, -, hb, -⟩ := mem_bandColumn hcol
        have := level hσ hn t ht
        omega
    · intro hs
      obtain ⟨q, hq, rfl⟩ := List.mem_take_iff_getElem.1 hs
      obtain ⟨σ', hσ', -, hla, -⟩ := hname (q := q) (by omega)
      obtain rfl := Option.some.inj (hσ.symm.trans hσ')
      exact (mem_passedPieces hst).2 ⟨q, by omega, .inl ⟨by omega, hla ▸ ht⟩⟩
  · constructor
    · intro hp
      obtain ⟨q, hq, ⟨-, h⟩ | ⟨hqx, h⟩⟩ := (mem_passedPieces hst).1 hp
      · obtain ⟨σ, hσ, hn, hla, -⟩ := hname hq
        rw [← hla] at h
        obtain ⟨-, -, hb, -⟩ := mem_bandColumn ht
        have := level hσ hn t h
        omega
      · obtain ⟨P', y', eP, hy', hyc', hla', hcol⟩ := bridge hq h
        obtain ⟨n₁, n₂, -, eX⟩ := mem_bandColumn ht
        obtain ⟨m₁, m₂, -, eX'⟩ := mem_bandColumn hcol
        have e : lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P
            (slidLane i side y.1) =
            lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P' a := by
          rw [eX] at eX'
          dsimp only [Prod.snd] at n₁ n₂ m₁ m₂ eX'
          split_ifs at eX' <;> omega
        rw [lanePlace_eq hy, lanePlace_eq hy'] at e
        obtain ⟨rfl, -⟩ := flatPlace_inj hy (laneIndex_lt _ (F.slidLane_spec hyc).1) hy'
          (laneIndex_lt _ (hla' ▸ (F.slidLane_spec hyc').1)) e
        exact List.mem_map.2 ⟨q + 1, List.mem_range'_1.2 ⟨by omega, by omega⟩, eP⟩
    · intro hq
      obtain ⟨q, hq, eP⟩ := List.mem_map.1 hq
      rw [List.mem_range'_1] at hq
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have hqL : q < (M.path k).length := by
        unfold IsPassState at hst
        cases e <;> simp at hst hq <;> omega
      obtain ⟨σ, hσ, hn, hla, eh⟩ := hname hqL
      rw [eP] at eh
      have ey := strand_of_end T.isPath hσ (Q := (j₀, P)) (.inr eh)
      rw [hy, Option.some.injEq] at ey
      have eyl : slidLane i side y.1 = a := by rw [← hla, ey]
      refine (mem_passedPieces hst).2 ⟨q, hqL, .inr ⟨by omega, ?_⟩⟩
      rw [eyl] at ht
      simp only [laneBridge, hσ, Option.elim_some, eh, if_true]
      split_ifs
      exacts [ht, List.mem_reverse.2 ht]

/-- **The phase of the pieces of the slid component.** -/
theorem isSlidReach_mark (M : TangleMarking T) {x : ℕ} {e : Bool}
    (hst : IsPassState (M.path c).length x e) :
    F.IsSlidReach (markPieces M i c side j₀ d path x e) ((M.path c).take x) (M.reachedPoints c x e)
      false false := by
  have h := F.mem_passed_slid M (k := c) (.inl rfl) hst
  simp only [show slidLane i side (some c) = 0 by simp [slidLane, F.slid_ne']] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  exact ⟨fun t ht => (h₁ t ht).1, h₂, h₃,
    iff_of_false (fun ht => (h₁ _ ht).2.1 rfl) (by simp),
    iff_of_false (fun ht => (h₁ _ ht).2.2 rfl) (by simp)⟩

/-- **The phase of the pieces of the parallel.** -/
theorem isSlidReach_detour (M : TangleMarking T) {y : ℕ} {e : Bool}
    (hst : IsPassState (M.path i).length y e) :
    F.IsSlidReach (detourPieces M i c side j₀ d path z y e) (M.path c ++ (M.path i).take y)
      (M.reachedPoints c (M.path c).length false ++ M.reachedPoints i y e) z.2 (!z.2) := by
  have hc := F.mem_passed_slid M (k := c) (x := (M.path c).length) (e := false) (.inl rfl)
    (by have := M.one_lt_length_path c; simp [IsPassState]; omega)
  simp only [show slidLane i side (some c) = 0 by simp [slidLane, F.slid_ne'], List.take_length]
    at hc
  have hi := F.mem_passed_slid M (k := i) (.inr rfl) hst
  simp only [show slidLane i side (some i) = bif side then 0 else 1 by simp [slidLane]] at hi
  obtain ⟨c₁, c₂, c₃⟩ := hc
  obtain ⟨i₁, i₂, i₃⟩ := hi
  have mem : ∀ t, t ∈ detourPieces M i c side j₀ d path z y e ↔
      t ∈ markPieces M i c side j₀ d path (M.path c).length false ∨
      t = ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if z.2 then 0 else
          1), d) ∨
      t ∈ passedPieces (fun s => path s (bif side then 0 else 1))
        (laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
            (bif side then 0 else 1)))
        (M.path i) y e := fun t => by simp [detourPieces]
  have turn : ∀ t, (t.1 < (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ ∨
      (blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + 2 ≤ t.1) ∨ t.2 ≠ d →
      t ≠ ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if z.2 then 0 else
          1), d) := by
    rintro t h rfl
    cases hb : z.2 <;> simp [hb] at h
  refine ⟨fun t ht => ?_, fun s σ hσ hn t ht => ?_, fun P x hx hxc hz hw t ht => ?_, ?_, ?_⟩
  · rcases (mem t).1 ht with h | rfl | h
    · exact (c₁ t h).1
    · cases z.2
      · simpa using F.cup.exists_segmentAt List.mem_cons_self
      · simpa using F.cap.exists_segmentAt List.mem_cons_self
    · exact (i₁ t h).1
  · rw [mem, List.mem_append]
    have hturn : t ≠ ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if z.2
        then 0 else 1), d) := by
      refine turn t (.inl ?_)
      obtain ⟨h1, h2⟩ := F.lanes.level s σ _ hσ (F.slidLane_spec hn).1 t ht
      by_cases hlt : s.1 < j₀
      · have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers (show s.1 +
          1 ≤ j₀ by omega)
        simp only [hlt, if_true] at h2
        omega
      · have := blockBottom_mono (D := (pushOffStrands i (some c) side false)) T.layers
          (Nat.le_of_not_lt hlt)
        simp only [hlt, if_false] at h1
        omega
    exact or_congr (c₂ s σ hσ hn t ht) (Iff.trans (or_iff_right hturn) (i₂ s σ hσ hn t ht))
  · rw [mem, List.mem_append]
    have hturn : t ≠ ((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if z.2
        then 0 else 1), d) := by
      refine turn t (.inr ?_)
      obtain ⟨n₁, n₂, -, eX⟩ := mem_bandColumn ht
      rw [eX]
      simp only at n₁ n₂ ⊢
      split_ifs <;> omega
    exact or_congr (c₃ P x hx hxc hz hw t ht)
      (Iff.trans (or_iff_right hturn) (i₃ P x hx hxc hz hw t ht))
  · rw [mem]
    refine ⟨fun h => ?_, fun h => .inr (.inl (by simp [h]))⟩
    rcases h with h | h | h
    · exact absurd rfl (c₁ _ h).2.1
    · simpa using h
    · exact absurd rfl (i₁ _ h).2.1
  · rw [mem]
    refine ⟨fun h => ?_, fun h => .inr (.inl (by simpa using h))⟩
    rcases h with h | h | h
    · exact absurd rfl (c₁ _ h).2.2
    · simpa using h
    · exact absurd rfl (i₁ _ h).2.2

variable (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hJ : M.point c = (j₀, posZ))

include hi hJ

/-- The last segments have no bridges. -/
theorem bridge_last {k : Fin r} (hk : k = c ∨ k = i)
    (hL : (M.path k).length - 1 < (M.path k).length) :
    laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
        (slidLane i side (some k)))
      (M.path k)[(M.path k).length - 1] = [] := by
  obtain ⟨σ, hσ, -, -, eh⟩ := M.exists_pathSegment k hL
  rw [Nat.sub_add_cancel (by omega), TangleMarking.pathPoint_length,
    TangleMarking.pathPoint_zero] at eh
  obtain ⟨P, hP, hn⟩ : ∃ P, σ.head = (j₀, P) ∧
      (lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P (slidLane i
          side (some k)) = placeZ ∨
        lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P (slidLane i
            side (some k)) = placeY) := by
    rcases hk with rfl | rfl
    · exact ⟨posZ, eh.trans hJ, .inl (by simp [slidLane, F.slid_ne', F.placeZ_eq])⟩
    · exact ⟨posW, eh.trans hi, .inr (by simp [slidLane, F.placeY_eq])⟩
  simp only [laneBridge, hσ, Option.elim_some, hP, if_true, bandColumn]
  rw [if_pos (show lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P
      (slidLane i side (some k)) = d ∨
    lanePlace (pushOffStrands i (some c) side false) (levelWord u T.layers j₀) P (slidLane i side
        (some k)) = d + 1 by
      have := F.places
      omega)]
  simp

/-- **The way of the slid component**: all pieces of the two phases and the second turn. -/
theorem pushedWay_slid :
    pushedWay M i (some c) side false j₀ d path z w c =
      detourPieces M i c side j₀ d path z (M.path i).length false ++
        [((blockBottom (pushOffStrands i (some c) side false) T.layers) j₀ + (if z.2 then 1 else
            0), d)] := by
  have hne := F.slid_ne'
  have full : ∀ {k : Fin r}, k = c ∨ k = i → ∀ {a : ℕ}, a = slidLane i side (some k) →
      passedPieces (fun s => path s a) (laneBridge T.layers j₀ (bandColumn
          (pushOffStrands i (some c) side false) u T.layers j₀ d a))
        (M.path k) (M.path k).length false =
      (M.path k).flatMap (lanePiece j₀ d path a T (pushOffStrands i (some c) side false)) := by
    intro k hk a ha
    subst ha
    have hL : (M.path k).length - 1 < (M.path k).length := by
      have := M.one_lt_length_path k; omega
    conv_rhs =>
      rw [← List.take_append_drop ((M.path k).length - 1) (M.path k),
        List.drop_eq_getElem_cons hL, List.drop_of_length_le (by omega)]
    simp only [passedPieces, Bool.false_eq_true, if_false, List.getElem?_eq_getElem hL,
      Option.elim_some, List.flatMap_append, List.flatMap_singleton, lanePiece,
      F.bridge_last M hi hJ hk hL, List.append_nil]
    rfl
  have hf := F.flip_eq
  have e₀ := full (k := c) (.inl rfl) (a := 0) (by simp [slidLane, hne])
  have e₁ := full (k := i) (.inr rfl) (a := bif side then 0 else 1) (by simp [slidLane])
  simp only [pushedWay, bandDetour, if_pos, detourPieces, markPieces, e₀, e₁,
    originalLane, hne, if_false]
  cases hz : z.2 <;> cases hw : w.2 <;> simp [hz, hw] at hf ⊢

/-- **The reached segments begin the way.** -/
theorem slidPieces_prefix :
    (∀ {x : ℕ} {e : Bool}, IsPassState (M.path c).length x e →
      markPieces M i c side j₀ d path x e <+: pushedWay M i (some c) side false j₀ d path z w c) ∧
    ∀ {y : ℕ} {e : Bool}, IsPassState (M.path i).length y e →
      detourPieces M i c side j₀ d path z y e <+:
        pushedWay M i (some c) side false j₀ d path z w c := by
  have all : ∀ {k : Fin r}, k = c ∨ k = i → ∀ {a : ℕ}, a = slidLane i side (some k) →
      ∀ {x : ℕ} {e : Bool}, IsPassState (M.path k).length x e →
      passedPieces (fun s => path s a) (laneBridge T.layers j₀ (bandColumn
          (pushOffStrands i (some c) side false) u T.layers j₀ d a))
          (M.path k) x e <+:
        passedPieces (fun s => path s a) (laneBridge T.layers j₀ (bandColumn
            (pushOffStrands i (some c) side false) u T.layers j₀ d a))
          (M.path k) (M.path k).length false := by
    intro k hk a ha x e hst
    subst ha
    have hL : (M.path k).length - 1 < (M.path k).length := by
      have := M.one_lt_length_path k; omega
    refine (passedPieces_prefix hst).trans ?_
    apply Eq.subst (motive := fun L => _ <+: L) ?_ (List.prefix_refl _)
    conv_lhs =>
      rw [← List.take_append_drop ((M.path k).length - 1) (M.path k),
        List.drop_eq_getElem_cons hL, List.drop_of_length_le (by omega)]
    simp only [passedPieces, Bool.false_eq_true, if_false, List.getElem?_eq_getElem hL,
      Option.elim_some, List.flatMap_append, List.flatMap_singleton,
      F.bridge_last M hi hJ hk hL, List.append_nil]
  have hne := F.slid_ne'
  rw [F.pushedWay_slid M hi hJ]
  refine ⟨fun hst => ?_, fun hst => ?_⟩
  · exact ((all (.inl rfl) (by simp [slidLane, hne]) hst).trans (List.prefix_append _ _)).trans
      (List.prefix_append _ _)
  · refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
    simp only [detourPieces, List.prefix_append_right_inj, List.cons_prefix_cons, true_and]
    exact all (.inr rfl) (by simp [slidLane]) hst

end BandFrame

end FoamCat

end
