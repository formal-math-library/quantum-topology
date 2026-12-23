/-
The stages of the block of a layer in the cable of a doubled diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionSegments
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BlockLifts
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedChains
import Canon.Lemmas.FoamCategories.Kirby.Windows.Turns

/-!
# Blocks in the cable of a doubled diagram

When the multiplicities are constant along the chains of a doubled diagram, the chains of a layer
get names of their own, so the stages of its block are a region.  They replace the layer cabled
by the sums over the parallels, and next to the block every point carries the multiplicities of
its parallels.

## Main definitions

* `FoamCat.laneRow`: the multiplicities of the parallels at a point.
* `FoamCat.pushedBottom`: the level at which a block begins.

## Main results

* `FoamCat.isPath_laneBlock`: the words at the ends of a block.
* `FoamCat.exists_laneLift`: a lift with a name for each parallel.
* `FoamCat.exists_pushedBlock`: **the stages of a block**.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} (D : TangleStrand r → List (TangleStrand r))

/-- The multiplicities of the parallels at a point from left to right, the parallel `a` counted
along the strand having `f a`. -/
def laneRow (f : ℕ → ℕ) (x : TangleStrand r) : List ℕ :=
  (List.range (D x).length).map fun k => f (laneIndex (D x).length x.2 k)

/-- The level at which the block of the layer `i` begins, with `δ` further layers at `j₀`. -/
def pushedBottom (ls : List (TangleLayer r)) (j₀ δ i : ℕ) : ℕ :=
  blockBottom D ls i + if i < j₀ then 0 else δ

variable {D}

theorem laneRow_sum (f : ℕ → ℕ) (x : TangleStrand r) :
    (laneRow D f x).sum = ((List.range (D x).length).map f).sum := by
  rw [laneRow]
  cases x.2
  · have e : ((List.range (D x).length).map fun k => f (laneIndex (D x).length false k)) =
        ((List.range (D x).length).map f).reverse :=
      List.ext_getElem (by simp) fun k h₁ h₂ => by simp [laneIndex, List.getElem_reverse]
    rw [e, List.sum_reverse]
  · simp [laneIndex]

/-- The segments of a renamed layer. -/
theorem layerSegments_renameLayer {r' : ℕ} (ρ : Option (Fin r') → Option (Fin r))
    (l : TangleLayer r') (j : ℕ) :
    layerSegments (renameLayer ρ l) j = (layerSegments l j).map (Segment.rename ρ) := by
  refine List.ext_getElem? fun t => ?_
  have e := segmentAt_rename ρ (List.replicate (j + 1) l) (j, t)
  simpa [segmentAt, List.getElem?_replicate] using e

/-- A diagram among straight strands. -/
theorem isPath_whisker (P Q : List (TangleStrand r)) :
    ∀ {C : List (TangleLayer r)} {a b : List (TangleStrand r)},
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a C b →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (P ++ a ++ Q)
        (C.map (Layer.whisker P Q)) (P ++ b ++ Q)
  | [], _, _, h => by obtain rfl := h; exact rfl
  | l :: C, _, _, ⟨e, h⟩ => by
    refine ⟨by rw [e]; simp [Layer.dom, Layer.whisker], ?_⟩
    have := isPath_whisker P Q h
    simpa [Layer.cod, Layer.whisker] using this

/-- **The words at the ends of a block.** -/
theorem isPath_laneBlock (hD : IsDoubling D) (l : TangleLayer r) :
    laneBlock D l ≠ [] ∧ IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
      ((l.dom TangleStrand.reverse PEmpty.elim).flatMap D) (laneBlock D l)
      ((l.cod TangleStrand.reverse PEmpty.elim).flatMap D) := by
  obtain ⟨pw, g, qw⟩ := l
  obtain ⟨hp, hne, -⟩ := exists_pieceCover hD g
  rw [laneBlock_eq]
  exact ⟨by simpa using hne,
    by simpa [Layer.dom, Layer.cod, List.flatMap_append] using isPath_whisker _ _ hp⟩

/-- A strand and its reverse have as many parallels. -/
theorem IsDoubling.length_reverse (hD : IsDoubling D) (x : TangleStrand r) :
    (D x.reverse).length = (D x).length := by
  simp [(hD x).1]

/-- The two strands with one name. -/
theorem eq_or_eq_reverse {x y : TangleStrand r} (h : x.1 = y.1) : x = y ∨ x = y.reverse := by
  obtain ⟨c, b⟩ := x
  obtain ⟨c', b'⟩ := y
  obtain rfl : c = c' := h
  cases b <;> cases b' <;> simp [TangleStrand.reverse]

variable {base base' : Option (Fin r) → ℕ}

/-- **A lift with a name for each segment and each of its parallels**, on which the multiplicities
are functions of names. -/
theorem exists_laneLift (hD : IsDoubling D) (l : TangleLayer r) (ν : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (hν : ∀ s σ, (layerSegments l 0)[s]? = some σ →
      ν s = ((List.range (D σ.strand).length).map (f s)).sum ∧
      (Odd (base σ.strand.1) ↔ Odd (ν s)) ∧ ∀ a z, a < (D σ.strand).length →
        (D σ.strand)[laneIndex (D σ.strand).length σ.strand.2 a]? = some z →
        (Odd (base' z.1) ↔ Odd (f s a))) :
    ∃ (r' : ℕ) (ρ : Option (Fin r') → Option (Fin r)) (l' : TangleLayer r')
      (D' : TangleStrand r' → List (TangleStrand r')) (w W : Option (Fin r') → ℕ),
      IsDoubling D' ∧ renameLayer ρ l' = l ∧
        (laneBlock D' l').map (renameLayer ρ) = laneBlock D l ∧
        (∀ j s σ, (layerSegments l' j)[s]? = some σ → ν s = W σ.strand.1 ∧
          cabledWidth w (D' σ.strand) = W σ.strand.1 ∧
          ∀ y, y.1 = σ.strand.1 →
            (D' y).map (fun z => w z.1) = laneRow D (f s) (renameStrand ρ y) ∧
              (D' y).map (renameStrand ρ) = D (renameStrand ρ y)) ∧
        (∀ x, Odd (W x) ↔ Odd (base (ρ x))) ∧ ∀ x, Odd (w x) ↔ Odd (base' (ρ x)) := by
  classical
  let e : ℕ → List (TangleStrand r) := fun s =>
    ((layerSegments l 0)[s]?).elim [] fun σ => D σ.strand
  let g : ℕ → ℕ → ℕ := fun s k => f s
    (((layerSegments l 0)[s]?).elim 0 fun σ => laneIndex (D σ.strand).length σ.strand.2 k)
  have hseg : ∀ s < segmentCount l, ∃ σ, (layerSegments l 0)[s]? = some σ := fun s hs =>
    ⟨_, List.getElem?_eq_getElem (by rwa [← segmentCount_eq])⟩
  obtain ⟨r', ρ, l', e', w, W, hl, hblock, hW, hw, pW, pw, inj⟩ := exists_segmentLift l e ν g
    base base' (fun s hs => by
      obtain ⟨σ, hσ⟩ := hseg s hs
      simp only [e, g, hσ, Option.elim_some]
      exact (laneRow_sum (f s) σ.strand).trans (hν s σ hσ).1.symm)
    (fun s σ hσ => (hν s σ hσ).2.1) fun s hs k x hx => by
      obtain ⟨σ, hσ⟩ := hseg s hs
      simp only [e, g, hσ, Option.elim_some] at hx ⊢
      have hk := (List.getElem?_eq_some_iff.1 hx).1
      exact (hν s σ hσ).2.2 _ x (laneIndex_lt _ hk) (by rwa [laneIndex_laneIndex _ hk])
  have hcount : segmentCount l' = segmentCount l := by
    rw [← hl, segmentCount_eq _ 0, segmentCount_eq _ 0, ← List.length_map (f := Segment.strand),
      ← List.length_map (f := Segment.strand) (as := layerSegments (renameLayer ρ l') 0),
      map_strand_layerSegments, map_strand_layerSegments]
    obtain ⟨p, h | x | x | ⟨x, y, o⟩, q⟩ := l'
    · exact h.elim
    all_goals simp [renameLayer, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]
  have hstrand : ∀ j s σ, (layerSegments l' j)[s]? = some σ → s < segmentCount l ∧
      ∃ τ, (layerSegments l 0)[s]? = some τ ∧ τ.strand = renameStrand ρ σ.strand := by
    intro j s σ hσ
    refine ⟨by rw [← hcount, segmentCount_eq _ j]; exact (List.getElem?_eq_some_iff.1 hσ).1, ?_⟩
    have h : (layerSegments l j)[s]? = some (σ.rename ρ) := by
      rw [← hl, layerSegments_renameLayer, List.getElem?_map, hσ]
      rfl
    have h0 := congrArg (·[s]?) ((map_strand_layerSegments l 0).trans
      (map_strand_layerSegments l j).symm)
    simp only [List.getElem?_map, h, Option.map_some] at h0
    obtain ⟨τ, hτ, eτ⟩ := Option.map_eq_some_iff.1 h0
    exact ⟨τ, hτ, eτ⟩
  have hmap : ∀ j s σ, (layerSegments l' j)[s]? = some σ →
      (e' s).map (renameStrand ρ) = D (renameStrand ρ σ.strand) ∧
      (e' s).map (fun z => w z.1) = laneRow D (f s) (renameStrand ρ σ.strand) := by
    intro j s σ hσ
    obtain ⟨hs, τ, hτ, eτ⟩ := hstrand j s σ hσ
    have h1 : (e' s).map (renameStrand ρ) = e s := hblock s hs
    simp only [e, hτ, Option.elim_some, eτ] at h1
    refine ⟨h1, List.ext_getElem (by simpa [laneRow] using congrArg List.length h1)
      fun k hk hk' => ?_⟩
    have hk₀ : k < (e' s).length := by simpa using hk
    rw [List.getElem_map, hw s hs k _ (List.getElem?_eq_getElem hk₀)]
    simp [g, hτ, laneRow, eτ]
  let D' : TangleStrand r' → List (TangleStrand r') := fun y =>
    if h : ∃ (s : ℕ) (σ : Segment r'), (layerSegments l' 0)[s]? = some σ ∧ σ.strand.1 = y.1 then
      if y.2 = h.choose_spec.choose.strand.2 then e' h.choose
      else ((e' h.choose).map TangleStrand.reverse).reverse
    else [y]
  have hrev : ∀ z : TangleStrand r', TangleStrand.reverse (TangleStrand.reverse z) = z :=
    fun z => by simp [TangleStrand.reverse]
  have hD' : ∀ j s σ, (layerSegments l' j)[s]? = some σ → ∀ y : TangleStrand r',
      y.1 = σ.strand.1 → D' y = if y.2 = σ.strand.2 then e' s
        else ((e' s).map TangleStrand.reverse).reverse := by
    intro j s σ hσ y hy
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, (layerSegments l' 0)[s]? = some σ₀ :=
      ⟨_, List.getElem?_eq_getElem (by
        rw [length_layerSegments l' 0 j]; exact (List.getElem?_eq_some_iff.1 hσ).1)⟩
    have e0 : σ₀.strand = σ.strand := by
      have := congrArg (·[s]?) ((map_strand_layerSegments l' 0).trans
        (map_strand_layerSegments l' j).symm)
      simpa [List.getElem?_map, hσ, hσ₀] using this
    have hex : ∃ (s : ℕ) (σ : Segment r'), (layerSegments l' 0)[s]? = some σ ∧
        σ.strand.1 = y.1 := ⟨s, σ₀, hσ₀, by rw [e0, hy]⟩
    obtain ⟨h1, h2⟩ := hex.choose_spec.choose_spec
    have es : hex.choose = s :=
      inj 0 _ _ _ _ h1 hσ₀ (by rw [h2, e0, hy])
    have hcs : ∀ (s' : ℕ) (τ : Segment r'), (layerSegments l' 0)[s']? = some τ → s' = s →
        τ.strand = σ.strand := by
      rintro _ τ hτ rfl
      rw [← e0, Option.some.inj (hτ.symm.trans hσ₀)]
    simp only [D', dif_pos hex, hcs _ _ h1 es]
    rw [es]
  have hdbl : IsDoubling D' := by
    intro y
    by_cases hy : ∃ (s : ℕ) (σ : Segment r'), (layerSegments l' 0)[s]? = some σ ∧ σ.strand.1 = y.1
    · obtain ⟨s, σ, hσ, hy⟩ := hy
      have hlen : (e' s).length = (D (renameStrand ρ σ.strand)).length := by
        simpa using congrArg List.length (hmap 0 s σ hσ).1
      rw [hD' 0 s σ hσ y hy.symm, hD' 0 s σ hσ y.reverse hy.symm]
      refine ⟨?_, ?_⟩
      · rw [snd_reverse]
        cases y.2 <;> cases σ.strand.2 <;>
          simp [List.map_reverse, List.map_map, Function.comp_def, hrev]
      · split_ifs <;>
        rcases (hD (renameStrand ρ σ.strand)).2 with ⟨a, ha⟩ | ⟨a, b, ha⟩ <;>
          rw [ha] at hlen <;>
          first
          | (obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen; rw [hx]; simp)
          | (obtain ⟨x, x', hx⟩ := List.length_eq_two.1 hlen; rw [hx]; simp)
    · have e₁ : D' y = [y] := dif_neg hy
      have e₂ : D' y.reverse = [y.reverse] := dif_neg hy
      exact ⟨by simp [e₁, e₂], Or.inl ⟨y, e₁⟩⟩
  refine ⟨r', ρ, l', D', w, W, hdbl, hl, ?_, ?_, pW, pw⟩
  · rw [laneBlock]
    refine (map_mapLayer_cableLayer (f := renameStrand ρ) (fun _ => rfl) fun s hs => ?_).trans
      (by rw [show mapLayer (renameStrand ρ) l' = l from hl]; rfl)
    obtain ⟨σ, hσ⟩ : ∃ σ, (layerSegments l' 0)[s]? = some σ :=
      ⟨_, List.getElem?_eq_getElem (by rwa [← segmentCount_eq])⟩
    obtain ⟨-, τ, hτ, eτ⟩ := hstrand 0 s σ hσ
    simp only [hσ, hτ, Option.elim_some, eτ, hD' 0 s σ hσ _ rfl, if_true]
    exact (hmap 0 s σ hσ).1
  · intro j s σ hσ
    obtain ⟨hν', hw'⟩ := hW j s σ hσ
    obtain ⟨hm, hm'⟩ := hmap j s σ hσ
    refine ⟨hν', by simpa [hD' j s σ hσ _ rfl] using hw', fun y hy => ?_⟩
    rw [hD' j s σ hσ y hy]
    rcases eq_or_eq_reverse hy with rfl | rfl
    · simpa using And.intro hm' hm
    · rw [if_neg (by simp [snd_reverse])]
      have hr : ∀ z : TangleStrand r', renameStrand ρ (TangleStrand.reverse z) =
          TangleStrand.reverse (renameStrand ρ z) := fun z => rfl
      refine ⟨?_, ?_⟩
      · rw [hr, laneRow, (hD _).1, List.length_reverse, List.length_map]
        rw [List.map_reverse, List.map_map, show ((fun z : TangleStrand r' => w z.1) ∘
          TangleStrand.reverse) = fun z => w z.1 from rfl, hm', laneRow]
        refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
        simp [snd_reverse, List.getElem_reverse]
        congr 1
        simp at h₂
        unfold laneIndex
        cases (renameStrand ρ σ.strand).2 <;> simp <;> omega
      · rw [hr, (hD _).1, List.map_reverse, List.map_map, ← hm, List.map_map]
        rfl

/-- A word of parallels read point by point. -/
theorem sideFlatten_eq {r' : ℕ} {ρ : Option (Fin r') → Option (Fin r)}
    {D' : TangleStrand r' → List (TangleStrand r')} {w : Option (Fin r') → ℕ}
    {word : List (TangleStrand r')} {x : List (TangleStrand r)} {slots : List ℕ}
    {f : ℕ → ℕ → ℕ}
    (hlen : x.length = word.length ∧ slots.length = word.length)
    (h : ∀ (P : ℕ) (y : TangleStrand r'), word[P]? = some y → ∃ t : ℕ, slots[P]? = some t ∧
      x[P]? = some (renameStrand ρ y) ∧
        (D' y).map (fun z => w z.1) = laneRow D (f t) (renameStrand ρ y)) :
    (word.flatMap D').map (fun z => w z.1) =
      (List.zipWith (fun x t => laneRow D (f t) x) x slots).flatten := by
  rw [List.flatMap_def, List.map_flatten, List.map_map]
  refine congrArg List.flatten (List.ext_getElem (by simp [hlen.1, hlen.2]) fun P h₁ h₂ => ?_)
  have hP : P < word.length := by simpa using h₁
  obtain ⟨t, ht, hx, e⟩ := h P _ (List.getElem?_eq_getElem hP)
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  obtain ⟨_, ex⟩ := List.getElem?_eq_some_iff.1 hx
  simp [ex, e]

/-- A run of segments of which consecutive ones agree is constant. -/
theorem IsSegmentRun.eq_head {ls : List (TangleLayer r)} {c : Option (Fin r)} {α : Type*}
    {path : List (ℕ × ℕ)} {A B : ℕ × ℕ} (h : IsSegmentRun ls c path A B) (F : ℕ × ℕ → α)
    (hF : ∀ s ∈ path, ∀ t ∈ path, Follows ls s t → F s = F t) :
    ∃ s₀ σ₀, segmentAt ls s₀ = some σ₀ ∧ σ₀.tail = A ∧ s₀ ∈ path ∧ ∀ s ∈ path, F s = F s₀ := by
  induction h with
  | single h₁ _ => exact ⟨_, _, h₁, rfl, List.mem_singleton_self _, by simp⟩
  | cons h₁ _ _ ih =>
    obtain ⟨s₁, σ₁, g₁, e₁, m₁, hc⟩ := ih fun s hs t ht =>
      hF s (List.mem_cons_of_mem _ hs) t (List.mem_cons_of_mem _ ht)
    have e := hF _ List.mem_cons_self _ (List.mem_cons_of_mem _ m₁) ⟨_, _, h₁, g₁, e₁.symm⟩
    refine ⟨_, _, h₁, rfl, List.mem_cons_self, fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [rfl, (hc s hs).trans e.symm]

variable {u v : List Bool} {ls ls' : List (TangleLayer r)} {j₀ δ i : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {l : TangleLayer r} {μ' : ℕ × ℕ → ℕ} {a : ℕ} {qf : ℕ → ℤ}

/-- **The stages of a block**: those of a region, which replace the layer cabled by the sums,
with the multiplicities of the parallels at the two sides. -/
theorem exists_pushedBlock (hD : IsDoubling D)
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    (hP : IsPushedLanes D u ls ls' j₀ δ path) (hl : ls[i]? = some l)
    (hblock : ∀ k < (laneBlock D l).length,
      ls'[pushedBottom D ls j₀ δ i + k]? = (laneBlock D l)[k]?)
    {f : ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ}
    (hμ : ∀ s σ, (layerSegments l i)[s]? = some σ → ∀ a < (D σ.strand).length,
      ∀ t ∈ path (i, s) a, μ' t = f s a)
    (hν : ∀ s σ, (layerSegments l i)[s]? = some σ →
      ν (i, s) = ((List.range (D σ.strand).length).map (f s)).sum ∧
      (Odd (base σ.strand.1) ↔ Odd (ν (i, s))) ∧ ∀ a z, a < (D σ.strand).length →
        (D σ.strand)[laneIndex (D σ.strand).length σ.strand.2 a]? = some z →
        (Odd (base' z.1) ↔ Odd (f s a)))
    (hq : ∀ k, 0 < k → k < (laneBlock D l).length →
      qf (pushedBottom D ls j₀ δ i + k) = 0) :
    let o := pushedBottom D ls j₀ δ i
    let K := (laneBlock D l).length
    ∃ Bk : List TowerStage,
      stagePairs u ls' base' μ' a qf o K = Bk ++ [junctionStage u ls' base' μ' a qf (o + K)] ∧
      IsStageBlock ((bottomSlots l).map fun t => ν (i, t)).sum
        ((topSlots l).map fun t => ν (i, t)).sum [layerStage ν l i] Bk ∧
      2 * blockShift [layerStage ν l i] Bk =
        (oddCrossings base' (laneBlock D l) : ℤ) - oddCrossings base [l] ∧
      aboveMultiplicities u ls' base' μ' o = (List.zipWith (fun x t => laneRow D (f t) x)
        (l.dom TangleStrand.reverse PEmpty.elim) (bottomSlots l)).flatten ∧
      belowMultiplicities u ls' base' μ' (o + K) = (List.zipWith (fun x t => laneRow D (f t) x)
        (l.cod TangleStrand.reverse PEmpty.elim) (topSlots l)).flatten := by
  intro o K
  classical
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hl
  have hT : ∀ (s : ℕ) (σ : Segment r), (layerSegments l 0)[s]? = some σ →
      ∃ τ : Segment r, (layerSegments l i)[s]? = some τ ∧
      τ.strand = σ.strand := fun s σ hσ => by
    have h := congrArg (·[s]?) ((map_strand_layerSegments l i).trans
      (map_strand_layerSegments l 0).symm)
    simp only [List.getElem?_map, hσ, Option.map_some] at h
    exact Option.map_eq_some_iff.1 h
  obtain ⟨r', ρ, l', D', w, W, hD', hl', hblk, hseg, pW, pw⟩ :=
    exists_laneLift (base := base) (base' := base') hD l (fun s => ν (i, s)) f fun s σ hσ => by
      obtain ⟨τ, hτ, eτ⟩ := hT s σ hσ
      rw [← eτ]
      exact hν s τ hτ
  obtain ⟨hne, hpath⟩ := isPath_laneBlock hD' l'
  have hK : (laneBlock D' l').length = K := by simp [K, ← hblk]
  have hls : ∀ k < (laneBlock D' l').length,
      ls'[o + k]? = ((laneBlock D' l')[k]?).map (renameLayer ρ) := fun k hk => by
    rw [← List.getElem?_map, hblk]
    exact hblock k (show k < K by omega)
  set L := laneBlock D' l' with hL
  have hsegAt : ∀ k t, k < L.length → segmentAt ls' (o + k, t) =
      (segmentAt L (k, t)).map (fun σ => (σ.rename ρ).up o) := by
    intro k t hk
    rcases hLk : L[k]? with _ | x
    · simp [segmentAt, hls k hk, hLk]
    · simp only [segmentAt, hls k hk, hLk, Option.map_some, Option.bind_some, layerSegments_up,
        layerSegments_renameLayer, List.getElem?_map, Option.map_map, Function.comp_def]
  have hlev := fun (s : ℕ) (σ : Segment r) (hσ : (layerSegments l i)[s]? = some σ) (a : ℕ)
      (ha : a < (D σ.strand).length) =>
    hP.level (i, s) σ a (segmentAt_eq_some.2 ⟨l, hl, hσ⟩) ha
  have hpb : blockBottom D ls (i + 1) + (if i < j₀ then 0 else δ) = o + K := by
    simp only [o, K, pushedBottom, blockBottom_succ hl]
    omega
  have hin : ∀ (s : ℕ) (σ : Segment r) (a : ℕ), (layerSegments l i)[s]? = some σ →
      a < (D σ.strand).length →
      ∀ t ∈ path (i, s) a, o ≤ t.1 ∧ t.1 < o + L.length := fun s σ a hσ ha t ht => by
    rw [hK, ← hpb]
    exact hlev s σ hσ a ha t ht
  have hword : ∀ Q : ℕ × ℕ, Q.1 = i ∨ Q.1 = i + 1 → levelWord u ls Q.1 =
      if Q.1 = i then l.dom TangleStrand.reverse PEmpty.elim
        else l.cod TangleStrand.reverse PEmpty.elim := by
    rintro Q (e | e) <;> rw [e]
    · rw [if_pos rfl, (levelWord_eq hp).1 i l hl]
    · simp [levelWord, hl]
  -- the strands of the lift at the two sides
  have hends : ∀ (y : TangleStrand r'), y ∈ l'.dom TangleStrand.reverse PEmpty.elim ∨
      y ∈ l'.cod TangleStrand.reverse PEmpty.elim →
      (D' y).length = (D (renameStrand ρ y)).length := by
    intro y hy
    obtain ⟨s, σ, hσ, e⟩ : ∃ (s : ℕ) (σ : Segment r'),
        (layerSegments l' 0)[s]? = some σ ∧ σ.strand.1 = y.1 := by
      rcases hy with hy | hy <;> obtain ⟨P, hP, rfl⟩ := List.getElem_of_mem hy
      · have h := congrArg (·[P]?) (map_bottomSlots l' 0)
        simp only [List.getElem?_map, List.getElem?_eq_getElem hP, Option.map_some] at h
        obtain ⟨s, -, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 h
        exact ⟨s, σ, hσ, h⟩
      · have h := congrArg (·[P]?) (map_topSlots l' 0)
        simp only [List.getElem?_map, List.getElem?_eq_getElem hP, Option.map_some] at h
        obtain ⟨s, -, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 h
        exact ⟨s, σ, hσ, h⟩
    simpa using congrArg List.length ((hseg 0 s σ hσ).2.2 y e.symm).2
  have hflat : ∀ w' : List (TangleStrand r'), (∀ y ∈ w', y ∈ l'.dom TangleStrand.reverse
      PEmpty.elim ∨ y ∈ l'.cod TangleStrand.reverse PEmpty.elim) → ∀ P k,
      flatPlace D' w' P k = flatPlace D (w'.map (renameStrand ρ)) P k := fun w' hw' P k => by
    simp only [flatPlace, ← List.map_take, List.map_map, Function.comp_def]
    exact congrArg (fun L : List ℕ => L.sum + k)
      (List.map_congr_left fun y hy => hends y (hw' y (List.mem_of_mem_take hy)))
  -- the multiplicity of a chain is that of its name
  have hname : ∀ (s : ℕ) (σ : Segment r) (a : ℕ), (layerSegments l i)[s]? = some σ →
      a < (D σ.strand).length →
      ∀ k t τ, (o + k, t) ∈ path (i, s) a → k < L.length → segmentAt L (k, t) = some τ →
        w τ.strand.1 = f s a := by
    intro s σ a hσ ha k t τ ht hk hτ
    have hz : laneIndex (D σ.strand).length σ.strand.2 a < (D σ.strand).length :=
      laneIndex_lt _ ha
    have hjoin := hP.joins (i, s) σ (segmentAt_eq_some.2 ⟨l, hl, hσ⟩) a _ ha
      (List.getElem?_eq_getElem hz)
    let F : ℕ × ℕ → Option (Option (Fin r')) := fun q =>
      (segmentAt L (q.1 - o, q.2)).map fun σ => σ.strand.1
    have hF : ∀ q ∈ path (i, s) a, ∀ q' ∈ path (i, s) a, Follows ls' q q' → F q = F q' := by
      intro q hq q' hq' ⟨σ₁, σ₂, g₁, g₂, e⟩
      obtain ⟨b₁, c₁⟩ := hin s σ a hσ ha q hq
      obtain ⟨b₂, c₂⟩ := hin s σ a hσ ha q' hq'
      obtain ⟨x, y⟩ := q
      obtain ⟨x', y'⟩ := q'
      obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le b₁
      obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le b₂
      simp only [Nat.add_lt_add_iff_left] at c₁ c₂
      rw [hsegAt _ _ c₁] at g₁
      rw [hsegAt _ _ c₂] at g₂
      obtain ⟨τ₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 g₁
      obtain ⟨τ₂, h₂, rfl⟩ := Option.map_eq_some_iff.1 g₂
      have : τ₁.head = τ₂.tail := by
        simpa [Segment.up, Segment.rename, Segment.tail, Segment.head, Prod.ext_iff] using e
      simp only [F, Nat.add_sub_cancel_left, h₁, h₂, Option.map_some]
      exact congrArg some (follows_name hpath ⟨τ₁, τ₂, h₁, h₂, this⟩ h₁ h₂)
    obtain ⟨Q, hQ, q₀, σ₀, g₀, e₀, m₀, hc⟩ : ∃ Q, (Q = σ.tail ∨ Q = σ.head) ∧
        ∃ q₀ σ₀, segmentAt ls' q₀ = some σ₀ ∧ σ₀.tail = lanePoint D u ls j₀ δ i Q a ∧
          q₀ ∈ path (i, s) a ∧ ∀ q ∈ path (i, s) a, F q = F q₀ := by
      unfold Joins at hjoin
      split at hjoin
      · exact ⟨_, Or.inl rfl, hjoin.eq_head F hF⟩
      · obtain ⟨q₀, σ₀, g₀, e₀, m₀, hc⟩ := hjoin.eq_head F fun q hq q' hq' =>
          hF q (List.mem_reverse.1 hq) q' (List.mem_reverse.1 hq')
        exact ⟨_, Or.inr rfl, q₀, σ₀, g₀, e₀, List.mem_reverse.1 m₀,
          fun q hq => hc q (List.mem_reverse.2 hq)⟩
    obtain ⟨b₀, c₀⟩ := hin s σ a hσ ha q₀ m₀
    obtain ⟨x₀, y₀⟩ := q₀
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le b₀
    simp only [Nat.add_lt_add_iff_left] at c₀
    rw [hsegAt _ _ c₀] at g₀
    obtain ⟨τ₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 g₀
    -- the point where the chain begins
    have hQ' : σ.tail = Q ∨ σ.head = Q := hQ.imp Eq.symm Eq.symm
    obtain ⟨y, hy, hyσ, hyd⟩ : ∃ y : TangleStrand r',
        (if Q.1 = i then l'.dom TangleStrand.reverse PEmpty.elim
          else l'.cod TangleStrand.reverse PEmpty.elim)[Q.2]? = some y ∧
        (∃ σ', (layerSegments l' i)[s]? = some σ' ∧ y.1 = σ'.strand.1) ∧
        (Q.1 = i ∨ Q.1 = i + 1) := by
      obtain ⟨σ', hσ', -⟩ : ∃ σ', (layerSegments l' i)[s]? = some σ' ∧ σ'.rename ρ = σ := by
        rw [← hl', layerSegments_renameLayer, List.getElem?_map] at hσ
        exact Option.map_eq_some_iff.1 hσ
      rcases ((isEnd_layerSegments hσ).1 Q).1 hQ' with ⟨e, h⟩ | ⟨e, h⟩
      · rw [if_pos e]
        rw [← hl', bottomSlots_renameLayer] at h
        exact ⟨_, getElem?_bottomStrand hσ' h, ⟨σ', hσ', rfl⟩, Or.inl e⟩
      · rw [if_neg (by omega)]
        rw [← hl', topSlots_renameLayer] at h
        exact ⟨_, getElem?_topStrand hσ' h, ⟨σ', hσ', rfl⟩, Or.inr e⟩
    obtain ⟨σ', hσ', hy'⟩ := hyσ
    have hx : (levelWord u ls Q.1)[Q.2]? = some (renameStrand ρ y) := by
      rw [hword Q hyd, ← hl', dom_renameLayer, cod_renameLayer]
      split at hy <;> simp_all
    have hlen : (D' y).length = (D (renameStrand ρ y)).length := by
      simpa using congrArg List.length ((hseg i s σ' hσ').2.2 y hy').2
    have hrow := ((hseg i s σ' hσ').2.2 y hy').1
    have hlenσ : (D (renameStrand ρ y)).length = (D σ.strand).length := by
      have := strand_of_end hp (s := (i, s)) (segmentAt_eq_some.2 ⟨l, hl, hσ⟩) hQ'
      rw [hx, Option.some.injEq] at this
      rcases eq_or_eq_reverse (x := renameStrand ρ y) (y := σ.strand) (by rw [this]) with e | e
      · rw [e]
      · rw [e, hD.length_reverse]
    set kk := laneIndex (D (renameStrand ρ y)).length (renameStrand ρ y).2 a
    have hkk : kk < (D' y).length := by
      rw [hlen]
      exact laneIndex_lt _ (hlenσ ▸ ha)
    have hstart : (τ₀.tail) = ((if Q.1 = i then 0 else L.length), flatPlace D'
        (if Q.1 = i then l'.dom TangleStrand.reverse PEmpty.elim
          else l'.cod TangleStrand.reverse PEmpty.elim) Q.2 kk) := by
      have hl2 : lanePlace D (levelWord u ls Q.1) Q.2 a = flatPlace D'
          (if Q.1 = i then l'.dom TangleStrand.reverse PEmpty.elim
            else l'.cod TangleStrand.reverse PEmpty.elim) Q.2 kk := by
        rw [lanePlace_eq hx, hflat _ (fun y hy => by split at hy <;> simp [hy]), hword Q hyd,
          ← hl', dom_renameLayer, cod_renameLayer]
        split <;> rfl
      have e1 : o + τ₀.tail.1 = blockBottom D ls Q.1 + (if i < j₀ then 0 else δ) := by
        simpa [Segment.up, Segment.rename, Segment.tail, lanePoint] using congrArg Prod.fst e₀
      refine Prod.ext ?_ ?_
      · rcases hyd with e | e
        · rw [if_pos e]
          rw [e] at e1
          simp only [o, pushedBottom] at e1 ⊢
          omega
        · rw [if_neg (by omega), hK]
          rw [e, hpb] at e1
          simp only
          omega
      · rw [← hl2]
        simpa [Segment.up, Segment.rename, Segment.tail, lanePoint] using congrArg Prod.snd e₀
    have hat := regionWord_of_end hpath h₀ (Or.inl rfl)
    rw [hstart] at hat
    have hreg : ∀ n : ℕ, (regionWord ((l'.dom TangleStrand.reverse PEmpty.elim).flatMap D') L
          (if Q.1 = i then 0 else L.length))[n]? =
        ((if Q.1 = i then l'.dom TangleStrand.reverse PEmpty.elim
          else l'.cod TangleStrand.reverse PEmpty.elim).flatMap D')[n]? := fun n => by
      split
      · rfl
      · rw [(regionWord_eq hpath).2]
    rw [hreg, getElem?_flatMap_flatPlace hy hkk] at hat
    have hw0 : w τ₀.strand.1 = f s a := by
      have h := congrArg (·[kk]?) hrow
      simp only [List.getElem?_map, hat, Option.map_some, laneRow,
        List.getElem?_range (hlen ▸ hkk), Option.some.injEq] at h
      rw [h]
      exact congrArg (f s) (laneIndex_laneIndex _ (hlenσ ▸ ha))
    have := hc _ ht
    simp only [F, Nat.add_sub_cancel_left, hτ, h₀, Option.map_some, Option.some.injEq] at this
    rw [this, hw0]
  have hμ' : ∀ k t τ, segmentAt L (k, t) = some τ → μ' (o + k, t) = w τ.strand.1 := by
    intro k t τ hτ
    have hk : k < L.length := (segmentAt_ends hτ).2.2.2
    have hsome : (segmentAt ls' (o + k, t)).isSome := by simp [hsegAt k t hk, hτ]
    rcases hP.cover _ hsome with ⟨h1, h2⟩ | ⟨⟨i', s⟩, σ, a, hσ, ha, ht⟩
    · exfalso
      simp only at h1 h2
      by_cases hij : i < j₀
      · have := blockBottom_mono (D := D) ls (show i + 1 ≤ j₀ by omega)
        simp only [o, pushedBottom, hij, if_true] at h1 h2
        rw [hK] at hk
        simp only [K] at hk
        rw [blockBottom_succ hl] at this
        omega
      · have := blockBottom_mono (D := D) ls (show j₀ ≤ i by omega)
        simp only [o, pushedBottom, hij, if_false] at h1 h2
        omega
    · obtain ⟨g1, g2⟩ := hP.level _ σ a hσ ha _ ht
      simp only at g1 g2
      obtain rfl : i' = i := by
        rcases Nat.lt_trichotomy i' i with hlt | he | hlt
        · exfalso
          have := blockBottom_mono (D := D) ls (show i' + 1 ≤ i by omega)
          simp only [o, pushedBottom] at g1 g2
          split_ifs at g1 g2 <;> omega
        · exact he
        · exfalso
          have := blockBottom_mono (D := D) ls (show i + 1 ≤ i' by omega)
          rw [hK] at hk
          simp only [o, pushedBottom] at g1 g2 hpb
          split_ifs at g1 g2 hpb <;> omega
      obtain ⟨l₁, hl₁, hσ'⟩ := segmentAt_eq_some.1 hσ
      obtain rfl := Option.some.inj (hl.symm.trans hl₁)
      rw [hname s σ a hσ' ha k t τ ht hk hτ]
      exact hμ s σ hσ' a ha _ ht
  obtain ⟨hpairs, habove, hbelow⟩ := stagePairs_region (u := u) (base := base') (μ := μ') (a := a)
    (q := qf) (j := o) hne hpath hls hμ' fun k h1 h2 => hq k h1 (show k < K by omega)
  have hνW : ∀ s σ, (layerSegments l' i)[s]? = some σ → ν (i, s) = W σ.strand.1 :=
    fun s σ hσ => (hseg i s σ hσ).1
  have hblk' := isStageBlock_cableLayer (ρ := ρ) (l := l') (ν := ν) (j := i) (w := w) (W := W)
    (e := fun s => ((layerSegments l' 0)[s]?).elim [] fun σ => D' σ.strand) hνW
    fun s σ hσ => by
      obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, (layerSegments l' 0)[s]? = some σ₀ :=
        ⟨_, List.getElem?_eq_getElem (by
          rw [length_layerSegments l' 0 i]; exact (List.getElem?_eq_some_iff.1 hσ).1)⟩
      have e0 : σ₀.strand = σ.strand := by
        have := congrArg (·[s]?) ((map_strand_layerSegments l' 0).trans
          (map_strand_layerSegments l' i).symm)
        simpa [List.getElem?_map, hσ, hσ₀] using this
      rw [hσ₀, Option.elim_some, e0]
      exact (hseg i s σ hσ).2.1
  have hbs : ((bottomSlots l).map fun t => ν (i, t)).sum =
      cabledWidth W (l'.dom TangleStrand.reverse PEmpty.elim) := by
    rw [← hl', bottomSlots_renameLayer, map_bottomSlots_eq W (fun t => ν (i, t)) l' i hνW]
    rfl
  have hts : ((topSlots l).map fun t => ν (i, t)).sum =
      cabledWidth W (l'.cod TangleStrand.reverse PEmpty.elim) := by
    rw [← hl', topSlots_renameLayer, map_topSlots_eq W (fun t => ν (i, t)) l' i hνW]
    rfl
  rw [hl'] at hblk'
  refine ⟨regionStages w L, hK ▸ hpairs, ?_, ?_, ?_, ?_⟩
  · rw [hbs, hts]
    exact hblk'.1
  · refine hblk'.2.trans ?_
    rw [← hblk, oddCrossings_renameLayer (base := base') pw, ← hl',
      ← oddCrossings_renameLayer (base := base) pW [l']]
    rfl
  · rw [habove]
    refine sideFlatten_eq (ρ := ρ) ⟨by rw [← hl', dom_renameLayer, List.length_map], ?_⟩ ?_
    · simpa [← hl', bottomSlots_renameLayer] using congrArg List.length (map_bottomSlots l' i)
    intro P y hy
    obtain ⟨t, σ', ht, hσ', e⟩ : ∃ (t : ℕ) (σ' : Segment r'), (bottomSlots l)[P]? = some t ∧
        (layerSegments l' i)[t]? = some σ' ∧ σ'.strand.1 = y.1 := by
      have h := congrArg (·[P]?) (map_bottomSlots l' i)
      simp only [List.getElem?_map, hy, Option.map_some] at h
      obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨σ', hσ', h⟩ := Option.map_eq_some_iff.1 h
      exact ⟨t, σ', by rw [← hl', bottomSlots_renameLayer]; exact ht, hσ', h⟩
    refine ⟨t, ht, ?_, ((hseg i t σ' hσ').2.2 y e.symm).1⟩
    rw [← hl', dom_renameLayer, List.getElem?_map, hy, Option.map_some]
  · rw [← hK, hbelow]
    refine sideFlatten_eq (ρ := ρ) ⟨by rw [← hl', cod_renameLayer, List.length_map], ?_⟩ ?_
    · simpa [← hl', topSlots_renameLayer] using congrArg List.length (map_topSlots l' i)
    intro P y hy
    obtain ⟨t, σ', ht, hσ', e⟩ : ∃ (t : ℕ) (σ' : Segment r'), (topSlots l)[P]? = some t ∧
        (layerSegments l' i)[t]? = some σ' ∧ σ'.strand.1 = y.1 := by
      have h := congrArg (·[P]?) (map_topSlots l' i)
      simp only [List.getElem?_map, hy, Option.map_some] at h
      obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨σ', hσ', h⟩ := Option.map_eq_some_iff.1 h
      exact ⟨t, σ', by rw [← hl', topSlots_renameLayer]; exact ht, hσ', h⟩
    refine ⟨t, ht, ?_, ((hseg i t σ' hσ').2.2 y e.symm).1⟩
    rw [← hl', cod_renameLayer, List.getElem?_map, hy, Option.map_some]

end FoamCat

end
