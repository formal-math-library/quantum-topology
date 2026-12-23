/-
The two ends of the movie of an annulus through a band sum, read at the states of the way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StraightItems
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransport

/-!
# The ends of the way of an annulus

A state without turnbacks is also one of the colours with the parallels of the annulus not counted
and with turnbacks at their place.  So the moves along the first chain are a scalar times one map
from the straight state to that after the first segment, and the moves over the last crossing of
the band one map from the last state to the straight state with two parallels more, both read
through the refinements.

## Main results

* `FoamCat.BandFrame.mem_pushedWay_iff`: the way is the component.
* `FoamCat.BandFrame.exists_eq_smul_wayStart`: **the first piece**.
* `FoamCat.BandFrame.exists_eq_smul_wayEnd`: **the last piece**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- States with the same items have the same stages in the further layers. -/
theorem IsPushedState.middle_eq_of_items {D : TangleStrand r → List (TangleStrand r)}
    {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
    {base base₁ base' base₁' : Option (Fin r) → ℕ} {μ' μ₁ : ℕ × ℕ → ℕ} {a a₁ : ℕ} {qf qf₁ : ℕ → ℤ}
    {f f₁ : ℕ × ℕ → ℕ → ℕ} {ν ν₁ : ℕ × ℕ → ℕ} {q q' q₁ q₁' : ℕ → ℤ}
    {Ml Mu Ml₁ Mu₁ : List (List ℕ)}
    (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu)
    (h₁ : IsPushedState D T T' mid j₀ base₁ base₁' μ₁ a₁ qf₁ f₁ ν₁ q₁ q₁' Ml₁ Mu₁)
    {γ : TowerStage} (e : h.items γ = h₁.items γ) : h.middle = h₁.middle := by
  have len : ∀ (b : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece))
      (s : ℕ → ℤ) (B : ℕ → List TowerStage),
      (refinedPairs T.layers b μ P s B 0 j₀).length = 2 * j₀ := fun b μ P s B => by
    rw [refinedPairs, List.length_flatMap, List.map_congr_left (g := fun _ => 2) fun l hl => ?_]
    · simp [Nat.mul_comm]
    · have := (List.mem_range'_1.1 hl).2
      have := h.lt
      simp [List.getElem?_eq_getElem (show l < T.layers.length by omega)]
  have e' := (List.append_inj e (by rw [len, len])).2
  simp only [List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at e'
  exact e'.1

namespace BandFrame

variable {k : Type} [Field k] {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi hJ

/-- The pieces of the way of `i` are the segments of `i` in the band sum. -/
theorem mem_pushedWay_iff {t : ℕ × ℕ} {τ : Segment r} (hτ : segmentAt T'.layers t = some τ) :
    t ∈ pushedWay M i J side flip j₀ d path z w i ↔ τ.strand.1 = some i := by
  rw [← F.path_pushedMarking M hi hJ i]
  obtain ⟨⟨-, -, hmem, -⟩, hall⟩ := (F.pushedMarking M hi hJ).isCircuit i
  refine ⟨fun h => ?_, hall t τ hτ⟩
  obtain ⟨τ', hτ', hc⟩ := hmem t h
  rwa [Option.some.inj (hτ.symm.trans hτ')]

/-- The colours with the whole way grown are those with two parallels more. -/
theorem grownMultiplicity_pushedWay (m' : Fin r → ℕ) :
    grownMultiplicity T'.layers m' (pushedWay M i J side flip j₀ d path z w i) =
      grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) [] := by
  funext t
  simp only [grownMultiplicity, List.not_mem_nil, if_false, add_zero]
  rw [← F.path_pushedMarking M hi hJ i]
  exact (F.pushedMarking M hi hJ).segmentBase_full i t

variable {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
  {a a' a₁ : ℕ} (ha : a ≤ m' i) (ha' : a' = (bif side then cableBase m' J else 0) + a)
  {qf qg : ℕ → ℤ}
  (hB : qg (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) = 0)
  (hqg : ∀ y, y ≠ blockBottom (pushOffStrands i J side flip) T.layers j₀ +
    (if (((M.path i)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) → qg y = qf y)
  {h : M.IsBandSite m i a' (min posZ posW)}
  {hβ : IsPlanarWord (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.siteOffset m i (min posZ posW + 2) - M.siteOffset m i (min posZ posW))
    (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))}
  {mid : List (TangleLayer r)} {base₁ base₁' : Option (Fin r) → ℕ} {f₁ : ℕ × ℕ → ℕ → ℕ}
  {ν₁ : ℕ × ℕ → ℕ} {Ml₁ Mu₁ : List (List ℕ)}
  (hpar : ∀ c, Odd (base₁ c) ↔ Odd (cableBase m c))
  {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
  {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
  {n : ℕ} {pos : ℕ → ℕ} {S : List TowerStage} {hS : towerAfter u.length S = v.length}

include hcol ha hB hqg hpar

omit hB hqg ha in
/-- **The straight state named as at the start of the way**, with any shifts that agree with its
own. -/
theorem exists_straightStart
    (hA : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base₁ base₁'
      (grownMultiplicity T'.layers m' []) a₁ qf f₁ ν₁
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀,
      l < (pushOffStrands i J side flip σ.strand).length →
      (pushOffStrands i J side flip σ.strand)[laneIndex
        (pushOffStrands i J side flip σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase m' z₀.1)
    (hmid : mid.length = 2) {qL qU : ℕ → ℤ}
    (eL : ∀ l ≤ j₀, qf (blockBottom (pushOffStrands i J side flip) T.layers l) = qL l)
    (eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length →
      qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2) = qU l) :
    ∃ hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ (cableBase m) (cableBase m')
        (grownMultiplicity T'.layers m' []) a qf (wayChains M m' i J side flip 0)
        (M.reachedMultiplicity m i 0) qL qU (wayRows M m m' i J side 1 false)
        (wayRows M m m' i J side 1 false),
      stateStage T.layers base₁ hA.lowerBundles
          (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0 =
        stateStage T.layers (cableBase m) hs.lowerBundles qL 0 ∧
      (∀ γ, hA.items γ = hs.items γ) ∧ hs.middle = hA.middle ∧
      Ml₁ = wayRows M m m' i J side 1 false ∧ Mu₁ = wayRows M m m' i J side 1 false := by
  obtain ⟨mid₂, h₂, hev, hT'⟩ := F.layers
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hA.layers.symm.trans hT'))
  obtain ⟨Ml, Mu, hs₀⟩ := (hmid ▸ F.lanes : IsPushedLanes (pushOffStrands i J side flip) u T.layers
      T'.layers j₀ mid.length path).exists_isPushedState (T := T) (T' := T') (a := a) (qf := qf)
    (q := qL) (q' := qU) (m := m) (m' := m') (J := [])
    (isDoubling_pushOffStrands i J side flip) (fun b => by simp [pushOffStrands]) hA.layers
    hA.mid_ne (hev _) hA.pos hA.lt (fun y => by rw [hcol]) (by simp [CarriesPairs])
    (fun _ _ _ _ _ _ _ _ _ => by simp) hA.inside eL
    (fun l hl hlT => by rw [hmid]; exact eU l hl hlT)
  have hs := hs₀.congr_valid (g := wayChains M m' i J side flip 0)
    (ν' := M.reachedMultiplicity m i 0) (fun s σ hσ l hl => by
      have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hl)
      rw [F.chainMultiplicity_straight m' hσ rfl hl hz]
      simp [wayChains, hσ, hz])
    fun s σ _ => by rw [M.reachedMultiplicity_start, F.chainTotal_straight hcol]
  obtain ⟨eMl, eMu, eS, -⟩ := hA.items_congr (m := m')
    (funext fun s => by simp) hs hpar
    (fun s σ hσ l hl => by
      have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hl)
      rw [hf₁ s σ hσ l _ hl hz]
      simp [wayChains, hσ, hz]) eL eU (0, 0, [])
  have eI := fun γ => (hA.items_congr (m := m') (funext fun s => by simp) hs hpar
    (fun s σ hσ l hl => by
      have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hl)
      rw [hf₁ s σ hσ l _ hl hz]
      simp [wayChains, hσ, hz]) eL eU γ).2.2.2
  subst eMl eMu
  have emA := hA.middle_eq_of_items hs (eI (0, 0, []))
  have hne := hA.lt
  have h0 : 0 < (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
  -- the rows next to the band
  have eR : Ml₁ = wayRows M m m' i J side 1 false ∧ Mu₁ = wayRows M m m' i J side 1 false := by
    obtain ⟨-, low, upp⟩ := hA.below_eq_above (m := m') (funext fun s => by simp)
    have row : ∀ (P : ℕ) (y : TangleStrand r), (levelWord u T.layers j₀)[P]? = some y →
        (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m')
          (wayChains M m' i J side flip 0) j₀)[P]? =
          some (bundleRow m' i J side y (cableBase m y.1)) ∧
        (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m')
          (wayChains M m' i J side flip 0) j₀)[P]? =
          some (bundleRow m' i J side y (cableBase m y.1)) := by
      intro P y hy
      have straight : ∀ (t : ℕ × ℕ) (τ : Segment r), segmentAt T.layers t = some τ →
          τ.strand.1 = y.1 → laneRow (pushOffStrands i J side flip)
            (wayChains M m' i J side flip 0 t) y = bundleRow m' i J side y (cableBase m y.1) := by
        intro t τ hτ hy'
        have e := laneRow_eq_bundleRow (flip := flip) (J := J) hcol (y := y)
          (g := wayChains M m' i J side flip 0 t) (p := False) fun l z₀ hl hz => by
            obtain ⟨z', hl', hz', ez⟩ := pushOff_lane_name hy'.symm hz hl
            simp [wayChains, hτ, hz', ez]
        simpa using e
      obtain ⟨p', hp'⟩ : ∃ p', j₀ = p' + 1 := ⟨j₀ - 1, by have := hA.pos; omega⟩
      constructor
      · have hll := List.getElem?_eq_getElem (show p' < T.layers.length by omega)
        subst hp'
        obtain ⟨t, τ, ht, hτ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).2 _ rfl y
          (by simpa [levelWord, hll] using hy)
        simp only [belowRows, hll, Option.elim_some, List.getElem?_zipWith, hy, ht]
        rw [straight _ τ hτ ec]
      · have hll := List.getElem?_eq_getElem hne
        obtain ⟨t, τ, ht, hτ, ec, -⟩ := (exists_segment_of_slots (k := P) hll).1 _ rfl y
          (by rw [← (levelWord_eq T.isPath).1 j₀ _ hll]; exact hy)
        simp only [aboveRows, hll, Option.elim_some, List.getElem?_zipWith, hy, ht]
        rw [straight _ τ hτ ec]
    obtain ⟨e₁, e₂⟩ : (if j₀ = j₀ then Ml₁ else _) = _ ∧ (if j₀ = j₀ then Mu₁ else _) = _ :=
      ⟨(hs.below_eq_above (m := m') (funext fun s => by simp)).2.1 j₀ le_rfl,
        (hs.below_eq_above (m := m') (funext fun s => by simp)).2.2 j₀ le_rfl hne.le⟩
    simp only [if_true] at e₁ e₂
    have emid : M.straddleMid m i 1 false = M.siteLevel m i := by
      simp only [TangleMarking.straddleMid, TangleMarking.midBelow,
        TangleMarking.midAbove, TangleMarking.siteLevel]
      refine List.ext_getElem? fun P => ?_
      obtain ⟨y₀, hy₀, -, hr⟩ := M.exists_markStrand i
      cases hu : M.runsUp (M.point i) <;>
        simp only [cond_false, cond_true, List.getElem?_mapIdx, List.getElem?_map] <;>
        rcases hy : (levelWord u T.layers (M.point i).1)[P]? with _ | y <;>
        simp [TangleMarking.midMultiplicity]
      all_goals
        intro hP
        subst hP
        rw [hy] at hy₀
        cases hy₀
        simp_all
    constructor <;> refine List.ext_getElem? fun P => ?_
    all_goals
      rw [wayRows, hi, List.getElem?_zipWith, emid, TangleMarking.siteLevel, hi,
        List.getElem?_map]
      rcases hy : (levelWord u T.layers j₀)[P]? with _ | y
      · rw [List.getElem?_eq_none_iff] at hy
        have := hA.above_lower.1.length_eq
        have := hA.below_upper.1.length_eq
        simp
        omega
    · rw [e₁, (row P y hy).1]
      simp
    · rw [e₂, (row P y hy).2]
      simp
  obtain ⟨rfl, rfl⟩ := eR
  exact ⟨hs, eS, eI, emA.symm, rfl, rfl⟩

omit hB in
/-- **Moves along the first chain** are a scalar times one map between the straight state and
that after the first segment, either way. -/
theorem exists_eq_smul_wayStart {hst : IsPassState (M.path i).length 1 false}
    (hA : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base₁ base₁'
      (grownMultiplicity T'.layers m' []) a₁ qf f₁ ν₁
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀,
      l < (pushOffStrands i J side flip σ.strand).length →
      (pushOffStrands i J side flip σ.strand)[laneIndex
        (pushOffStrands i J side flip σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase m' z₀.1)
    (hmid : mid.length = 2)
    (hγA : IsStageBlock (sideTops (hA.lowerBundles j₀)).sum (sideBottoms (hA.upperBundles j₀)).sum
      [((0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
        (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))) : TowerStage)]
      hA.middle)
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ q, 0 < q →
      q < (laneBlock (pushOffStrands i J side flip) L).length →
      qg (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + q) = 0)
    (hG : ∀ p < n, IsStageMove (pos p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      ∃ t ∈ path (((M.path i)[0]?).getD (0, 0)) (originalLane i side i), pos p = 2 * t.1) :
    (∀ {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)},
      IsRefinement u.length (stateStage T.layers base₁ hA.lowerBundles
          (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
        (hA.items (0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
            (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J)))) θA →
      ∀ {θ' : h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length (P n) (hP n)}, F.IsWayCut M qg m' a 1 false h hst θ' →
      ∀ {f : towerArrow k u.length S hS ⟶ h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ},
        IsFreeLift (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
          else 2 * M.stepLevel i 0 + 2) 3 f →
        ∃ c : k, θA ≫
            seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
          c • (f ≫ θ')) ∧
    (∀ {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P n) (hP n)},
      IsRefinement u.length (stateStage T.layers base₁ hA.lowerBundles
          (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
        (hA.items (0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
            (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J)))) θA →
      ∀ {θ' : h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length (P 0) (hP 0)}, F.IsWayCut M qg m' a 1 false h hst θ' →
      ∀ {f : h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length S hS},
        IsFreeLift (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
          else 2 * M.stepLevel i 0 + 2) 3 f →
        ∃ c : k, θ' ≫
            seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
          c • (f ≫ θA)) := by
  have hs' := F.isPushedState_way M hi hcol le_rfl hst ha hA.layers
    (by rw [hmid]; exact hinside)
  have h0 : 0 < (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
  obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment i h0
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  obtain ⟨-, -, -, -, hup, hdown⟩ := M.mark_side i
  simp only [hi] at hup hdown
  rw [M.stepLevel_eq h0] at hup hdown ⊢
  simp only [List.getElem?_eq_getElem h0, Option.getD_some] at hqg hG
  simp only [hi]
  set i₀ := ((M.path i)[0]).1
  have hit : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  have hadj : i₀ + 1 = j₀ ∨ i₀ = j₀ := by
    cases hu : M.runsUp (j₀, posW)
    exacts [Or.inl (hdown hu).symm, Or.inr (hup hu).symm]
  have hne := hA.lt
  have hb : ∀ l ≤ T.layers.length, l ≠ j₀ →
      blockBottom (pushOffStrands i J side flip) T.layers l ≠
        blockBottom (pushOffStrands i J side flip) T.layers j₀ := fun l hl hlj => by
    rcases Nat.lt_or_gt_of_ne hlj with g | g
    · exact (blockBottom_lt hA.doubling _ g hne.le).ne
    · exact (blockBottom_lt hA.doubling _ g hl).ne'
  have top : ∀ l, T.layers.length ≤ l → blockBottom (pushOffStrands i J side flip) T.layers l =
      blockBottom (pushOffStrands i J side flip) T.layers T.layers.length := fun l hl => by
    simp [blockBottom, List.take_of_length_le hl]
  -- the straight state with turnbacks at `a`, the shifts at the far side those of the way
  set qL : ℕ → ℤ := if i₀ < j₀ then
      fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)
    else fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l) with hqL
  set qU : ℕ → ℤ := if i₀ < j₀ then
      fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)
    else fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2) with hqU
  have eL : ∀ l ≤ j₀, qf (blockBottom (pushOffStrands i J side flip) T.layers l) = qL l :=
    fun l hl => by
      simp only [hqL]
      split_ifs with g
      · rfl
      · refine (hqg _ ?_).symm
        have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers hl
        simp only [g, if_false]
        omega
  have eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length →
      qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2) = qU l := fun l hl _ => by
    simp only [hqU]
    split_ifs with g
    · refine (hqg _ ?_).symm
      have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers hl
      simp only [g, if_true]
      omega
    · rfl
  obtain ⟨hs, eS, eI, emA, eM₁, eM₂⟩ :=
    F.exists_straightStart M hi hJ hcol hpar (a := a) hA hf₁ hmid eL eU
  subst eM₁ eM₂
  rw [eS, eI]
  have hγ : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
      [((0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
        (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))) : TowerStage)]
      hs.middle := by
    rw [(hs.lowerBundles_spec le_rfl).2.2.2.1, (hs.upperBundles_spec le_rfl hne.le).2.2.1, emA]
    rw [(hA.lowerBundles_spec le_rfl).2.2.2.1, (hA.upperBundles_spec le_rfl hne.le).2.2.1] at hγA
    simpa only [if_true] using hγA
  have hstep : ∀ s : ℕ × ℕ, s.1 ≠ i₀ →
      (s ∈ (M.path i).take (0 + 1) ↔ s ∈ (M.path i).take 0) := fun s hs' =>
    TangleMarking.mem_take_succ_iff h0 hs'
  have hν : ∀ b t, b ≠ i₀ → M.reachedMultiplicity m i 0 (b, t) =
      M.reachedMultiplicity m i 1 (b, t) := fun b t hb => by
    simp only [TangleMarking.reachedMultiplicity]
    rw [if_congr (hstep (b, t) hb) rfl rfl]
  have hch : ∀ b t, b ≠ i₀ →
      wayChains M m' i J side flip 0 (b, t) = wayChains M m' i J side flip 1 (b, t) :=
    fun b t hb => by
      funext q
      simp only [wayChains, hstep (b, t) hb]
  have hlev : ∀ t ∈ path ((M.path i)[0]) (originalLane i side i),
      pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 i₀ ≤ t.1 ∧
        t.1 < (blockBottom (pushOffStrands i J side flip) T.layers (i₀ + 1) +
          if i₀ < j₀ then 0 else 2) :=
    fun t ht => F.lanes.level _ σ _ hσ (originalLane_lt hc) t ht
  have hμ : ∀ b t, (b < pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 i₀ ∨
      (blockBottom (pushOffStrands i J side flip) T.layers (i₀ + 1) +
        if i₀ < j₀ then 0 else 2) ≤ b) →
      grownMultiplicity T'.layers m' [] (b, t) = grownMultiplicity T'.layers m'
        (reachedPieces M i J side flip j₀ d path z w 1 false) (b, t) := fun b t hb => by
    simp only [grownMultiplicity, List.not_mem_nil, if_false]
    rw [if_neg]
    rw [mem_reachedPieces J side flip j₀ d path z w le_rfl hst]
    rintro ⟨p, hp, ⟨hp', g⟩ | ⟨hp', -⟩⟩
    · obtain rfl : p = 0 := by omega
      have := hlev _ g
      omega
    · simp at hp'
  have hmidle : hs.middle = hs'.middle := by
    refine innerPairs_congr (by
      have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers hne.le
      have := hs.length_layers
      omega) (fun q hq t => hμ _ t ?_) fun q hq₀ hq => ?_
    · rw [hmid] at hq
      simp only [pushedBottom]
      rcases hadj with g | g
      · simp only [show i₀ < j₀ by omega, if_true, g]
        omega
      · simp only [g, lt_irrefl, if_false]
        omega
    · rw [hmid] at hq
      obtain rfl : q = 1 := by omega
      refine (hqg _ ?_).symm
      split_ifs <;> omega
  have h00 : qL 0 = qg (blockBottom (pushOffStrands i J side flip) T.layers 0) := by
    have := blockBottom_lt hA.doubling T.layers hA.pos hne.le
    simp only [hqL]
    split_ifs with g
    · exact (hqg _ (by simp only [g, if_true]; omega)).symm
    · rfl
  have h0' : stateStage T.layers (cableBase m) hs.lowerBundles qL 0 =
      stateStage T.layers (cableBase m) hs'.lowerBundles
        (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l)) 0 ∧
      (stateStage T.layers (cableBase m) hs.lowerBundles qL 0).word = [] := by
    have w₀ := (hs.lowerBundles_spec (Nat.zero_le _)).1
    have w₁ := (hs'.lowerBundles_spec (Nat.zero_le _)).1
    simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil,
      word_junctionStage_grown (K := []) (by simp [CarriesPairs]) qf] at w₀
    simp only [blockBottom, List.take_zero, List.flatMap_nil, List.length_nil,
      word_junctionStage_grown (F.carriesPairs_reached M (x := 1) (e := false) (ha := ha))
        qg] at w₁
    simp only [stateStage, TowerStage.word] at w₀ w₁ ⊢
    exact ⟨Prod.ext rfl (Prod.ext (by rw [h00]) (w₀.symm.trans w₁)), w₀.symm⟩
  have hbelow : ∀ l' ≤ T.layers.length, l' ≠ i₀ + 1 →
      (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m')
        (wayChains M m' i J side flip 0) l').map List.sum =
      (belowRows (pushOffStrands i J side flip) u T.layers (cableBase m')
        (wayChains M m' i J side flip 1) l').map List.sum := fun l' hl' hne => by
    rw [← hs.map_sum_belowRows hl', ← hs'.map_sum_belowRows hl']
    exact belowMultiplicities_congr fun b t e => hν b t (by omega)
  have habove : ∀ l' ≤ T.layers.length, l' ≠ i₀ →
      (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m')
        (wayChains M m' i J side flip 0) l').map List.sum =
      (aboveRows (pushOffStrands i J side flip) u T.layers (cableBase m')
        (wayChains M m' i J side flip 1) l').map List.sum := fun l' hl' hne => by
    rw [← hs.map_sum_aboveRows hl', ← hs'.map_sum_aboveRows hl']
    exact aboveMultiplicities_congr_level fun t => hν l' t hne
  have hγ' : IsStageBlock (sideTops (hs'.lowerBundles j₀)).sum
      (sideBottoms (hs'.upperBundles j₀)).sum
      [((0, 0, (M.passRows m i a' (min posZ posW) 1 false).middle
        (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J))) : TowerStage)]
      hs'.middle := by
    rw [(hs'.lowerBundles_spec le_rfl).2.2.2.1, (hs'.upperBundles_spec le_rfl hne.le).2.2.1,
      ← hmidle]
    rw [(hs.lowerBundles_spec le_rfl).2.2.2.1, (hs.upperBundles_spec le_rfl hne.le).2.2.1] at hγ
    simpa only [if_true] using hγ
  have window : ∀ p < n, ∀ lo hi' : ℕ,
      (∀ t ∈ path ((M.path i)[0]) (originalLane i side i), lo ≤ t.1 ∧ t.1 < hi') →
      2 * lo ≤ pos p ∧ pos p + 3 ≤ 2 * hi' + 1 ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G' : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos p) G' (G p) ∧ (False → IsIso G') := by
    intro p hp lo hi' hbd
    obtain ⟨hmove, t, ht, ep⟩ := hG p hp
    obtain ⟨h₁, h₂⟩ := hbd t ht
    obtain ⟨_, _, _, _, _, _, _, _, hl, hl', G', -, hG'⟩ := hmove.exists_isLift
    exact ⟨by omega, by omega, _, _, _, _, _, _, _, _, hl, hl', G', hG', False.elim⟩
  rcases hadj with g | g
  · have hlt : i₀ < j₀ := by omega
    rw [if_pos (show ((M.path i)[0]).1 < j₀ from hlt)]
    have hμ' := fun b t hb => hμ b t (show _ by simpa [pushedBottom, hlt] using hb)
    have hq : ∀ l, l ≠ i₀ → l ≠ i₀ + 1 →
        qL l = qg (blockBottom (pushOffStrands i J side flip) T.layers l) := fun l h₁ h₂ => by
      rw [hqL, if_pos hlt]
      refine (hqg _ ?_).symm
      rw [if_pos (show ((M.path i)[0]).1 < j₀ from hlt), Nat.add_zero]
      rcases Nat.lt_or_ge T.layers.length l with g' | g'
      · rw [top l g'.le]
        exact hb _ le_rfl (by omega)
      · exact hb l g' (by omega)
    have eqU : qU = fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2) := by
      rw [hqU, if_pos hlt]
    have hp : (sideBottoms (hs.lowerBundles i₀)).sum = (sideBottoms (hs'.lowerBundles i₀)).sum := by
      rw [(hs.lowerBundles_spec hlt.le).2.2.1, (hs'.lowerBundles_spec hlt.le).2.2.1,
        hbelow _ hit.le (by omega)]
    have ht : (sideTops (hs.lowerBundles (i₀ + 1))).sum =
        (sideTops (hs'.lowerBundles (i₀ + 1))).sum := by
      rw [(hs.lowerBundles_spec (by omega)).2.2.2.1, (hs'.lowerBundles_spec (by omega)).2.2.2.1,
        if_pos g, if_pos g]
    have hwin := fun p hp => window p hp _ _ fun t ht => by
      simpa [pushedBottom, hlt] using hlev t ht
    refine ⟨fun hθA _ hθ' f hf => ?_, fun hθA _ hθ' f hf => ?_⟩ <;> obtain ⟨_, hs₂, hr'⟩ := hθ' <;>
      obtain rfl := List.append_cancel_left
        (List.append_cancel_right (hA.layers.symm.trans hs₂.layers))
    · obtain ⟨c, e, -⟩ := hs.exists_eq_smul_lower hs' (pos := pos) (Q := fun _ => False) hγ hlt hit
        hch hν hμ' ⟨rfl, rfl⟩ hq eqU hmidle h0'.1 (fun _ => h0'.2) hp ht hθA hr' hf hwin
      exact ⟨c, e⟩
    · obtain ⟨c, e, -⟩ := hs'.exists_eq_smul_lower hs (pos := pos) (Q := fun _ => False) hγ' hlt hit
        (fun b t hb => (hch b t hb).symm) (fun b t hb => (hν b t hb).symm)
        (fun b t hb => (hμ' b t hb).symm) ⟨rfl, rfl⟩ (fun l h₁ h₂ => (hq l h₁ h₂).symm)
        eqU.symm hmidle.symm h0'.1.symm (fun _ => h0'.1 ▸ h0'.2) hp.symm ht.symm hr' hθA hf hwin
      exact ⟨c, e⟩
  · have hge : ¬ i₀ < j₀ := by omega
    rw [if_neg (show ¬ ((M.path i)[0]).1 < j₀ from hge)]
    have hμ' : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers i₀ + mid.length ∨
        blockBottom (pushOffStrands i J side flip) T.layers (i₀ + 1) + mid.length ≤ b) →
        grownMultiplicity T'.layers m' [] (b, t) = grownMultiplicity T'.layers m'
          (reachedPieces M i J side flip j₀ d path z w 1 false) (b, t) := fun b t hb =>
      hμ b t (by simpa [pushedBottom, hge, hmid] using hb)
    have eqL : qL = fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l) := by
      rw [hqL, if_neg hge]
    have hq : ∀ l, l ≠ i₀ → l ≠ i₀ + 1 →
        qU l = qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2) := fun l h₁ h₂ => by
      rw [hqU, if_neg hge]
      refine (hqg _ ?_).symm
      rw [if_neg (show ¬ ((M.path i)[0]).1 < j₀ from hge)]
      rcases Nat.lt_or_ge T.layers.length l with g' | g'
      · rw [top l g'.le]
        have := hb _ le_rfl (show T.layers.length ≠ j₀ by omega)
        omega
      · have := hb l g' (by omega)
        omega
    have hp : (sideBottoms (hs.upperBundles i₀)).sum = (sideBottoms (hs'.upperBundles i₀)).sum := by
      rw [(hs.upperBundles_spec (by omega) hit.le).2.2.1,
        (hs'.upperBundles_spec (by omega) hit.le).2.2.1, if_pos g, if_pos g]
    have ht : (sideTops (hs.upperBundles (i₀ + 1))).sum =
        (sideTops (hs'.upperBundles (i₀ + 1))).sum := by
      rw [(hs.upperBundles_spec (by omega) hit).2.2.2.1,
        (hs'.upperBundles_spec (by omega) hit).2.2.2.1, habove _ hit (by omega)]
    have hwin := fun p hp => window p hp
      (blockBottom (pushOffStrands i J side flip) T.layers i₀ + 2)
      (blockBottom (pushOffStrands i J side flip) T.layers (i₀ + 1) + 2) fun t ht => by
        simpa [pushedBottom, hge] using hlev t ht
    refine ⟨fun hθA _ hθ' f hf => ?_, fun hθA _ hθ' f hf => ?_⟩ <;> obtain ⟨_, hs₂, hr'⟩ := hθ' <;>
      obtain rfl := List.append_cancel_left
        (List.append_cancel_right (hA.layers.symm.trans hs₂.layers))
    · obtain ⟨c, e, -⟩ := hs.exists_eq_smul_upper hs' (pos := pos) (Q := fun _ => False) hγ
        (show j₀ ≤ i₀ by omega) hit hch hν hμ' ⟨rfl, rfl⟩ eqL hq hmidle hp ht hθA hr' hf
        fun p hp => by rw [hmid]; exact hwin p hp
      exact ⟨c, e⟩
    · obtain ⟨c, e, -⟩ := hs'.exists_eq_smul_upper hs (pos := pos) (Q := fun _ => False) hγ'
        (show j₀ ≤ i₀ by omega) hit (fun b t hb => (hch b t hb).symm)
        (fun b t hb => (hν b t hb).symm) (fun b t hb => (hμ' b t hb).symm)
        ⟨rfl, rfl⟩ eqL.symm (fun l h₁ h₂ => (hq l h₁ h₂).symm) hmidle.symm hp.symm
        ht.symm hr' hθA hf fun p hp => by rw [hmid]; exact hwin p hp
      exact ⟨c, e⟩

omit hB hqg hpar ha hi hJ in
/-- With the whole way grown the chains carry the parallels of two more. -/
theorem wayChains_length {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers s = some σ) {l : ℕ}
    {z₀ : TangleStrand r} (hl : l < (pushOffStrands i J side flip σ.strand).length)
    (hz : (pushOffStrands i J side flip σ.strand)[laneIndex
      (pushOffStrands i J side flip σ.strand).length σ.strand.2 l]? = some z₀) :
    wayChains M m' i J side flip (M.path i).length s l =
      cableBase (Function.update m' i (m' i + 2)) z₀.1 := by
  have hmem : s ∈ M.path i ↔ σ.strand.1 = some i := by
    obtain ⟨⟨-, -, hmem, -⟩, hall⟩ := M.isCircuit i
    refine ⟨fun h => ?_, hall s σ hσ⟩
    obtain ⟨σ', hσ', hc⟩ := hmem s h
    rwa [Option.some.inj (hσ.symm.trans hσ')]
  simp only [wayChains, hσ, Option.elim_some, List.take_length, hmem, hz]
  obtain ⟨⟨c, b⟩, hσs⟩ : ∃ y, σ.strand = y := ⟨_, rfl⟩
  rw [hσs] at hl hz ⊢
  have hJi : J ≠ some i := F.slid_ne
  by_cases hc : c = some i
  · subst hc
    have hl' : l = 0 ∨ l = 1 := by
      simp [pushOffStrands] at hl
      cases side <;> cases b <;> simp at hl <;> omega
    rcases hl' with rfl | rfl <;> cases side <;> cases b <;>
      simp [pushOffStrands, laneIndex, originalLane] at hz ⊢ <;> subst hz <;>
      rcases J with _ | c' <;> simp_all [cableBase]
  · have hl' : l = 0 := by
      simp [pushOffStrands, hc] at hl
      omega
    subst hl'
    simp [pushOffStrands, hc, laneIndex] at hz
    subst hz
    rcases c with _ | c' <;> simp_all [cableBase]

include ha' in
/-- **Moves over the last crossing of the band** are a scalar times one map between the last
state and the straight state with two parallels more, either way. -/
theorem exists_eq_smul_wayEnd {hst : IsPassState (M.path i).length (M.path i).length false}
    (hC : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base₁ base₁'
      (grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) []) a₁ qf f₁ ν₁
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀,
      l < (pushOffStrands i J side flip σ.strand).length →
      (pushOffStrands i J side flip σ.strand)[laneIndex
        (pushOffStrands i J side flip σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase (Function.update m' i (m' i + 2)) z₀.1)
    (hmid : mid.length = 2) {γ' : TowerStage}
    (hγC : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ'] hC.middle ∧ blockShift [γ'] hC.middle = 0)
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ q, 0 < q →
      q < (laneBlock (pushOffStrands i J side flip) L).length →
      qg (pushedBottom (pushOffStrands i J side flip) T.layers j₀ 2 l + q) = 0)
    (hG : ∀ p < n, IsStageMove (pos p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      ∃ b, (b = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
        b = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 1) ∧ pos p = 2 * b) :
    (∀ {θ : h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length (P 0) (hP 0)},
      F.IsWayCut M qg m' a (M.path i).length false h hst θ →
      ∀ {θC : towerArrow k u.length S hS ⟶ towerArrow k u.length (P n) (hP n)},
      IsRefinement u.length (stateStage T.layers base₁ hC.lowerBundles
          (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
        (hC.items γ') θC →
      ∀ {f : h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length S hS},
        IsFreeLift (2 * (M.point i).1) 3 f →
        ∃ c : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
          c • (f ≫ θC)) ∧
    (∀ {θ : h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ ⟶
          towerArrow k u.length (P n) (hP n)},
      F.IsWayCut M qg m' a (M.path i).length false h hst θ →
      ∀ {θC : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)},
      IsRefinement u.length (stateStage T.layers base₁ hC.lowerBundles
          (fun l => qf (blockBottom (pushOffStrands i J side flip) T.layers l)) 0) []
        (hC.items γ') θC →
      ∀ {f : towerArrow k u.length S hS ⟶ h.straddledArrow k hst
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l))
          (fun l => qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2)) 0 hβ},
        IsFreeLift (2 * (M.point i).1) 3 f →
        ∃ c : k, θC ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
          c • (f ≫ θ)) := by
  have h0 : 1 ≤ (M.path i).length := Nat.lt_of_succ_lt (M.one_lt_length_path i)
  have hs' := F.isPushedState_way M hi hcol h0 hst ha hC.layers (by rw [hmid]; exact hinside)
  simp only [hi]
  have hne := hC.lt
  have eμ := F.grownMultiplicity_pushedWay M hi hJ m'
  set lv := blockBottom (pushOffStrands i J side flip) T.layers j₀ +
    (if (((M.path i)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) with hlv
  have lvb : lv = blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      lv = blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2 := by
    rw [hlv]
    split_ifs <;> simp
  -- the straight state named with turnbacks at `a`, its shifts off the cut those of the way
  set sL : ℕ → ℤ := fun l => if l = j₀ then
      qf (blockBottom (pushOffStrands i J side flip) T.layers j₀)
    else qg (blockBottom (pushOffStrands i J side flip) T.layers l) with hsL
  set sU : ℕ → ℤ := fun l => if l = j₀ then
      qf (blockBottom (pushOffStrands i J side flip) T.layers j₀ + 2)
    else qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2) with hsU
  have eL : ∀ l ≤ j₀, qf (blockBottom (pushOffStrands i J side flip) T.layers l) = sL l :=
    fun l hl => by
      simp only [hsL]
      split_ifs with g
      · rw [g]
      · refine (hqg _ ?_).symm
        have := blockBottom_lt hC.doubling T.layers (show l < j₀ by omega) hne.le
        rcases lvb with e | e <;> omega
  have eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length →
      qf (blockBottom (pushOffStrands i J side flip) T.layers l + 2) = sU l := fun l hl hlT => by
    simp only [hsU]
    split_ifs with g
    · rw [g]
    · refine (hqg _ ?_).symm
      have := blockBottom_lt hC.doubling T.layers (show j₀ < l by omega) hlT
      rcases lvb with e | e <;> omega
  obtain ⟨mid₂, -, hev, hT'⟩ := F.layers
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hC.layers.symm.trans hT'))
  obtain ⟨Ml, Mu, hs₀⟩ := (hmid ▸ F.lanes : IsPushedLanes (pushOffStrands i J side flip) u T.layers
      T'.layers j₀ mid.length path).exists_isPushedState (T := T) (T' := T') (a := a) (qf := qf)
    (q := sL) (q' := sU) (m := m) (m' := m') (J := pushedWay M i J side flip j₀ d path z w i)
    (isDoubling_pushOffStrands i J side flip) (fun b => by simp [pushOffStrands]) hC.layers
    hC.mid_ne (hev _) hC.pos hne (fun y => by rw [hcol])
    (carriesPairs_of_name ha fun t ht τ hτ => (F.mem_pushedWay_iff M hi hJ hτ).1 ht)
    (fun s σ l hσ hl t ht t' ht' hmem => by
      obtain ⟨τ, hτ, hc⟩ := (F.lanes.joins s σ hσ l _ hl (List.getElem?_eq_getElem
        (laneIndex_lt _ hl))).exists_segmentAt ht
      obtain ⟨τ', hτ', hc'⟩ := (F.lanes.joins s σ hσ l _ hl (List.getElem?_eq_getElem
        (laneIndex_lt _ hl))).exists_segmentAt ht'
      rw [F.mem_pushedWay_iff M hi hJ hτ', hc', ← hc]
      exact (F.mem_pushedWay_iff M hi hJ hτ).1 hmem)
    hC.inside eL (fun l hl hlT => by rw [hmid]; exact eU l hl hlT)
  rw [eμ] at hs₀
  have hch : ∀ s σ, segmentAt T.layers s = some σ →
      ∀ l < (pushOffStrands i J side flip σ.strand).length,
      chainMultiplicity path
          (grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) []) s l =
        wayChains M m' i J side flip (M.path i).length s l := fun s σ hσ l hl => by
    have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hl)
    rw [F.chainMultiplicity_straight _ hσ rfl hl hz, F.wayChains_length M hcol hσ hl hz]
  have hs := hs₀.congr_valid (g := wayChains M m' i J side flip (M.path i).length)
    (ν' := M.reachedMultiplicity m i (M.path i).length) hch fun s σ hσ => by
      rw [chainTotal, hσ, Option.elim_some, hs'.total s σ hσ]
      exact congrArg List.sum (List.map_congr_left fun l hl => hch s σ hσ l (List.mem_range.1 hl))
  obtain ⟨eMl, eMu, eS, eI⟩ := hC.items_congr (m := Function.update m' i (m' i + 2))
    (funext fun s => by simp) hs hpar
    (fun s σ hσ l hl => by
      have hz := List.getElem?_eq_getElem (laneIndex_lt σ.strand.2 hl)
      rw [hf₁ s σ hσ l _ hl hz, F.wayChains_length M hcol hσ hl hz]) eL eU γ'
  subst eMl eMu
  have emC := hC.middle_eq_of_items hs eI
  rw [eS, eI]
  obtain ⟨hγ, hd⟩ := F.isStageBlock_way M hi hcol h0 hst ha hs'.layers hs'.inside ha' hB
  have hγ' : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
      [γ'] hs.middle := by
    have hγC' := hγC.1
    rw [(hs.lowerBundles_spec le_rfl).2.2.2.1, (hs.upperBundles_spec le_rfl hne.le).2.2.1, ← emC]
    rw [(hC.lowerBundles_spec le_rfl).2.2.2.1,
      (hC.upperBundles_spec le_rfl hne.le).2.2.1] at hγC'
    simpa only [if_true] using hγC'
  have hμ : ∀ b t, (b < blockBottom (pushOffStrands i J side flip) T.layers j₀ ∨
      blockBottom (pushOffStrands i J side flip) T.layers j₀ + mid.length ≤ b) →
      grownMultiplicity T'.layers m'
          (reachedPieces M i J side flip j₀ d path z w (M.path i).length false) (b, t) =
        grownMultiplicity T'.layers (Function.update m' i (m' i + 2)) [] (b, t) := fun b t hb => by
    rw [← eμ]
    simp only [grownMultiplicity]
    congr 1
    refine if_congr ⟨List.mem_of_mem_take, fun g => ?_⟩ rfl rfl
    rw [mem_reachedPieces J side flip j₀ d path z w h0 hst]
    simp only [pushedWay, show ¬ some i = J from fun e => F.slid_ne e.symm, if_false,
      List.append_nil, List.mem_flatMap, lanePiece, List.mem_append] at g
    obtain ⟨e, he, g | g⟩ := g <;> obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem he
    · exact ⟨p, hp, .inl ⟨hp, g⟩⟩
    · by_cases hp' : p + 1 < (M.path i).length
      · exact ⟨p, hp, .inr ⟨by simpa using hp', g⟩⟩
      · obtain ⟨τ, -, -, hcol'⟩ := mem_laneBridge g
        have := (mem_bandColumn hcol').2.2.1
        rw [hmid] at hb
        omega
  have hd' : blockShift [(0, 0, (M.passRows m i a' (min posZ posW) (M.path i).length false).middle
      (M.levelBand i (min posZ posW) (m i) (cableBase m J) (cableBase m J)))] hs'.middle =
      blockShift [γ'] hs.middle := hd.trans (by rw [← emC]; exact hγC.2.symm)
  have hqL : ∀ l, l ≠ j₀ → qg (blockBottom (pushOffStrands i J side flip) T.layers l) = sL l :=
    fun l hl => by simp [hsL, hl]
  have hqU : ∀ l, l ≠ j₀ → qg (blockBottom (pushOffStrands i J side flip) T.layers l + 2) = sU l :=
    fun l hl => by simp [hsU, hl]
  have window : ∀ p < n, 2 * blockBottom (pushOffStrands i J side flip) T.layers j₀ ≤ pos p ∧
      pos p + 3 ≤ 2 * (blockBottom (pushOffStrands i J side flip) T.layers j₀ + mid.length) + 1 ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G' : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos p) G' (G p) ∧ (False → IsIso G') := fun p hp => by
    obtain ⟨hmove, b, hb, ep⟩ := hG p hp
    obtain ⟨_, _, _, _, _, _, _, _, hl, hl', G', -, hG'⟩ := hmove.exists_isLift
    exact ⟨by omega, by rw [hmid]; omega, _, _, _, _, _, _, _, _, hl, hl', G', hG', False.elim⟩
  refine ⟨fun hθ _ hθC f hf => ?_, fun hθ _ hθC f hf => ?_⟩ <;> obtain ⟨_, hs₂, hr'⟩ := hθ <;>
    obtain rfl := List.append_cancel_left
      (List.append_cancel_right (hC.layers.symm.trans hs₂.layers))
  · obtain ⟨c, e, -⟩ := hs'.exists_eq_smul_cut hs (pos := pos) (Q := fun _ => False) hγ hγ' hd'
      (fun _ _ => rfl) (fun _ _ => rfl) hμ hqL hqU hr' hθC hf window
    exact ⟨c, e⟩
  · obtain ⟨c, e, -⟩ := hs.exists_eq_smul_cut hs' (pos := pos) (Q := fun _ => False) hγ' hγ hd'.symm
      (fun _ _ => rfl) (fun _ _ => rfl) (fun b t hb => (hμ b t hb).symm)
      (fun l hl => (hqL l hl).symm) (fun l hl => (hqU l hl).symm) hθC hr' hf window
    exact ⟨c, e⟩

end BandFrame

end FoamCat

end
