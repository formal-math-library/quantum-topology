/-
The movie of an annulus on the detour of a band sum, read beside the waiting cup.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ForeignWay
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidReach
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransport

/-!
# An annulus on the detour

While the annulus of the slid component goes along the parallel of `i`, its moves along a chain
lie in one block and those over the band in its two layers.  Read through the refinements of the
states beside the waiting cup at the ends of these pieces they are scalars times the slides and
the steps of the way of `i` beside that cup, so all of them together are a scalar times a chain of
these.

## Main definitions

* `FoamCat.BandFrame.IsDetourCut`: the refinement of a state.

## Main results

* `FoamCat.BandFrame.exists_isDetourCut`: **the refinements exist**.
* `FoamCat.BandFrame.exists_eq_smul_detour`: **the middle of the movie**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- A point of a component between two layers is a point of its way. -/
theorem TangleMarking.exists_pathPoint_eq {T : FramedTangle r u v} (M : TangleMarking T)
    {c : Fin r} {j P : ℕ} {Y : TangleStrand r} (hj : 0 < j) (hlt : j < T.layers.length)
    (hY : (levelWord u T.layers j)[P]? = some Y) (hc : Y.1 = some c) :
    ∃ q < (M.path c).length, M.pathPoint c q = (j, P) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨t, t', σ, σ', g, g', c₁, c₂, hend, -⟩ := exists_pointSegments T.isPath hlt hY
  obtain ⟨p, hp, ep⟩ := List.getElem_of_mem ((M.isCircuit c).2 _ σ g (c₁.trans hc))
  obtain ⟨τ, hτ, -, tτ, dτ⟩ := M.exists_pathSegment c hp
  rw [ep, g] at hτ
  obtain rfl := Option.some.inj hτ
  rcases hend with h | h
  · exact ⟨p, hp, tτ.symm.trans h⟩
  · exact ⟨(p + 1) % (M.path c).length, Nat.mod_lt _ (by omega),
      (M.pathPoint_mod c _).trans (dτ.symm.trans h)⟩

/-- An index inside the second part of a prefix finds an element of that part. -/
theorem exists_mem_getD_of_prefix {W A C : List (ℕ × ℕ)} (h : A ++ C <+: W) {p : ℕ}
    (hp : p < C.length) : ∃ x ∈ C, (W[A.length + p]?).getD (0, 0) = x := by
  obtain ⟨V, rfl⟩ := h
  exact ⟨_, List.getElem_mem hp, by simp [List.getElem?_append, hp]⟩

namespace BandFrame

variable {k : Type} [Field k] {T T' : FramedTangle r u v} {i c : Fin r} {side : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hc : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a a' y : ℕ} {e : Bool} (ha : a ≤ m' c) (ha' : a' = (bif side then 0 else m' i) + a) {qf : ℕ → ℤ}

include F in
/-- The segments and the points reached on the detour. -/
theorem detour_reached :
    (∀ s σ, segmentAt T.layers s = some σ →
      M.reachedMultiplicity (addTwo m c) i y s = cableBase m σ.strand.1 +
        if (σ.strand.1 = some c ∨ σ.strand.1 = some i) ∧ s ∈ M.path c ++ (M.path i).take y then 2
        else 0) ∧
    ∀ P Y, (levelWord u T.layers j₀)[P]? = some Y → (j₀, P) ≠ M.point c →
      (Y.1 = some c ∨ (j₀, P) ∈ M.reachedPoints i y e ↔
        (j₀, P) ∈ M.reachedPoints c (M.path c).length false ++ M.reachedPoints i y e) := by
  have hne := F.slid_ne'
  obtain ⟨hpos, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  refine ⟨fun s σ hσ => ?_, fun P Y hY hPc => ?_⟩
  · rw [reachedMultiplicity_addTwo M y hσ]
    have h₁ : s ∈ (M.path i).take y → σ.strand.1 = some i := fun h => by
      obtain ⟨σ', hσ', hn⟩ := (M.isCircuit i).1.2.2.1 s (List.mem_of_mem_take h)
      rw [Option.some.inj (hσ.symm.trans hσ'), hn]
    by_cases hn : σ.strand.1 = some c
    · have h₂ : s ∉ (M.path i).take y := fun h => hne (Option.some.inj (hn.symm.trans (h₁ h)))
      rw [if_pos hn, if_neg h₂, Nat.add_zero,
        if_pos ⟨.inl hn, List.mem_append_left _ ((M.isCircuit c).2 s σ hσ hn)⟩]
    · rw [if_neg hn, Nat.add_zero]
      refine congrArg _ (if_congr ⟨fun h => ⟨.inr (h₁ h), List.mem_append_right _ h⟩, ?_⟩ rfl rfl)
      rintro ⟨-, h⟩
      refine (List.mem_append.1 h).resolve_left fun h' => hn ?_
      obtain ⟨σ', hσ', hn'⟩ := (M.isCircuit c).1.2.2.1 s h'
      rw [Option.some.inj (hσ.symm.trans hσ'), hn']
  · rw [List.mem_append]
    refine or_congr ⟨fun hn => ?_, fun h => ?_⟩ Iff.rfl
    · obtain ⟨q, hq, eq⟩ := M.exists_pathPoint_eq hpos hlt hY hn
      have hq₀ : q ≠ 0 := by
        rintro rfl
        exact hPc (eq.symm.trans (M.pathPoint_zero c))
      exact List.mem_map.2 ⟨q, List.mem_range'_1.2 ⟨by omega, by simp; omega⟩, eq⟩
    · obtain ⟨q, -, eq⟩ := List.mem_map.1 h
      obtain ⟨τ, hτ, hτc, et, -⟩ := M.exists_pathSegment c (Nat.mod_lt q
        (show 0 < (M.path c).length by have := M.one_lt_length_path c; omega))
      rw [TangleMarking.pathPoint_mod, eq] at et
      rw [Option.some.inj (hY.symm.trans (strand_of_end T.isPath hτ (.inl et))), hτc]

/-- **The refinement of a state on the detour**: from the state beside the waiting cup to the
cable of the band sum with the segments reached grown. -/
def IsDetourCut (_ : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
    (qf : ℕ → ℤ) (m' : Fin r → ℕ) (a : ℕ) (y : ℕ) (e : Bool)
    (H : M.IsForeignSite m i c a' a (min posZ posW))
    (hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW))))
    (hst : IsPassState (M.path i).length y e) {S : List TowerStage}
    {hS : towerAfter u.length S = v.length}
    (θ : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length S hS) : Prop :=
  ∃ (mid : List (TangleLayer r)) (Ml Mu : List (List ℕ))
    (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z y e)) a qf
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
          (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z y e)))
      (M.reachedMultiplicity (addTwo m c) i y) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) Ml Mu),
    Ml.map List.sum = M.foreignLow m i c y e ∧ Mu.map List.sum = M.foreignHigh m i c y e ∧
    IsRefinement u.length (stateStage T.layers (cableBase m) hs.lowerBundles (fun l => qf
        (blockBottom (pushOffStrands i (some c) side false) T.layers l)) 0) []
      (hs.items ((0, 0, (M.passRows (addTwo m c) i a' (min posZ posW) y e).middle
        (M.detourBand m i c (min posZ posW))) : TowerStage))
      θ

include F hi hc hcol ha ha'

/-- The band of a state on the detour. -/
theorem isStageBlock_detourCut (hst : IsPassState (M.path i).length y e)
    {mid : List (TangleLayer r)} {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z y e)) a qf
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
          (grownMultiplicity T'.layers m' (detourPieces M i c side j₀ d path z y e)))
      (M.reachedMultiplicity (addTwo m c) i y) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) Ml Mu)
    (hMl : Ml.map List.sum = M.foreignLow m i c y e) (hB : qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers j₀ + 1) = 0) :
    let γ : TowerStage := (0, 0, (M.passRows (addTwo m c) i a' (min posZ posW) y e).middle
        (M.detourBand m i c (min posZ posW)))
    IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
        [γ] hs.middle ∧ blockShift [γ] hs.middle = 0 := by
  have hR := F.isSlidReach_detour M hst
  have hm : m' c = m c := by
    simpa [pushOffStrands, cabledWidth, cableBase, F.slid_ne'] using (hcol (some c, true)).symm
  refine F.isStageBlock_detour M hi hc hcol ha ha' hs hst hMl (fun t ht => hR.grown_band m' ht)
    ?_ ?_ hB
  · simpa [cableBase, hm] using (hR.grown_turns m').1
  · have := (hR.grown_turns m').2
    cases hz : z.2 <;> simp [hz, cableBase, hm] at this ⊢ <;> exact this

/-- **The refinements exist.** -/
theorem exists_isDetourCut (hst : IsPassState (M.path i).length y e)
    (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k → k < (laneBlock (pushOffStrands i
        (some c) side false) L).length →
      qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 l + k) = 0)
    (hB : qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0)
        (H : M.IsForeignSite m i c a' a (min posZ posW))
    (hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW))))
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    (hSeq : S = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m'
        (detourPieces M i c side j₀ d path z y e))
      a qf) :
    ∃ θ : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length S hS,
      IsIso θ ∧ F.IsDetourCut M qf m' a y e H hγ hst θ := by
  subst hSeq
  obtain ⟨mid, hmid, -, hlayers⟩ := F.layers
  rw [← hmid] at hinside
  obtain ⟨hnu, hpts⟩ := F.detour_reached M (m := m) (y := y) (e := e)
  obtain ⟨Ml, Mu, hs, hsum⟩ :=
    (F.isSlidReach_detour M hst).exists_state hcol ha hlayers hinside hnu
  have hJ : ∀ t ∈ detourPieces M i c side j₀ d path z y e, ∀ τ, segmentAt T'.layers t = some τ →
      τ.strand.1 = some c :=
    fun t ht τ hτ => by
      obtain ⟨τ', hτ', hn⟩ := (F.isSlidReach_detour M hst).name t ht
      rwa [Option.some.inj (hτ.symm.trans hτ')]
  have hmid' : ∀ (up : Bool), (bif up then Mu else Ml).map List.sum =
      bif up then M.foreignHigh m i c y e else M.foreignLow m i c y e := fun up => by
    refine List.ext_getElem? fun P => ?_
    rcases hY : (levelWord u T.layers j₀)[P]? with _ | Y
    · have hl := hs.above_lower.1.length_eq
      have hu := hs.below_upper.1.length_eq
      rw [List.getElem?_eq_none_iff] at hY
      rw [List.getElem?_eq_none, List.getElem?_eq_none]
      · cases up <;> simp only [TangleMarking.foreignLow, TangleMarking.foreignHigh, cond] <;>
          split <;> simpa [TangleMarking.midBelow, TangleMarking.midAbove, hi] using hY
      · cases up <;> simp only [cond, List.length_map] <;> omega
    have key : (Y.1 = some c ∨ Y.1 = some i) ∧ (if P = posZ ∨ P = posW then (z.2 != up) = true
          else Y.1 = some c ∨ (j₀, P) ∈ M.reachedPoints i y e) ↔
        (Y.1 = some c ∨ Y.1 = some i) ∧ (if P = posZ ∨ P = posW then (z.2 != up) = true
          else (j₀, P) ∈ M.reachedPoints c (M.path c).length false ++ M.reachedPoints i y e) := by
      refine and_congr_right fun _ => ?_
      by_cases hP : P = posZ ∨ P = posW
      · simp only [hP, if_true]
      · simp only [hP, if_false]
        exact hpts P Y hY fun e' => hP (.inl (by rw [hc] at e'; exact congrArg Prod.snd e'))
    rw [F.getElem?_foreignMid M hi hc hst hY up]
    refine Eq.trans ?_ (congrArg some (congrArg _ (if_congr key.symm rfl rfl)))
    cases up
    · simpa using (hsum P Y hY).1
    · have := (hsum P Y hY).2
      cases hz : z.2 <;> simpa [hz] using this
  have hMl := hmid' false
  have hMu := hmid' true
  simp only [cond] at hMl hMu
  obtain ⟨hblock, hd⟩ := F.isStageBlock_detourCut M hi hc hcol ha ha' hst hs hMl hB
  have et : middleTower T.layers (cableBase m) (M.reachedMultiplicity (addTwo m c) i y)
      hs.lowerBundles (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
          (0, 0, (M.passRows (addTwo m c) i a' (min posZ posW) y e).middle
        (M.detourBand m i c (min posZ posW)))
      hs.upperBundles (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) j₀ =
      M.foreignTower m i c a' a (min posZ posW) y e (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0
        (M.detourBand m i c (min posZ posW)) := by
    have hlt := hs.lt
    simp only [TangleMarking.foreignTower, middleTower, hi,
      stateTower_congr_base (odd_cableBase_addTwo m c)]
    congr 1
    · exact take_stateTower_congr hlt.le
        (fun l hl => F.lowerBundles_detour M hi hc hcol ha ha' hs hJ hst hMl hl)
        (fun _ _ => rfl) fun _ _ _ => rfl
    · congr 1
      rw [drop_stateTower hlt.le, drop_stateTower hlt.le]
      refine List.flatMap_congr fun l hl => stateLevel_congr ?_ rfl fun _ => rfl
      obtain ⟨h₁, h₂⟩ := List.mem_range'_1.1 hl
      exact F.upperBundles_detour M hi hc hcol ha ha' hs hJ hst hMu h₁ (by omega)
  obtain ⟨θ, hθ⟩ := hs.exists_isRefinement (k := k) hblock hd
    (et.symm ▸ H.towerAfter_foreign hst hγ _ _ _) hS
  obtain ⟨θ', h₁, h₂⟩ := hθ.exists_of_eq (hS' := H.towerAfter_foreign hst hγ (fun l => qf
      (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
      (pushOffStrands i (some c) side false) T.layers l + 2)) 0)
    (hT' := hS) et rfl
  exact ⟨θ', h₁, mid, Ml, Mu, hs, hMl, hMu, h₂⟩

variable {H : M.IsForeignSite m i c a' a (min posZ posW)}
  {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
    (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW)))}
  (hB : qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0)

include hB

/-- **Moves along a chain** are a scalar times the slide. -/
theorem exists_eq_smul_detourChain (hy : y < (M.path i).length)
    {hst : IsPassState (M.path i).length y true}
    {hst' : IsPassState (M.path i).length (y + 1) false}
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {lev : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (2 * lev p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      ∃ t ∈ path ((M.path i)[y]) (bif side then 0 else 1), lev p = t.1)
    {θ : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P 0) (hP 0)}
    {θ' : H.foreignArrow k hst' (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsDetourCut M qf m' a y true H hγ hst θ)
    (hθ' : F.IsDetourCut M qf m' a (y + 1) false H hγ hst' θ')
    {f : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ H.foreignArrow k hst' (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ}
    (hf : IsFreeLift (if M.stepLevel i y < (M.point i).1 then 2 * M.stepLevel i y
      else 2 * M.stepLevel i y + 2) 3 f) :
    ∃ c₀ : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c₀ • (f ≫ θ') := by
  obtain ⟨mid, Ml, Mu, hs, hMl, -, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', -, -, hr'⟩ := hθ'
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨hblock, -⟩ := F.isStageBlock_detourCut M hi hc hcol ha ha' hst hs hMl hB
  have hlanes : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := by
    rw [hmid]
    exact F.lanes
  obtain ⟨σ, hσ, hn, -, -⟩ := M.exists_pathSegment i hy
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
  rw [M.stepLevel_eq hy] at hf
  simp only [hi] at hf
  set i₀ := ((M.path i)[y]).1
  have hit : i₀ < T.layers.length := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨-, -, -, eγ⟩ :=
    TangleMarking.IsBandSite.middle_slide (M := M) (m := addTwo m c) (a := a')
      (P₀ := min posZ posW) hy (M.detourBand m i c (min posZ posW))
  rw [eγ H.site] at hr'
  have hlev : ∀ t ∈ path ((M.path i)[y]) (bif side then 0 else 1),
      pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 i₀ ≤ t.1 ∧ t.1 <
          (blockBottom (pushOffStrands i (some c) side false) T.layers
          (i₀ + 1) + if i₀ < j₀ then 0 else 2) :=
    fun t ht => F.lanes.level _ σ _ hσ
      (by cases side <;> simp [pushOffStrands, hn] <;> split <;> simp) t ht
  have hC : ∀ b t, (b < pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 i₀ ∨
      (blockBottom (pushOffStrands i (some c) side false) T.layers
          (i₀ + 1) + if i₀ < j₀ then 0 else 2) ≤ b) →
      ((b, t) ∈ detourPieces M i c side j₀ d path z y true ↔
          (b, t) ∈ detourPieces M i c side j₀ d path z (y + 1) false) := fun b t hb => by
    simp only [detourPieces, (passedPieces_succ hy).1, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h | h)
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]
    · rintro (h | h | h | h)
      exacts [.inl h, .inr (.inl h), .inr (.inr h), absurd hb (by have := hlev _ h; omega)]
  have hν : ∀ b t, b ≠ i₀ → M.reachedMultiplicity (addTwo m c) i y (b, t) =
      M.reachedMultiplicity (addTwo m c) i (y + 1) (b, t) := fun b t hb => by
    simp only [TangleMarking.reachedMultiplicity,
      TangleMarking.mem_take_succ_iff hy (show ((b, t) : ℕ × ℕ).1 ≠ i₀ from hb)]
  have hJ : ∀ {x : ℕ} {e : Bool}, IsPassState (M.path i).length x e →
      CarriesPairs T'.layers m' a (detourPieces M i c side j₀ d path z x e) := fun h =>
    carriesPairs_of_name ha fun t ht τ hτ => by
      obtain ⟨τ', hτ', hn⟩ := (F.isSlidReach_detour M h).name t ht
      rwa [Option.some.inj (hτ.symm.trans hτ')]
  rcases Nat.lt_or_ge i₀ j₀ with g | g
  · rw [if_pos (show ((M.path i)[y]).1 < j₀ from g)] at hf
    exact hs.exists_eq_smul_grownLower hlanes hs' (hJ hst) (hJ hst') g
      (fun b t hb => hC b t (by simp only [pushedBottom, g, if_true]; omega)) hν
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) rfl rfl hblock hr hr' hf (lev := lev) fun p hp => by
        obtain ⟨hm, t, ht, et⟩ := hG p hp
        have := hlev t ht
        simp only [pushedBottom, g, if_true] at this
        exact ⟨by omega, by omega, hm⟩
  · rw [if_neg (show ¬ ((M.path i)[y]).1 < j₀ from g.not_gt)] at hf
    exact hs.exists_eq_smul_grownUpper hlanes hs' g hit
      (fun b t hb => hC b t (by simp only [pushedBottom, g.not_gt, if_false, hmid] at hb ⊢; omega))
      hν (fun _ _ _ => rfl) rfl (fun _ _ _ => rfl) hblock hr hr' hf (lev := lev) fun p hp => by
        obtain ⟨hm, t, ht, et⟩ := hG p hp
        have := hlev t ht
        simp only [pushedBottom, g.not_gt, if_false] at this
        exact ⟨by omega, by omega, hm⟩

/-- **Moves over the band** are a scalar times the step across the cut. -/
theorem exists_eq_smul_detourBridge (hy : y < (M.path i).length)
    {hst : IsPassState (M.path i).length (y + 1) false}
    {hst' : IsPassState (M.path i).length (y + 1) true}
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {lev : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (2 * lev p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      (lev p = blockBottom (pushOffStrands i (some c) side false) T.layers j₀ ∨ lev p = blockBottom
          (pushOffStrands i (some c) side false) T.layers j₀ + 1))
    {θ : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P 0) (hP 0)}
    {θ' : H.foreignArrow k hst' (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsDetourCut M qf m' a (y + 1) false H hγ hst θ)
    (hθ' : F.IsDetourCut M qf m' a (y + 1) true H hγ hst' θ')
    {f : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ H.foreignArrow k hst' (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ}
    (hf : IsFreeLift (2 * (M.point i).1) 3 f) :
    ∃ c₀ : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c₀ • (f ≫ θ') := by
  obtain ⟨mid, Ml, Mu, hs, hMl, -, hr⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', hMl', -, hr'⟩ := hθ'
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hs.layers.symm.trans hs'.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨hblock, hd⟩ := F.isStageBlock_detourCut M hi hc hcol ha ha' hst hs hMl hB
  obtain ⟨hblock', hd'⟩ := F.isStageBlock_detourCut M hi hc hcol ha ha' hst' hs' hMl' hB
  simp only [hi] at hf
  have hlanes : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := by
    rw [hmid]
    exact F.lanes
  refine hs.exists_eq_smul_grownCut hlanes hs' (fun b t hb => ?_) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) hblock hblock' (hd.trans hd'.symm) hr hr' hf (lev := lev)
    fun p hp => ?_
  · simp only [detourPieces, (passedPieces_succ hy).2, List.mem_append, List.mem_cons]
    constructor
    · rintro (h | h | h)
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]
    · rintro (h | h | h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · obtain ⟨τ, -, -, h'⟩ := mem_laneBridge h
        have := (mem_bandColumn h').2.2.1
        rw [hmid] at hb
        omega
  · obtain ⟨hm, hb⟩ := hG p hp
    exact ⟨by omega, by omega, hm⟩

omit F hi hc hcol ha ha' hB in
/-- The pieces grow along the detour. -/
theorem detour_length (hy : y < (M.path i).length) :
    (detourPieces M i c side j₀ d path z (y + 1) false).length =
        (detourPieces M i c side j₀ d path z y true).length +
        (path ((M.path i)[y]) (bif side then 0 else 1)).length ∧
      (detourPieces M i c side j₀ d path z (y + 1) true).length =
          (detourPieces M i c side j₀ d path z (y + 1) false).length +
        (laneBridge T.layers j₀ (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d
            (bif side then 0 else 1))
          ((M.path i)[y])).length := by
  obtain ⟨h₁, h₂⟩ := passedPieces_succ (chain := fun s => path s (bif side then 0 else 1))
    (bridge := laneBridge T.layers j₀ (bandColumn (pushOffStrands i
        (some c) side false) u T.layers j₀ d (bif side then 0 else 1)))
    (p := M.path i) hy
  constructor <;> simp only [detourPieces, h₁, h₂, List.length_append, List.length_cons] <;> omega

/-- **The middle of the movie**: the moves from the first turn of the band to the end of the
chain of a segment of `i` are a scalar times the chain of slides and steps. -/
theorem exists_eq_smul_detour :
    ∀ {y : ℕ} {hst' : IsPassState (M.path i).length y false}
      {χ : H.foreignArrow k H.site.passStart (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0 hγ ⟶ H.foreignArrow k hst' (fun l => qf
          (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
          (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ},
      H.IsForeignChain k hγ y χ →
      ∀ {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
        {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶
          towerArrow k u.length (P (p + 1)) (hP (p + 1))} {n : ℕ},
      (detourPieces M i c side j₀ d path z 0 true).length + n =
          (detourPieces M i c side j₀ d path z y false).length →
      (∀ p ≤ n, P p = levelTower u T'.layers (cableBase m')
        (grownMultiplicity T'.layers m' ((pushedWay M i (some c) side false j₀ d path z w c).take
          ((detourPieces M i c side j₀ d path z 0 true).length + p))) a qf) →
      (∀ p < n, IsStageMove (2 * (((pushedWay M i (some c) side false j₀ d path z w
          c)[(detourPieces M i c side j₀ d path z 0 true).length + p]?).getD (0, 0)).1) _ _ (hP p)
              (hP (p + 1)) (G p)) →
      ∀ {θ : H.foreignArrow k H.site.passStart (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P 0) (hP 0)}
        {θ' : H.foreignArrow k hst' (fun l => qf (blockBottom (pushOffStrands i
            (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
            (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P n) (hP n)},
      F.IsDetourCut M qf m' a 0 true H hγ H.site.passStart θ →
      F.IsDetourCut M qf m' a y false H hγ hst' θ' →
      ∃ c₀ : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
        c₀ • (χ ≫ θ')
  | 0, _, _, hχ, _, _, _, _, _, _, _, _, _, _, _ => hχ.elim
  | 1, hst', χ, hχ, P, hP, G, n, hn, _, hG, θ, θ', hθ, hθ' => by
    have h0 : 0 < (M.path i).length := by have := M.one_lt_length_path i; omega
    refine F.exists_eq_smul_detourChain M hi hc hcol ha ha' hB h0 (hst := H.site.passStart)
      (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w
        c)[(detourPieces M i c side j₀ d path z 0 true).length + p]?).getD (0, 0)).1)
            (fun p hp => ⟨hG p hp, ?_⟩) hθ hθ' hχ.2
    obtain ⟨h₁, -⟩ := passedPieces_succ (chain := fun s => path s (bif side then 0 else 1))
      (bridge := laneBridge T.layers j₀ (bandColumn (pushOffStrands i
          (some c) side false) u T.layers j₀ d (bif side then 0 else 1)))
      (p := M.path i) h0
    have hl := (detour_length (i := i) (c := c) (side := side) (j₀ := j₀) (d := d) (path := path)
      (z := z)
      M h0).1
    simp only [Nat.zero_add] at hl h₁
    obtain ⟨x, hx, ex⟩ := exists_mem_getD_of_prefix (A := detourPieces M i c side j₀ d path z 0
        true)
      (C := path ((M.path i)[0]) (bif side then 0 else 1)) (by
        simpa [detourPieces, h₁] using (F.slidPieces_prefix M hi hc).2 hst') (p := p) (by omega)
    exact ⟨x, hx, by rw [ex]⟩
  | y + 2, hst', _, hχ, P, hP, G, n, hn, hstates, hG, θ, θ', hθ, hθ' => by
    obtain ⟨s₁, s₂, ψ, t, f, hψ, -, ht, -, hf, rfl⟩ := hχ
    have hlt : y + 1 < (M.path i).length := by simpa [IsPassState] using s₂
    have hpre : ∀ {x : ℕ} {e : Bool}, IsPassState (M.path i).length x e →
        detourPieces M i c side j₀ d path z x e <+: pushedWay M i
            (some c) side false j₀ d path z w c :=
      fun h => (F.slidPieces_prefix M hi hc).2 h
    obtain ⟨mid, _, _, hs, -, -, -⟩ := id hθ
    obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
    have hin := hs.inside
    rw [hmid] at hin
    have hb := (detour_length (i := i) (c := c) (side := side) (j₀ := j₀) (d := d) (path := path)
      (z := z)
      M (show y < (M.path i).length by omega)).2
    have hch := (detour_length (i := i) (c := c) (side := side) (j₀ := j₀) (d := d) (path := path)
      (z := z)
      M hlt).1
    rw [show y + 1 + 1 = y + 2 from rfl] at hch
    have h0le : (detourPieces M i c side j₀ d path z 0 true).length ≤
        (detourPieces M i c side j₀ d path z (y + 1) false).length := by
      simp [detourPieces, passedPieces]
    obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_add_of_le h0le
    obtain ⟨n₂, hn₂⟩ : ∃ x, x = (laneBridge T.layers j₀
      (bandColumn (pushOffStrands i (some c) side false) u T.layers j₀ d (bif side then 0 else 1))
          ((M.path i)[y]'(by omega))).length :=
      ⟨_, rfl⟩
    obtain ⟨n₃, hn₃⟩ : ∃ x, x = (path ((M.path i)[y + 1]) (bif side then 0 else 1)).length :=
      ⟨_, rfl⟩
    rw [← hn₂] at hb
    rw [← hn₃] at hch
    obtain rfl : n = n₁ + (n₂ + n₃) := by omega
    obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isDetourCut (k := k) M hi hc hcol ha ha' s₁ hin hB H hγ
      (hS := hP n₁) (by rw [hstates n₁ (by omega), ← hn₁,
        ← List.prefix_iff_eq_take.1 (hpre s₁)])
    obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isDetourCut (k := k) M hi hc hcol ha ha' s₂ hin hB H hγ
      (hS := hP (n₁ + n₂)) (by rw [hstates (n₁ + n₂) (by omega),
        show (detourPieces M i c side j₀ d path z 0 true).length + (n₁ + n₂) =
            (detourPieces M i c side j₀ d path z (y + 1) true).length by omega,
        ← List.prefix_iff_eq_take.1 (hpre s₂)])
    obtain ⟨c₁, e₁⟩ := exists_eq_smul_detour (y := y + 1) hψ hn₁.symm
      (fun p hp => hstates p (by omega)) (fun p hp => hG p (by omega)) hθ hθ₁
    obtain ⟨-, h₂⟩ := passedPieces_succ (chain := fun s => path s (bif side then 0 else 1))
      (bridge := laneBridge T.layers j₀ (bandColumn (pushOffStrands i
          (some c) side false) u T.layers j₀ d (bif side then 0 else 1)))
      (p := M.path i) (show y < (M.path i).length by omega)
    obtain ⟨h₃, -⟩ := passedPieces_succ (chain := fun s => path s (bif side then 0 else 1))
      (bridge := laneBridge T.layers j₀ (bandColumn (pushOffStrands i
          (some c) side false) u T.layers j₀ d (bif side then 0 else 1)))
      (p := M.path i) hlt
    obtain ⟨c₂, e₂⟩ := F.exists_eq_smul_detourBridge M hi hc hcol ha ha' hB
      (show y < (M.path i).length by omega)
      (P := fun p => P (n₁ + p)) (hP := fun p => hP (n₁ + p)) (G := fun p => G (n₁ + p)) (n := n₂)
      (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w
        c)[(detourPieces M i c side j₀ d path z (y + 1) false).length + p]?).getD (0, 0)).1)
      (fun p hp => by
        refine ⟨?_, ?_⟩
        · rw [hn₁, Nat.add_assoc]
          exact hG (n₁ + p) (by omega)
        · obtain ⟨x, hx, ex⟩ := exists_mem_getD_of_prefix (A := detourPieces M i c side j₀ d path z
            (y + 1) false) (by
            simpa [detourPieces, h₂] using hpre s₂) (hp.trans_eq hn₂)
          obtain ⟨τ, -, -, hcol'⟩ := mem_laneBridge hx
          rw [ex]
          exact (mem_bandColumn hcol').2.2.1)
      (θ := θ₁) (θ' := θ₂) hθ₁ hθ₂ ht
    obtain ⟨c₃, e₃⟩ := F.exists_eq_smul_detourChain M hi hc hcol ha ha' hB hlt
      (P := fun p => P (n₁ + (n₂ + p))) (hP := fun p => hP (n₁ + (n₂ + p)))
      (G := fun p => G (n₁ + (n₂ + p))) (n := n₃)
      (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w
        c)[(detourPieces M i c side j₀ d path z (y + 1) true).length + p]?).getD (0, 0)).1)
      (fun p hp => by
        refine ⟨?_, ?_⟩
        · rw [show (detourPieces M i c side j₀ d path z (y + 1) true).length + p =
            (detourPieces M i c side j₀ d path z 0 true).length + (n₁ + (n₂ + p)) by omega]
          exact hG (n₁ + (n₂ + p)) (by omega)
        · obtain ⟨x, hx, ex⟩ := exists_mem_getD_of_prefix (A := detourPieces M i c side j₀ d path z
            (y + 1) true) (by
            simpa [detourPieces, h₃] using hpre hst') (hp.trans_eq hn₃)
          exact ⟨x, hx, by rw [ex]⟩)
      (θ := θ₂) (θ' := θ') hθ₂ hθ' hf
    refine ⟨c₁ * c₂ * c₃, ?_⟩
    rw [seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p)) G n₁,
      seqComp_add (X := fun p => towerArrow k u.length (P (n₁ + p)) (hP (n₁ + p)))
        (fun p => G (n₁ + p)) n₂, ← Category.assoc θ, e₁, Linear.smul_comp, Category.assoc,
      ← Category.assoc θ₁, e₂, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      e₃, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, Category.assoc, Category.assoc,
      mul_assoc]

end BandFrame

end FoamCat

end
