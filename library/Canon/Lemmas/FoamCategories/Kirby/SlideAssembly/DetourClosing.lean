/-
The last move of an annulus of the slid component, over the second turn of the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayEnds

/-!
# The closing of the detour

When an annulus of the slid component has gone along the whole parallel of `i`, one turn of the
band is left.  The moves over it are, read through the refinements, a scalar times one map from the
last state beside the waiting cup to the state without turnbacks of two parallels more on both
components.

## Main results

* `FoamCat.BandFrame.cabledWidth_addTwo`: two more on the slid component are two more on both.
* `FoamCat.BandFrame.exists_closingState`: the straight state named as on the detour.
* `FoamCat.BandFrame.exists_eq_smul_detourClosing`,
  `FoamCat.BandFrame.exists_eq_smul_detourClosingBack`: **the closing**, either way.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i c : Fin r}
  {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hc : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))

include F hcol in
/-- **Two parallels more on the slid component are two more on both components.** -/
theorem cabledWidth_addTwo (y : TangleStrand r) :
    cableBase (addTwo (addTwo m c) i) y.1 = cabledWidth (cableBase (addTwo m' c)) (pushOffStrands i
        (some c) side false y) := by
  have hne := F.slid_ne'
  have h := hcol y
  obtain ⟨n, b⟩ := y
  rcases n with _ | l
  · simp [pushOffStrands, cabledWidth, cableBase]
  rcases eq_or_ne l i with rfl | hli
  · cases b <;> cases side <;>
      simp [pushOffStrands, cabledWidth, cableBase, addTwo, Ne.symm hne] at h ⊢ <;> omega
  · rcases eq_or_ne l c with rfl | hlc <;>
      simp [pushOffStrands, cabledWidth, cableBase, addTwo, *] at h ⊢ <;> omega

include F hi hc in
/-- The colours with the whole way of the slid component grown. -/
theorem grownMultiplicity_pushedWay_slid (m' : Fin r → ℕ) :
    grownMultiplicity T'.layers m' (pushedWay M i (some c) side false j₀ d path z w c) =
      grownMultiplicity T'.layers (addTwo m' c) [] := by
  funext t
  simp only [grownMultiplicity, List.not_mem_nil, if_false, add_zero]
  have hJ : ∀ l, some c = some l → M.point l = (j₀, posZ) := fun l h => Option.some.inj h ▸ hc
  rw [← F.path_pushedMarking M hi hJ c]
  exact (F.pushedMarking M hi hJ).segmentBase_full c t

include F hi hc hcol

omit hcol in
/-- Off the band nothing is left to reach. -/
theorem mem_detour_full {n₀ : ℕ} (hn : n₀ = 2) (b t : ℕ)
    (hb : b < blockBottom (pushOffStrands i (some c) side false) T.layers j₀ ∨
      blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + n₀ ≤ b) :
    (b, t) ∈ detourPieces M i c side j₀ d path z (M.path i).length false ↔
      (b, t) ∈ pushedWay M i (some c) side false j₀ d path z w c := by
  rw [F.pushedWay_slid M hi hc, List.mem_append, List.mem_singleton]
  refine ⟨.inl, fun h => h.resolve_right fun e => ?_⟩
  simp only [Prod.mk.injEq] at e
  split at e <;> omega

/-- **The straight state at the end of the detour**, named as a state on it, with the shifts of
the detour off the band. -/
theorem exists_closingState {a a₁ : ℕ} {qf qg : ℕ → ℤ}
    (hqg : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ → y ≠ blockBottom
        (pushOffStrands i (some c) side false) T.layers j₀ + 2 → qg y = qf y)
    {mid : List (TangleLayer r)} {base₁ : Option (Fin r) → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)} (hpar : ∀ x, Odd (base₁ x) ↔ Odd (cableBase m x))
    (hC : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ base₁ (cableBase
        (addTwo m' c))
      (grownMultiplicity T'.layers (addTwo m' c) []) a₁ qg
      (chainMultiplicity path (grownMultiplicity T'.layers (addTwo m' c) [])) ν₁
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qg
          (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₁ Mu₁)
    {γ₁ : TowerStage}
    (hγ₁ : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ₁] hC.middle ∧ blockShift [γ₁] hC.middle = 0) :
    ∃ (sL sU : ℕ → ℤ) (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀
        (cableBase m) (cableBase m')
        (grownMultiplicity T'.layers m' (pushedWay M i (some c) side false j₀ d path z w c)) a qg
        (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
          (grownMultiplicity T'.layers m' (pushedWay M i (some c) side false j₀ d path z w c)))
        (M.reachedMultiplicity (addTwo m c) i (M.path i).length) sL sU Ml₁ Mu₁),
      (∀ l, l ≠ j₀ → qf (blockBottom (pushOffStrands i (some c) side false) T.layers l) = sL l ∧
        qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2) = sU l) ∧
      stateStage T.layers base₁ hC.lowerBundles
          (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l)) 0 =
        stateStage T.layers (cableBase m) hs.lowerBundles sL 0 ∧
      hC.items γ₁ = hs.items γ₁ ∧
      IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
        [γ₁] hs.middle ∧ blockShift [γ₁] hs.middle = 0 := by
  obtain ⟨hmid, -⟩ := F.mid_spec hC.layers
  have hne := hC.lt
  have hcol₁ := F.cabledWidth_addTwo hcol
  -- the straight state named as on the detour, with the shifts of the detour off the band
  set sL : ℕ → ℤ := fun l => if l = j₀ then qg (blockBottom (pushOffStrands i
      (some c) side false) T.layers j₀) else qf (blockBottom (pushOffStrands i
      (some c) side false) T.layers l) with hsL
  set sU : ℕ → ℤ := fun l => if l = j₀ then qg (blockBottom (pushOffStrands i
      (some c) side false) T.layers j₀ + 2) else qf (blockBottom (pushOffStrands i
      (some c) side false) T.layers l + 2) with hsU
  have eL : ∀ l ≤ j₀, qg (blockBottom (pushOffStrands i (some c) side false) T.layers l) = sL l :=
      fun l hl => by
    simp only [hsL]
    split_ifs with g
    · rw [g]
    · have := blockBottom_lt hC.doubling T.layers (show l < j₀ by omega) hne.le
      exact hqg _ (by omega) (by omega)
  have eU : ∀ l, j₀ ≤ l → l ≤ T.layers.length → qg (blockBottom (pushOffStrands i
      (some c) side false) T.layers l + 2) = sU l := fun l hl hlT => by
    simp only [hsU]
    split_ifs with g
    · rw [g]
    · have := blockBottom_lt hC.doubling T.layers (show j₀ < l by omega) hlT
      exact hqg _ (by omega) (by omega)
  have hμ₀ : grownMultiplicity T'.layers (addTwo m' c) [] =
      segmentBase T'.layers (addTwo m' c) := funext fun s => by simp
  have hW := F.grownMultiplicity_pushedWay_slid M hi hc m'
  have e₀ := F.chainTotal_straight hcol₁
  generalize hμ₁ : grownMultiplicity T'.layers (addTwo m' c) [] = μ₁ at *
  subst hW
  have hs₀ := hC.exists_straight hμ₀ a (base₁ := cableBase m) (base₁' := cableBase m')
    ⟨rfl, rfl⟩ (fun x => (hpar x).symm) fun x => (odd_cableBase_addTwo m' c x).symm
  have hν : ∀ s σ, segmentAt T.layers s = some σ →
      ν₁ s = M.reachedMultiplicity (addTwo m c) i (M.path i).length s := fun s σ hσ => by
    rw [M.reachedMultiplicity_end]
    change ν₁ s = segmentBase T.layers (addTwo (addTwo m c) i) s
    rw [← e₀, chainTotal, hσ, Option.elim_some, hC.total s σ hσ]
  have hs₁ : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
      (cableBase m')
      (grownMultiplicity T'.layers m' (pushedWay M i (some c) side false j₀ d path z w c)) a qg
      (laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
        (grownMultiplicity T'.layers m' (pushedWay M i (some c) side false j₀ d path z w c)))
      (M.reachedMultiplicity (addTwo m c) i (M.path i).length) sL sU Ml₁ Mu₁ :=
    { hs₀.congr_valid
        (g := laneMultiplicity (pushOffStrands i (some c) side false) T.layers path
          (grownMultiplicity T'.layers m' (pushedWay M i (some c) side false j₀ d path z w c)))
        (fun s σ hσ l hl => by simp [laneMultiplicity, hσ, hl]) hν with
      shift_lower := eL
      shift_upper := fun l hl hlT => by rw [hmid]; exact eU l hl hlT }
  obtain ⟨-, -, eS, eI⟩ := hC.items_congr hμ₀ hs₁ hpar
    (fun s σ hσ l hl => by simp [laneMultiplicity, hσ, hl]) eL eU γ₁
  have emC := hC.middle_eq_of_items hs₁ eI
  have hγ' : IsStageBlock (sideTops (hs₁.lowerBundles j₀)).sum
      (sideBottoms (hs₁.upperBundles j₀)).sum [γ₁] hs₁.middle := by
    have := hγ₁.1
    rw [(hs₁.lowerBundles_spec le_rfl).2.2.2.1, (hs₁.upperBundles_spec le_rfl hne.le).2.2.1, ← emC]
    rw [(hC.lowerBundles_spec le_rfl).2.2.2.1, (hC.upperBundles_spec le_rfl hne.le).2.2.1] at this
    simpa only [if_true] using this
  exact ⟨sL, sU, hs₁, fun l hl => ⟨by simp [hsL, hl], by simp [hsU, hl]⟩, eS, eI, hγ',
    by rw [← emC]; exact hγ₁.2⟩

/-- **The closing**: the moves over the second turn are a scalar times one map from the last state
of the detour to the straight state with two parallels more, whose shifts may differ at the
band. -/
theorem exists_eq_smul_detourClosing {a a' a₁ : ℕ} (ha : a ≤ m' c)
    (ha' : a' = (bif side then 0 else m' i) + a) {qf qg : ℕ → ℤ} (hB : qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0)
    (hqg : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ → y ≠ blockBottom
        (pushOffStrands i (some c) side false) T.layers j₀ + 2 → qg y = qf y)
    {H : M.IsForeignSite m i c a' a (min posZ posW)}
    {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW)))}
    {hst : IsPassState (M.path i).length (M.path i).length false}
    {mid : List (TangleLayer r)} {base₁ : Option (Fin r) → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)} (hpar : ∀ x, Odd (base₁ x) ↔ Odd (cableBase m x))
    (hC : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ base₁ (cableBase
        (addTwo m' c))
      (grownMultiplicity T'.layers (addTwo m' c) []) a₁ qg
      (chainMultiplicity path (grownMultiplicity T'.layers (addTwo m' c) [])) ν₁
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qg
          (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₁ Mu₁)
    {γ₁ : TowerStage}
    (hγ₁ : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ₁] hC.middle ∧ blockShift [γ₁] hC.middle = 0)
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {lev : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (2 * lev p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      (lev p = blockBottom (pushOffStrands i (some c) side false) T.layers j₀ ∨ lev p = blockBottom
          (pushOffStrands i (some c) side false) T.layers j₀ + 1))
    {θ : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶
      towerArrow k u.length (P 0) (hP 0)}
    (hθ : F.IsDetourCut M qf m' a (M.path i).length false H hγ hst θ)
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    {θC : towerArrow k u.length S hS ⟶ towerArrow k u.length (P n) (hP n)}
    (hθC : IsRefinement u.length
      (stateStage T.layers base₁ hC.lowerBundles (fun l => qg (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) 0) [] (hC.items γ₁) θC)
    {f : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶
      towerArrow k u.length S hS}
    (hf : IsFreeLift (2 * (M.point i).1) 3 f) :
    ∃ c₀ : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c₀ • (f ≫ θC) := by
  obtain ⟨mid', Ml, Mu, hs, hMl, -, hr⟩ := hθ
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hC.layers.symm.trans hs.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨hblock, hd⟩ := F.isStageBlock_detourCut M hi hc hcol ha ha' hst hs hMl hB
  simp only [hi] at hf
  have hlanes : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := by
    rw [hmid]
    exact F.lanes
  obtain ⟨sL, sU, hs₁, hq, eS, eI, hγ', hd'⟩ :=
    F.exists_closingState M hi hc hcol (a := a) hqg hpar hC hγ₁
  rw [eS, eI] at hθC
  refine hs.exists_eq_smul_grownCut hlanes hs₁ (F.mem_detour_full M hi hc hmid) rfl
    (fun l hl => (hq l hl).1) (fun l hl => (hq l hl).2) hblock hγ' (hd.trans hd'.symm) hr hθC hf
    (lev := lev) fun p hp => ?_
  obtain ⟨hm, hb⟩ := hG p hp
  exact ⟨by omega, by omega, hm⟩

/-- **The closing backwards**: from the straight state into the last state of the detour. -/
theorem exists_eq_smul_detourClosingBack {a a' a₁ : ℕ} (ha : a ≤ m' c)
    (ha' : a' = (bif side then 0 else m' i) + a) {qf qg : ℕ → ℤ} (hB : qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0)
    (hqg : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ → y ≠ blockBottom
        (pushOffStrands i (some c) side false) T.layers j₀ + 2 → qg y = qf y)
    {H : M.IsForeignSite m i c a' a (min posZ posW)}
    {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW)))}
    {hst : IsPassState (M.path i).length (M.path i).length false}
    {mid : List (TangleLayer r)} {base₁ : Option (Fin r) → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)} (hpar : ∀ x, Odd (base₁ x) ↔ Odd (cableBase m x))
    (hC : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ base₁ (cableBase
        (addTwo m' c))
      (grownMultiplicity T'.layers (addTwo m' c) []) a₁ qg
      (chainMultiplicity path (grownMultiplicity T'.layers (addTwo m' c) [])) ν₁
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qg
          (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₁ Mu₁)
    {γ₁ : TowerStage}
    (hγ₁ : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ₁] hC.middle ∧ blockShift [γ₁] hC.middle = 0)
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ} {lev : ℕ → ℕ}
    (hG : ∀ p < n, IsStageMove (2 * lev p) _ _ (hP p) (hP (p + 1)) (G p) ∧
      (lev p = blockBottom (pushOffStrands i (some c) side false) T.layers j₀ ∨ lev p = blockBottom
          (pushOffStrands i (some c) side false) T.layers j₀ + 1))
    {θ : H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶
      towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsDetourCut M qf m' a (M.path i).length false H hγ hst θ)
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    {θC : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)}
    (hθC : IsRefinement u.length
      (stateStage T.layers base₁ hC.lowerBundles (fun l => qg (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) 0) [] (hC.items γ₁) θC)
    {f : towerArrow k u.length S hS ⟶
      H.foreignArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ}
    (hf : IsFreeLift (2 * (M.point i).1) 3 f) :
    ∃ c₀ : k, θC ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c₀ • (f ≫ θ) := by
  obtain ⟨mid', Ml, Mu, hs, hMl, -, hr⟩ := hθ
  obtain rfl : mid = mid' := List.append_cancel_left
    (List.append_cancel_right (hC.layers.symm.trans hs.layers))
  obtain ⟨hmid, -⟩ := F.mid_spec hs.layers
  obtain ⟨hblock, hd⟩ := F.isStageBlock_detourCut M hi hc hcol ha ha' hst hs hMl hB
  simp only [hi] at hf
  have hlanes : IsPushedLanes (pushOffStrands i (some c) side false) u T.layers T'.layers j₀
      mid.length path := by
    rw [hmid]
    exact F.lanes
  obtain ⟨sL, sU, hs₁, hq, eS, eI, hγ', hd'⟩ :=
    F.exists_closingState M hi hc hcol (a := a) hqg hpar hC hγ₁
  rw [eS, eI] at hθC
  refine hs₁.exists_eq_smul_grownCut hlanes hs (fun b t hb => (F.mem_detour_full M hi hc hmid b t
    hb).symm) rfl (fun l hl => (hq l hl).1.symm) (fun l hl => (hq l hl).2.symm) hγ' hblock
    (hd'.trans hd.symm) hθC hr hf (lev := lev) fun p hp => ?_
  obtain ⟨hm, hb⟩ := hG p hp
  exact ⟨by omega, by omega, hm⟩

end FoamCat.BandFrame

end
