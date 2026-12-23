/-
An annulus of the slid component dying through a band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourClosing
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidEntry
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransportDeath

/-!
# Deaths of the slid component

An annulus of the slid component dies by the moves of its birth backwards: over the last turn of
the band, back along the parallel of `i`, over the first turn, back along the slid component and
down its first chain.  Between the ends these are isomorphisms, so read through the refinements
the death is a map at the cut, a chain backwards, a map at the cut, a chain backwards and a death
in the first window, up to a unit.

## Main results

* `FoamCat.exists_eq_smul_backwards`: **isomorphisms read backwards**.
* `FoamCat.BandFrame.eqUpToUnit_slidDeath`: **the death**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **Isomorphisms read backwards**: if every sequence of moves backwards through the states is a
scalar times `χ`, the moves are a scalar times its inverse. -/
theorem exists_eq_smul_backwards {k : Type} [Field k] {n b : ℕ} {S : ℕ → List TowerStage}
    {hS : ∀ p, towerAfter n (S p) = b} {pos : ℕ → ℕ} {N : ℕ}
    {F : ∀ p, towerArrow k n (S p) (hS p) ⟶ towerArrow k n (S (p + 1)) (hS (p + 1))}
    (hF : ∀ p < N, ∃ f', F p ≫ f' = 𝟙 _ ∧ f' ≫ F p = 𝟙 _ ∧
      IsStageMove (pos p) (S (p + 1)) (S p) (hS (p + 1)) (hS p) f')
    {A A' : (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩} {θ₀ : A ⟶ towerArrow k n (S 0) (hS 0)}
    {θN : A' ⟶ towerArrow k n (S N) (hS N)} [IsIso θN] {χ : A' ⟶ A} [IsIso χ]
    (h : ∀ (G : ∀ p, towerArrow k n (S (N - p)) (hS (N - p)) ⟶
          towerArrow k n (S (N - (p + 1))) (hS (N - (p + 1)))) (e : S 0 = S (N - N)),
      (∀ p < N, IsStageMove (pos (N - (p + 1))) _ _ (hS (N - p)) (hS (N - (p + 1))) (G p)) →
      ∃ c₀ : k, θN ≫ seqComp (X := fun p => towerArrow k n (S (N - p)) (hS (N - p))) G N =
        c₀ • (χ ≫ θ₀ ≫ eqToHom (towerArrow_congr e (hS 0) (hS (N - N))))) :
    ∃ c₀ : k, θ₀ ≫ seqComp (X := fun p => towerArrow k n (S p) (hS p)) F N =
      c₀ • (inv χ ≫ θN) := by
  obtain ⟨G, hG, hinv⟩ := exists_seqComp_reverse (k := k) (hS := hS) (F := F) (pos := pos) hF
  have := fun p (hp : p < N) => (hG p hp).2
  set G' := seqComp (X := fun p => towerArrow k n (S (N - p)) (hS (N - p))) G N
  set F' := seqComp (X := fun p => towerArrow k n (S p) (hS p)) F N
  have e0 : ∀ j, j = 0 → ∀ (e : towerArrow k n (S 0) (hS 0) = towerArrow k n (S j) (hS j)),
      seqComp (X := fun p => towerArrow k n (S p) (hS p)) F j = eqToHom e := by
    rintro j rfl e
    rfl
  have eS : S 0 = S (N - N) := by rw [Nat.sub_self]
  set E : towerArrow k n (S 0) (hS 0) ⟶ towerArrow k n (S (N - N)) (hS (N - N)) :=
    eqToHom (towerArrow_congr eS _ _)
  have hFG : F' ≫ G' = E := (hinv N le_rfl).trans (e0 _ (Nat.sub_self N) _)
  have hiso : IsIso G' := isIso_seqComp _ this
  have hGF : (G' ≫ inv E) ≫ F' = 𝟙 _ := by
    have e : F' ≫ G' ≫ inv E = 𝟙 _ := by rw [← Category.assoc, hFG, IsIso.hom_inv_id]
    rw [← cancel_mono (G' ≫ inv E), Category.assoc, e, Category.comp_id, Category.id_comp]
  obtain ⟨c₀, hc⟩ := h G eS fun p hp => (hG p hp).1
  obtain ⟨w, hw⟩ := eqUpToUnit_reverse (χ := χ) (θ' := θ₀) hGF (c := c₀) (by
    rw [← Category.assoc, hc, Linear.smul_comp]
    simp [E])
  exact ⟨w, hw⟩

namespace BandFrame

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v}
  {i c : Fin r} {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hc : M.point c = (j₀, posZ))
  (hJ : ∀ l, some c = some l → M.point l = (j₀, posZ))

variable [CharZero k] {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a a' : ℕ} (ha : a ≤ m' c) (ha' : a' = (bif side then 0 else m' i) + a)

include F hi hc hJ hcol ha ha'

/-- **An annulus of the slid component dying** is, read through the refinements of the straight
states, a map at the cut, a chain backwards, a map at the cut, a chain backwards and a death in
the first window, up to a unit. -/
theorem eqUpToUnit_slidDeath {τ : Fin r → ℤ} {qP qf : ℕ → ℤ}
    (hqP : qP = (F.pushedMarking M hi hJ).levelShift fun l => -τ l)
    (hqf : qf = (F.pushedMarking M hi hJ).levelShift fun l => -τ l + if l = c then 1 else 0)
    {H : M.IsForeignSite m i c a' a (min posZ posW)}
    {hβ : IsPlanarWord (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
      (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
      (M.levelBand i (min posZ posW) (m i) (m c) (m c))}
    {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW)))}
    {hst : IsPassState (M.path c).length 1 false}
    {mid : List (TangleLayer r)} {a₁ : ℕ} {f₁ : ℕ × ℕ → ℕ → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)}
    (hA : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
        (cableBase m')
      (grownMultiplicity T'.layers m' []) a₁ qP f₁ ν₁ (fun l => qP (blockBottom (pushOffStrands i
          (some c) side false) T.layers l))
      (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀, l < ((pushOffStrands i
        (some c) side false) σ.strand).length →
      ((pushOffStrands i (some c) side false) σ.strand)[laneIndex ((pushOffStrands i
          (some c) side false) σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase m' z₀.1)
    {mid₂ : List (TangleLayer r)} {base₂ : Option (Fin r) → ℕ} {a₂ : ℕ} {ν₂ : ℕ × ℕ → ℕ}
    {Ml₂ Mu₂ : List (List ℕ)} (hpar : ∀ x, Odd (base₂ x) ↔ Odd (cableBase m x))
    (hC : IsPushedState (pushOffStrands i (some c) side false) T T' mid₂ j₀ base₂ (cableBase
        (addTwo m' c))
      (grownMultiplicity T'.layers (addTwo m' c) []) a₂ qP
      (chainMultiplicity path (grownMultiplicity T'.layers (addTwo m' c) [])) ν₂
      (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qP
          (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₂ Mu₂)
    {γ₁ : TowerStage}
    (hγ₁ : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ₁] hC.middle ∧ blockShift [γ₁] hC.middle = 0)
    {SA : List TowerStage} {hSA : towerAfter u.length SA = v.length}
    {θA : towerArrow k u.length SA hSA ⟶ (F.pushedMarking M hi hJ).colourArrow k τ m'}
    (hθA : IsRefinement u.length
      (stateStage T.layers (cableBase m) hA.lowerBundles (fun l => qP (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) 0) []
      (hA.items ((0, 0, (M.passRows m c a (min posZ posW) 1 false).middle
        (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)) θA)
    {SC : List TowerStage} {hSC : towerAfter u.length SC = v.length}
    {θC : towerArrow k u.length SC hSC ⟶ (F.pushedMarking M hi hJ).colourArrow k τ (addTwo m' c)}
    [IsIso θC]
    (hθC : IsRefinement u.length (stateStage T.layers base₂ hC.lowerBundles (fun l => qP
        (blockBottom (pushOffStrands i (some c) side false) T.layers l)) 0)
      [] (hC.items γ₁) θC)
    {x : towerArrow k u.length SC hSC ⟶ H.foreignArrow k H.site.passEnd (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ}
    (hx : IsFreeLift (2 * (M.point i).1) 3 x)
    {χ' : H.foreignArrow k H.site.passStart (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶
      H.foreignArrow k H.site.passEnd (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0 hγ} [IsIso χ']
    (hχ' : H.IsForeignChain k hγ (M.path i).length χ')
    {t : H.foreignArrow k H.site.passStart (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶
      H.turn.straddledArrow k H.turn.passEnd (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0 hβ}
    (ht : IsFreeLift (2 * (M.point i).1) 3 t)
    {χ : H.turn.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hβ ⟶
      H.turn.straddledArrow k H.turn.passEnd (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0 hβ} [IsIso χ]
    (hχ : H.turn.IsStraddledChain k hβ (M.path c).length χ)
    {dd : H.turn.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hβ ⟶ towerArrow k u.length SA hSA}
    (hdd : IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
      else 2 * M.stepLevel c 0 + 2) 3 dd)
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (addTwo m' c) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ m'}
    (hf : IsDeathMovie (F.pushedMarking M hi hJ) τ τ (addTwo m' c) m' c a
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f) :
    EqUpToUnit k (θC ≫ f) (x ≫ inv χ' ≫ t ≫ inv χ ≫ dd ≫ θA) := by
  have hway : (F.pushedMarking M hi hJ).path c = (pushedWay M i
      (some c) side false j₀ d path z w c) := F.path_pushedMarking M hi hJ c
  -- the shifts
  have hmark : ((F.pushedMarking M hi hJ).point c).1 =
      blockBottom (pushOffStrands i (some c) side false) T.layers j₀ +
        if (((M.path c)[0]?).getD (0, 0)).1 < j₀ then 0 else 2 := by
    rw [F.point_pushedMarking M hi hJ c, lanePoint, List.getElem?_eq_getElem, Option.getD_some, hc]
  have hqg : ∀ y, y ≠ ((F.pushedMarking M hi hJ).point c).1 → qP y = qf y := fun y hy => by
    rw [hqP, hqf, (F.pushedMarking M hi hJ).levelShift_add_at, if_neg (Ne.symm hy), add_zero]
  have hqC : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ → y ≠
      blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 2 → qP y = qf y := fun y h₁
      h₂ =>
    hqg y (by rw [hmark]; split <;> omega)
  have hqA : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + (if
      (((M.path c)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) →
      qP y = qf y := fun y hy => hqg y (by rw [hmark]; exact hy)
  obtain ⟨hin, hB⟩ := F.levelShift_inside M hi hJ fun l => -τ l + if l = c then 1 else 0
  rw [← hqf] at hin hB
  -- the moves
  have hf' := hf
  obtain ⟨-, -, -, h₀, hL, f', e₀, eL, ⟨hseq, -⟩, hfeq⟩ := hf
  have hDt := (F.pushedMarking M hi hJ).towerAfter_deathTower τ τ (addTwo m' c) m' c a
  obtain ⟨G, hG, rfl⟩ := IsMoveSequence.exists_seqComp hDt hseq
  set S := (F.pushedMarking M hi hJ).deathTower τ τ (addTwo m' c) m' c a with hSdef
  -- the lengths
  have hpre := F.slidPieces_prefix M hi hc
  have hstd : IsPassState (M.path i).length 0 true := H.site.passStart
  have hsL : IsPassState (M.path i).length (M.path i).length false := H.site.passEnd
  have hcL : IsPassState (M.path c).length (M.path c).length false := H.turn.passEnd
  have hLc : 1 ≤ (M.path c).length := by have := M.one_lt_length_path c; omega
  have h₁ := (markPieces_one_prefix (M := M) (i := i) (side := side) (j₀ := j₀) (d := d)
    (path := path) hLc le_rfl).length_le
  have hd₀ : detourPieces M i c side j₀ d path z 0 true =
      markPieces M i c side j₀ d path (M.path c).length false ++
        [(blockBottom (pushOffStrands i (some c) side false) T.layers j₀ +
            (if z.2 then 0 else 1), d)] := by
    simp [detourPieces, passedPieces]
  have h₂ : (detourPieces M i c side j₀ d path z 0 true).length ≤
      (detourPieces M i c side j₀ d path z (M.path i).length false).length := by
    simp [detourPieces, passedPieces]
  have hlen₀ := congrArg List.length hd₀
  simp only [List.length_append, List.length_singleton] at hlen₀
  have hlenW := congrArg List.length ((hway.trans (F.pushedWay_slid M hi hc)))
  simp only [List.length_append, List.length_singleton] at hlenW
  obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨n₃, hn₃⟩ := Nat.exists_eq_add_of_le h₂
  set r₁ := (markPieces M i c side j₀ d path 1 false).length
  have hr₁ : 0 < r₁ := by
    obtain ⟨A, C, B', σ, e', hA', hC', -, -, -, hrun⟩ := F.exists_chain M hi hJ (k := c)
      (x := 0) hLc
    obtain ⟨s₀, l₀, σ'', hC'', -⟩ := hrun.exists_head
    have : 0 < (path (M.path c)[0] (originalLane i side c)).length := by
      rw [← hC', hC'']
      simp
    simpa [r₁, markPieces, passedPieces, List.getElem?_eq_getElem (show 0 < (M.path c).length from
      hLc), originalLane, F.slid_ne'] using this
  have hlen : ((F.pushedMarking M hi hJ).path c).length = 1 + (n₃ + (1 + (n₁ + r₁))) := by omega
  have hturn : ∀ p, p ≠ 0 → p < ((F.pushedMarking M hi hJ).path c).length →
      ∀ {Js : List (ℕ × ℕ)}, Js <+: (pushedWay M i (some c) side false j₀ d path z w c) → Js.length
          + p = ((F.pushedMarking M hi hJ).path c).length →
      S p = levelTower u T'.layers (cableBase m') (grownMultiplicity T'.layers m' Js) a qf :=
    fun p hp₀ hp₁ Js hJs hJp => by
      rw [hSdef, TangleMarking.deathTower, if_neg hp₀, if_neg (Nat.not_le.2 hp₁),
        TangleMarking.turnbackTower_eq, hqf, hway]
      have e : (pushedWay M i (some c) side false j₀ d path z w c).length - p = Js.length := by
        rw [← hway]
        omega
      rw [e, ← List.prefix_iff_eq_take.1 hJs]
  have hmove : ∀ p < ((F.pushedMarking M hi hJ).path c).length, IsStageMove
      (2 * (((pushedWay M i (some c) side false j₀ d path z w c)[((F.pushedMarking M hi hJ).path
          c).length - 1 - p]?).getD (0, 0)).1)
      _ _ (hDt p) (hDt (p + 1)) (G p) := fun p hp => by
    have := hG p hp
    rw [hway] at this ⊢
    exact this
  have hinv : ∀ p, 0 < p → p + 1 < ((F.pushedMarking M hi hJ).path c).length →
      ∃ f', G p ≫ f' = 𝟙 _ ∧ f' ≫ G p = 𝟙 _ ∧ IsStageMove
        (2 * (((pushedWay M i (some c) side false j₀ d path z w c)[((F.pushedMarking M hi hJ).path
            c).length - 1 - p]?).getD (0, 0)).1)
        _ _ (hDt (p + 1)) (hDt p) f' := fun p hp₀ hp₁ => by
    rw [← hway]
    exact (F.pushedMarking M hi hJ).exists_inv_deathStep c ha (by simp [addTwo]) rfl
      (fun l hl => ⟨rfl, by simp [addTwo, hl]⟩) hp₀ hp₁ (hG p (by omega))
  -- the refinements
  obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isDetourCut (k := k) M hi hc hcol ha ha' hsL hin hB H hγ
    (hS := hDt 1) (hturn 1 (by omega) (by omega) (hpre.2 hsL) (by omega))
  obtain ⟨θ₂, hi₂, hθ₂⟩ := F.exists_isDetourCut (k := k) M hi hc hcol ha ha' hstd hin hB H hγ
    (hS := hDt (1 + n₃)) (hturn _ (by omega) (by omega) (hpre.2 hstd) (by omega))
  obtain ⟨θ₃, -, hθ₃⟩ := F.exists_isMarkCut (k := k) M hi hc hcol ha hLc hcL hin hB H.turn hβ
    (hS := hDt (1 + (n₃ + 1))) (hturn _ (by omega) (by omega) (hpre.1 hcL) (by omega))
  obtain ⟨θ₄, hi₄, hθ₄⟩ := F.exists_isMarkCut (k := k) M hi hc hcol ha le_rfl hst hin hB H.turn hβ
    (hS := hDt (1 + (n₃ + (1 + n₁)))) (hturn _ (by omega) (by omega) (hpre.1 hst) (by omega))
  have e0D : (F.pushedMarking M hi hJ).colourTower τ (addTwo m' c) = S 0 := by
    simp [hSdef, TangleMarking.deathTower]
  -- over the last turn
  obtain ⟨c₁, q₁⟩ := F.exists_eq_smul_detourClosingBack (k := k) M hi hc hcol ha ha' hB hqC hpar hC
    hγ₁ (P := S) (hP := hDt) (G := G) (n := 1)
    (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w c)[((F.pushedMarking M hi
        hJ).path c).length - 1 - p]?).getD (0, 0)).1)
    (fun p hp => ⟨hmove p (by omega), by
      obtain rfl : p = 0 := by omega
      obtain ⟨x₀, hx₀, ex⟩ := exists_mem_getD_of_prefix (C := [(blockBottom (pushOffStrands i
          (some c) side false) T.layers j₀ + (if z.2 then 1 else 0), d)])
        (A := detourPieces M i c side j₀ d path z (M.path i).length false)
        (W := (pushedWay M i (some c) side false j₀ d path z w c))
            (by rw [F.pushedWay_slid M hi hc]) (p := 0) (by simp)
      rw [List.mem_singleton] at hx₀
      rw [show ((F.pushedMarking M hi hJ).path c).length - 1 - 0 =
        (detourPieces M i c side j₀ d path z (M.path i).length false).length + 0 by omega, ex, hx₀]
      cases z.2 <;> simp⟩)
    (θ := θ₁) hθ₁ (hθC.comp_eqToHom e0D (hDt 0)) hx
  -- back along the parallel
  obtain ⟨c₂, q₂⟩ := exists_eq_smul_backwards (hS := fun p => hDt (1 + p))
    (F := fun p => G (1 + p)) (N := n₃)
    (fun p hp => hinv (1 + p) (by omega) (by omega)) (θ₀ := θ₁) (θN := θ₂) (χ := χ')
    fun Gb e hGb => by
      obtain ⟨mid', Ml, Mu, hs, hMl, hMu, hr⟩ := hθ₁
      exact F.exists_eq_smul_detour M hi hc hcol ha ha' hB hχ'
        (P := fun p => S (1 + (n₃ - p))) (hP := fun p => hDt (1 + (n₃ - p))) (G := Gb) (n := n₃)
        hn₃.symm
        (fun p hp => hturn _ (by omega) (by omega) (List.take_prefix _ _) (by
          rw [List.length_take, ← hway]; omega))
        (fun p hp => by
          have := hGb p hp
          rw [show ((F.pushedMarking M hi hJ).path c).length - 1 - (1 + (n₃ - (p + 1))) =
            (detourPieces M i c side j₀ d path z 0 true).length + p by omega] at this
          exact this)
        hθ₂ ⟨mid', Ml, Mu, hs, hMl, hMu, hr.comp_eqToHom e _⟩
  -- over the first turn
  obtain ⟨mid', Ml, Mu, hs', hMl, hMu, hr'⟩ := id hθ₂
  obtain ⟨c₃, q₃⟩ := F.exists_eq_smul_slidEntryBack (k := k) M hi hc hcol ha hB
    (P := fun p => S (1 + (n₃ + p))) (hP := fun p => hDt (1 + (n₃ + p)))
    (G := fun p => G (1 + (n₃ + p))) (n := 1)
    (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w c)[((F.pushedMarking M hi
        hJ).path c).length - 1 -
      (1 + (n₃ + p))]?).getD (0, 0)).1)
    (fun p hp => ⟨hmove _ (by omega), by
      obtain rfl : p = 0 := by omega
      obtain ⟨x₀, hx₀, ex⟩ := exists_mem_getD_of_prefix (hd₀ ▸ hpre.2 hstd) (p := 0) (by simp)
      rw [List.mem_singleton] at hx₀
      rw [show ((F.pushedMarking M hi hJ).path c).length - 1 - (1 + (n₃ + 0)) =
        (markPieces M i c side j₀ d path (M.path c).length false).length + 0 by omega, ex, hx₀]
      cases z.2 <;> simp⟩)
    (θ := θ₃) hθ₃ ha' hs' hMl (θ' := θ₂) hr' (f := t) (by simpa [hi, hc] using ht)
  -- back along the slid component
  obtain ⟨c₄, q₄⟩ := exists_eq_smul_backwards (hS := fun p => hDt (1 + (n₃ + (1 + p))))
    (F := fun p => G (1 + (n₃ + (1 + p)))) (N := n₁)
    (fun p hp => hinv (1 + (n₃ + (1 + p))) (by omega) (by omega)) (θ₀ := θ₃) (θN := θ₄) (χ := χ)
    fun Gb e hGb => by
      obtain ⟨mid'', Ml', Mu', hs, hr⟩ := hθ₃
      exact F.exists_eq_smul_markWay M hi hc hcol ha hB hin hχ (hpre.1 hcL)
        (P := fun p => S (1 + (n₃ + (1 + (n₁ - p)))))
        (hP := fun p => hDt (1 + (n₃ + (1 + (n₁ - p))))) (G := Gb) (n := n₁) hn₁.symm
        (fun p hp => hturn _ (by omega) (by omega) (List.take_prefix _ _) (by
          rw [List.length_take, ← hway]; omega))
        (fun p hp => by
          have := hGb p hp
          rw [show ((F.pushedMarking M hi hJ).path c).length - 1 -
            (1 + (n₃ + (1 + (n₁ - (p + 1))))) = r₁ + p by omega] at this
          exact this)
        hθ₄ ⟨mid'', Ml', Mu', hs, hr.comp_eqToHom e _⟩
  -- down the first chain
  have eD : (F.pushedMarking M hi hJ).colourTower τ m' = S (1 + (n₃ + (1 + (n₁ + r₁)))) := by
    rw [hSdef, TangleMarking.deathTower, if_neg (by omega), if_pos hlen.le]
  obtain ⟨c₅, q₅⟩ := (F.exists_eq_smul_markStarts (k := k) M hi hc hcol ha hB
    (P := fun p => S (1 + (n₃ + (1 + (n₁ + p))))) (hP := fun p => hDt (1 + (n₃ + (1 + (n₁ + p)))))
    (G := fun p => G (1 + (n₃ + (1 + (n₁ + p))))) (n := r₁)
    (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w c)[((F.pushedMarking M hi
        hJ).path c).length - 1 -
      (1 + (n₃ + (1 + (n₁ + p))))]?).getD (0, 0)).1)
    hqA hA hf₁ (fun p hp => ⟨hmove _ (by omega), by
      obtain ⟨x₀, hx₀, ex⟩ := exists_mem_getD_of_prefix (A := [])
        (C := markPieces M i c side j₀ d path 1 false) (W := (pushedWay M i
            (some c) side false j₀ d path z w c))
        (by simpa using hpre.1 hst) (p := r₁ - 1 - p) (by omega)
      have h0 : 0 < (M.path c).length := hLc
      refine ⟨x₀, ?_, ?_⟩
      · simpa [markPieces, passedPieces, List.getElem?_eq_getElem h0] using hx₀
      rw [← ex]
      congr 4
      simp only [List.length_nil]
      omega⟩)
    (hst := hst)).2 (θA := θA ≫ eqToHom (towerArrow_congr eD _ (hDt _)))
    (hθA.comp_eqToHom eD (hDt _)) (θ' := θ₄) hθ₄ (f := dd) hdd
  -- assembly
  have eLD : S ((F.pushedMarking M hi hJ).path c).length =
      (F.pushedMarking M hi hJ).colourTower τ m' := by
    rw [hlen]
    exact eD.symm
  have hcomp : ∀ K, seqComp (X := fun p => towerObj k u.length (S p) (hDt p)) G K =
      seqComp (X := fun p => towerArrow k u.length (S p) (hDt p)) G K := fun K => by
    induction K with
    | zero => rfl
    | succ K ih => exact congrArg (· ≫ G K) ih
  have hfA : f = eqToHom (towerArrow_congr e0D _ (hDt 0)) ≫
      seqComp (X := fun p => towerArrow k u.length (S p) (hDt p)) G
        ((F.pushedMarking M hi hJ).path c).length ≫
      eqToHom (towerArrow_congr eLD (hDt _) _) := by
    rw [hfeq]
    exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (hcomp _) rfl)
  have key : θC ≫ f = (c₁ * c₂ * c₃ * c₄ * c₅) • (x ≫ inv χ' ≫ t ≫ inv χ ≫ dd ≫ θA) := by
    have split : ∀ (L K : ℕ) (eK : L = K),
        seqComp (X := fun p => towerArrow k u.length (S p) (hDt p)) G L =
          seqComp (X := fun p => towerArrow k u.length (S p) (hDt p)) G K ≫
            eqToHom (by rw [eK]) := by
      rintro L K rfl
      simp
    rw [hfA, split _ (1 + (n₃ + (1 + (n₁ + r₁)))) hlen,
      seqComp_add (X := fun p => towerArrow k u.length (S p) (hDt p)) G 1,
      seqComp_add (X := fun p => towerArrow k u.length (S (1 + p)) (hDt (1 + p)))
        (fun p => G (1 + p)) n₃,
      seqComp_add (X := fun p => towerArrow k u.length (S (1 + (n₃ + p))) (hDt (1 + (n₃ + p))))
        (fun p => G (1 + (n₃ + p))) 1,
      seqComp_add (X := fun p => towerArrow k u.length (S (1 + (n₃ + (1 + p))))
        (hDt (1 + (n₃ + (1 + p))))) (fun p => G (1 + (n₃ + (1 + p)))) n₁]
    simp only [Category.assoc] at q₁ q₂ q₃ q₄ q₅ ⊢
    rw [reassoc_of% q₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [reassoc_of% q₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% q₃]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% q₄]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% q₅]
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_assoc]
  refine eqUpToUnit_of_eq_smul key (Or.inr ?_)
  obtain ⟨sec, hsec⟩ := (F.pushedMarking M hi hJ).exists_section_of_isDeathMovie
    ha ⟨by simp [addTwo], fun l hl => by simp [addTwo, hl]⟩ hf'
  exact ⟨sec ≫ inv θC, by simp [hsec]⟩

end BandFrame

end FoamCat

end
