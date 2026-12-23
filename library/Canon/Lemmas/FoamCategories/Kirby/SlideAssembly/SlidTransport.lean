/-
An annulus born on the slid component of a band sum is the ring of the band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourClosing
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBandSum
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidPhases
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidShares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayTransportDeath

/-!
# An annulus born on the slid component

The way of the slid component in a band sum runs along that component, over the band, along the
parallel of the other one and over the band again.  So the moves of an annulus born on it are, read
through the refinements, a scalar times a birth in the first window, a chain, a map at the cut, a
chain and a map at the cut.  Up to a unit this is the ring of the band sum, and so it is at all
shifts that are those of the cables.

## Main results

* `FoamCat.BandFrame.exists_eq_smul_birthWay`: **the moves along the way**.
* `FoamCat.BandFrame.exists_bandSumRing_birth`: **an annulus born on the slid component is the ring
  of the band sum**, through the identifications of the top cuts.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i c : Fin r}
  {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))

section Way

variable (hc : M.point c = (j₀, posZ)) {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a a' : ℕ} (ha : a ≤ m' c) (ha' : a' = (bif side then 0 else m' i) + a) {qf qg : ℕ → ℤ}
  (hB : qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0)
  (hinside : ∀ l L, T.layers[l]? = some L → ∀ x, 0 < x →
    x < (laneBlock (pushOffStrands i (some c) side false) L).length →
    qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 l + x) = 0)
  (hqg : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ +
      (if (((M.path c)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) → qg y = qf y)

include F hi hc hcol ha ha' hB hinside hqg

/-- **The moves along the way of the slid component** are a scalar times a map in the first
window, a chain, a map at the cut, a chain and a map at the cut, read through the refinements. -/
theorem exists_eq_smul_birthWay {H : M.IsForeignSite m i c a' a (min posZ posW)}
    {hβ : IsPlanarWord (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
      (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
      (M.levelBand i (min posZ posW) (m i) (m c) (m c))}
    {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW)))}
    {hst : IsPassState (M.path c).length 1 false}
    {mid : List (TangleLayer r)} {a₁ : ℕ} {f₁ : ℕ × ℕ → ℕ → ℕ} {ν₁ : ℕ × ℕ → ℕ}
    {Ml₁ Mu₁ : List (List ℕ)}
    (hA : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀ (cableBase m)
      (cableBase m') (grownMultiplicity T'.layers m' []) a₁ qg f₁ ν₁
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₁ Mu₁)
    (hf₁ : ∀ s σ, segmentAt T.layers s = some σ → ∀ l z₀,
      l < (pushOffStrands i (some c) side false σ.strand).length →
      (pushOffStrands i (some c) side false σ.strand)[laneIndex
        (pushOffStrands i (some c) side false σ.strand).length σ.strand.2 l]? = some z₀ →
      f₁ s l = cableBase m' z₀.1)
    {mid₂ : List (TangleLayer r)} {a₂ : ℕ} {base₂ : Option (Fin r) → ℕ} {ν₂ : ℕ × ℕ → ℕ}
    {Ml₂ Mu₂ : List (List ℕ)} (hpar : ∀ x, Odd (base₂ x) ↔ Odd (cableBase m x))
    (hC : IsPushedState (pushOffStrands i (some c) side false) T T' mid₂ j₀ base₂
      (cableBase (addTwo m' c)) (grownMultiplicity T'.layers (addTwo m' c) []) a₂ qg
      (chainMultiplicity path (grownMultiplicity T'.layers (addTwo m' c) [])) ν₂
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₂ Mu₂)
    {γ₂ : TowerStage}
    (hγ₂ : IsStageBlock (sideTops (hC.lowerBundles j₀)).sum (sideBottoms (hC.upperBundles j₀)).sum
      [γ₂] hC.middle ∧ blockShift [γ₂] hC.middle = 0)
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {L : ℕ} (hL : (pushedWay M i (some c) side false j₀ d path z w c).length = L)
    (hstates : ∀ p, 0 < p → p < L → P p = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m'
        ((pushedWay M i (some c) side false j₀ d path z w c).take p)) a qf)
    (hG : ∀ p < L, IsStageMove (2 * (((pushedWay M i (some c) side false j₀ d path z w
      c)[p]?).getD (0, 0)).1) _ _ (hP p) (hP (p + 1)) (G p))
    {S : List TowerStage} {hS : towerAfter u.length S = v.length}
    {θA : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)}
    (hθA : IsRefinement u.length (stateStage T.layers (cableBase m) hA.lowerBundles
        (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l)) 0) []
      (hA.items ((0, 0, (M.passRows m c a (min posZ posW) 1 false).middle
        (M.levelBand i (min posZ posW) (m i) (m c) (m c))) : TowerStage)) θA)
    {S' : List TowerStage} {hS' : towerAfter u.length S' = v.length}
    {θC : towerArrow k u.length S' hS' ⟶ towerArrow k u.length (P L) (hP L)}
    (hθC : IsRefinement u.length (stateStage T.layers base₂ hC.lowerBundles
        (fun l => qg (blockBottom (pushOffStrands i (some c) side false) T.layers l)) 0) []
      (hC.items γ₂) θC)
    {b : towerArrow k u.length S hS ⟶ H.turn.straddledArrow k hst
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hβ}
    {χ : H.turn.straddledArrow k hst
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hβ ⟶
      H.turn.straddledArrow k H.turn.passEnd
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hβ}
    {t : H.turn.straddledArrow k H.turn.passEnd
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hβ ⟶
      H.foreignArrow k H.site.passStart
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ}
    {χ' : H.foreignArrow k H.site.passStart
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ ⟶
      H.foreignArrow k H.site.passEnd
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ}
    {x : H.foreignArrow k H.site.passEnd
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ ⟶
      towerArrow k u.length S' hS'}
    (hb : IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
      else 2 * M.stepLevel c 0 + 2) 3 b)
    (hχ : H.turn.IsStraddledChain k hβ (M.path c).length χ)
    (ht : IsFreeLift (2 * (M.point i).1) 3 t) (hχ' : H.IsForeignChain k hγ (M.path i).length χ')
    (hx : IsFreeLift (2 * (M.point i).1) 3 x) :
    ∃ c₀ : k, θA ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G L =
      c₀ • ((b ≫ χ ≫ t ≫ χ' ≫ x) ≫ θC) := by
  set way := pushedWay M i (some c) side false j₀ d path z w c with hway
  obtain ⟨hpre, hpre'⟩ := F.slidPieces_prefix M hi hc
  have hw₁ : markPieces M i c side j₀ d path 1 false <+: way := hpre hst
  have h0 : 0 < (M.path c).length := Nat.lt_of_succ_lt (M.one_lt_length_path c)
  have eone : markPieces M i c side j₀ d path 1 false = path (M.path c)[0] 0 := by
    simp [markPieces, passedPieces, List.getElem?_eq_getElem h0]
  have hne₁ : 0 < (markPieces M i c side j₀ d path 1 false).length := by
    obtain ⟨σ, hσ, hn, -, -⟩ := M.exists_pathSegment c h0
    have hk : 0 < (pushOffStrands i (some c) side false σ.strand).length := by
      simp [pushOffStrands, hn, F.slid_ne']
    obtain ⟨z', hz'⟩ : ∃ z', (pushOffStrands i (some c) side false σ.strand)[laneIndex
        (pushOffStrands i (some c) side false σ.strand).length σ.strand.2 0]? = some z' :=
      ⟨_, List.getElem?_eq_getElem (laneIndex_lt _ hk)⟩
    rw [eone]
    exact List.length_pos_of_ne_nil (F.lanes.joins _ σ hσ 0 z' hk hz').ne_nil
  -- the lengths of the phases
  obtain ⟨n, hn⟩ : ∃ n, (markPieces M i c side j₀ d path 1 false).length + n =
      (detourPieces M i c side j₀ d path z (M.path i).length false).length := by
    refine ⟨_, Nat.add_sub_cancel' ?_⟩
    refine (markPieces_one_prefix (M := M) (i := i) (c := c) (side := side) (j₀ := j₀) (d := d)
      (path := path) h0 le_rfl).length_le.trans ?_
    simp [detourPieces]
  set A₁ := (markPieces M i c side j₀ d path 1 false).length with hA₁
  have elast := F.pushedWay_slid M hi hc
  obtain rfl : A₁ + (n + 1) = L := by
    rw [← hL, hway, elast, List.length_append, List.length_singleton]
    omega
  -- the states between
  obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isMarkCut (k := k) M hi hc hcol ha le_rfl hst hinside hB
    H.turn hβ (hS := hP A₁)
    (by rw [hstates _ hne₁ (by omega), ← List.prefix_iff_eq_take.1 hw₁])
  obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isDetourCut (k := k) M hi hc hcol ha ha' H.site.passEnd
    hinside hB H hγ (hS := hP (A₁ + n)) (by
      rw [hstates _ (by omega) (by omega), hn,
        ← List.prefix_iff_eq_take.1 (hpre' H.site.passEnd)])
  -- the two ends and the phases between
  obtain ⟨c₁, q₁⟩ := F.exists_eq_smul_markStart (k := k) M hi hc hcol ha hB hqg hA hf₁
    (P := P) (hP := hP) (G := G) (n := A₁) (lev := fun p => ((way[p]?).getD (0, 0)).1)
    (fun p hp => ⟨hG p (by omega), (way[p]?).getD (0, 0), by
      obtain ⟨x, hx, ex⟩ := exists_mem_getD_of_prefix (A := []) hw₁ hp
      rw [List.getElem?_eq_getElem h0, Option.getD_some, ← eone]
      simp only [List.length_nil, Nat.zero_add] at ex
      exact ex ▸ hx, rfl⟩)
    hθA hθ₁ hb
  obtain ⟨c₂, q₂⟩ := F.exists_eq_smul_slidPhases (k := k) M hi hc hcol ha ha' hB hinside hχ
    ht hχ' (P := fun p => P (A₁ + p)) (hP := fun p => hP (A₁ + p))
    (G := fun p => G (A₁ + p)) hn (fun p hp => hstates _ (by omega) (by omega))
    (fun p hp => hG _ (by omega)) hθ₁ hθ₂
  obtain ⟨c₃, q₃⟩ := F.exists_eq_smul_detourClosing (k := k) M hi hc hcol ha ha' hB
    (qg := qg) (fun y hy hy' => hqg y (by split_ifs <;> omega)) hpar hC hγ₂
    (P := fun p => P (A₁ + (n + p))) (hP := fun p => hP (A₁ + (n + p)))
    (G := fun p => G (A₁ + (n + p))) (n := 1)
    (lev := fun p => ((way[A₁ + (n + p)]?).getD (0, 0)).1)
    (fun p hp => by
      refine ⟨hG _ (by omega), ?_⟩
      obtain ⟨x, hx, ex⟩ := exists_mem_getD_of_prefix (W := way)
        (A := detourPieces M i c side j₀ d path z (M.path i).length false)
        (by rw [hway, elast]) (p := p) (by simpa using hp)
      rw [List.mem_singleton] at hx
      rw [show A₁ + (n + p) = (detourPieces M i c side j₀ d path z (M.path i).length
        false).length + p by omega, ex, hx]
      cases z.2 <;> simp)
    hθ₂ hθC hx
  refine ⟨c₁ * c₂ * c₃, ?_⟩
  rw [seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p)) G A₁,
    seqComp_add (X := fun p => towerArrow k u.length (P (A₁ + p)) (hP (A₁ + p)))
      (fun p => G (A₁ + p)) n]
  simp only [Category.assoc] at q₁ q₂ q₃ ⊢
  rw [reassoc_of% q₁]
  simp only [Linear.smul_comp, Category.assoc]
  rw [reassoc_of% q₂]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [q₃]
  simp [Linear.comp_smul, smul_smul, mul_assoc]

end Way

section Birth

variable [CharZero k] (hJ : ∀ l, some c = some l → M.point l = (j₀, posZ))
  {m m₁ : Fin r → ℕ} {a₀ a₁ W n x : ℕ} (h : M.IsBandSite m i a₀ (min posZ posW))
  (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
  (h₁ : M.IsBandSite m₁ i a₁ (min posZ posW))
  (hw₁ : (M.siteLevel m₁ i)[M.besidePlace i (min posZ posW)]? = some (W + 2))

include F

/-- The places from the band run at the slid component as at the other one. -/
theorem isMirrored_slid (hc : M.point c = (j₀, posZ)) :
    M.isMirrored c (min posZ posW) = !side := by
  have hz : M.runsUp (M.point c) = z.2 := by simp [TangleMarking.runsUp, hc, F.z_at]
  have hf := F.flip_eq
  rw [TangleMarking.isMirrored, hz, hc]
  rcases F.positions with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [decide_eq_true (show posZ = min posZ posW by omega)]
    revert hf
    cases z.2 <;> cases w.2 <;> simp
  · rw [decide_eq_false (show posZ ≠ min posZ posW by omega)]
    revert hf
    cases z.2 <;> cases w.2 <;> simp

include hi hJ

/-- **An annulus born on the slid component of a band sum is the ring of the band sum**, read
through the identifications of the top cuts, up to a unit. -/
theorem exists_bandSumRing_birth (hm₁ : m₁ = Function.update m c (W + 2)) (hx : x ≤ W)
    {τ : Fin r → ℤ} {p p' : ℕ → ℤ} {g : ℤ} (hcut : M.IsCutShift i τ p p' g)
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      h.bandArrow hw k p p' (n + W) W g} [IsIso θ]
    {θ₁ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m₁ i n) ⟶
      h₁.bandArrow hw₁ k p p' (n + (W + 2)) (W + 2) g} [IsIso θ₁]
    (hθ : F.IsTopCut M hi hJ h hw τ n θ) (hθ₁ : F.IsTopCut M hi hJ h₁ hw₁ τ n θ₁)
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m₁ i n)}
    (hf : IsBirthMovie (F.pushedMarking M hi hJ) τ τ (Function.update m i n)
      (Function.update m₁ i n) c x ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f) :
    ∃ G, h.IsBandSumRing k hw h₁ hw₁ (c := c) p p'
        (M.ringPlace c (min posZ posW) 0 x (W - x)) (n + W) G ∧
      EqUpToUnit k (f ≫ θ₁) (θ ≫ G) := by
  have hne := F.slid_ne'
  have hW : m c = W := F.width_eq M hi hw
  have hc : M.point c = (j₀, posZ) := hJ c rfl
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hc, hi]
  have hcb : M.point c = ((M.point i).1, M.besidePlace i (min posZ posW)) := by
    rw [F.besidePlace_eq M hi, hc, hi]
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  have hD := isDoubling_pushOffStrands i (some c) side false
  set mC := Function.update m i (n + W) with hmC
  have hmCi : mC i = n + W := by simp [hmC]
  have hmCc : mC c = W := by simp [hmC, hne, hW]
  have hMc : Function.update m i n c = W := by simp [hne, hW]
  have hcol : ∀ y : TangleStrand r, cableBase mC y.1 =
      cabledWidth (cableBase (Function.update m i n)) (pushOffStrands i (some c) side false y) := by
    rw [hmC, ← hW]
    exact F.cabledWidth_update m n
  have hm₂ : Function.update m₁ i n = addTwo (Function.update m i n) c := by
    rw [hm₁, addTwo, hMc, Function.update_comm hne]
  -- the places
  set j := M.ringPlace c (min posZ posW) 0 x (W - x) with hjdef
  obtain ⟨a', ha'⟩ : ∃ a', a' = (bif side then 0 else Function.update m i n i) + x := ⟨_, rfl⟩
  have hjv : j = bif side then x else W - x := by
    simp [hjdef, TangleMarking.ringPlace, F.isMirrored_slid M hc]
    cases side <;> simp
  have hj : j ≤ W := by rw [hjv]; cases side <;> simp only [cond] <;> omega
  have hb : x = M.ringPlace c (min posZ posW) j 0 (W - j) := by
    rw [TangleMarking.ringPlace, F.isMirrored_slid M hc, hjv]
    cases side <;>
      simp only [cond, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
      omega
  have hA' : a' = M.ringPlace i (min posZ posW) j 0 (n + W - j) := by
    rw [TangleMarking.ringPlace, F.isMirrored_eq M hi, hjv, ha', Function.update_self]
    cases side <;>
      simp only [cond, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
      omega
  have ha : x ≤ Function.update m i n c := hMc ▸ hx
  have H : M.IsForeignSite mC i c a' x (min posZ posW) :=
    F.isForeignSite M hi hc (hmCc ▸ hx) (by
      rw [hmCi, ha', Function.update_self]
      cases side <;> simp <;> omega)
  -- the shifts of the states
  set qP : ℕ → ℤ := (F.pushedMarking M hi hJ).levelShift fun l => -τ l with hqP
  set qf : ℕ → ℤ := (F.pushedMarking M hi hJ).levelShift fun l =>
    -τ l + if l = c then -1 else 0 with hqf
  have hmark : ((F.pushedMarking M hi hJ).point c).1 =
      blockBottom (pushOffStrands i (some c) side false) T.layers j₀ +
      if M.runsUp (M.point c) then 2 else 0 := F.mark_level M hi hJ (by rw [hc])
  have hqe : ∀ y, qf y = qP y +
      if ((F.pushedMarking M hi hJ).point c).1 = y then -1 else 0 := fun y => by
    rw [hqf, (F.pushedMarking M hi hJ).levelShift_add_at]
  have hqne : ∀ y, y ≠ ((F.pushedMarking M hi hJ).point c).1 → qP y = qf y := fun y hy => by
    rw [hqe, if_neg (Ne.symm hy), add_zero]
  have hfirst : (((M.path c)[0]?).getD (0, 0)).1 < j₀ ↔ M.runsUp (M.point c) = false := by
    obtain ⟨σ, -, -, -, hup, hdn⟩ := M.mark_side c
    have h0 : 0 < (M.path c).length := Nat.lt_of_succ_lt (M.one_lt_length_path c)
    rw [List.getElem?_eq_getElem h0, Option.getD_some, ← M.stepLevel_eq h0]
    rw [hc] at hup hdn ⊢
    cases hu : M.runsUp (j₀, posZ)
    · simpa using show M.stepLevel c 0 < j₀ by have := hdn hu; omega
    · simpa using show j₀ ≤ M.stepLevel c 0 by have := hup hu; omega
  have hqg : ∀ y, y ≠ blockBottom (pushOffStrands i (some c) side false) T.layers j₀ +
      (if (((M.path c)[0]?).getD (0, 0)).1 < j₀ then 0 else 2) → qP y = qf y := fun y hy => by
    refine hqne y ?_
    rw [hmark]
    cases hu : M.runsUp (M.point c) <;> simp [hfirst, hu] at hy ⊢ <;> exact hy
  obtain ⟨hin, hB⟩ := F.levelShift_inside M hi hJ fun l => -τ l + if l = c then -1 else 0
  rw [← hqf] at hin hB
  -- the identifications of the top cuts
  obtain ⟨mid, Ml, Mu, hsA, θA, Φ, hmid, hθA, hΦ, eΦ⟩ := hθ
  obtain ⟨mid₂, Ml₂, Mu₂, hsC, θC, Φ₁, hmid₂, hθC, hΦ₁, eΦ₁⟩ := hθ₁
  set γC : TowerStage := (0, 0, (M.levelBand i (min posZ posW) (n + (W + 2)) (W + 2) (W + 2)).map
    (PlanarPiece.move (M.siteOffset (Function.update m₁ i (n + (W + 2))) i (min posZ posW))))
    with hγCdef
  have hγ₀ : IsStageBlock (sideTops (hsC.lowerBundles j₀)).sum
      (sideBottoms (hsC.upperBundles j₀)).sum [γC] hsC.middle ∧
      blockShift [γC] hsC.middle = 0 := by
    clear hθC
    have hW₁ := F.width_eq M hi hw₁
    revert hsC
    rw [hγCdef, ← hW₁]
    exact fun hsC => F.isStageBlock_topStage M hi hJ hsC
  obtain ⟨hsC', hθC', hγC⟩ : ∃ hs : IsPushedState (pushOffStrands i (some c) side false) T T'
      mid₂ j₀ (cableBase (Function.update m₁ i (n + (W + 2))))
      (cableBase (addTwo (Function.update m i n) c))
      (grownMultiplicity T'.layers (addTwo (Function.update m i n) c) []) 0 qP
      (chainMultiplicity path (grownMultiplicity T'.layers (addTwo (Function.update m i n) c) []))
      (chainTotal (pushOffStrands i (some c) side false) T.layers path
        (grownMultiplicity T'.layers (addTwo (Function.update m i n) c) []))
      (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l))
      (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) Ml₂ Mu₂,
      IsRefinement u.length (stateStage T.layers
          (cableBase (Function.update m₁ i (n + (W + 2)))) hs.lowerBundles
          (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l)) 0) []
        (hs.items γC) θC ∧
      IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
          [γC] hs.middle ∧ blockShift [γC] hs.middle = 0 := by
    rw [← hm₂]
    exact ⟨hsC, hθC, hγ₀⟩
  -- the coarse side at the shifts of the states
  set q : ℕ → ℤ := fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l)
    with hq
  set q' : ℕ → ℤ :=
    fun l => qf (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2) with hq'
  have hqlo : ∀ l < j₀, qP (blockBottom (pushOffStrands i (some c) side false) T.layers l) =
      q l := fun l hl => hqne _ (by
    have := blockBottom_lt hD T.layers hl hlt.le
    rw [hmark]; split <;> omega)
  have hqhi : ∀ l, j₀ < l → qP (blockBottom (pushOffStrands i (some c) side false) T.layers l +
      2) = q' l := fun l hl => hqne _ (by
    have := blockBottom_lt hD T.layers (show j₀ < j₀ + 1 by omega) hlt
    have := blockBottom_mono (D := pushOffStrands i (some c) side false) T.layers
      (show j₀ + 1 ≤ l from hl)
    rw [hmark]; split <;> omega)
  have hsum : q j₀ + q' j₀ + 1 =
      qP (blockBottom (pushOffStrands i (some c) side false) T.layers j₀) +
        qP (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 2) := by
    simp only [hq, hq', hqe, hmark]
    cases M.runsUp (M.point c) <;> simp <;> ring
  have hj' : (M.point i).1 = j₀ := by rw [hi]
  obtain ⟨Φq, hΦq⟩ := (h.colour (n + W)).exists_isSiteShare (k := k) (q := q) (q' := q')
    (p := fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l))
    (p' := fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2))
    (g := 1) (g' := 0) (hβ := h.isSiteWord_levelBand hw (n + W) W)
    (fun l hl => (hqlo l (hj' ▸ hl)).symm) (fun l hl => (hqhi l (hj' ▸ hl)).symm)
    (by rw [hj']; omega)
  obtain ⟨Φq₁, hΦq₁⟩ := (h₁.colour (n + (W + 2))).exists_isSiteShare (k := k) (q := q) (q' := q')
    (p := fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l))
    (p' := fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2))
    (g := 1) (g' := 0) (hβ := h₁.isSiteWord_levelBand hw₁ (n + (W + 2)) (W + 2))
    (fun l hl => (hqlo l (hj' ▸ hl)).symm) (fun l hl => (hqhi l (hj' ▸ hl)).symm)
    (by rw [hj']; omega)
  -- the words of the coarse side
  have eβ : M.levelBand i (min posZ posW) (mC i) (mC c) (mC c) =
      M.levelBand i (min posZ posW) (n + W) W W := by rw [hmCi, hmCc]
  have hW₀ : M.IsSiteWord mC c (min posZ posW) (M.levelBand i (min posZ posW) (n + W) W W) :=
    TangleMarking.IsBandSite.isSiteWord_beside hcb (h.isSiteWord_levelBand hw (n + W) W)
  have hβ : IsPlanarWord
      (M.siteOffset mC c (min posZ posW + 2) - M.siteOffset mC c (min posZ posW))
      (M.siteOffset mC c (min posZ posW + 2) - M.siteOffset mC c (min posZ posW))
      (M.levelBand i (min posZ posW) (n + W) W W) := by
    obtain ⟨e₁, -, -, -⟩ := h.besideWidths hcb hne hW H.turn
    obtain ⟨n', hn', -, -, en⟩ := H.turn.exists_siteWidth
    rw [← en, show n' = n + W + W by omega, TangleMarking.levelBand, if_pos ⟨by omega, le_rfl⟩]
    refine isPlanarWord_bandWord ?_
    simp only [TangleMarking.bandStart]
    split_ifs <;> omega
  obtain ⟨hγ, hBp⟩ :
      IsPlanarWord H.site.siteWidth H.site.siteWidth'
        (M.ringWord mC c x (min posZ posW) (M.detourBand mC i c (min posZ posW))) ∧
      M.IsSiteWord (Function.update (addTwo mC c) i (addTwo mC c i + 2)) i (min posZ posW)
        (M.levelBand i (min posZ posW) (n + W + 2) (W + 2) (W + 2)) := by
    obtain ⟨G₀, hJ₀, h', -, -, hβ', hBp, -⟩ := h.exists_bandSumRing hw hcb hne hW hm₁ h₁ hw₁
      (k := k) (q := q) (q' := q') hj (Nat.le_add_left W n) 1
    have eC : Function.update m₁ i (n + W) = addTwo mC c :=
      (TangleMarking.IsBandSite.colour_beside hne hW hm₁ (n + W)).symm
    rw [eC] at hBp
    refine ⟨?_, hBp⟩
    rw [h.ringWord_detourBand hcb hne hW hj H hb]
    revert hβ'
    rw! [eC, ← hA']
    exact fun hβ' => hβ'
  have et : ∀ s s' : ℕ → ℤ, ∀ e : ℤ,
      M.siteTower mC i (min posZ posW) s s' e (M.levelBand i (min posZ posW) (n + W) W W) =
        M.siteTower mC c (min posZ posW) s s' e
          (M.levelBand i (min posZ posW) (mC i) (mC c) (mC c)) := fun s s' e => by
    rw [eβ, (TangleMarking.IsBandSite.siteTower_beside hcb _ e _).1]
  have et₁ : M.siteTower (Function.update (addTwo mC c) i (addTwo mC c i + 2)) i (min posZ posW)
      q q' 1 (M.levelBand i (min posZ posW) (n + W + 2) (W + 2) (W + 2)) =
      M.siteTower (Function.update m₁ i (n + W + 2)) i (min posZ posW) q q' 1
        (M.levelBand i (min posZ posW) (n + W + 2) (W + 2) (W + 2)) := by
    congr 1
    rw [addTwo, hmC, hm₁]
    simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm, Function.update_self, hW]
    rw [Function.update_comm hne, Function.update_idem]
    exact Function.update_comm hne.symm _ _ _
  have eE : M.siteTower mC c (min posZ posW)
      (startShift (!M.runsUp (M.point c)) (M.point c).1 1 q)
      (startShift (M.runsUp (M.point c)) (M.point c).1 1 q') 0
      (M.levelBand i (min posZ posW) (mC i) (mC c) (mC c)) =
      M.siteTower mC i (min posZ posW)
        (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l))
        (fun l => qP (blockBottom (pushOffStrands i (some c) side false) T.layers l + 2)) 0
        (M.levelBand i (min posZ posW) (n + W) W W) := by
    rw [eβ, (TangleMarking.IsBandSite.siteTower_beside hcb _ _ _).1]
    simp only [TangleMarking.siteTower, middleTower]
    rw [take_stateTower_congr h.lt.le (fun _ _ => rfl) (fun l hl => ?_) fun _ _ _ => rfl,
      drop_stateTower_congr h.lt.le (fun _ _ => rfl) (fun l hl => ?_) fun _ _ _ => rfl]
    · rw [hj'] at hl
      rw [hlev, hj']
      rcases hl.lt_or_eq with g | rfl
      · cases M.runsUp (M.point c) <;> simp [startShift, g.ne', hqhi l g]
      · simp only [startShift, hq', hqe, hmark]
        cases M.runsUp (M.point c) <;> simp
    · rw [hj'] at hl
      rw [hlev, hj']
      rcases hl.lt_or_eq with g | rfl
      · cases M.runsUp (M.point c) <;> simp [startShift, g.ne, hqlo l g]
      · simp only [startShift, hq, hqe, hmark]
        cases M.runsUp (M.point c) <;> simp
  have hst : IsPassState (M.path c).length 1 false := by
    have := M.one_lt_length_path c
    simp [IsPassState]
    omega
  have e₁ : h.bandArrow hw k q q' (n + W) W 1 = H.turn.siteArrow k q q' 1 hW₀ :=
    towerArrow_congr ((et q q' 1).trans (by rw [eβ])) _ _
  have hchain := h.exists_bandSumRing_chain hw hcb hne hW hm₁ h₁ hw₁ (k := k) (q := q) (q' := q')
    hj (Nat.le_add_left W n) H hb hA' (g := 1) (hβ := hβ) (hγ := hγ) (hW₀ := hW₀) (hBp := hBp)
    e₁ (towerArrow_congr et₁ _ _) hst
  rw [sub_self] at hchain
  revert hchain e₁ hW₀ hβ
  rw [← eβ]
  intro hW₀ hβ e₁ hchain
  obtain ⟨F₀, hF₀, σ, b, χ, t, χ', xc, hσ, hb', hχ, ht, hχ', hxc, hFe⟩ := hchain
  obtain ⟨G, hG, hGe⟩ := TangleMarking.IsBandSite.IsBandSumRing.exists_reshift h (g' := g)
    (p := p) (p' := p')
    (fun l hl => by
      rw [hcut.1 l hl]
      simp only [hq, hqf]
      rw [F.levelShift_pushedMarking_lower M hi hJ _ (hj' ▸ hl),
        M.levelShift_add_at, if_neg (hlev ▸ Nat.ne_of_gt hl), add_zero])
    (fun l hl => by
      rw [hcut.2.1 l hl]
      simp only [hq', hqf]
      rw [F.levelShift_pushedMarking_upper M hi hJ _ (hj' ▸ hl),
        M.levelShift_add_at, if_neg (hlev ▸ Nat.ne_of_lt hl), add_zero])
    (by
      have := F.levelShift_pushedMarking_cut M hi hJ fun l => -τ l + if l = c then -1 else 0
      rw [M.levelShift_add_at, if_pos (by rw [hc]), ← hqf] at this
      have hg := hcut.2.2
      rw [hj'] at hg ⊢
      simp only [hq, hq']
      omega)
    hw hcb h₁ hw₁ hF₀ (hΦq.comp hΦ).isWindowIso (hΦq₁.comp hΦ₁).isWindowIso
  refine ⟨G, hG, ?_⟩
  -- the moves
  obtain ⟨-, -, -, h₀, hL, f', e₀, eL, ⟨hseq, -⟩, hfeq⟩ := id hf
  have hDt : ∀ p, towerAfter u.length ((F.pushedMarking M hi hJ).birthTower τ τ
      (Function.update m i n) (Function.update m₁ i n) c x p) = v.length :=
    fun p => (F.pushedMarking M hi hJ).towerAfter_birthTower τ τ _ _ c x p
  obtain ⟨G', hG', rfl⟩ := IsMoveSequence.exists_seqComp hDt hseq
  set D := (F.pushedMarking M hi hJ).birthTower τ τ (Function.update m i n)
    (Function.update m₁ i n) c x with hDdef
  have hway : (F.pushedMarking M hi hJ).path c =
      pushedWay M i (some c) side false j₀ d path z w c :=
    F.path_pushedMarking M hi hJ c
  have hlen : 0 < ((F.pushedMarking M hi hJ).path c).length :=
    Nat.lt_of_succ_lt ((F.pushedMarking M hi hJ).one_lt_length_path c)
  have e0D : (F.pushedMarking M hi hJ).colourTower τ (Function.update m i n) = D 0 := by
    simp [hDdef, TangleMarking.birthTower]
  have eLD : (F.pushedMarking M hi hJ).colourTower τ (Function.update m₁ i n) =
      D ((F.pushedMarking M hi hJ).path c).length := by
    rw [hDdef, TangleMarking.birthTower, if_neg hlen.ne', if_pos le_rfl]
  have hstates : ∀ p, 0 < p → p < ((F.pushedMarking M hi hJ).path c).length → D p =
      levelTower u T'.layers (cableBase (Function.update m i n))
        (grownMultiplicity T'.layers (Function.update m i n)
        ((pushedWay M i (some c) side false j₀ d path z w c).take p)) x qf := fun p hp hp' => by
    simp only [hDdef, TangleMarking.birthTower, if_neg hp.ne', if_neg (Nat.not_le.2 hp'),
      TangleMarking.turnbackTower_eq, ← hway, hqf]
  obtain ⟨c₀, key⟩ := F.exists_eq_smul_birthWay (k := k) M hi hc hcol ha ha' hB hin hqg
    (H := H) (hβ := hβ) (hγ := hγ) hsA
    (fun s σ hσ l z₀ hl hz => F.chainMultiplicity_straight _ hσ rfl hl hz)
    (base₂ := cableBase (Function.update m₁ i (n + (W + 2))))
    (fun y => by
      rcases y with _ | l
      · simp [cableBase]
      rcases eq_or_ne l i with rfl | hli
      · simp [cableBase, hmC, Nat.odd_add, Nat.even_add]
      rcases eq_or_ne l c with rfl | hlc
      · simp [cableBase, hmC, hm₁, hli, hW, Nat.odd_add]
      · simp [cableBase, hmC, hm₁, hli, hlc])
    hsC' hγC (P := D) (hP := hDt) (G := G') (L := ((F.pushedMarking M hi hJ).path c).length)
    (congrArg List.length hway).symm hstates
    (fun q hq₀ => by rw [← hway]; exact hG' q hq₀)
    (θA := θA ≫ eqToHom (towerArrow_congr e0D _ (hDt 0)))
    (by
      convert hθA.comp_eqToHom e0D (hDt 0) using 1
      rw [H.turn.middle_passRows_one,
        (TangleMarking.IsBandSite.siteTower_beside (q := q) (q' := q') hcb _ 0 []).2.1, eβ])
    (hθC'.comp_eqToHom eLD (hDt _))
    (hb'.eqToHom_comp eE.symm _) hχ ht hχ'
    ((hxc.comp_eqToHom et₁ _).comp_iso hΦq₁.isWindowIso)
  -- the assembly
  have := hΦ.isIso
  have := hΦq.isIso
  have hσq : EqUpToUnit k (eqToHom (towerArrow_congr (et q q' 1) _ _) ≫ σ ≫
      eqToHom (towerArrow_congr eE _ _)) Φq := by
    obtain ⟨-, E, -, -, hE, -⟩ := h.exists_smoothings_levelRing (k := k) hw (j := W) (a := n)
      (b := 0) le_rfl
    simp only [Nat.add_zero] at hE
    replace hσ := Eq.subst (motive := fun l => IsWindowIso (2 * l) 3 3 σ) hlev hσ
    exact (TangleMarking.IsBandSite.hasFreeWindow_share hΦq hE).eqUpToUnit
      (hσ.conj_eqToHom (et q q' 1) eE _ _) hΦq.isWindowIso
  obtain ⟨cσ, hcσ⟩ := hσq.symm
  obtain ⟨cF, hcF⟩ := hFe.symm
  obtain ⟨cG, hcG⟩ := hGe
  have hcomp : ∀ K, seqComp (X := fun p => towerObj k u.length (D p) (hDt p)) G' K =
      seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G' K := fun K => by
    induction K with
    | zero => rfl
    | succ K ih => exact congrArg (· ≫ G' K) ih
  have hfA : f = eqToHom (towerArrow_congr e0D _ (hDt 0)) ≫
      seqComp (X := fun p => towerArrow k u.length (D p) (hDt p)) G'
        ((F.pushedMarking M hi hJ).path c).length ≫
      eqToHom (towerArrow_congr eLD.symm (hDt _) _) := by
    rw [hfeq]
    exact congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (hcomp _) rfl)
  have key' : θA ≫ f = c₀ • ((eqToHom (towerArrow_congr eE.symm _ _) ≫ b ≫ χ ≫ t ≫ χ' ≫
      xc ≫ eqToHom (towerArrow_congr et₁ _ _) ≫ Φq₁) ≫ θC) := by
    simp only [Category.assoc] at key
    rw [hfA, reassoc_of% key]
    simp
  have s₁ : θA ≫ f ≫ θ₁ = c₀ • (eqToHom (towerArrow_congr eE.symm _ _) ≫ b ≫ χ ≫ t ≫ χ' ≫
      xc ≫ eqToHom (towerArrow_congr et₁ _ _) ≫ Φq₁ ≫ Φ₁) := by
    rw [← Category.assoc θA, key']
    simp [Linear.smul_comp, eΦ₁]
  have s₂ : Φq ≫ θA ≫ f ≫ θ₁ = ((cσ : k) * c₀) • ((eqToHom e₁ ≫ (σ ≫ b ≫ χ ≫ t ≫ χ' ≫ xc) ≫
      eqToHom (towerArrow_congr et₁ _ _)) ≫ Φq₁ ≫ Φ₁) := by
    rw [s₁, hcσ]
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
  have hfe : Φq ≫ θA ≫ f ≫ θ₁ = Φq ≫ θA ≫ (((cσ : k) * c₀ * cF * cG) • (θ ≫ G)) := by
    rw [s₂, hcF]
    simp only [Category.assoc] at hcG
    simp only [Linear.smul_comp, Linear.comp_smul, hcG, smul_smul, mul_assoc, ← eΦ, Category.assoc]
  rw [cancel_epi] at hfe
  have : IsIso (θA ≫ θ) := eΦ ▸ hΦ.isIso
  have : IsIso θA := IsIso.of_isIso_comp_right θA θ
  rw [cancel_epi] at hfe
  refine eqUpToUnit_of_eq_smul hfe (Or.inl ?_)
  obtain ⟨ret, hret⟩ := (F.pushedMarking M hi hJ).exists_retraction_of_isBirthMovie ha
    ⟨by rw [hm₂]; simp [addTwo], fun l hl => by rw [hm₂]; simp [addTwo, hl]⟩ hf
  exact ⟨inv θ₁ ≫ ret, by simp [hret]⟩

end Birth

end FoamCat.BandFrame

end
