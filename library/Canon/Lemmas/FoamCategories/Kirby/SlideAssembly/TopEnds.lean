/-
The level of the whole band as a line of the satellite functor of the band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSetup
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RefinedDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteShares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut

/-!
# The top end of the levels of a band

The level with all caps of the band matches the cables of the band sum at the pushed marking: the
mark of the component slid over lies at the band, its parallels are the free ones of the level, and
the places of the satellite count from the band as those without a band do.  So where dots at
points go to the dots of the free parallels and annuli to rings, the level is the line of a
satellite functor of the band sum.

## Main results

* `FoamCat.BandFrame.markedStrand_pushedMarking`: the marked strands at the band.
* `FoamCat.TangleMarking.IsBandSite.bandDot_share`: dots of the free parallels at either end of
  the level pass sharings to the dots at their bottom ends.
* `FoamCat.BandFrame.pushedDot_cut`: **the dot of the component slid over at the top**, through
  refinements and sharings.
* `FoamCat.BandFrame.IsTopCut.comm_dot`: the same at top cuts.
* `FoamCat.TangleMarking.IsSatelliteAt.exists_levelTopLine`: the top level is a line.
-/

open CategoryTheory BarNatan CategoryTheory.Limits Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

include F hi hJ

/-- **The marked strands of the component slid over at the band**: its parallel `x` from the band
is the free parallel `x` of the level with all caps, at the place of the satellite. -/
theorem markedStrand_pushedMarking
    (hlevel : levelWord u T'.layers ((F.pushedMarking M hi hJ).point i).1 =
      (levelWord u T.layers j₀).flatMap (pushOffStrands i J side flip))
    {m m' : Fin r → ℕ} (hcol : ∀ y ∈ levelWord u T.layers j₀,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {W N x b : ℕ} (hW : cableBase m' J = W) (hN : m' i = N) (hx : x + 1 + b = N) :
    (F.pushedMarking M hi hJ).markedStrand m' i
        (M.ringPlace i (min posZ posW) 0 x b) =
      M.siteOffset m i (min posZ posW) + M.parallelStrand i (min posZ posW) (N + W) W W x := by
  have hw := F.w_eq
  obtain ⟨hlen, hlane⟩ := pushOff_original (c := J) (side := side) (flip := flip) hw
  have hP : ((F.pushedMarking M hi hJ).point i).2 =
      lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posW
        (bif side then 1 else 0) := by
    rw [F.point_pushedMarking M hi hJ i, hi]
    simp [lanePoint, originalLane]
  rw [(F.pushedMarking M hi hJ).markedStrand_of_lanePlace m' hlevel hP F.w_at hlen hlane]
  have hsum : (((levelWord u T.layers j₀).take posW).map fun y =>
      cabledWidth (cableBase m') (pushOffStrands i J side flip y)).sum =
      M.siteOffset m i posW := by
    simp only [TangleMarking.siteOffset, hi]
    exact congrArg List.sum
      (List.map_congr_left fun y hy => (hcol y (List.mem_of_mem_take hy)).symm)
  rw [hsum]
  have hmir := F.isMirrored_eq M hi
  obtain ⟨hposle, hoff⟩ : min posZ posW ≤ posW ∧ M.siteOffset m i posW =
      M.siteOffset m i (min posZ posW) + if posW = min posZ posW then 0 else W := by
    rcases F.positions with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [show min posZ posW = posZ by omega, if_neg (by omega)]
      refine ⟨by omega, ?_⟩
      subst e
      have hz : cableBase m z.1 = W := by
        rw [hcol z (List.mem_of_getElem? F.z_at)]
        simp [pushOffStrands, F.z_eq, F.slid_ne, hW]
      simp [TangleMarking.siteOffset, hi, List.take_add_one, F.z_at, hz]
    · rw [show min posZ posW = posW by omega, if_pos rfl]
      exact ⟨le_rfl, rfl⟩
  rw [hoff]
  simp only [TangleMarking.ringPlace, hmir, TangleMarking.parallelStrand, hi]
  rcases w with ⟨a, up⟩
  obtain rfl : a = some i := hw
  have hup : M.runsUp (M.point i) = up := by simp [TangleMarking.runsUp, hi, F.w_at]
  have key : (up == decide (posW = min posZ posW)) = !side := by
    rw [← hup, ← hmir, TangleMarking.isMirrored, hi]
  cases side <;> cases up <;>
    simp [pushOffStrands, laneIndex, hN] at key ⊢
  all_goals (split_ifs <;> omega)

end BandFrame

/-- A strand outside the caps of a band runs straight up. -/
theorem strandAfter_bandWord {c m p : ℕ} (hp : p < c ∨ c + 2 * m ≤ p) :
    strandAfter (bandWord c m) p = some p := by
  have hw := isPlanarWord_bandWord (c := c) (m := m) le_rfl
  rcases hp with hp | hp
  · exact strandAfter_move_of_lt
      (show wordCrossings (nestedCaps m ++ nestedCups m) = 0 by
        have e := hw.crossings
        simpa [bandWord, wordCrossings, List.map_map, Function.comp_def] using e) hp
  · rw [strandAfter_of_le hw.fits hw.crossings hp, hw.after]
    exact congrArg _ (by omega)

namespace TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ w : ℕ} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)

include h

/-- **A dot of a free parallel at either end of the level of all caps becomes, through sharings,
the dot at its bottom end.** -/
theorem bandDot_share {N x : ℕ} (hx : x < N) {q q' p p' s s' : ℕ → ℤ} {g g' g₁ g₁' : ℤ}
    {pos : ℕ} (hpos : pos = 2 * (M.point i).1 ∨ pos = 2 * (M.point i).1 + 2)
    {D : h.bandArrow hw k q q' (N + w) w g ⟶ h.bandArrow hw k p p' (N + w) w g'}
    (hD : IsPointDot pos (Sum.inl (M.siteOffset (Function.update m i (N + w)) i P₀ +
      M.parallelStrand i P₀ (N + w) w w x)) D)
    {Φ : h.bandArrow hw k q q' (N + w) w g ⟶ h.bandArrow hw k s s' (N + w) w g₁}
    {Ψ : h.bandArrow hw k p p' (N + w) w g' ⟶ h.bandArrow hw k s s' (N + w) w g₁'}
    (hΦ : (h.colour (N + w)).IsSiteShare Φ) (hΨ : (h.colour (N + w)).IsSiteShare Ψ)
    (hg : g₁ + 2 = g₁') :
    D ≫ Ψ = Φ ≫ h.bandDotAt hw k s s' (N + w) w g₁ g₁'
      (M.parallelStrand i P₀ (N + w) w w x) := by
  subst hg
  have hle := h.offset_add_le hw (N + w)
  have hp : M.parallelStrand i P₀ (N + w) w w x < N + w + w ∧
      (M.parallelStrand i P₀ (N + w) w w x < M.bandStart i P₀ (N + w) w w ∨
        M.bandStart i P₀ (N + w) w w + 2 * w ≤ M.parallelStrand i P₀ (N + w) w w x) := by
    simp only [parallelStrand, bandStart]
    split_ifs <;> omega
  set y := M.siteOffset (Function.update m i (N + w)) i P₀ +
    M.parallelStrand i P₀ (N + w) w w x with hy
  have hlt : y < M.siteStrands (Function.update m i (N + w)) i := by omega
  have hs : strandAfter ((M.levelBand i P₀ (N + w) w w).map
      (PlanarPiece.move (M.siteOffset (Function.update m i (N + w)) i P₀))) y = some y := by
    rw [hy, strandAfter_move, levelBand, if_pos (by omega), strandAfter_bandWord hp.2]
    rfl
  have hB : (h.colour (N + w)).IsSiteDot (boundaryEquiv _ _ (Sum.inl ⟨y, hlt⟩))
      (h.bandDotAt hw k s s' (N + w) w g₁ (g₁ + 2) (M.parallelStrand i P₀ (N + w) w w x)) :=
    (h.colour (N + w)).isSiteDot_middle (isPointAt_below hlt)
      ⟨_, _, _, _, _, _, _, isPointAt_below hlt, h.isLift_bandDotAt hw (top := false) hlt⟩
  have hD' : (h.colour (N + w)).IsSiteDot (boundaryEquiv _ _ (Sum.inl ⟨y, hlt⟩)) D := by
    rcases hpos with rfl | rfl
    · exact (h.colour (N + w)).isSiteDot_below hlt hD
    · exact ((h.colour (N + w)).isSiteDot_iff_of_strand hlt hlt hs).2
        ((h.colour (N + w)).isSiteDot_above hlt (Or.inl rfl) hD)
  exact hD'.comm hB hΦ hΨ

end TangleMarking.IsBandSite

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

include F hi hJ

/-- **The dot of the component slid over at the top**: at the pushed mark the dot of the cable of
the band sum is, through refinements of the cut state and sharings, exactly the dot at the bottom
end of the free parallel. -/
theorem pushedDot_cut {m m' : Fin r → ℕ} {a W N x b : ℕ}
    (h : M.IsBandSite m i a (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
    (hW : cableBase m' J = W) (hN : m' i = N) (hx : x + 1 + b = N)
    (hcol : ∀ y ∈ levelWord u T.layers j₀, cableBase (Function.update m i (N + W)) y.1 =
      cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    {mid : List (TangleLayer r)} (hmid : mid.length = 2) {base base' : Option (Fin r) → ℕ}
    {μ' : ℕ × ℕ → ℕ} {a' : ℕ} {qf qf' : ℕ → ℤ} {fn : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ}
    {q q' s s' p p' : ℕ → ℤ} {g g₁ g₁' : ℤ} {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a' qf fn ν q q'
      Ml Mu)
    (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a' qf' fn ν s s'
      Ml Mu)
    (hqf : ∀ l, l ≠ ((F.pushedMarking M hi hJ).point i).1 → qf' l = qf l) {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
      [γ] hs.middle)
    {k : Type} [Field k] {τ τ' : Fin r → ℤ}
    {θA : h.bandArrow hw k q q' (N + W) W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ m'}
    {θA' : h.bandArrow hw k s s' (N + W) W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    [IsIso θA]
    (hA : IsRefinement u.length (stateStage T.layers base hs.lowerBundles q 0) [] (hs.items γ) θA)
    (hA' : IsRefinement u.length (stateStage T.layers base hs'.lowerBundles s 0) []
      (hs'.items γ) θA')
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶ h.bandArrow hw k p p' (N + W) W g₁}
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ' m' ⟶ h.bandArrow hw k p p' (N + W) W g₁'}
    {Φ : h.bandArrow hw k q q' (N + W) W g ⟶ h.bandArrow hw k p p' (N + W) W g₁}
    {Φ' : h.bandArrow hw k s s' (N + W) W g ⟶ h.bandArrow hw k p p' (N + W) W g₁'}
    (hΦ : (h.colour (N + W)).IsSiteShare Φ) (hΦ' : (h.colour (N + W)).IsSiteShare Φ')
    (eθ : θA ≫ θ = Φ) (eθ' : θA' ≫ θ' = Φ') (hg : g₁ + 2 = g₁')
    {f : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    (hf : IsPointDot (2 * ((F.pushedMarking M hi hJ).point i).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand m' i
        (M.ringPlace i (min posZ posW) 0 x b))) f) :
    f ≫ θ' = θ ≫ h.bandDotAt hw k p p' (N + W) W g₁ g₁'
      (M.parallelStrand i (min posZ posW) (N + W) W W x) := by
  have hpt := congrArg Prod.fst (F.point_pushedMarking M hi hJ i)
  simp only [lanePoint, hi] at hpt
  have hlev := levelWord_pushedLevels (u := u) (v := v) hs.doubling hs.ends hs.layers hs.lt
    (l := j₀)
  obtain ⟨D₀, pos, hpos, hd, hsq⟩ : ∃ D₀ : h.bandArrow hw k q q' (N + W) W g ⟶
        h.bandArrow hw k s s' (N + W) W g, ∃ pos,
      (pos = 2 * (M.point i).1 ∨ pos = 2 * (M.point i).1 + 2) ∧
        IsPointDot pos (Sum.inl (M.siteOffset (Function.update m i (N + W)) i (min posZ posW) +
          M.parallelStrand i (min posZ posW) (N + W) W W x)) D₀ ∧ D₀ ≫ θA' = θA ≫ f := by
    have hlevel : levelWord u T'.layers ((F.pushedMarking M hi hJ).point i).1 =
        (levelWord u T.layers j₀).flatMap (pushOffStrands i J side flip) := by
      rw [hpt]
      split_ifs
      · exact hlev.1 le_rfl
      · rw [← hmid]
        exact hlev.2 le_rfl hs.lt.le
    rw [F.markedStrand_pushedMarking M hi hJ hlevel hcol hW hN hx] at hf
    split_ifs at hpt with hk
    · rw [Nat.add_zero] at hpt
      rw [hpt] at hqf hf
      obtain ⟨D₀, hD₀, e⟩ := hs.exists_pointDot_lower hs' hγ hs.pos le_rfl hqf hA hA' hf
      exact ⟨D₀, _, Or.inl (by rw [hi]), hD₀, e⟩
    · rw [hpt] at hqf hf
      obtain ⟨D₀, hD₀, e⟩ := hs.exists_pointDot_upper hs' hγ le_rfl hs.lt.le
        (fun l hl => hqf l (by rwa [hmid] at hl)) hA hA' (by rw [hmid]; exact hf)
      exact ⟨D₀, _, Or.inr (by rw [hi]), hD₀, e⟩
  rw [← cancel_epi θA, ← reassoc_of% hsq, eθ', h.bandDot_share hw (by omega) hpos hd hΦ hΦ' hg,
    reassoc_of% eθ]

/-- **Top cuts take the dot of the component slid over to the dot of its free parallel**,
exactly. -/
theorem IsTopCut.comm_dot {m : Fin r → ℕ} {a W n x b : ℕ}
    {h : M.IsBandSite m i a (min posZ posW)}
    {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W} {k : Type} [Field k]
    {τ τ' : Fin r → ℤ} (hτ : ∀ c, c ≠ i → τ' c = τ c) {p p' : ℕ → ℤ} {g g' : ℤ}
    (hg : g + 2 = g') (hx : x + 1 + b = n)
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      h.bandArrow hw k p p' (n + W) W g} [IsIso θ]
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m i n) ⟶
      h.bandArrow hw k p p' (n + W) W g'}
    (hθ : F.IsTopCut M hi hJ h hw τ n θ) (hθ' : F.IsTopCut M hi hJ h hw τ' n θ')
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m i n)}
    (hf : IsPointDot (2 * ((F.pushedMarking M hi hJ).point i).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand (Function.update m i n) i
        (M.ringPlace i (min posZ posW) 0 x b))) f) :
    f ≫ θ' = θ ≫ h.bandDotAt hw k p p' (n + W) W g g'
      (M.parallelStrand i (min posZ posW) (n + W) W W x) := by
  obtain rfl := F.width_eq M hi hw
  obtain ⟨mid, Ml, Mu, hs, θA, Φ, hmid, hA, hΦ, eθ⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', θA', Φ', hmid', hA', hΦ', eθ'⟩ := hθ'
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs.layers) rfl).1)
      (hmid'.trans hmid.symm)).2
  obtain ⟨eMl, eMu⟩ := middle_straight hs
  obtain ⟨eMl', eMu'⟩ := middle_straight hs'
  obtain rfl : Ml' = Ml := eMl'.trans eMl.symm
  obtain rfl : Mu' = Mu := eMu'.trans eMu.symm
  have hJ' : cableBase (Function.update m i n) J = cableBase m J := by
    rcases J with _ | c
    · rfl
    · simp [cableBase, show c ≠ i from fun e => F.slid_ne (by rw [e])]
  have hcol := F.cabledWidth_update m n
  obtain ⟨hγ, -, -⟩ := F.isStageBlock_band_offSite hs (by simp) (by simp) M hi
  rw [F.levelShift_pushedMarking_zero M hi hJ _ fun l hl => ?_] at hγ
  swap
  · constructor <;> intro g₀ <;>
      have := blockBottom_mono (D := pushOffStrands i J side flip) T.layers g₀ <;> omega
  rw [hJ', Function.update_self, show ((Ml'.map List.sum).take (min posZ posW)).sum =
      M.siteOffset (Function.update m i (n + cableBase m J)) i (min posZ posW) by
    simp only [eMl', TangleMarking.siteOffset, hi, List.map_map, ← List.map_take]
    exact congrArg List.sum (List.map_congr_left fun y _ => (hcol y).symm)] at hγ
  have : IsIso θA := by
    have := hΦ.isIso
    have : IsIso (θA ≫ θ) := eθ ▸ this
    exact IsIso.of_isIso_comp_right θA θ
  exact F.pushedDot_cut M hi hJ h hw hJ' (Function.update_self i n m) hx (fun y _ => hcol y) hmid
    hs hs' (fun l hl => by
      simp only [TangleMarking.levelShift]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c = i
      · rw [hc, if_neg (Ne.symm hl), if_neg (Ne.symm hl)]
      · rw [hτ c hc])
    hγ hA hA' hΦ hΦ' eθ eθ' hg hf

end BandFrame

namespace TangleMarking

variable {k : Type} [Field k] {u v : List Bool} {n : ℕ} {T T' : FramedTangle (n + 1) u v}
  {M : TangleMarking T}

/-- **The top level is the line of a satellite functor** of the band sum, if its dots go to the
dots at the free parallels and its annuli to rings. -/
theorem IsSatelliteAt.exists_levelTopLine {M' : TangleMarking T'}
    {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    {e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M'.cableObj k t m} (he : M'.IsSatelliteAt Φ e)
    {i : Fin (n + 1)} {μ : Fin n → ℕ} {m : Fin (n + 1) → ℕ} {a P₀ w : ℕ}
    (h : M.IsBandSite m i a P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
    {t : Fin n → ℤ} {q q' : ℕ → ℤ} {g₀ : ℤ}
    (θ : ∀ s N, M'.colourArrow k (i.insertNth s t) (i.insertNth N μ) ≅
      h.bandLevel hw k q q' g₀ w s N)
    (hdot : ∀ {s s' : ℤ} {N x b : ℕ} (_ : x + 1 + b = N) (_ : s - s' = 2)
      (f : M'.colourArrow k (i.insertNth s t) (i.insertNth N μ) ⟶
        M'.colourArrow k (i.insertNth s' t) (i.insertNth N μ)),
      IsPointDot (2 * (M'.point i).1)
          (Sum.inl (M'.markedStrand (i.insertNth N μ) i (M.ringPlace i P₀ 0 x b))) f →
        EqUpToUnit k (f ≫ (θ s' N).hom) ((θ s N).hom ≫
          h.bandDotAt hw k q q' (N + w) w (g₀ - s) (g₀ - s')
            (M.parallelStrand i P₀ (N + w) w w x)))
    (hbirth : ∀ {s : ℤ} {N N' x' : ℕ} (_ : x' ≤ N)
      (f : M'.colourArrow k (i.insertNth s t) (i.insertNth N μ) ⟶
        M'.colourArrow k (i.insertNth s t) (i.insertNth N' μ)),
      IsBirthMovie M' (i.insertNth s t) (i.insertNth s t) (i.insertNth N μ) (i.insertNth N' μ) i
          x' (M'.towerAfter_colourTower _ _) (M'.towerAfter_colourTower _ _) f →
        ∀ R : h.bandLevel hw k q q' g₀ w s N ⟶ h.bandLevel hw k q q' g₀ w s N',
          h.IsLevelCup hw k q q' g₀ w (bif M.isMirrored i P₀ then x' else w + x') R →
            EqUpToUnit k (f ≫ (θ s N').hom) ((θ s N).hom ≫ R))
    (hdeath : ∀ {s : ℤ} {N N' x' : ℕ} (_ : x' ≤ N)
      (f : M'.colourArrow k (i.insertNth s t) (i.insertNth N' μ) ⟶
        M'.colourArrow k (i.insertNth s t) (i.insertNth N μ)),
      IsDeathMovie M' (i.insertNth s t) (i.insertNth s t) (i.insertNth N' μ) (i.insertNth N μ) i
          x' (M'.towerAfter_colourTower _ _) (M'.towerAfter_colourTower _ _) f →
        ∀ R : h.bandLevel hw k q q' g₀ w s N' ⟶ h.bandLevel hw k q q' g₀ w s N,
          h.IsLevelCap hw k q q' g₀ w (bif M.isMirrored i P₀ then x' else w + x') R →
            EqUpToUnit k (f ≫ (θ s N).hom) ((θ s N').hom ≫ R)) :
    ∀ {N N' : ℕ} {s s' : ℤ} (g : DottedTLGen) {x b x' b' : ℕ}
      (_ : x' = bif M.isMirrored i P₀ then b else x)
      (_ : b' = bif M.isMirrored i P₀ then x else b)
      (hn : x + g.dom + b = N) (hm : x + g.cod + b = N') (hd : g.degree = s - s')
      (hn' : x' + g.dom + b' = N) (hm' : x' + g.cod + b' = N'),
      ∃ c : kˣ, (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          (h.levelGen hw k q q' g₀ w g x b hn hm hd) ≫ (M'.stageIso e i t μ (θ s' N')).hom =
        (c : k) • ((M'.stageIso e i t μ (θ s N)).hom ≫
          (indLine i Φ t μ).map (ShiftedDottedTL.gen g x' b' hn' hm' hd)) := by
  intro N₀ N₀' s₀ s₀' g₁ x₁ b₁ x₁' b₁' ha₁ hb₁ hn₁ hm₁ hd₁ hn₁' hm₁'
  refine he.exists_levelLine h hw w θ (fun g x b x' b' s s' N N' ha hb hn hm hd f hf => ?_)
    g₁ ha₁ hb₁ hn₁ hm₁ hd₁ hn₁' hm₁'
  have hplace : (bif M.isMirrored i P₀ then x' else w + x') = M.ringPlace i P₀ w x b := by
    rw [ha, ringPlace]
    cases M.isMirrored i P₀ <;> simp
  rcases g with ⟨⟩ | _ | _
  · obtain rfl : N' = N := by simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
    rw [h.levelGen_dot hw]
    refine hdot hn hd.symm f ?_
    have hx' : M.ringPlace i P₀ 0 x b = x' := by
      rw [ha, ringPlace]
      cases M.isMirrored i P₀ <;> simp
    rw [hx']
    exact IsDotMap.isPointDot hf
  · obtain rfl : s' = s := by simp only [DottedTLGen.degree] at hd; omega
    have hle : x' ≤ N := by simpa using hf.1
    refine hbirth hle f hf _ ?_
    rw [hplace]
    exact h.isLevelCup_levelGen_cup hw le_rfl hn hm hd
  · obtain rfl : s' = s := by simp only [DottedTLGen.degree] at hd; omega
    have hle : x' ≤ N' := by simpa using hf.1
    refine hdeath hle f hf _ ?_
    rw [hplace]
    exact h.isLevelCap_levelGen_cap hw le_rfl hn hm hd

end TangleMarking

end FoamCat

end
