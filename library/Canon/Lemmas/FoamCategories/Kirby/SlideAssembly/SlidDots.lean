/-
The dot of the slid component through refinements and the saddle out of the band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteDotPairs
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherLevels

/-!
# The dot of the slid component

The slid component is marked at the band beside the component slid over, where its parallels are
the ends of the arcs of the band of all caps.  At the pushed mark its dot is the dot at one end of
its strand in the stack of the level, below or above as it runs.  The two differ at the band and
agree behind the saddle out, where they are the dot at the same strand of the straight level.

## Main results

* `FoamCat.BandFrame.markedStrand_slid`: the marked strands of the slid component.
* `FoamCat.BandFrame.slidDot_cut`: **its dot, through refinements, sharings and the saddle out**,
  is exactly the dot of the straight level.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

include F hi hJ

/-- **The marked strands of the slid component** at the band are those of the cable of the
diagram with the colours of the bundles. -/
theorem markedStrand_slid {c : Fin r} (hc : J = some c)
    (hlevel : levelWord u T'.layers ((F.pushedMarking M hi hJ).point c).1 =
      (levelWord u T.layers j₀).flatMap (pushOffStrands i J side flip))
    {m m' : Fin r → ℕ} (hcol : ∀ y ∈ levelWord u T.layers j₀,
      cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    (hm : m c = m' c) (a : ℕ) :
    (F.pushedMarking M hi hJ).markedStrand m' c a = M.markedStrand m c a := by
  have hne : c ≠ i := fun e => F.slid_ne (by rw [hc, e])
  have hzc : z.1 = some c := F.z_eq.trans hc
  have hlane := pushOff_other (c := J) (side := side) (flip := flip)
    (fun e => hne (Option.some_injective _ e)) hzc
  have hP : ((F.pushedMarking M hi hJ).point c).2 =
      lanePlace (pushOffStrands i J side flip) (levelWord u T.layers j₀) posZ 0 := by
    rw [F.point_pushedMarking M hi hJ c, hJ c hc]
    simp [lanePoint, originalLane, hne]
  rw [(F.pushedMarking M hi hJ).markedStrand_of_lanePlace m' hlevel hP F.z_at hlane.1 hlane.2]
  have hlen : (pushOffStrands i J side flip z).length = 1 := by
    simp [pushOffStrands, hzc, hne]
  have hl := laneIndex_lt z.2 hlane.1
  rw [hlen] at hl ⊢
  rw [show laneIndex 1 z.2 0 = 0 by omega, List.take_zero, cabledWidth_nil, Nat.add_zero]
  simp only [TangleMarking.markedStrand, hJ c hc, F.z_at, Option.elim_some, hm]
  congr 1
  · exact congrArg List.sum
      (List.map_congr_left fun y hy => (hcol y (List.mem_of_mem_take hy)).symm)
  · cases z.2 <;> simp

/-- **The dot of the slid component, through refinements, sharings and the saddle out of the
band**: exactly the dot at its strand of the straight level, below the cut. -/
theorem slidDot_cut {c : Fin r} (hc : J = some c) {m m' : Fin r → ℕ} {a₀ W n N x : ℕ}
    (h : M.IsBandSite m i a₀ (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
    (hcol : ∀ y ∈ levelWord u T.layers j₀, cableBase (Function.update m i (n + W)) y.1 =
      cabledWidth (cableBase m') (pushOffStrands i J side flip y))
    (hm : m c = m' c) (eN : n + W = N)
    (hx : M.markedStrand (Function.update m i (n + W)) c x <
      M.siteStrands (Function.update m i (n + W)) i)
    {mid : List (TangleLayer r)} (hmid : mid.length = 2) {base base' : Option (Fin r) → ℕ}
    {μ' : ℕ × ℕ → ℕ} {a' : ℕ} {qf qf' : ℕ → ℤ} {fn : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ}
    {q q' s s' p p' p₁ p₁' : ℕ → ℤ} {g g₁ g₂ : ℤ} {Ml Mu : List (List ℕ)}
    (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a' qf fn ν q q'
      Ml Mu)
    (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀ base base' μ' a' qf' fn ν s s'
      Ml Mu)
    (hqf : ∀ l, l ≠ ((F.pushedMarking M hi hJ).point c).1 → qf' l = qf l) {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (hs.lowerBundles j₀)).sum (sideBottoms (hs.upperBundles j₀)).sum
      [γ] hs.middle)
    {k : Type} [Field k] {τ τ' : Fin r → ℤ}
    {θA : h.bandArrow hw k q q' (n + W) W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ m'}
    {θA' : h.bandArrow hw k s s' (n + W) W g ⟶ (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    [IsIso θA]
    (hA : IsRefinement u.length (stateStage T.layers base hs.lowerBundles q 0) [] (hs.items γ) θA)
    (hA' : IsRefinement u.length (stateStage T.layers base hs'.lowerBundles s 0) []
      (hs'.items γ) θA')
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶ h.bandArrow hw k p p' (n + W) W g₁}
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ' m' ⟶ h.bandArrow hw k p₁ p₁' (n + W) W g₁}
    {Φ : h.bandArrow hw k q q' (n + W) W g ⟶ h.bandArrow hw k p p' (n + W) W g₁}
    {Φ' : h.bandArrow hw k s s' (n + W) W g ⟶ h.bandArrow hw k p₁ p₁' (n + W) W g₁}
    (hΦ : (h.colour (n + W)).IsSiteShare Φ) (hΦ' : (h.colour (n + W)).IsSiteShare Φ')
    (eθ : θA ≫ θ = Φ) (eθ' : θA' ≫ θ' = Φ')
    (hlo : ∀ l < j₀, p l = p₁ l) (hhi : ∀ l, j₀ < l → p' l = p₁' l) (hg : g₁ - g₂ = -(W : ℤ))
    {f : (F.pushedMarking M hi hJ).colourArrow k τ m' ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' m'}
    (hf : IsPointDot (2 * ((F.pushedMarking M hi hJ).point c).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand m' c x)) f)
    {D₀ : h.bandArrow hw k p p' N 0 g₂ ⟶ h.bandArrow hw k p₁ p₁' N 0 g₂}
    (hD₀ : IsPointDot (2 * j₀)
      (Sum.inl (M.markedStrand (Function.update m i (n + W)) c x)) D₀) :
    f ≫ θ' ≫ h.bandSaddle hw k p₁ p₁' eN W 0 g₁ g₂ =
      θ ≫ h.bandSaddle hw k p p' eN W 0 g₁ g₂ ≫ D₀ := by
  subst eN
  set P := M.markedStrand (Function.update m i (n + W)) c x with hP
  have hji : (M.point i).1 = j₀ := by rw [hi]
  have hpt := congrArg Prod.fst (F.point_pushedMarking M hi hJ c)
  simp only [lanePoint, hJ c hc] at hpt
  have hlev := levelWord_pushedLevels (u := u) (v := v) hs.doubling hs.ends hs.layers hs.lt
    (l := j₀)
  have hlevel : levelWord u T'.layers ((F.pushedMarking M hi hJ).point c).1 =
      (levelWord u T.layers j₀).flatMap (pushOffStrands i J side flip) := by
    rw [hpt]
    split_ifs
    · exact hlev.1 le_rfl
    · rw [← hmid]
      exact hlev.2 le_rfl hs.lt.le
  have hne : c ≠ i := fun e => F.slid_ne (by rw [hc, e])
  rw [F.markedStrand_slid M hi hJ hc hlevel hcol (by simp [hne, hm]), ← hP] at hf
  have hstraight : ∀ z, stageDot (k := k) 0 z
        ((M.levelBand i (min posZ posW) (n + W) W 0).map (PlanarPiece.move
          (M.siteOffset (Function.update m i (n + W)) i (min posZ posW))))
        (h.isSiteWord_levelBand hw (n + W) 0).after (boundaryEquiv _ _ (Sum.inr ⟨P, hx⟩)) =
      stageDot 0 z _ (h.isSiteWord_levelBand hw (n + W) 0).after
        (boundaryEquiv _ _ (Sum.inl ⟨P, hx⟩)) := by
    have key : ∀ {b : List PlanarPiece}
        (hb : wordAfter (M.siteStrands (Function.update m i (n + W)) i) b =
          M.siteStrands (Function.update m i (n + W)) i), b = [] →
        ∀ z, stageDot (k := k) 0 z b hb (boundaryEquiv _ _ (Sum.inr ⟨P, hx⟩)) =
          stageDot 0 z b hb (boundaryEquiv _ _ (Sum.inl ⟨P, hx⟩)) := by
      rintro _ hb rfl z
      exact (stageDot_straight 0 z hb _).symm
    exact key _ (by rw [M.levelBand_zero]; rfl)
  obtain ⟨y, Dn, hDn, hsq, hy⟩ : ∃ (y : Fin (M.siteStrands (Function.update m i (n + W)) i +
        M.siteStrands (Function.update m i (n + W)) i))
      (Dn : h.bandArrow hw k q q' (n + W) W g ⟶ h.bandArrow hw k s s' (n + W) W g),
      (h.colour (n + W)).IsSiteDot y Dn ∧ Dn ≫ θA' = θA ≫ f ∧
        (y = boundaryEquiv _ _ (Sum.inl ⟨P, hx⟩) ∨
          y = boundaryEquiv _ _ (Sum.inr ⟨P, hx⟩)) := by
    split_ifs at hpt with hk
    · rw [Nat.add_zero] at hpt
      rw [hpt] at hqf hf
      obtain ⟨D, hD, e⟩ := hs.exists_pointDot_lower hs' hγ hs.pos le_rfl hqf hA hA' hf
      rw [← hji] at hD
      exact ⟨_, D, (h.colour (n + W)).isSiteDot_below hx hD, e, Or.inl rfl⟩
    · rw [hpt] at hqf hf
      obtain ⟨D, hD, e⟩ := hs.exists_pointDot_upper hs' hγ le_rfl hs.lt.le
        (fun l hl => hqf l (by rwa [hmid] at hl)) hA hA' (by rw [hmid]; exact hf)
      rw [← hji] at hD
      exact ⟨_, D, (h.colour (n + W)).isSiteDot_above hx (Or.inl rfl) hD, e, Or.inr rfl⟩
  obtain ⟨Db, hDb, hsad⟩ := h.exists_otherDot hw (j := W) (Nat.le_add_left W n) le_rfl
    (g := g₁) (g' := g₁) hg (Or.inl ⟨by omega, rfl, rfl⟩) hD₀
  rw [← hji] at hDb
  have hDb' := (h.colour (n + W)).isSiteDot_below hx hDb
  obtain ⟨e, -⟩ := id hDb'
  obtain ⟨D, hD⟩ := (h.colour (n + W)).exists_isSiteDot (k := k) (g := g₁) (g' := g₁)
    (hβ := h.isSiteWord_levelBand hw (n + W) W) (fun l hl => hlo l (hji ▸ hl))
    (fun l hl => hhi l (hji ▸ hl)) e y
  have ht := h.isTopPair_levelBand hw (k := k) (N := n + W)
    (show W ≤ n + W ∧ W ≤ W by omega) (show 0 ≤ n + W ∧ 0 ≤ W by omega) (g := g₁) (g' := g₂)
    (by omega)
  have hends : D ≫ h.bandSaddle hw k p₁ p₁' rfl W 0 g₁ g₂ =
      Db ≫ h.bandSaddle hw k p₁ p₁' rfl W 0 g₁ g₂ :=
    hD.comp_eq hDb' ht (fun z => by rcases hy with rfl | rfl; exacts [rfl, hstraight z])
      (h.isLift_bandSaddle hw ht)
  rw [← cancel_epi θA, ← reassoc_of% hsq, reassoc_of% eθ', reassoc_of% (hDn.comm hD hΦ hΦ'),
    hends, hsad, reassoc_of% eθ]

end FoamCat.BandFrame

end
