/-
Rings on the free parallels of the levels of a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteGen

/-!
# Rings at the levels of a band

A ring at a level is born and closed at a free parallel, so outside the band.  The circle born
leaves the diagram of the band, and at the other end the turnback round the band is a saddle away
from the band past two parallels more.  So the rings exist and are unique up to units, and the
chosen generators of a level are rings.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_levelCup`,
  `FoamCat.TangleMarking.IsBandSite.exists_levelCap`: rings exist at every free place.
* `FoamCat.TangleMarking.IsBandSite.isLevelCup_levelGen_cup`,
  `FoamCat.TangleMarking.IsBandSite.isLevelCap_levelGen_cap`: the generators are rings.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_levelCup`: rings born are unique up to units.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram)

variable (k : Type) [CommRing k]

/-- A small circle above or below leaves the diagram of a band. -/
theorem exists_hasSmoothing_band_circle {n c j p : ℕ} (h : c + 2 * j ≤ n) (hp : p ≤ n) :
    ∃ E : Diagram n n, HasSmoothing k n (bandWord c j) E 0 ∧
      HasSmoothing k n (bandWord c j ++ [.cup p, .cap p]) E 1 ∧
      HasSmoothing k n (.cup p :: .cap p :: bandWord c j) E 1 := by
  obtain ⟨E, hE, -⟩ := exists_hasSmoothing_bandWord k h
  refine ⟨E, hE, ?_, ?_⟩
  · simpa [Diagram.comp_id, Diagram.loops_id_right] using
      hE.insert_circle (HasSmoothing.nil (k := k) n) hp
  · simpa [Diagram.id_comp, Diagram.loops_id_left] using
      (HasSmoothing.nil (k := k) n).insert_circle hE hp

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {i : Fin r} {P₀ : ℕ} {m : Fin r → ℕ} {a₀ w : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)

include h hw

/-- The two bundles with any number of parallels of `i`: where the mark is, and their strands. -/
theorem bundles_colour (N : ℕ) :
    M.markOffset (Function.update m i N) i P₀ = (if (M.point i).2 = P₀ then 0 else w) ∧
      M.siteOffset (Function.update m i N) i (P₀ + 2) -
        M.siteOffset (Function.update m i N) i P₀ = N + w := by
  obtain ⟨y, hy, hyi, -⟩ := M.exists_markStrand i
  obtain ⟨z, hz, hzw⟩ : ∃ z, (levelWord u T.layers (M.point i).1)[M.besidePlace i P₀]? = some z ∧
      cableBase m z.1 = w := by
    simpa [siteLevel] using hw
  have hb : M.besidePlace i P₀ = P₀ ∨ M.besidePlace i P₀ = P₀ + 1 := by
    rw [besidePlace]
    split_ifs <;> omega
  have hbm : M.besidePlace i P₀ ≠ (M.point i).2 := by
    rw [besidePlace]
    rcases h.mark with e | e <;> split_ifs <;> omega
  have hfy : cableBase (Function.update m i N) y.1 = N := by simp [hyi, cableBase]
  have hfz : cableBase (Function.update m i N) z.1 = w := by
    have hne : z.1 ≠ some i := h.off _ _ hb hbm hz
    rw [← hzw]
    match hc : z.1 with
    | none => rfl
    | some c => simp [cableBase, show c ≠ i from fun e => hne (by rw [hc, e])]
  rcases h.mark with e | e
  · rw [show M.besidePlace i P₀ = P₀ + 1 by simp [besidePlace, e]] at hz
    rw [e] at hy
    refine ⟨by simp [markOffset, e], ?_⟩
    simp [siteOffset, show P₀ + 2 = P₀ + 1 + 1 from rfl, List.take_add_one, hy, hz, hfy, hfz]
  · rw [show M.besidePlace i P₀ = P₀ by simp [besidePlace, e]] at hz
    rw [e] at hy
    refine ⟨by simp [markOffset, siteOffset, e, List.take_add_one, hz, hfz], ?_⟩
    simp [siteOffset, show P₀ + 2 = P₀ + 1 + 1 from rfl, List.take_add_one, hy, hz, hfy, hfz]
    omega

/-- The places of a turnback at a free parallel `a` of a level with `b` more beyond it. -/
theorem ringPlace_spec {j a b : ℕ} :
    M.ringPlace i P₀ j a b ≤ a + b + j ∧
      (M.markOffset (Function.update m i (a + b + j)) i P₀ +
        if M.runsUp (M.point i) then M.ringPlace i P₀ j a b
        else a + b + j - M.ringPlace i P₀ j a b) =
      (if (M.point i).2 = P₀ then b else w + j + a) := by
  rw [(h.bundles_colour hw _).1]
  unfold ringPlace isMirrored
  rcases h.mark with e | e <;> cases M.runsUp (M.point i) <;> simp [e] <;> omega

/-- The word of a ring at a level fits on the two bundles. -/
theorem planar_levelRing {j a b : ℕ} (hj : j ≤ w) (ha : M.ringPlace i P₀ j a b ≤ a + b + j) :
    IsPlanarWord (h.colourAt (a + b + j) _ ha).siteWidth
      (h.colourAt (a + b + j) _ ha).siteWidth'
      (M.ringWord (Function.update m i (a + b + j)) i (M.ringPlace i P₀ j a b) P₀
        (M.levelBand i P₀ (a + b + j) w j)) := by
  refine (h.colourAt (a + b + j) _ ha).planar_ringWord ?_
  rw [(h.bundles_colour hw _).2, levelBand, if_pos ⟨by omega, hj⟩]
  refine isPlanarWord_bandWord ?_
  simp only [bandStart]
  split_ifs <;> omega

/-- **The smoothings of a ring at a level**: the circle born leaves the diagram of the band, the
turnback round it is a saddle from the band past two parallels more. -/
theorem exists_smoothings_levelRing {j a b : ℕ} (hj : j ≤ w) :
    let N := a + b + j
    let m₀ := Function.update m i N
    let m₂ := Function.update m₀ i (m₀ i + 2)
    let β' := M.ringWord m₀ i (M.ringPlace i P₀ j a b) P₀ (M.levelBand i P₀ N w j)
    let W := M.levelBand i P₀ (N + 2) w j
    M.IsSiteWord m₂ i P₀ W ∧
    ∃ (E : Diagram (M.siteStrands m₀ i) (M.siteStrands m₀ i))
      (D' Dw : Diagram (M.siteStrands m₂ i) (M.siteStrands m₂ i)),
      HasSmoothing k _ ((M.levelBand i P₀ N w j).map (move (M.siteOffset m₀ i P₀))) E 0 ∧
      HasSmoothing k _ ((M.startWord m₀ i (M.ringPlace i P₀ j a b) P₀ β').map
        (move (M.siteOffset m₀ i P₀))) E 1 ∧
      HasSmoothing k _ (W.map (move (M.siteOffset m₂ i P₀))) Dw 0 ∧
      HasSmoothing k _ ((M.endWord m₀ i (M.ringPlace i P₀ j a b) P₀ β').map
        (move (M.siteOffset m₂ i P₀))) D' 0 ∧
      IsApart (-1) D' 0 Dw 0 := by
  intro N m₀ m₂ β' W
  obtain ⟨-, hp⟩ := h.ringPlace_spec hw (j := j) (a := a) (b := b)
  have e₂ : m₂ = Function.update m i (N + 2) := by
    simp [m₂, m₀, Function.update_idem, Function.update_self]
  refine ⟨e₂ ▸ h.isSiteWord_levelBand hw (N + 2) j, ?_⟩
  set p := if (M.point i).2 = P₀ then b else w + j + a with hpdef
  set c := M.bandStart i P₀ N w j with hc
  set c₂ := M.bandStart i P₀ (N + 2) w j with hc₂
  have hpN : p ≤ N + w ∧ c + 2 * j ≤ N + w ∧ c₂ + 2 * j ≤ N + 2 + w ∧
      (p ≤ c ∧ c₂ = c + 2 ∨ c + 2 * j ≤ p ∧ c₂ = c) := by
    simp only [hpdef, hc, hc₂, bandStart, N]
    split_ifs <;> omega
  have eW : W = bandWord c₂ j := by simp [W, levelBand, hc₂, show j ≤ N + 2 by omega, hj]
  have eB : M.levelBand i P₀ N w j = bandWord c j := by
    simp [levelBand, hc, show j ≤ N by omega, hj]
  have eN : m₀ i = N := Function.update_self i N m
  have eS : ∀ off : ℕ, (M.startWord m₀ i (M.ringPlace i P₀ j a b) P₀ β').map (move off) =
      if M.runsUp (M.point i) then bandWord (off + c) j ++ [.cup (off + p), .cap (off + p)]
      else .cup (off + p) :: .cap (off + p) :: bandWord (off + c) j := by
    intro off
    simp only [β', startWord, ringWord, eB, eN]
    rw [← hp]
    cases M.runsUp (M.point i) <;>
      simp [map_move_bandWord, PlanarPiece.move, m₀, N]
  have eE : ∀ off : ℕ, (M.endWord m₀ i (M.ringPlace i P₀ j a b) P₀ β').map (move off) =
      (PlanarPiece.cap p :: bandWord c j ++ [PlanarPiece.cup p]).map (move off) := by
    intro off
    simp only [β', endWord, ringWord, eB, eN]
    rw [← hp]
    cases M.runsUp (M.point i) <;> simp [PlanarPiece.move, m₀, N]
  -- the start
  have h₀ := h.offset_add_le hw N
  obtain ⟨E, hE, hup, hdown⟩ := exists_hasSmoothing_band_circle k (n := M.siteStrands m₀ i)
    (c := M.siteOffset m₀ i P₀ + c) (j := j) (p := M.siteOffset m₀ i P₀ + p)
    (by simp only [m₀] at h₀ ⊢; omega) (by simp only [m₀] at h₀ ⊢; omega)
  have hS : HasSmoothing k (M.siteStrands m₀ i) ((M.startWord m₀ i (M.ringPlace i P₀ j a b) P₀
      β').map (move (M.siteOffset m₀ i P₀))) E 1 := by
    rw [eS]
    cases M.runsUp (M.point i)
    exacts [hdown, hup]
  refine ⟨E, ?_⟩
  -- the end
  have hpair : IsApartPair k (N + w + 2) (N + w + 2) (bandWord c₂ j)
      (PlanarPiece.cap p :: bandWord c j ++ [PlanarPiece.cup p]) (-1) := by
    rcases hpN.2.2.2 with ⟨hpc, e⟩ | ⟨hpc, e⟩ <;> rw [e]
    exacts [isApartPair_turn_left k hpc hpN.2.1, isApartPair_turn_right k hpc hpN.1]
  obtain ⟨d, hd⟩ : ∃ d, M.siteOffset m₂ i P₀ + (N + w + 2 + d) = M.siteStrands m₂ i := by
    have := h.offset_add_le hw (N + 2)
    refine ⟨M.siteStrands m₂ i - (M.siteOffset m₂ i P₀ + (N + w + 2)), ?_⟩
    rw [e₂]
    omega
  have key : ∀ {S : ℕ}, M.siteOffset m₂ i P₀ + (N + w + 2 + d) = S →
      ∃ D' Dw : Diagram S S,
        HasSmoothing k S ((bandWord c₂ j).map (move (M.siteOffset m₂ i P₀))) Dw 0 ∧
        HasSmoothing k S ((PlanarPiece.cap p :: bandWord c j ++ [PlanarPiece.cup p]).map
          (move (M.siteOffset m₂ i P₀))) D' 0 ∧ IsApart (-1) D' 0 Dw 0 := by
    rintro _ rfl
    have ex : ∀ {x : List PlanarPiece}, IsPlanarWord (N + w + 2) (N + w + 2) x →
        IsCapsCups (N + w + 2) x → ∃ D : Diagram (M.siteOffset m₂ i P₀ + (N + w + 2 + d))
            (M.siteOffset m₂ i P₀ + (N + w + 2 + d)),
          HasSmoothing k _ (x.map (move (M.siteOffset m₂ i P₀))) D 0 := by
      intro x px cx
      obtain ⟨b', D, hD⟩ := (cx.amongStraight (M.siteOffset m₂ i P₀) d).exists_hasSmoothing k
      obtain rfl : b' = M.siteOffset m₂ i P₀ + (N + w + 2 + d) := by
        refine hD.wordAfter_eq.symm.trans ?_
        rw [(px.fits.pad d).wordAfter_move, px.fits.wordAfter_pad, px.after]
      exact ⟨D, hD⟩
    obtain ⟨Dw, hDw⟩ := ex hpair.planar hpair.capsCups
    obtain ⟨D', hD'⟩ := ex hpair.planar₁ hpair.capsCups₁
    exact ⟨D', Dw, hDw, hD', (hpair.apart _ _ hDw hD').symm⟩
  obtain ⟨D', Dw, hDw, hD', hap⟩ := key hd
  exact ⟨D', Dw, by rwa [eB, map_move_bandWord], hS, by rwa [eW], by rwa [eE], hap⟩

variable {q q' : ℕ → ℤ} {g₀ : ℤ} {j a b n n' : ℕ} {t : ℤ}

/-- **Cups exist** at every free place of a level. -/
theorem exists_levelCup (hj : j ≤ w) (hn : a + b = n) (hn' : n + 2 = n') :
    ∃ f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n',
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f := by
  subst hn hn'
  obtain ⟨ha, -⟩ := h.ringPlace_spec hw (j := j) (a := a) (b := b)
  obtain ⟨hW, E, D', Dw, hE, hE', hDw, hD', hap⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := a) (b := b) hj
  rw [show a + b + j + 2 = a + b + 2 + j by omega] at hW hDw
  obtain ⟨f, hf⟩ := (h.colourAt (a + b + j) _ ha).exists_ringBirth (q := q) (q' := q')
    (g := g₀ - t) (hβ := h.isSiteWord_levelBand hw (a + b + j) j)
    (hβ' := h.planar_levelRing hw hj ha) (hW := hW) hE hE' hDw hD' hap
  exact ⟨_, ha, rfl, _, hW, towerArrow_congr (by rw [Function.update_idem, Function.update_self,
    show a + b + j + 2 = a + b + 2 + j by omega]) _ _, f, hf, rfl⟩

/-- **Caps exist** at every free place of a level. -/
theorem exists_levelCap (hj : j ≤ w) (hn : a + b = n) (hn' : n + 2 = n') :
    ∃ f : h.bandLevel hw k q q' g₀ j t n' ⟶ h.bandLevel hw k q q' g₀ j t n,
      h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f := by
  subst hn hn'
  obtain ⟨ha, -⟩ := h.ringPlace_spec hw (j := j) (a := a) (b := b)
  obtain ⟨hW, E, D', Dw, hE, hE', hDw, hD', hap⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := a) (b := b) hj
  rw [show a + b + j + 2 = a + b + 2 + j by omega] at hW hDw
  obtain ⟨f, hf⟩ := (h.colourAt (a + b + j) _ ha).exists_ringDeath (q := q) (q' := q')
    (g := g₀ - t) (hβ := h.isSiteWord_levelBand hw (a + b + j) j)
    (hβ' := h.planar_levelRing hw hj ha) (hW := hW) hE hE' hDw hD' hap
  exact ⟨_, ha, rfl, _, hW, towerArrow_congr (by rw [Function.update_idem, Function.update_self,
    show a + b + j + 2 = a + b + 2 + j by omega]) _ _, f, hf, rfl⟩

/-- **Cups at one place differ by units.** -/
theorem eqUpToUnit_levelCup (hj : j ≤ w) (hn : a + b = n)
    {f f' : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n'}
    (hf : h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f)
    (hf' : h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f') : EqUpToUnit k f f' := by
  obtain ⟨ha, hn', hβ', hW, e, f₀, hr, rfl⟩ := hf
  obtain ⟨_, _, _, _, _, f₁, hr', rfl⟩ := hf'
  subst hn hn'
  obtain ⟨-, E, D', Dw, hE, hE', hDw, hD', -⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := a) (b := b) hj
  rw [show a + b + j + 2 = a + b + 2 + j by omega] at hDw
  exact ((h.colourAt _ _ ha).eqUpToUnit_ringBirth ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDw⟩
    ⟨_, _, hD'⟩ hr hr').comp_right _

/-- **The cup of a level is a ring.** -/
theorem isLevelCup_levelGen_cup (hj : j ≤ w) (hn : a + DottedTLGen.cup.dom + b = n)
    (hn' : a + DottedTLGen.cup.cod + b = n') (hd : DottedTLGen.cup.degree = t - t) :
    h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b)
      (h.levelGen hw k q q' g₀ j .cup a b hn hn' hd) := by
  refine h.isLevelCup_levelGen hw hn hn' hd (h.exists_levelCup hw hj ?_ ?_) <;>
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hn' <;> omega

/-- **The cap of a level is a ring.** -/
theorem isLevelCap_levelGen_cap (hj : j ≤ w) (hn : a + DottedTLGen.cap.dom + b = n')
    (hn' : a + DottedTLGen.cap.cod + b = n) (hd : DottedTLGen.cap.degree = t - t) :
    h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b)
      (h.levelGen hw k q q' g₀ j .cap a b hn hn' hd) := by
  refine h.isLevelCap_levelGen hw hn hn' hd (h.exists_levelCap hw hj ?_ ?_) <;>
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hn' <;> omega

end TangleMarking.IsBandSite

end FoamCat

end
