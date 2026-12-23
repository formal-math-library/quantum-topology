/-
Annuli of components off the band carried at the cuts of the site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandGenMarkedDeath

/-!
# Annuli at the cuts of the site

An annulus of a component that is neither the slid one nor the one slid over is carried through
the cuts of the site by that of the diagram, wherever it is marked.

## Main results

* `FoamCat.BandFrame.exists_otherCarried`: **annuli of components off the band are carried**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))

/-- The shifts of the site are those of the straight station. -/
theorem siteShifts_eq {c : Fin r} (hj : (M.point i).1 = j₀)
    {m : Fin r → ℕ} {a : ℕ} (h : M.IsBandSite m i a (min posZ posW)) (τ : Fin r → ℤ) :
    h.siteShifts (F.topLower M hi hJ τ) (F.topUpper M hi hJ τ) =
      F.stationShift M hi hJ τ c false 0 := by
  subst hj
  rw [(F.stationShift_eq_zero M hi hJ false).1]
  funext l
  rcases lt_trichotomy l (M.point i).1 with g | g | g
  · simp [TangleMarking.IsBandSite.siteShifts, sideShift, stationFine, topLower, g, g.le]
  · simp [TangleMarking.IsBandSite.siteShifts, sideShift, stationFine, topLower, g]
  · simp [TangleMarking.IsBandSite.siteShifts, sideShift, stationFine, topUpper, g, g.not_gt,
      g.not_ge]

include F hi hJ in
/-- **Annuli of components off the band are carried**, wherever they are marked. -/
theorem exists_otherCarried {k : Type} [Field k] [CharZero k] {g : DottedTLGen} (hg : g ≠ .dot)
    {c : Fin r} (hci : c ≠ i) (hcJ : some c ≠ J) : ∀ {b : ℕ}
      {m m' : Fin r → ℕ} {a a' W : ℕ} {h : M.IsBandSite m i a (min posZ posW)}
      {hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W}
      {h' : M.IsBandSite m' i a' (min posZ posW)}
      {hw' : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W}
      {τ τ₀ : Fin r → ℤ} {p p' : ℕ → ℤ} {s s₀ : ℤ}, M.IsCutShift i τ p p' s →
      M.IsCutShift i τ₀ p p' s₀ → s - s₀ = -(W : ℤ) → ∀ {l N : ℕ} (hN : l + W = N)
      {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l) ⟶
        (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i l)}
      {f₀ : M.colourArrow k τ₀ (Function.update m i N) ⟶
        M.colourArrow k τ₀ (Function.update m' i N)},
      (F.pushedMarking M hi hJ).IsGenMap g c b τ τ (Function.update m i l)
        (Function.update m' i l) f →
      M.IsGenMap g c b τ₀ τ₀ (Function.update m i N) (Function.update m' i N) f₀ →
      ∀ {n₁ n₂ : ℕ}
        (H : IsOffSite u T.layers (cableBase (Function.update m i (l + W))) (M.point i).1
          (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m i (l + W))) fun _ => [])
        (H' : IsOffSite u T.layers (cableBase (Function.update m' i (l + W))) (M.point i).1
          (min posZ posW) n₁ n₂ (segmentBase T.layers (Function.update m' i (l + W))) fun _ => [])
        (hn : n₁ + n₂ = l + W + W) (mid : List (TangleLayer r)) (_ : mid.length = 2)
        {Ml Mu Ml' Mu' : List (List ℕ)} {q q' q₁ q₁' : ℕ → ℤ}
        (_ : q = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x))
        (_ : q₁ = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x))
        (_ : q' = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x + 2))
        (_ : q₁' = fun x => (F.pushedMarking M hi hJ).levelShift (fun y => -τ y)
          (blockBottom (pushOffStrands i J side flip) T.layers x + 2))
        (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update m i (l + W))) (cableBase (Function.update m i l))
          (grownMultiplicity T'.layers (Function.update m i l) []) 0
          ((F.pushedMarking M hi hJ).levelShift fun y => -τ y)
          (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i l) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update m i l) [])) q q' Ml Mu)
        (hs' : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update m' i (l + W))) (cableBase (Function.update m' i l))
          (grownMultiplicity T'.layers (Function.update m' i l) []) 0
          ((F.pushedMarking M hi hJ).levelShift fun y => -τ y)
          (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m' i l) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update m' i l) [])) q₁ q₁' Ml' Mu')
        {θA : h.bandArrow hw k q q' (l + W) W 0 ⟶
          (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i l)}
        {θA' : h'.bandArrow hw' k q₁ q₁' (l + W) W 0 ⟶
          (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i l)},
        IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (l + W)))
            hs.lowerBundles q 0) []
          (hs.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
            (M.siteOffset (Function.update m i (l + W)) i (min posZ posW)))) : TowerStage)) θA →
        IsRefinement u.length (stateStage T.layers (cableBase (Function.update m' i (l + W)))
            hs'.lowerBundles q₁ 0) []
          (hs'.items ((0, 0, (M.levelBand i (min posZ posW) (l + W) W W).map (PlanarPiece.move
            (M.siteOffset (Function.update m' i (l + W)) i (min posZ posW)))) : TowerStage)) θA' →
        ∃ (C : M.colourArrow k τ₀ (Function.update m i (l + W)) ⟶ H.offArrow k false
            ((h.colour (l + W)).siteShifts q q') W (q' (M.point i).1)
            (IsOffSite.planar_nil (n₁ + n₂)))
          (C' : M.colourArrow k τ₀ (Function.update m' i (l + W)) ⟶ H'.offArrow k false
            ((h'.colour (l + W)).siteShifts q₁ q₁') W (q₁' (M.point i).1)
            (IsOffSite.planar_nil (n₁ + n₂))),
          IsWindowIso (2 * (M.point i).1) 1 3 C ∧ IsWindowIso (2 * (M.point i).1) 1 3 C' ∧
          ∀ (e : H.offArrow k false ((h.colour (l + W)).siteShifts q q') 0 (q' (M.point i).1)
              (TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W) =
                h.bandArrow hw k q q' (l + W) W 0)
            (e' : H'.offArrow k false ((h'.colour (l + W)).siteShifts q₁ q₁') 0 (q₁' (M.point i).1)
              (TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W) =
                h'.bandArrow hw' k q₁ q₁' (l + W) W 0),
            IsOffSite.IsCarried (eqToHom e ≫ θA) (eqToHom e' ≫ θA') C C' f
              (eqToHom (by rw [hN]) ≫ f₀ ≫ eqToHom (by rw [hN])) := by
  intro b m m' a a' W h hw h' hw' τ τ₀ p p' s s₀ hp hp₀ hs l N hN f f₀ hf hf₀ n₁ n₂ H H' hn mid
    hmid Ml Mu Ml' Mu' q q' q₁ q₁' eq eq' eq₁ eq₁' hs₁ hs₁' θA θA' hA hA'
  subst eq eq' eq₁ eq₁' hN
  obtain rfl : j₀ = (M.point i).1 := by rw [hi]
  have sh₁ := F.siteShifts_eq M hi hJ (c := c) rfl (h.colour (l + W)) τ
  have hτ : ∀ x, x ≠ (M.point i).1 →
      M.levelShift (fun e => -τ₀ e) x = M.levelShift (fun e => -τ e) x := fun x hx => by
    rcases Nat.lt_or_gt_of_ne hx with g | g
    · rw [← hp.1 x g, ← hp₀.1 x g]
    · rw [← hp.2.1 x g, ← hp₀.2.1 x g]
  have hgS : M.levelShift (fun e => -τ e) (M.point i).1 + (W : ℤ) =
      M.levelShift (fun e => -τ₀ e) (M.point i).1 := by
    rw [← hp.2.2, ← hp₀.2.2]
    omega
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [sh₁]
  have hβ : IsPlanarWord (n₁ + n₂) (n₁ + n₂) (M.levelBand i (min posZ posW) (l + W) W W) :=
    TangleMarking.planar_levelBand (M := M) (i := i) (P₀ := min posZ posW) hn W
  rcases g with ⟨⟩ | _ | _
  · exact absurd rfl hg
  · obtain ⟨hb, -, e, -⟩ := id hf
    have hm₂ : ∀ N, Function.update m' i N =
        Function.update (Function.update m i N) c (Function.update m i N c + 2) := fun N => by
      funext x
      have := congrFun e x
      by_cases hx : x = c
      · subst hx
        simpa [hci] using this
      · by_cases hxi : x = i
        · subst hxi
          simp [hx]
        · simpa [hx, hxi] using this
    rw [Function.update_of_ne hci] at hb
    have eband := (F.offAnnulus_setting M hi hci hcJ hm₂ hb (h := h) (hw := hw) (H := H) hn).2.2.2.1
    have hβ' : IsPlanarWord (n₁ + n₂) (n₁ + n₂)
        (offBand (Function.update m i l) J M i (min posZ posW)) := eband.symm ▸ hβ
    have hA₁ : F.IsTopRefinement M hi hJ θA := ⟨mid, Ml, Mu, hs₁, hmid, hA⟩
    have hA₂ : F.IsTopRefinement M hi hJ θA' := ⟨mid, Ml', Mu', hs₁', hmid, hA'⟩
    obtain ⟨C, C', hC, hC', hF⟩ :=
      if hc₁ : (M.point c).1 = (M.point i).1 then
        F.exists_isCarried_markedBirth M hi hJ hci hcJ hc₁ hm₂ hb (h := h) (hw := hw) (h₂ := h')
          (hw₂ := hw') (H := H) (H₂ := H') hn hβ' hτ hA₁ hA₂ hgS hf hf₀
      else
        F.exists_isCarried_birth M hi hJ hci hcJ hc₁ hm₂ hb (h := h) (hw := hw) (h₂ := h')
          (hw₂ := hw') (H := H) (H₂ := H') hn hβ' hτ hA₁ hA₂ hgS hf hf₀
    refine ⟨C, C', hC, hC', ?_⟩
    revert hF
    revert hβ'
    rw [eband]
    exact fun _ hF => hF
  · obtain ⟨hb, -, e, -⟩ := id hf
    have hm₂ : ∀ N, Function.update m i N =
        Function.update (Function.update m' i N) c (Function.update m' i N c + 2) := fun N => by
      funext x
      have := congrFun e x
      by_cases hx : x = c
      · subst hx
        simpa [hci] using this
      · by_cases hxi : x = i
        · subst hxi
          simp [hx]
        · simpa [hx, hxi] using this
    rw [Function.update_of_ne hci] at hb
    have eband :=
      (F.offAnnulus_setting M hi hci hcJ hm₂ hb (h := h') (hw := hw') (H := H') hn).2.2.2.1
    have hβ' : IsPlanarWord (n₁ + n₂) (n₁ + n₂)
        (offBand (Function.update m' i l) J M i (min posZ posW)) := eband.symm ▸ hβ
    have hA₁ : F.IsTopRefinement M hi hJ θA' := ⟨mid, Ml', Mu', hs₁', hmid, hA'⟩
    have hA₂ : F.IsTopRefinement M hi hJ θA := ⟨mid, Ml, Mu, hs₁, hmid, hA⟩
    obtain ⟨C', C, hC', hC, hF⟩ :=
      if hc₁ : (M.point c).1 = (M.point i).1 then
        F.exists_isCarried_markedDeath M hi hJ hci hcJ hc₁ hm₂ hb (h := h') (hw := hw') (h₂ := h)
          (hw₂ := hw) (H := H') (H₂ := H) hn hβ' hτ hA₁ hA₂ hgS hf hf₀
      else
        F.exists_isCarried_death M hi hJ hci hcJ hc₁ hm₂ hb (h := h') (hw := hw') (h₂ := h)
          (hw₂ := hw) (H := H') (H₂ := H) hn hβ' hτ hA₁ hA₂ hgS hf hf₀
    refine ⟨C, C', hC, hC', ?_⟩
    revert hF
    revert hβ'
    rw [eband]
    exact fun _ hF e e' => hF e' e

end BandFrame

end FoamCat

end
