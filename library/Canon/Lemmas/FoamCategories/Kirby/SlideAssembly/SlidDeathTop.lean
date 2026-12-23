/-
The cap of a band sum at the slid component from the refinements of its cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidDeathShares

/-!
# The cap of a band sum at the slid component through the top cuts

A top cut is a refinement of the straight cable of the band sum and a sharing of the shifts at the
band.  The ring of a band sum closed is one at other shifts through such sharings.  So a map of the
cables that is the ring of the band sum closed through the refinements is one through the cuts.

## Main results

* `FoamCat.BandFrame.exists_deathRing_topCut`: **the ring closed through the top cuts**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r}
  {J : Option (Fin r)} {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, J = some e → M.point e = (j₀, posZ))
  {m m' : Fin r → ℕ} {c : Fin r} {a a₁ W W' n p₀ : ℕ}
  (h : M.IsBandSite m i a (min posZ posW))
  (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
  (h₁ : M.IsBandSite m' i a₁ (min posZ posW))
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W')

include F hi hJ h hw h₁ hw₁

/-- **A map of the cables is the ring of a band sum closed through the top cuts** if it is one
through their refinements. -/
theorem exists_deathRing_topCut (hc : M.point c = ((M.point i).1,
      M.besidePlace i (min posZ posW)))
    (eW : W' = W + 2) {τ : Fin r → ℤ} {p p' : ℕ → ℤ} {g : ℤ} (hcut : M.IsCutShift i τ p p' g)
    {θ₁ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i n) ≅
      h₁.bandArrow hw₁ k p p' (n + W') W' g}
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ≅
      h.bandArrow hw k p p' (n + W) W g}
    (hθ₁ : F.IsTopCut M hi hJ h₁ hw₁ τ n θ₁.hom) (hθ : F.IsTopCut M hi hJ h hw τ n θ.hom)
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i n) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n)}
    (hexit : let qP := (F.pushedMarking M hi hJ).levelShift fun e => -τ e
      let bot := blockBottom (pushOffStrands i J side flip) T.layers
      let qB := fun l => qP (bot l)
      let qT := fun l => qP (bot l + 2)
      ∀ {mid : List (TangleLayer r)} {Ml₁ Mu₁ Ml Mu : List (List ℕ)}
        (hs₁ : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update m' i (n + W'))) (cableBase (Function.update m' i n))
          (grownMultiplicity T'.layers (Function.update m' i n) []) 0 qP
          (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m' i n) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update m' i n) [])) qB qT Ml₁ Mu₁)
        (hs : IsPushedState (pushOffStrands i J side flip) T T' mid j₀
          (cableBase (Function.update m i (n + W))) (cableBase (Function.update m i n))
          (grownMultiplicity T'.layers (Function.update m i n) []) 0 qP
          (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
          (chainTotal (pushOffStrands i J side flip) T.layers path
            (grownMultiplicity T'.layers (Function.update m i n) [])) qB qT Ml Mu)
        {θA₁ : h₁.bandArrow hw₁ k qB qT (n + W') W' 0 ⟶
          (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i n)}
        {θA : h.bandArrow hw k qB qT (n + W) W 0 ⟶
          (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n)},
        mid.length = 2 →
        IsRefinement u.length (stateStage T.layers (cableBase (Function.update m' i (n + W')))
            hs₁.lowerBundles qB 0) []
          (hs₁.items ((0, 0, (M.levelBand i (min posZ posW) (n + W') W' W').map (PlanarPiece.move
            (M.siteOffset (Function.update m' i (n + W')) i (min posZ posW)))) : TowerStage))
          θA₁ →
        IsRefinement u.length (stateStage T.layers (cableBase (Function.update m i (n + W)))
            hs.lowerBundles qB 0) []
          (hs.items ((0, 0, (M.levelBand i (min posZ posW) (n + W) W W).map (PlanarPiece.move
            (M.siteOffset (Function.update m i (n + W)) i (min posZ posW)))) : TowerStage)) θA →
        ∀ (hw₂ : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some (W + 2))
          (e₂ : h₁.bandArrow hw₂ k qB qT (n + W + 2) (W + 2) 0 =
            h₁.bandArrow hw₁ k qB qT (n + W') W' 0),
        ∃ R, h.IsBandSumRingDeath k hw h₁ hw₂ (c := c) qB qT p₀ (n + W) R ∧
          EqUpToUnit k (eqToHom e₂ ≫ θA₁ ≫ f) (R ≫ θA))
    (hw₂ : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some (W + 2))
    (e : h₁.bandArrow hw₁ k p p' (n + W') W' g =
      h₁.bandArrow hw₂ k p p' (n + W + 2) (W + 2) g) :
    ∃ R, h.IsBandSumRingDeath k hw h₁ hw₂ (c := c) p p' p₀ (n + W) R ∧
      EqUpToUnit k (eqToHom e.symm ≫ θ₁.inv ≫ f) (R ≫ θ.inv) := by
  subst eW
  obtain ⟨mid, Ml₁, Mu₁, hs₁, θA₁, Φ₁, hmid, hA₁, hΦ₁, eΦ₁⟩ := hθ₁
  obtain ⟨mid₂, Ml, Mu, hs, θA, Φ, -, hA, hΦ, eΦ⟩ := hθ
  obtain rfl : mid = mid₂ := List.append_cancel_left
    (List.append_cancel_right (hs₁.layers.symm.trans hs.layers))
  obtain ⟨R, hR, hf⟩ := hexit hs₁ hs hmid hA₁ hA hw₂ rfl
  have hj : (M.point i).1 = j₀ := by rw [hi]
  obtain ⟨R', hR', hRR⟩ := hR.exists_reshift h hw hc h₁ hw₂
    (p := p) (p' := p') (g' := g)
    (fun l hl => by
      rw [hcut.1 l hl, F.levelShift_pushedMarking_lower M hi hJ _ (hj ▸ hl)])
    (fun l hl => by
      rw [hcut.2.1 l hl, F.levelShift_pushedMarking_upper M hi hJ _ (hj ▸ hl)])
    (by rw [hcut.2.2, hj, add_zero, F.levelShift_pushedMarking_cut M hi hJ])
    hΦ₁.isWindowIso hΦ.isWindowIso
  refine ⟨R', hR', ?_⟩
  have := hΦ₁.isIso
  have := hΦ.isIso
  have i₁ : θ₁.inv = inv Φ₁ ≫ θA₁ := by
    rw [IsIso.eq_inv_comp, ← eΦ₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have i₂ : θ.inv = inv Φ ≫ θA := by
    rw [IsIso.eq_inv_comp, ← eΦ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have s₁ := hf.comp_left (inv Φ₁)
  have s₂ := (hRR.comp_left (inv Φ₁)).comp_right (inv Φ ≫ θA)
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc] at s₁ s₂
  simp only [eqToHom_refl, Category.id_comp, i₁, i₂, Category.assoc] at s₁ ⊢
  exact s₁.trans s₂

end FoamCat.BandFrame

end
