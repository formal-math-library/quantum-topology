/-
Generators through the turns between a marking read backwards and the one of the reversed band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedMarking
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkRotation
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkShift
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkAway

/-!
# The two turns at the column of a reversed band

The marking of a band sum in the reversed diagrams is that of the band sum read backwards, its
mark moved along the two segments of the column across the band.  So the annuli of the other
components of the two correspond up to units through the shifts of the moved mark.

## Main results

* `FoamCat.TangleMarking.IsGenMap.reverseComponent`: the annuli of the other components.
* `FoamCat.TangleMarking.IsMarkTurn.eqUpToUnit_away_twice`: annuli through two turns.
* `FoamCat.BandFrame.exists_twoTurns`: **the two turns**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

namespace TangleMarking

variable {T : FramedTangle r u v} {k : Type} [Field k]

/-- **The annuli of the other components in the reversed diagram.** -/
theorem IsGenMap.reverseComponent {M : TangleMarking T} {i c : Fin r} (hc : c ≠ i)
    {g : DottedTLGen} (hg : g ≠ .dot) {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    {f : M.cableObj k t m ⟶ M.cableObj k t' m'} (hf : M.IsGenMap g c a t t' m m' f) :
    (M.reverseComponent i).IsGenMap g c a t t' m m'
      (eqToHom (towerObj_congr (colourTower_reverseComponent i M t m)
          ((M.reverseComponent i).towerAfter_colourTower t m) (M.towerAfter_colourTower t m)) ≫
        f ≫ eqToHom (towerObj_congr (colourTower_reverseComponent i M t' m').symm
          (M.towerAfter_colourTower t' m')
          ((M.reverseComponent i).towerAfter_colourTower t' m'))) := by
  have ep : (M.reverseComponent i).path c = M.path c := by
    rw [path_reverseComponent, if_neg hc]
  have eX := colourTower_reverseComponent i M t m
  have eY := colourTower_reverseComponent i M t' m'
  rcases g with ⟨⟩ | _ | _
  · exact absurd rfl hg
  · obtain ⟨ha, ht, hm, h₀, hL, f', e₀, eL, hs, rfl⟩ := hf
    refine ⟨ha, ht, hm, ?_⟩
    rw [ep, show (M.reverseComponent i).birthTower t t' m m' c a = M.birthTower t t' m m' c a from
      funext fun p => birthTower_reverseComponent i M t m t' m' hc a p]
    exact ⟨h₀, hL, f', (towerObj_congr eX _ _).trans e₀, eL.trans (towerObj_congr eY.symm _ _),
      hs, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩
  · obtain ⟨ha, ht, hm, h₀, hL, f', e₀, eL, hs, rfl⟩ := hf
    refine ⟨ha, ht, hm, ?_⟩
    rw [ep, show (M.reverseComponent i).deathTower t t' m m' c a = M.deathTower t t' m m' c a from
      funext fun p => deathTower_reverseComponent i M t' m' t m hc a p]
    exact ⟨h₀, hL, f', (towerObj_congr eX _ _).trans e₀, eL.trans (towerObj_congr eY.symm _ _),
      hs, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- **Annuli of another component through two turns of a mark.** -/
theorem IsMarkTurn.eqUpToUnit_away_twice {M N M' : TangleMarking T} {i c : Fin r}
    (h₁ : IsMarkTurn M N i) (h₂ : IsMarkTurn N M' i) (hc : c ≠ i) {g : DottedTLGen}
    (hg : g ≠ .dot) {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn : a + g.dom + b = m c) (hm : a + g.cod + b = m' c) (hd : g.degree = t c - t' c)
    (ho : ∀ l, l ≠ c → t l = t' l ∧ m l = m' l)
    {E₁ : M.colourArrow k t m ⟶ N.colourArrow k t m}
    {E₁' : M.colourArrow k t' m' ⟶ N.colourArrow k t' m'}
    {E₂ : N.colourArrow k t m ⟶ M'.colourArrow k t m}
    {E₂' : N.colourArrow k t' m' ⟶ M'.colourArrow k t' m'}
    (hE₁ : IsWindowIso (2 * M.stepLevel i 0) 3 3 E₁)
    (hE₁' : IsWindowIso (2 * M.stepLevel i 0) 3 3 E₁')
    (hE₂ : IsWindowIso (2 * N.stepLevel i 0) 3 3 E₂)
    (hE₂' : IsWindowIso (2 * N.stepLevel i 0) 3 3 E₂')
    {f : M.colourArrow k t m ⟶ M.colourArrow k t' m'}
    {f' : M'.colourArrow k t m ⟶ M'.colourArrow k t' m'}
    (hf : M.IsGenMap g c a t t' m m' f) (hf' : M'.IsGenMap g c a t t' m m' f') :
    EqUpToUnit k (f ≫ E₁' ≫ E₂') (E₁ ≫ E₂ ≫ f') := by
  obtain ⟨(f'' : N.colourArrow k t m ⟶ N.colourArrow k t' m'), hf''⟩ :=
    N.exists_isGenMap (k := k) g hn hm hd ho
  have := hE₁.isIso
  have := hE₁'.isIso
  have := hE₂.isIso
  have := hE₂'.isIso
  let iso : ∀ {N₁ N₂ : TangleMarking T} {t₀ : Fin r → ℤ} {m₀ : Fin r → ℕ},
      (N₁.colourArrow k t₀ m₀ ≅ N₂.colourArrow k t₀ m₀) →
      (N₁.cableObj k t₀ m₀ ≅ N₂.cableObj k t₀ m₀) :=
    fun e => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  have e₁ : EqUpToUnit k (f ≫ E₁') (E₁ ≫ f'') :=
    h₁.exists_smul_away (k := k) hc hg hn hm hd ho (iso (asIso E₁)) (iso (asIso E₁')) hE₁ hE₁' hf hf''
  have e₂ : EqUpToUnit k (f'' ≫ E₂') (E₂ ≫ f') :=
    h₂.exists_smul_away (k := k) hc hg hn hm hd ho (iso (asIso E₂)) (iso (asIso E₂')) hE₂ hE₂' hf'' hf'
  have e₁' := e₁.comp_right E₂'
  simp only [Category.assoc] at e₁'
  exact e₁'.trans (e₂.comp_left E₁)

end TangleMarking

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))

include F hi hJ

/-- **The two turns along the column of the band.** -/
theorem exists_twoTurns (hi' : (M.reverseComponent i).point i = (j₀, posW))
    (hJ' : ∀ c, J = some c → (M.reverseComponent i).point c = (j₀, posZ)) :
    ∃ N : TangleMarking (T'.reverseComponent i),
      ((F.pushedMarking M hi hJ).reverseComponent i).IsMarkTurn N i ∧
      N.IsMarkTurn (F.reverseComponent.pushedMarking (M.reverseComponent i) hi' hJ') i ∧
      let B := blockBottom (pushOffStrands i J side flip) T.layers j₀
      (((F.pushedMarking M hi hJ).reverseComponent i).stepLevel i 0 = B ∨
        ((F.pushedMarking M hi hJ).reverseComponent i).stepLevel i 0 = B + 1) ∧
      (N.stepLevel i 0 = B ∨ N.stepLevel i 0 = B + 1) := by
  set R := (F.pushedMarking M hi hJ).reverseComponent i
  obtain ⟨N, hN, eN⟩ := R.exists_isMarkTurn i
  obtain ⟨Y, s, t, e, e', hlev⟩ := F.exists_column M hi
  have eR : R.path i = t :: s :: Y.reverse := by
    simp [R, TangleMarking.path_reverseComponent, F.path_pushedMarking M hi hJ, e]
  have eN' : N.path i = s :: (Y.reverse ++ [t]) := by
    rw [eN, eR]
    simp [List.rotate_cons_succ]
  refine ⟨N, hN, ⟨?_, fun c hc => ?_⟩, ?_, ?_⟩
  · rw [F.reverseComponent.path_pushedMarking _ hi' hJ', e', eN']
    simp
  · rw [F.reverseComponent.path_pushedMarking _ hi' hJ', F.pushedWay_reverse M hi, if_neg hc,
      hN.path_other c hc]
    simp [R, TangleMarking.path_reverseComponent, hc, F.path_pushedMarking M hi hJ]
  · rw [R.stepLevel_eq (by simp [eR])]
    simp only [eR, List.getElem_cons_zero]
    rcases hlev with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inr h, Or.inl h]
  · rw [N.stepLevel_eq (by simp [eN'])]
    simp only [eN', List.getElem_cons_zero]
    rcases hlev with ⟨h, -⟩ | ⟨h, -⟩
    exacts [Or.inl h, Or.inr h]

end BandFrame

end FoamCat

end
