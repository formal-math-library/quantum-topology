/-
Squares of changes in two layers that share a level.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircledBlocks
import Canon.Lemmas.FoamCategories.Kirby.States.StateTower
import Canon.Lemmas.FoamCategories.Kirby.Windows.Squares

/-!
# Changes in neighbouring layers

The level between two layers carries words side by side in two parts, one changed with the lower
layer and one with the upper.  Each part makes a block with its layer, joined to the next by a map
with a retraction when the words through its segments keep to moves or gain a circle.  Carried to
the windows, these make a commuting square.

## Main results

* `FoamCat.nonempty_sideJunction`: a level in two parts.
* `FoamCat.exists_adjacentLayers`: the square.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {k : Type} [CommRing k] {r n m p c : ℕ}

/-- **A junction with words side by side in two parts splits.** -/
theorem nonempty_sideJunction {L Lo Hi : List (ℕ × List PlanarPiece)} (hLo : IsSide Lo)
    (hHi : IsSide Hi) (e : sideBottoms Hi = sideTops Lo) (hS : SideMove L (stackPieces Lo Hi))
    (hL : ∀ z ∈ L, wordCrossings z.2 = 0) (cLo : ∀ z ∈ Lo, wordCrossings z.2 = 0)
    (cHi : ∀ z ∈ Hi, wordCrossings z.2 = 0) (hm : (sideBottoms L).sum = m)
    {h q hX qX hY qY : ℤ} (eh : h = hX + hY) (eq : q = qX + qY)
    (tX : towerAfter m [(hX, qX, sideWord Lo)] = p) (tY : towerAfter p [(hY, qY, sideWord Hi)] = c)
    (tZ : towerAfter m [(h, q, sideWord L)] = c) :
    Nonempty (towerArrow k m [(h, q, sideWord L)] tZ ≅
      towerArrow k m [(hX, qX, sideWord Lo)] tX ≫ towerArrow k p [(hY, qY, sideWord Hi)] tY) := by
  have hb : sideBottoms Lo = sideBottoms L := by
    rw [← (sideBottoms_stack e).1, hS.tops_eq.1]
  refine exists_junctionIso (zX := (hX, qX, sideWord Lo)) (zY := (hY, qY, sideWord Hi)) ?_ ?_
    eh eq tX tY tZ
  · have h₁ := sideWord_congr (isSide_stack hLo hHi e) hS
    have h₂ := sideWord_stack hLo hHi e
    rw [hb, hm] at h₂
    rw [hm] at h₁
    exact h₁.trans h₂.symm
  · change wordCrossings (sideWord L) = wordCrossings (sideWord Lo ++ sideWord Hi)
    rw [wordCrossings_append, wordCrossings_sideWord hL, wordCrossings_sideWord cLo,
      wordCrossings_sideWord cHi]

variable {μ μ' : ℕ × ℕ → ℕ} {l : TangleLayer r} {j : ℕ}
  {A A' C C' : List (ℕ × List PlanarPiece)}

/-- The strands above words side by side and a cabled layer. -/
theorem towerAfter_sideLayer (h : IsLayerSides l (fun s => μ (j, s)) A C) (hx qx : ℤ)
    (hn : (sideBottoms A).sum = n) :
    towerAfter n [(hx, qx, sideWord A), layerStage μ l j] = (sideBottoms C).sum := by
  subst hn
  have e := wordAfter_cableLayer
    (fun t => ((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand) l
  rw [map_length_layerParallels (map_bottomSlots _ j),
    map_length_layerParallels (map_topSlots _ j), ← h.tops_eq, ← h.bottoms_eq] at e
  change wordAfter (wordAfter _ (sideWord A)) (layerStage μ l j).word = _
  rw [(fits_sideWord h.fits_below).2]
  exact e

section Square

variable {k : Type} [Field k] {r n b n₀ p e J : ℕ} {l l' : TangleLayer r} {m c : Bool → ℕ}
  {μ μ' : Bool → ℕ × ℕ → ℕ} {A Lo Hi C : Bool → List (ℕ × List PlanarPiece)}
  {Z : Bool → Bool → List (ℕ × List PlanarPiece)} {hx hJ hw : ℤ} {qx ql qh qw : Bool → ℤ}
  {qJ : Bool → Bool → ℤ} {pos : ℕ}
  {S S₁ S₂ S' : List TowerStage} {hS : towerAfter n S = b} {hS₁ : towerAfter n S₁ = b}
  {hS₂ : towerAfter n S₂ = b} {hS' : towerAfter n S' = b}
  {f₁ : towerArrow k n S hS ⟶ towerArrow k n S₁ hS₁}
  {f₂ : towerArrow k n S₁ hS₁ ⟶ towerArrow k n S' hS'}
  {e₂ : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂}
  {e₁ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S' hS'}

/-- **Two changes in layers that share a level make a commuting square.**  The first index
changes the lower layer, the second the upper; in each half at most one circle is put in. -/
theorem exists_adjacentLayers
    (hlo : ∀ a, IsLayerSides l (fun s => μ a (J, s)) (A a) (Lo a))
    (hhi : ∀ b, IsLayerSides l' (fun s => μ' b (J + 1, s)) (Hi b) (C b))
    (hn₀ : ∀ a, (sideBottoms (A a)).sum = n₀) (hm : ∀ a, (sideBottoms (Lo a)).sum = m a)
    (hp : ∀ b, (sideBottoms (Hi b)).sum = p) (hc : ∀ b, (sideTops (Hi b)).sum = c b)
    {d d' : ℕ} (hd : d ≤ 1) (hd' : d' ≤ 1) {TL TH : List (ℕ × List PlanarPiece)}
    (cL : CircledSegments (layerThrough l (A false) (Lo false)) TL d)
    (hLT : SideMove TL (layerThrough l (A true) (Lo true)))
    (cH : CircledSegments (layerThrough l' (Hi false) (C false)) TH d')
    (hHT : SideMove TH (layerThrough l' (Hi true) (C true)))
    (hmid : ∀ a b, sideBottoms (Hi b) = sideTops (Lo a))
    (hZ : ∀ a b, SideMove (Z a b) (stackPieces (Lo a) (Hi b)))
    (cZ : ∀ a b, ∀ z ∈ Z a b, wordCrossings z.2 = 0)
    (qZ : ∀ a b, qJ a b = ql a + qh b) (qL : qx false + ql false = qx true + ql true + d)
    (qH : qh false + qw false = qh true + qw true + d')
    (hP : ∀ a b, towerAfter n₀
      [(hx, qx a, sideWord (A a)), layerStage (μ a) l J, (hJ, qJ a b, sideWord (Z a b))] = c b)
    (hQ : ∀ a b, towerAfter (m a)
      [(hJ, qJ a b, sideWord (Z a b)), layerStage (μ' b) l' (J + 1),
        (hw, qw b, sideWord (C b))] = e)
    {G₀ : towerArrow k n₀ _ (hP false false) ⟶ towerArrow k n₀ _ (hP true false)}
    {G : towerArrow k n₀ _ (hP false true) ⟶ towerArrow k n₀ _ (hP true true)}
    {H₀ : towerArrow k (m false) _ (hQ false false) ⟶ towerArrow k (m false) _ (hQ false true)}
    {H : towerArrow k (m true) _ (hQ true false) ⟶ towerArrow k (m true) _ (hQ true true)}
    (h₁ : IsLift pos G₀ f₁) (h₂ : IsLift (pos + 2) H f₂)
    (k₂ : IsLift (pos + 2) H₀ e₂) (k₁ : IsLift pos G e₁) :
    ∃ (G' : towerArrow k n₀ _ (hP false false) ⟶ towerArrow k n₀ _ (hP true false))
      (G'' : towerArrow k n₀ _ (hP false true) ⟶ towerArrow k n₀ _ (hP true true))
      (H' : towerArrow k (m false) _ (hQ false false) ⟶ towerArrow k (m false) _ (hQ false true))
      (H'' : towerArrow k (m true) _ (hQ true false) ⟶ towerArrow k (m true) _ (hQ true true))
      (F : towerArrow k n S hS ⟶ towerArrow k n S₁ hS₁)
      (F₂ : towerArrow k n S₁ hS₁ ⟶ towerArrow k n S' hS')
      (E : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂)
      (E₁ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S' hS'),
      ((∃ R, G' ≫ R = 𝟙 _) ∧ (∃ R, G'' ≫ R = 𝟙 _) ∧ (∃ R, H' ≫ R = 𝟙 _) ∧
        ∃ R, H'' ≫ R = 𝟙 _) ∧
      (IsLift pos G' F ∧ IsLift (pos + 2) H'' F₂ ∧ IsLift (pos + 2) H' E ∧ IsLift pos G'' E₁) ∧
        F ≫ F₂ = E ≫ E₁ := by
  have hP₀ : ∀ a, towerAfter n₀ [(hx, qx a, sideWord (A a)), layerStage (μ a) l J] = m a :=
    fun a => (towerAfter_sideLayer (hlo a) hx (qx a) (hn₀ a)).trans (hm a)
  have hX : ∀ a, towerAfter (m a) [(hJ, ql a, sideWord (Lo a))] = p := fun a => by
    change wordAfter (m a) (sideWord (Lo a)) = p
    rw [← hm a, (fits_sideWord (hlo a).fits_above).2, ← hmid a false]
    exact hp false
  have hY : ∀ b, towerAfter p [((0 : ℤ), qh b, sideWord (Hi b))] = c b := fun b => by
    change wordAfter p (sideWord (Hi b)) = c b
    rw [← hp b, (fits_sideWord (hhi b).fits_below).2, hc b]
  have hU : ∀ b, towerAfter (c b) [layerStage (μ' b) l' (J + 1), (hw, qw b, sideWord (C b))] = e :=
    fun b => by
      have h' := hQ false b
      change towerAfter (wordAfter (m false) (sideWord (Z false b))) _ = e at h'
      have hz : wordAfter (m false) (sideWord (Z false b)) = c b := by
        have := hP false b
        rwa [show ([(hx, qx false, sideWord (A false)), layerStage (μ false) l J,
            (hJ, qJ false b, sideWord (Z false b))] : List TowerStage) =
            [(hx, qx false, sideWord (A false)), layerStage (μ false) l J] ++
              [(hJ, qJ false b, sideWord (Z false b))] from rfl,
          towerAfter_append, hP₀ false] at this
      rwa [hz] at h'
  have hz : ∀ a b, towerAfter (m a) [(hJ, qJ a b, sideWord (Z a b))] = c b := fun a b => by
    have := hP a b
    rwa [show ([(hx, qx a, sideWord (A a)), layerStage (μ a) l J,
        (hJ, qJ a b, sideWord (Z a b))] : List TowerStage) =
        [(hx, qx a, sideWord (A a)), layerStage (μ a) l J] ++
          [(hJ, qJ a b, sideWord (Z a b))] from rfl,
      towerAfter_append, hP₀ a] at this
  have ζ : ∀ a b, Nonempty (towerArrow k (m a) [(hJ, qJ a b, sideWord (Z a b))] (hz a b) ≅
      towerArrow k (m a) [(hJ, ql a, sideWord (Lo a))] (hX a) ≫
        towerArrow k p [((0 : ℤ), qh b, sideWord (Hi b))] (hY b)) := fun a b =>
    nonempty_sideJunction (hlo a).fits_above (hhi b).fits_below (hmid a b) (hZ a b) (cZ a b)
      (hlo a).planar_above (hhi b).planar_below
      (by rw [← (hZ a b).tops_eq.1, (sideBottoms_stack (hmid a b)).1, hm a]) (add_zero hJ).symm
      (qZ a b) _ _ _
  obtain ⟨g, r, hr⟩ := exists_retraction_sideBlocks (k := k) (c := p) (hlo false) (hlo true)
    (hn₀ false) (hn₀ true) cL hLT (towerAfter_window (hP₀ false) (hX false))
    (towerAfter_window (hP₀ true) (hX true)) rfl qL hd
  obtain ⟨g', r', hr'⟩ := exists_retraction_sideBlocks (k := k) (c := e) (hhi false) (hhi true)
    (hp false) (hp true) cH hHT (towerAfter_window (hY false) (hU false))
    (towerAfter_window (hY true) (hU true)) rfl qH hd'
  obtain ⟨F, F₂, E, E₁, hF, hF₂, hE, hE₁, he⟩ := IsLift.exists_exchange (k := k)
    (P₀ := [(hx, qx false, sideWord (A false)), layerStage (μ false) l J])
    (P₁ := [(hx, qx true, sideWord (A true)), layerStage (μ true) l J])
    (U₀ := [layerStage (μ' false) l' (J + 1), (hw, qw false, sideWord (C false))])
    (U₁ := [layerStage (μ' true) l' (J + 1), (hw, qw true, sideWord (C true))])
    (hP₀ := hP₀ false) (hP₁ := hP₀ true) (hU₀ := hU false) (hU₁ := hU true)
    (G₀ := G₀) (G₁ := G) (H₀ := H₀) (H₁ := H)
    (ζ false false).some (ζ false true).some (ζ true false).some (ζ true true).some g g'
    h₁ h₂ k₂ k₁
  refine ⟨_, _, _, _, F, F₂, E, E₁, ?_, ⟨hF, hF₂, hE, hE₁⟩, he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨_, lowerConj_retraction _ _ hr⟩
  · exact ⟨_, lowerConj_retraction _ _ hr⟩
  · exact ⟨_, upperConj_retraction _ _ hr'⟩
  · exact ⟨_, upperConj_retraction _ _ hr'⟩

end Square

end FoamCat

end
