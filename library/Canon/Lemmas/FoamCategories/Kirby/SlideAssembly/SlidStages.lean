/-
The dot of the slid component through the levels of a slide.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandGenDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherSquares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideEnds

/-!
# The dot of the slid component on the levels

Through a top cut, the saddle out and a bottom cut the dot of the slid component of the band sum
is the dot of that component of the diagram, with no scalar: the shifts of the ladder take its
step below the cut, where the mark is.  So it commutes with the map forth of the levels.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_isPointDot_below`: the dots below the middle stage.
* `FoamCat.BandFrame.slidDot_square`: **the square of the dot of the slid component**.
* `FoamCat.BandFrame.exists_slidDot`: **the dot of the slid component commutes with the map
  forth**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat

/-- **Dots at the stage below the middle one exist** between shifts that step there. -/
theorem TangleMarking.IsBandSite.exists_isPointDot_below {k : Type} [Field k] {r : ℕ}
    {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r}
    {a P₀ : ℕ} (h : M.IsBandSite m i a P₀) {q q' p p' : ℕ → ℤ} {g : ℤ} {β : List PlanarPiece}
    (hβ : M.IsSiteWord m i P₀ β) {x : ℕ} (hx : x < M.siteStrands m i)
    (hlo : ∀ l < (M.point i).1, q l = p l) (hhi : ∀ l, (M.point i).1 < l → q' l = p' l)
    (e : p (M.point i).1 = q (M.point i).1 + 2) (e' : p' (M.point i).1 = q' (M.point i).1) :
    ∃ D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k p p' g hβ,
      IsPointDot (2 * (M.point i).1) (Sum.inl x) D := by
  obtain ⟨pre, post, hl, hpre, hpost, eS, eS'⟩ := h.exists_shiftWindow hlo hhi
  obtain ⟨D, hD⟩ := exists_isPointDot (k := k) (P := Sum.inl x) (h := 0) (q := q (M.point i).1)
    (hS := h.towerAfter_siteTower q q' g hβ) (hS' := h.towerAfter_siteTower p p' g hβ)
    (wordAfter_straight _) hpre (post := [(0, g, β.map (PlanarPiece.move
      (M.siteOffset m i P₀))), (0, q' (M.point i).1, [])] ++ post)
    (by simp [towerAfter_stage_cons, towerAfter, hβ.after]; exact hpost)
    (by simpa using eS g β) (by simpa [e, e'] using eS' g β) _ (isPointAt_below hx)
  exact ⟨D, hl ▸ hD⟩

namespace BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)}
  {side flip : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ k, J = some k → M.point k = (j₀, posZ))

include F hi hJ

/-- **The square of the dot of the slid component**, exactly: through the top cuts, the saddle out
and the cuts without a band it is the dot of the diagram. -/
theorem slidDot_square {c : Fin r} (hc : J = some c) {m : Fin r → ℕ} {a W n N x : ℕ}
    (h : M.IsBandSite m i a (min posZ posW))
    (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W) (eN : n + W = N)
    {τ τ' τ₀ τ₀' : Fin r → ℤ} (hne : ∀ l, l ≠ c → τ' l = τ l)
    (hne₀ : ∀ l, l ≠ c → τ₀' l = τ₀ l) (hx : x < m c)
    {k : Type} [Field k] {p p' p₁ p₁' : ℕ → ℤ} (ep : p₁ j₀ = p j₀ + 2) (ep' : p₁' j₀ = p' j₀)
    {g g₁ : ℤ} (hg : g - g₁ = -(W : ℤ))
    {θ : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      h.bandArrow hw k p p' (n + W) W g} [IsIso θ]
    {θ' : (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m i n) ⟶
      h.bandArrow hw k p₁ p₁' (n + W) W g}
    (hθ : F.IsTopCut M hi hJ h hw τ n θ) (hθ' : F.IsTopCut M hi hJ h hw τ' n θ')
    (Θ : ∀ (t : Fin r → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t q q' g →
      (M.colourArrow k t (Function.update m i N) ⟶ h.bandArrow hw k q q' N 0 g))
    (hΘ : ∀ {t t' : Fin r → ℤ} {q q' s s' : ℕ → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
      (hs' : M.IsCutShift i t' s s' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
      (pos < 2 * (M.point i).1 ∧ pos' = pos ∨ 2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
          s (M.point i).1 = q (M.point i).1 ∧ s' (M.point i).1 = q' (M.point i).1 ∨
        pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
          s (M.point i).1 = q (M.point i).1 + 2 ∧ s' (M.point i).1 = q' (M.point i).1 →
      ∀ {f : M.colourArrow k t (Function.update m i N) ⟶
          M.colourArrow k t' (Function.update m i N)}
        {D : h.bandArrow hw k q q' N 0 g ⟶ h.bandArrow hw k s s' N 0 g},
        IsPointDot pos P f → IsPointDot pos' P D → f ≫ Θ t' s s' g hs' = Θ t q q' g hs ≫ D)
    (hc₀ : M.IsCutShift i τ₀ p p' g₁) (hc₀' : M.IsCutShift i τ₀' p₁ p₁' g₁)
    [IsIso (Θ _ _ _ _ hc₀)] [IsIso (Θ _ _ _ _ hc₀')]
    {f' : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ' (Function.update m i n)}
    (hf' : IsPointDot (2 * ((F.pushedMarking M hi hJ).point c).1)
      (Sum.inl ((F.pushedMarking M hi hJ).markedStrand (Function.update m i n) c x)) f')
    {f : M.colourArrow k τ₀ (Function.update m i N) ⟶
      M.colourArrow k τ₀' (Function.update m i N)}
    (hf : IsPointDot (2 * (M.point c).1)
      (Sum.inl (M.markedStrand (Function.update m i N) c x)) f) :
    f' ≫ θ' ≫ h.bandSaddle hw k p₁ p₁' eN W 0 g g₁ ≫ inv (Θ _ _ _ _ hc₀') =
      θ ≫ h.bandSaddle hw k p p' eN W 0 g g₁ ≫ inv (Θ _ _ _ _ hc₀) ≫ f := by
  subst eN
  obtain rfl := F.width_eq M hi hw
  have hci : c ≠ i := fun e => F.slid_ne (by rw [hc, e])
  have hji : (M.point i).1 = j₀ := by rw [hi]
  have hjc : (M.point c).1 = j₀ := by rw [hJ c hc]
  obtain ⟨mid, Ml, Mu, hs, θA, Φ, hmid, hA, hΦ, eθ⟩ := hθ
  obtain ⟨mid', Ml', Mu', hs', θA', Φ', hmid', hA', hΦ', eθ'⟩ := hθ'
  obtain rfl : mid' = mid :=
    (List.append_inj' ((List.append_inj' (hs'.layers.symm.trans hs.layers) rfl).1)
      (hmid'.trans hmid.symm)).2
  obtain ⟨eMl, eMu⟩ := middle_straight hs
  obtain ⟨eMl', eMu'⟩ := middle_straight hs'
  obtain rfl : Ml' = Ml := eMl'.trans eMl.symm
  obtain rfl : Mu' = Mu := eMu'.trans eMu.symm
  have hcol := F.cabledWidth_update m n
  have hJ' : cableBase (Function.update m i n) J = cableBase m J := by
    simp [hc, cableBase, hci]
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
  have hP : M.markedStrand (Function.update m i (n + cableBase m J)) c x <
      M.siteStrands (Function.update m i (n + cableBase m J)) i := by
    have := M.markedStrand_lt (Function.update m i (n + cableBase m J)) c
      (a := x) (by rw [Function.update_of_ne hci]; exact hx)
    rw [hjc, ← hji] at this
    exact this
  have same : ∀ (σ σ' : Fin r → ℤ), (∀ l, l ≠ c → σ' l = σ l) → ∀ l, l ≠ j₀ →
      M.levelShift (fun y => -σ' y) l = M.levelShift (fun y => -σ y) l := fun σ σ' e l hl => by
    simp only [TangleMarking.levelShift]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = c
    · subst hy
      rw [if_neg (hjc ▸ Ne.symm hl), if_neg (hjc ▸ Ne.symm hl)]
    · rw [e y hy]
  have hlo : ∀ l < j₀, p l = p₁ l := fun l hl => by
    rw [hc₀.1 l (hji ▸ hl), hc₀'.1 l (hji ▸ hl), same τ₀ τ₀' hne₀ l hl.ne]
  have hhi : ∀ l, j₀ < l → p' l = p₁' l := fun l hl => by
    rw [hc₀.2.1 l (hji ▸ hl), hc₀'.2.1 l (hji ▸ hl), same τ₀ τ₀' hne₀ l hl.ne']
  obtain ⟨D₀, hD₀⟩ := (h.colour (n + cableBase m J)).exists_isPointDot_below (k := k) (g := g₁)
    (h.isSiteWord_levelBand hw (n + cableBase m J) 0) hP (hji ▸ hlo) (hji ▸ hhi) (hji ▸ ep)
    (hji ▸ ep')
  have eΘ := hΘ hc₀ hc₀' (Or.inr ⟨by omega, rfl, ⟨_, rfl⟩, hji ▸ ep, hji ▸ ep'⟩) hf
    (by rw [hjc, ← hji]; exact hD₀)
  have eΘ' : inv (Θ _ _ _ _ hc₀) ≫ f = D₀ ≫ inv (Θ _ _ _ _ hc₀') := by
    rw [IsIso.inv_comp_eq, ← reassoc_of% eΘ]
    simp
  rw [eΘ']
  exact (reassoc_of% (F.slidDot_cut M hi hJ hc h hw (fun y _ => hcol y)
    (by simp [hci]) rfl hP hmid hs hs' (fun l hl => by
      simp only [TangleMarking.levelShift]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y = c
      · rw [hy, if_neg (Ne.symm hl), if_neg (Ne.symm hl)]
      · rw [hne y hy])
    hγ hA hA' hΦ hΦ' eθ eθ' hlo hhi hg hf' (hji ▸ hD₀))) _

end BandFrame

namespace BandFrame

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool} {T T' : FramedTangle (n + 1) u v}
  {i : Fin (n + 1)} {J : Option (Fin (n + 1))} {side flip : Bool} {j₀ d : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand (n + 1)} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ c, J = some c → M.point c = (j₀, posZ))
  (hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i → M.IsBandSite m i a (min posZ posW))
  (hwidth : ∀ m : Fin (n + 1) → ℕ,
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J))
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (e' : ∀ t m, Φ'.obj (powerTuple k t m) ≅ (F.pushedMarking M hi hJ).cableObj k t m)

include F hi hJ

/-- **The dot of the slid component commutes with the map forth** of the levels between top cuts
and cuts without a band, with no scalar. -/
theorem exists_slidDot
    (he : M.IsSatelliteAt Φ e) (he' : (F.pushedMarking M hi hJ).IsSatelliteAt Φ' e')
    (θ₀ : ∀ t μ x N, M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 x N)
    (θ₁ : ∀ t μ x N, (F.pushedMarking M hi hJ).colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅
      TangleMarking.ladderLevel (k := k) hsite hwidth t μ (cableBase (i.insertNth 0 μ) J) x N)
    (L : ∀ t μ, BandLevels k (Ind (TangleHomotopyCategory k (u.length + v.length)))
        (indLine i Φ' t μ) (indLine i Φ t μ) (cableBase (i.insertNth 0 μ) J))
    (hL : ∀ t μ m, (L t μ).fwdMap m =
      ((F.pushedMarking M hi hJ).stageIso e' i t μ (θ₁ t μ (-(m : ℤ)) m)).inv ≫
        (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map
          (TangleMarking.ladderSaddle hsite hwidth t μ m _ rfl) ≫
            (M.stageIso e i t μ (θ₀ t μ _ _)).hom)
    (hcut : ∀ t μ x N, F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
      (i.insertNth x t) N (eqToHom (by rw [Fin.update_insertNth]) ≫ (θ₁ t μ x N).hom))
    (hfam : ∀ (μ : Fin n → ℕ) (N : ℕ),
      let h := hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)
      ∃ Θ : ∀ (t : Fin (n + 1) → ℤ) (q q' : ℕ → ℤ) (g : ℤ), M.IsCutShift i t q q' g →
          (M.colourArrow k t (Function.update (i.insertNth 0 μ) i N) ⟶
            h.bandArrow (hwidth _) k q q' N 0 g),
        (∀ t q q' g hs, IsIso (Θ t q q' g hs)) ∧
        (∀ {t t' : Fin (n + 1) → ℤ} {q q' p p' : ℕ → ℤ} {g : ℤ} (hs : M.IsCutShift i t q q' g)
          (hs' : M.IsCutShift i t' p p' g) {pos pos' : ℕ} {P : ℕ ⊕ ℕ},
          (pos < 2 * (M.point i).1 ∧ pos' = pos ∨
              2 * (M.point i).1 < pos ∧ pos' = pos + 2) ∧
              p (M.point i).1 = q (M.point i).1 ∧ p' (M.point i).1 = q' (M.point i).1 ∨
            pos = 2 * (M.point i).1 ∧ pos' = pos ∧ (∃ x, P = Sum.inl x) ∧
              p (M.point i).1 = q (M.point i).1 + 2 ∧ p' (M.point i).1 = q' (M.point i).1 →
          ∀ {f : M.colourArrow k t (Function.update (i.insertNth 0 μ) i N) ⟶
              M.colourArrow k t' (Function.update (i.insertNth 0 μ) i N)}
            {D : h.bandArrow (hwidth _) k q q' N 0 g ⟶ h.bandArrow (hwidth _) k p p' N 0 g},
            IsPointDot pos P f → IsPointDot pos' P D →
              f ≫ Θ t' p p' g hs' = Θ t q q' g hs ≫ D) ∧
        ∀ (t : Fin n → ℤ) (x : ℤ), (θ₀ t μ x N).hom = eqToHom (by rw [Fin.update_insertNth]) ≫
          Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t x))
    (j : Fin n) (hj : some (i.succAbove j) = J) (t : Fin n → ℤ) (μ : Fin n → ℕ) (a b : ℕ)
    (hn : a + DottedTLGen.dot.dom + b = μ j) (m : ℕ)
    {Z : Ind (TangleHomotopyCategory k (u.length + v.length))}
    (σ : ∀ l, (indLine i Φ (Function.update t j (t j - DottedTLGen.dot.degree))
      (Function.update μ j (a + DottedTLGen.dot.cod + b))).obj (strandPower k l) ⟶ Z) :
    Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k m)).map
        ((otherPlaces _ i).map (tupleGen .dot t μ j a b hn)) ≫ bandFwd L _ _ m) ≫
        σ (m + cableBase
          (i.insertNth 0 (Function.update μ j (a + DottedTLGen.dot.cod + b))) J) =
      Ind.yoneda.map (bandFwd L t μ m ≫
        ((insertPowers i Φ).obj (strandPower k (m + cableBase (i.insertNth 0 μ) J))).map
          ((otherPlaces _ i).map (tupleGen .dot t μ j a b hn))) ≫
            σ (m + cableBase (i.insertNth 0 μ) J) := by
  have eμ : Function.update μ j (a + DottedTLGen.dot.cod + b) = μ := by
    rw [show a + DottedTLGen.dot.cod + b = μ j from hn, Function.update_eq_self]
  revert σ
  set N := m + cableBase (i.insertNth 0 μ) J with hN
  set t₁ := Function.update t j (t j - DottedTLGen.dot.degree) with ht₁
  have hN₁ : m + cableBase (i.insertNth 0 (Function.update μ j (a + DottedTLGen.dot.cod + b))) J =
      N := by rw [eμ]
  obtain ⟨c, hc, key⟩ := TangleMarking.exists_bandFwd_of_levels hsite hwidth e e' he he' θ₀ θ₁ L hL
    j .dot t μ a b hn m N rfl hN₁ (TangleMarking.exists_otherSquares hsite hwidth θ₀ θ₁ j .dot t μ
      a b hn m N rfl hN₁ fun f' f hf' hf => ⟨1, fun _ => rfl, by
        rw [Units.val_one, one_smul]
        obtain ⟨Θ, hiso, hΘ, eθ₀⟩ := hfam μ N
        have square : ∀ (mX mY : Fin (n + 1) → ℕ) (eX : mX = Function.update (i.insertNth 0 μ) i m)
            (eY : mY = Function.update (i.insertNth 0 μ) i N)
            (θ : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t) mX ≅
              TangleMarking.ladderLevel (k := k) hsite hwidth t μ
                (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m)
            (θ' : (F.pushedMarking M hi hJ).colourArrow k (i.insertNth (-(m : ℤ)) t₁) mX ≅
              TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ
                (cableBase (i.insertNth 0 μ) J) (-(m : ℤ)) m)
            (η : M.colourArrow k (i.insertNth (-(N : ℤ)) t) mY ≅
              TangleMarking.ladderLevel (k := k) hsite hwidth t μ 0 (-(N : ℤ)) N)
            (η' : M.colourArrow k (i.insertNth (-(N : ℤ)) t₁) mY ≅
              TangleMarking.ladderLevel (k := k) hsite hwidth t₁ μ 0 (-(N : ℤ)) N),
            F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
              (i.insertNth (-(m : ℤ)) t) m (eqToHom (by rw [eX]) ≫ θ.hom) →
            F.IsTopCut M hi hJ (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _)) (hwidth _)
              (i.insertNth (-(m : ℤ)) t₁) m (eqToHom (by rw [eX]) ≫ θ'.hom) →
            η.hom = eqToHom (by rw [eY]) ≫
              Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t _) →
            η'.hom = eqToHom (by rw [eY]) ≫
              Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t₁ _) →
            ∀ f f₀, (F.pushedMarking M hi hJ).IsGenMap .dot (i.succAbove j) a
                (i.insertNth (-(m : ℤ)) t) (i.insertNth (-(m : ℤ)) t₁) mX mX f →
              M.IsGenMap .dot (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
                (i.insertNth (-(N : ℤ)) t₁) mY mY f₀ →
              f ≫ θ'.hom ≫ TangleMarking.ladderSaddle hsite hwidth t₁ μ m N rfl ≫ η'.inv =
                θ.hom ≫ TangleMarking.ladderSaddle hsite hwidth t μ m N rfl ≫ η.inv ≫ f₀ := by
          rintro _ _ rfl rfl θ θ' η η' hθ hθ' hη hη' f f₀ hf hf₀
          rw [eqToHom_refl, Category.id_comp] at hθ hθ' hη hη'
          have hji : i.succAbove j ≠ i := Fin.succAbove_ne i j
          have ht : ∀ (x : ℤ), ∀ l, l ≠ i.succAbove j →
              i.insertNth (α := fun _ => ℤ) x t₁ l = i.insertNth (α := fun _ => ℤ) x t l := by
            intro x l hl
            rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨p, rfl⟩
            · simp
            · simp [ht₁, show p ≠ j from fun e => hl (e ▸ rfl)]
          obtain ⟨ep, ep'⟩ := M.ladderShift_dotStep hji (ht 0)
            (by simp [ht₁, DottedTLGen.degree])
          have hpt : (M.point (i.succAbove j)).1 = j₀ := by rw [hJ _ hj.symm]
          rw [hi, hpt, if_pos rfl] at ep
          rw [hi] at ep'
          have := hiso _ _ _ _ (TangleMarking.isCutShift_insertNth (M := M) (i := i) t (-(N : ℤ)))
          have := hiso _ _ _ _ (TangleMarking.isCutShift_insertNth (M := M) (i := i) t₁ (-(N : ℤ)))
          have eη : η.inv = inv (Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t _)) := by
            rw [← cancel_epi η.hom, Iso.hom_inv_id, hη, IsIso.hom_inv_id]
          have eη' : η'.inv = inv (Θ _ _ _ _ (TangleMarking.isCutShift_insertNth t₁ _)) := by
            rw [← cancel_epi η'.hom, Iso.hom_inv_id, hη', IsIso.hom_inv_id]
          rw [eη, eη']
          exact F.slidDot_square M hi hJ hj.symm (hsite (i.insertNth 0 μ) 0 (Nat.zero_le _))
            (hwidth _) (eN := by omega) (ht _) (ht _)
            (x := a) (by simp; simp [DottedTLGen.dom] at hn; omega) ep ep' (by omega) hθ hθ' Θ hΘ
            (TangleMarking.isCutShift_insertNth t _) (TangleMarking.isCutShift_insertNth t₁ _)
            (IsDotMap.isPointDot hf) (IsDotMap.isPointDot hf₀)
        have key : ∀ μ' (_ : μ' = μ) (hN' : m + cableBase (i.insertNth 0 μ') J = N) f' f,
            (F.pushedMarking M hi hJ).IsGenMap .dot (i.succAbove j) a
              (i.insertNth (-(m : ℤ)) t) (i.insertNth (-(m : ℤ)) t₁) (i.insertNth m μ)
              (i.insertNth m μ') f' →
            M.IsGenMap .dot (i.succAbove j) a (i.insertNth (-(N : ℤ)) t)
              (i.insertNth (-(N : ℤ)) t₁) (i.insertNth N μ) (i.insertNth N μ') f →
            f' ≫ (θ₁ t₁ μ' _ m).hom ≫
                TangleMarking.ladderSaddle hsite hwidth t₁ μ' m N hN' ≫ (θ₀ t₁ μ' _ N).inv =
              (θ₁ t μ _ m).hom ≫ TangleMarking.ladderSaddle hsite hwidth t μ m N rfl ≫
                (θ₀ t μ _ N).inv ≫ f := by
          rintro _ rfl _ f' f hf' hf
          exact square _ _ (by rw [Fin.update_insertNth]) (by rw [Fin.update_insertNth])
            (θ₁ t _ _ m) (θ₁ t₁ _ _ m) (θ₀ t _ _ N) (θ₀ t₁ _ _ N)
            (hcut _ _ _ _) (hcut _ _ _ _) (eθ₀ _ _) (eθ₀ _ _) f' f hf' hf
        exact key _ eμ hN₁ f' f hf' hf⟩)
  intro σ
  simpa [hc rfl] using key σ

end BandFrame

end FoamCat

end
