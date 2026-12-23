/-
The ring of a band sum closed exists, and is a chain backwards at the states of an annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBandSum
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCapGen

/-!
# The ring of a band sum closed, at the states of an annulus

An annulus of the slid component dying stands first in the states beside its waiting cup and then
in those with the cup at its mark, both backwards.  Read there, the ring of a band sum closed is a
map at the cut, a chain backwards, a map at the cut, a chain backwards, a death in the window of
the first segment and a shift of the middle stage, each with free classes.

## Main results

* `FoamCat.TangleMarking.IsForeignSite.exists_bandSumDeathChain`: **at these states**.
* `FoamCat.TangleMarking.IsBandSite.exists_bandSumRingDeath`: **rings of band sums closed exist**.
* `FoamCat.TangleMarking.IsBandSite.exists_bandSumRingDeath_chain`: **one that is such a chain**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

namespace IsForeignSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T} {m₁ : Fin r → ℕ} {i c : Fin r} {a b P₀ : ℕ}
  (H : M.IsForeignSite m₁ i c a b P₀) {q q' : ℕ → ℤ}
  {β γ Bp : List PlanarPiece}
  {hβ : IsPlanarWord (M.siteOffset m₁ c (P₀ + 2) - M.siteOffset m₁ c P₀)
    (M.siteOffset m₁ c (P₀ + 2) - M.siteOffset m₁ c P₀) β}
  {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth' (M.ringWord m₁ c b P₀ γ)}
  {hW₀ : M.IsSiteWord m₁ c P₀ β}
  {hBp : M.IsSiteWord (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i P₀ Bp}

include H

/-- **The ring of a band sum closed at the states of an annulus**: a map at the cut, a chain
backwards, a map at the cut, a chain backwards, a death in the first window and a shift. -/
theorem exists_bandSumDeathChain {hst : IsPassState (M.path c).length 1 false}
    (hcβ : IsCapsCups H.turn.siteWidth (M.ringWord m₁ c b P₀ β))
    (hcγ : IsCapsCups H.site.siteWidth (M.ringWord m₁ c b P₀ γ))
    (lβ : HasLoops k (M.siteStrands m₁ c) (β.map (move (M.siteOffset m₁ c P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m₁ c) ((M.startWord m₁ c b P₀ (M.ringWord m₁ c b P₀ β)).map
      (move (M.siteOffset m₁ c P₀))) 1)
    (lμ : HasLoops k (M.siteStrands (addTwo m₁ c) c)
      ((M.endWord m₁ c b P₀ (M.ringWord m₁ c b P₀ β)).map
        (move (M.siteOffset (addTwo m₁ c) c P₀))) 0)
    (lγ : HasLoops k (M.siteStrands (addTwo m₁ c) i)
      ((M.startWord (addTwo m₁ c) i a P₀ (M.ringWord m₁ c b P₀ γ)).map
        (move (M.siteOffset (addTwo m₁ c) i P₀))) 0)
    (lγ' : HasLoops k (M.siteStrands (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i)
      ((M.endWord (addTwo m₁ c) i a P₀ (M.ringWord m₁ c b P₀ γ)).map (move
        (M.siteOffset (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i P₀))) 0)
    (lB : HasLoops k (M.siteStrands (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i)
      (Bp.map (move
        (M.siteOffset (Function.update (addTwo m₁ c) i (addTwo m₁ c i + 2)) i P₀))) 0)
    {g : ℤ}
    {E : H.site.update.siteArrow k q q' g hBp ⟶
      H.site.passArrow k H.site.passEnd q q' (g + 1) hγ}
    {θ : H.site.passArrow k H.site.passStart q q' (g + 1) hγ ⟶
      H.turn.passArrow k H.turn.passEnd q q' (g + 1) (H.turn.planar_ringWord hβ)}
    {B : H.turn.passArrow k H.turn.passStart q q' (g + 1) (H.turn.planar_ringWord hβ) ⟶
      H.turn.siteArrow k q q' g hW₀}
    (hE : IsStageMove (2 * (M.point i).1) _ _ (H.site.update.towerAfter_siteTower q q' g hBp)
      (H.site.towerAfter_passTower H.site.passEnd hγ q q' (g + 1)) E)
    (hθ : IsStageMove (2 * (M.point c).1) _ _
      (H.site.towerAfter_passTower H.site.passStart hγ q q' (g + 1))
      (H.turn.towerAfter_passTower H.turn.passEnd (H.turn.planar_ringWord hβ) q q' (g + 1)) θ)
    (hB : IsStageMove (2 * (M.point c).1) _ _
      (H.turn.towerAfter_passTower H.turn.passStart (H.turn.planar_ringWord hβ) q q' (g + 1))
      (H.turn.towerAfter_siteTower q q' g hW₀) B) :
    let up := M.runsUp (M.point c)
    let j := (M.point c).1
    ∃ (x : H.site.update.siteArrow k q q' g hBp ⟶
        H.foreignArrow k H.site.passEnd q q' (g + 1) hγ)
      (χ' : H.foreignArrow k H.site.passStart q q' (g + 1) hγ ⟶
        H.foreignArrow k H.site.passEnd q q' (g + 1) hγ)
      (_ : IsIso χ')
      (t : H.foreignArrow k H.site.passStart q q' (g + 1) hγ ⟶
        H.turn.straddledArrow k H.turn.passEnd q q' (g + 1) hβ)
      (χ : H.turn.straddledArrow k hst q q' (g + 1) hβ ⟶
        H.turn.straddledArrow k H.turn.passEnd q q' (g + 1) hβ)
      (_ : IsIso χ)
      (d : H.turn.straddledArrow k hst q q' (g + 1) hβ ⟶
        H.turn.siteArrow k (startShift (!up) j (-1) q) (startShift up j (-1) q') (g + 1) hW₀)
      (σ : H.turn.siteArrow k (startShift (!up) j (-1) q) (startShift up j (-1) q') (g + 1) hW₀ ⟶
        H.turn.siteArrow k q q' g hW₀),
      IsFreeLift (2 * (M.point i).1) 3 x ∧ H.IsForeignChain k hγ (M.path i).length χ' ∧
      IsFreeLift (2 * (M.point i).1) 3 t ∧ H.turn.IsStraddledChain k hβ (M.path c).length χ ∧
      IsFreeLift (if M.stepLevel c 0 < j then 2 * M.stepLevel c 0
        else 2 * M.stepLevel c 0 + 2) 3 d ∧
      IsWindowIso (2 * j) 3 3 σ ∧
      EqUpToUnit k (E ≫ inv (H.site.wayFamily k q q' (g + 1) _ hγ) ≫ θ ≫
          inv (H.turn.wayFamily k q q' (g + 1) _ (H.turn.planar_ringWord hβ)) ≫ B)
        (x ≫ inv χ' ≫ t ≫ inv χ ≫ d ≫ σ) := by
  intro up j
  obtain ⟨κ, hκi, χ, hχi, d, σ, hκ, hχ, hd, hσ, eJ⟩ := H.turn.exists_straddledTail
    (hst := hst) (hsL := H.turn.passEnd) hcβ lβ lβ' hB
  obtain ⟨κ₀, χ', κ', _, hκ₀, hχ', hκ', eI⟩ :=
    H.exists_wayFamily_eq (k := k) (q := q) (q' := q') (g := g + 1) (hγ := hγ) hcγ
  obtain ⟨pre, post, C, C', hl, hlC, hlC', hpre, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    H.site.exists_cutPair H.site.passEnd _ (M.reachedMultiplicity_end _ i)
      (M.endWord _ i a P₀) q q' (H.site.endWin q q') (g := g) (g₁ := g + 1) hBp hγ
  have hEf : IsFreeLift (2 * (M.point i).1) 3 E :=
    isFreeLift_planar hl hlC hlC' hpre ((wordAfter_stagesWord _ _).symm.trans p₁.after)
      ((wordAfter_stagesWord _ _).symm.trans p₁'.after) eT eT' p₁.crossings p₁'.crossings
      (v₁.symm ▸ lB) (v₁'.symm ▸ lγ') eh₁ (δ := -1) (by omega) (by norm_num) hE
  have := (IsForeignIso.isWindowIso H hκ').isIso
  have := IsForeignChain.isIso H hχ'
  refine ⟨E ≫ inv κ', χ', inferInstance, κ₀ ≫ θ ≫ inv κ, χ, hχi, d, σ,
    hEf.comp_iso (IsForeignIso.isWindowIso H hκ').inv, hχ', ?_, hχ, hd, hσ, ?_⟩
  · exact (((H.isFreeLift_across lμ lγ).2 hθ).comp_iso (H.level ▸ hκ).inv).iso_comp
      hκ₀.isWindowIso
  · have hI : inv (H.site.wayFamily k q q' (g + 1) _ hγ) = inv κ' ≫ inv χ' ≫ κ₀ := by
      simp [eI]
    simpa [hI] using (eJ.comp_left (E ≫ inv (H.site.wayFamily k q q' (g + 1) _ hγ) ≫ θ))

end IsForeignSite

namespace IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T}
variable {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a₁ P₀ w j N : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (hm' : m' = Function.update m c (w + 2)) (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2)) {q q' : ℕ → ℤ}

include h hw hc hci hmc hm' h₁ hw₁

/-- **Rings of band sums closed exist.** -/
theorem exists_bandSumRingDeath (hj : j ≤ w) (hN : w ≤ N) (g : ℤ) :
    ∃ F : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g ⟶ h.bandArrow hw k q q' N w g,
      h.IsBandSumRingDeath k hw h₁ hw₁ (c := c) q q' j N F := by
  obtain ⟨o, rfl⟩ : ∃ o, w = j + o := ⟨w - j, by omega⟩
  have hwN := h₁.siteLevel_colour hw₁ N
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hc]
  have eC := colour_beside (c := c) hci hmc hm' N
  have hJ := h.beside hc hci (m' := Function.update m i N)
    (a' := M.ringPlace c P₀ j 0 (j + o - j)) (by
      simp only [ringPlace, Function.update_of_ne hci, hmc]; split_ifs <;> omega)
  have h' := h₁.colourAt N (M.ringPlace i P₀ j 0 (N - j)) (by
    simp only [ringPlace]; split_ifs <;> omega)
  obtain ⟨E, B₀, Bt₀, hE, hE', hB₀, hB₀', -, -⟩ :=
    h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := o) rfl hN le_rfl
  obtain ⟨D, D', Dp, hD, hS, hD', hDp, hap, -⟩ :=
    h'.exists_smoothings_continued k hwN rfl (j := j) (by simp) (by simp; omega) (by omega)
  have hp := h'.isApartPair_siteContinued k hwN (left := decide ((M.point i).2 = P₀)) (j := j)
    (by simp; omega) (by omega)
  have hT := h'.isSiteWord_slidTurn (left := decide ((M.point i).2 = P₀)) hwN (j := j)
    (o := o + 1) (by simp; omega) (by omega) (by simp; omega) (by omega)
  rw [show slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i N i) = slidContinued _ _ N
        from congrArg _ (Function.update_self ..)] at hp hS hD'
  rw [show slidTurn (decide ((M.point i).2 = P₀)) (Function.update m' i N i) = slidTurn _ N
        from congrArg _ (Function.update_self ..)] at hD hT
  rw [show M.levelBand i P₀ (Function.update m' i N i + 2) = M.levelBand i P₀ (N + 2) by simp]
    at hDp
  rw [show j + o + 1 - j = o + 1 by omega] at hD
  have hW : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N (j + o) (j + o)) :=
    isSiteWord_beside hc (h.isSiteWord_levelBand hw N (j + o))
  have hWJ : M.IsSiteWord (Function.update (Function.update m i N) c
      (Function.update m i N c + 2)) c P₀
      (slidTurn (decide ((M.point i).2 = P₀)) N (j + o) j (o + 1)) :=
    eC.symm ▸ isSiteWord_beside hc hT
  have hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth'
      (M.ringWord (Function.update m i N) c (M.ringPlace c P₀ j 0 (j + o - j)) P₀
        (M.levelBand i P₀ N (j + o) (j + o))) := by
    refine hJ.planar_ringWord ?_
    obtain ⟨n, f₁, -, -, en⟩ := hJ.exists_siteWidth
    obtain ⟨e₁, -, -, -⟩ := h.besideWidths hc hci hmc hJ
    rw [← en, show n = N + (j + o) by omega, levelBand, if_pos ⟨hN, le_rfl⟩]
    refine isPlanarWord_bandWord ?_
    simp only [bandStart]
    split_ifs <;> omega
  have hBp : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀
      (M.levelBand i P₀ (N + 2) (j + o + 2) (j + o + 2)) := by
    rw [Function.update_idem, Function.update_self]
    exact h₁.isSiteWord_levelBand hw₁ (N + 2) (j + o + 2)
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, hpost, e, e', p, p', eh, eq, eS, eS'⟩ :=
    hJ.exists_cutPair hJ.passStart _ (M.reachedMultiplicity_start _ c) (M.startWord _ c _ P₀)
      q q' (hJ.startWin q q') (g := g) (g₁ := g + 1) hW hμ
  obtain ⟨mb, hmb⟩ := exists_localMove_planar
    (hS := hJ.towerAfter_passTower hJ.passStart hμ q q' (g + 1))
    (hS' := hJ.towerAfter_siteTower q q' g hW) eS' eS hl hlB' hlB hpre hpost
    p' p (e'.symm ▸ hE') (e.symm ▸ hE) (isApart_birth E 1 0) eh.symm (by push_cast; omega)
  obtain ⟨-, ⟨θ, hθ⟩⟩ := h'.exists_turnAcross hJ (q := q) (q' := q') hlev
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC])
    (fun g x => by rw [(siteTower_beside hc _ g x).1, eC]) hWJ hT hμ hp.planar hB₀
    (heq_of_hasSmoothing (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC])
      (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, eC]) hB₀' hD)
    hS (g + 1)
  obtain ⟨pre₁, post₁, C, C', hl₁, hlC, hlC', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ := h'.exists_cutPair h'.passEnd _ (M.reachedMultiplicity_end _ i) (M.endWord _ i _ P₀)
      q q' (h'.endWin q q') (g := g) (g₁ := g + 1) hBp hp.planar
  obtain ⟨mc, hC⟩ := exists_localMove_planar
    (hS := h'.update.towerAfter_siteTower q q' g hBp)
    (hS' := h'.towerAfter_passTower h'.passEnd hp.planar q q' (g + 1)) eT eT' hl₁ hlC hlC' hpre₁
    hpost₁ p₁ p₁' (v₁.symm ▸ hDp) (v₁'.symm ▸ hD') hap.symm eh₁ (by omega)
  have e₀ : h.bandArrow hw k q q' N (j + o) g = hJ.siteArrow k q q' g hW :=
    towerArrow_congr (siteTower_beside hc _ g _).1.symm _ _
  have e₁ : h'.update.siteArrow k q q' g hBp =
      h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 2) g :=
    towerArrow_congr (by rw [Function.update_idem, Function.update_self]) _ _
  exact ⟨_, hJ, h', hW, hμ, hp.planar, hBp, e₁.symm, e₀.symm, mc, θ, mb, hC, hθ, hmb, rfl⟩

/-- **A ring of a band sum closed is a chain backwards at the states of an annulus**: a map at the
cut, a chain, a map at the cut, a chain, a death in the first window and a shift. -/
theorem exists_bandSumRingDeath_chain (hj : j ≤ w) (hN : w ≤ N) {A b : ℕ}
    (H : M.IsForeignSite (Function.update m i N) i c A b P₀)
    (hb : b = M.ringPlace c P₀ j 0 (w - j)) (hA : A = M.ringPlace i P₀ j 0 (N - j)) {g : ℤ}
    {hβ : IsPlanarWord
      (M.siteOffset (Function.update m i N) c (P₀ + 2) - M.siteOffset (Function.update m i N) c P₀)
      (M.siteOffset (Function.update m i N) c (P₀ + 2) - M.siteOffset (Function.update m i N) c P₀)
      (M.levelBand i P₀ N w w)}
    {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord (Function.update m i N) c b P₀ (M.detourBand (Function.update m i N) i c P₀))}
    {hW₀ : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w w)}
    {hBp : M.IsSiteWord (Function.update (addTwo (Function.update m i N) c) i
      (addTwo (Function.update m i N) c i + 2)) i P₀ (M.levelBand i P₀ (N + 2) (w + 2) (w + 2))}
    (e : H.turn.siteArrow k q q' g hW₀ = h.bandArrow hw k q q' N w g)
    (e' : h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g = H.site.update.siteArrow k q q' g hBp)
    (hst : IsPassState (M.path c).length 1 false) :
    ∃ F, h.IsBandSumRingDeath k hw h₁ hw₁ (c := c) q q' j N F ∧
    ∃ (x : H.site.update.siteArrow k q q' g hBp ⟶
        H.foreignArrow k H.site.passEnd q q' (g + 1) hγ)
      (χ' : H.foreignArrow k H.site.passStart q q' (g + 1) hγ ⟶
        H.foreignArrow k H.site.passEnd q q' (g + 1) hγ)
      (_ : IsIso χ')
      (t : H.foreignArrow k H.site.passStart q q' (g + 1) hγ ⟶
        H.turn.straddledArrow k H.turn.passEnd q q' (g + 1) hβ)
      (χ : H.turn.straddledArrow k hst q q' (g + 1) hβ ⟶
        H.turn.straddledArrow k H.turn.passEnd q q' (g + 1) hβ)
      (_ : IsIso χ)
      (d : H.turn.straddledArrow k hst q q' (g + 1) hβ ⟶ H.turn.siteArrow k
        (startShift (!M.runsUp (M.point c)) (M.point c).1 (-1) q)
        (startShift (M.runsUp (M.point c)) (M.point c).1 (-1) q') (g + 1) hW₀)
      (σ : H.turn.siteArrow k (startShift (!M.runsUp (M.point c)) (M.point c).1 (-1) q)
        (startShift (M.runsUp (M.point c)) (M.point c).1 (-1) q') (g + 1) hW₀ ⟶
        H.turn.siteArrow k q q' g hW₀),
      IsFreeLift (2 * (M.point i).1) 3 x ∧ H.IsForeignChain k hγ (M.path i).length χ' ∧
      IsFreeLift (2 * (M.point i).1) 3 t ∧ H.turn.IsStraddledChain k hβ (M.path c).length χ ∧
      IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
        else 2 * M.stepLevel c 0 + 2) 3 d ∧
      IsWindowIso (2 * (M.point c).1) 3 3 σ ∧
      EqUpToUnit k F (eqToHom e' ≫ (x ≫ inv χ' ≫ t ≫ inv χ ≫ d ≫ σ) ≫ eqToHom e) := by
  obtain ⟨F, hF⟩ := h.exists_bandSumRingDeath hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q')
    hj hN g
  refine ⟨F, hF, ?_⟩
  obtain ⟨hJ, h', hW, hμ, hβ', hBp', e₁, e₀, E, θ, B, hE, hθ, hB, rfl⟩ := hF
  obtain ⟨o, rfl⟩ : ∃ o, w = j + o := ⟨w - j, by omega⟩
  have hwN := h₁.siteLevel_colour hw₁ N
  obtain ⟨E₀, B₀, Bt₀, hE₀, hE₀', hB₀, -, -, -⟩ :=
    h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := o) rfl hN le_rfl
  obtain ⟨D, D', Dp, -, hS, hD', hDp, -, -⟩ :=
    h'.exists_smoothings_continued k hwN rfl (j := j) (by simp) (by simp; omega) (by omega)
  have hp := h'.isApartPair_siteContinued k hwN (left := decide ((M.point i).2 = P₀)) (j := j)
    (by simp; omega) (by omega)
  rw [show slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i N i) = slidContinued _ _ N
        from congrArg _ (Function.update_self ..)] at hp hS hD'
  rw [show M.levelBand i P₀ (Function.update m' i N i + 2) = M.levelBand i P₀ (N + 2) by simp]
    at hDp
  subst hb hA
  have eγ := h.ringWord_detourBand hc hci hmc hj H rfl
  have key : ∀ {m₂ : Fin r → ℕ} (_ : m₂ = addTwo (Function.update m i N) c)
      (h₂ : M.IsBandSite m₂ i (M.ringPlace i P₀ j 0 (N - j)) P₀) {β : List PlanarPiece}
      (_ : β = M.ringWord (Function.update m i N) c (M.ringPlace c P₀ j 0 (j + o - j)) P₀
        (M.detourBand (Function.update m i N) i c P₀))
      {hβ₂ : IsPlanarWord h₂.siteWidth h₂.siteWidth' β}
      {hB₂ : M.IsSiteWord (Function.update m₂ i (m₂ i + 2)) i P₀
        (M.levelBand i P₀ (N + 2) (j + o + 2) (j + o + 2))}
      (_ : IsCapsCups h₂.siteWidth β)
      (_ : HasLoops k (M.siteStrands m₂ i)
        ((M.startWord m₂ i (M.ringPlace i P₀ j 0 (N - j)) P₀ β).map
          (move (M.siteOffset m₂ i P₀))) 0)
      (_ : HasLoops k (M.siteStrands (Function.update m₂ i (m₂ i + 2)) i)
        ((M.endWord m₂ i (M.ringPlace i P₀ j 0 (N - j)) P₀ β).map
          (move (M.siteOffset (Function.update m₂ i (m₂ i + 2)) i P₀))) 0)
      (_ : HasLoops k (M.siteStrands (Function.update m₂ i (m₂ i + 2)) i)
        ((M.levelBand i P₀ (N + 2) (j + o + 2) (j + o + 2)).map
          (move (M.siteOffset (Function.update m₂ i (m₂ i + 2)) i P₀))) 0)
      {θ : h₂.passArrow k h₂.passStart q q' (g + 1) hβ₂ ⟶
        hJ.passArrow k hJ.passEnd q q' (g + 1) hμ}
      {E : h₂.update.siteArrow k q q' g hB₂ ⟶ h₂.passArrow k h₂.passEnd q q' (g + 1) hβ₂}
      (_ : IsStageMove (2 * (M.point c).1) _ _
        (h₂.towerAfter_passTower h₂.passStart hβ₂ q q' (g + 1))
        (hJ.towerAfter_passTower hJ.passEnd hμ q q' (g + 1)) θ)
      (_ : IsStageMove (2 * (M.point i).1) _ _ (h₂.update.towerAfter_siteTower q q' g hB₂)
        (h₂.towerAfter_passTower h₂.passEnd hβ₂ q q' (g + 1)) E)
      (e₁ : h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 2) g =
        h₂.update.siteArrow k q q' g hB₂),
      ∃ (x : H.site.update.siteArrow k q q' g hBp ⟶
          H.foreignArrow k H.site.passEnd q q' (g + 1) hγ)
        (χ' : H.foreignArrow k H.site.passStart q q' (g + 1) hγ ⟶
          H.foreignArrow k H.site.passEnd q q' (g + 1) hγ)
        (_ : IsIso χ')
        (t : H.foreignArrow k H.site.passStart q q' (g + 1) hγ ⟶
          H.turn.straddledArrow k H.turn.passEnd q q' (g + 1) hβ)
        (χ : H.turn.straddledArrow k hst q q' (g + 1) hβ ⟶
          H.turn.straddledArrow k H.turn.passEnd q q' (g + 1) hβ)
        (_ : IsIso χ)
        (d : H.turn.straddledArrow k hst q q' (g + 1) hβ ⟶ H.turn.siteArrow k
          (startShift (!M.runsUp (M.point c)) (M.point c).1 (-1) q)
          (startShift (M.runsUp (M.point c)) (M.point c).1 (-1) q') (g + 1) hW₀)
        (σ : H.turn.siteArrow k (startShift (!M.runsUp (M.point c)) (M.point c).1 (-1) q)
          (startShift (M.runsUp (M.point c)) (M.point c).1 (-1) q') (g + 1) hW₀ ⟶
          H.turn.siteArrow k q q' g hW₀),
        IsFreeLift (2 * (M.point i).1) 3 x ∧ H.IsForeignChain k hγ (M.path i).length χ' ∧
        IsFreeLift (2 * (M.point i).1) 3 t ∧ H.turn.IsStraddledChain k hβ (M.path c).length χ ∧
        IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
          else 2 * M.stepLevel c 0 + 2) 3 d ∧
        IsWindowIso (2 * (M.point c).1) 3 3 σ ∧
        EqUpToUnit k 
          (eqToHom e₁ ≫ (E ≫ inv (h₂.wayFamily k q q' (g + 1) β hβ₂) ≫ θ ≫
            inv (hJ.wayFamily k q q' (g + 1) _ hμ) ≫ B) ≫ eqToHom e₀)
          (eqToHom e' ≫ (x ≫ inv χ' ≫ t ≫ inv χ ≫ d ≫ σ) ≫ eqToHom e) := by
    rintro _ rfl h₂ _ rfl hβ₂ hB₂ hcγ lγ lγ' lB θ E hθ hE e₁
    obtain ⟨x, χ', hi', t, χ, hi, d, σ, hx, hχ', ht, hχ, hd, hσ, s⟩ :=
      H.exists_bandSumDeathChain (hst := hst) (hβ := hβ) (hγ := hγ) (hW₀ := hW₀) (hBp := hBp)
        (h.isCapsCups_besideBand hc hci hmc hN hJ) hcγ ⟨_, _, hE₀⟩ ⟨_, _, hE₀'⟩ ⟨_, _, hB₀⟩
        lγ lγ' lB hE hθ hB
    exact ⟨x, χ', hi', t, χ, hi, d, σ, hx, hχ', ht, hχ, hd, hσ,
      (s.comp_right (eqToHom e)).comp_left (eqToHom e')⟩
  exact key (colour_beside (c := c) hci hmc hm' N).symm h' eγ.symm hp.capsCups ⟨_, _, hS⟩
    ⟨_, _, hD'⟩ ⟨_, _, hDp⟩ hθ hE e₁

end IsBandSite

end FoamCat.TangleMarking

end
