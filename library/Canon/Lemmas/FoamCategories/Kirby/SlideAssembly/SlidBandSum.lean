/-
The ring of a band sum at the slid component exists.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBandChain
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidGen

/-!
# The ring of a band sum exists

The state at the end of the way of the slid component and the state at the start of the way of the
other have one diagram at the cut, so a move across the band joins them.  With a birth before the
first way and a closing move after the second this is the ring of the band sum.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_turnAcross`: the moves across.
* `FoamCat.TangleMarking.IsBandSite.exists_bandSumRing`: **the ring of a band sum exists**.
* `FoamCat.TangleMarking.IsBandSite.exists_bandSumRing_chain`: **one that is a chain at the states
  of an annulus**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

namespace TangleMarking.IsBandSite

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M : TangleMarking T}

/-- **Moves across the band** join the end of one way and the start of the other, either way, where
both states have one diagram. -/
theorem exists_turnAcross {m mJ : Fin r → ℕ} {i J : Fin r} {a P₀ aJ PJ : ℕ}
    (h : M.IsBandSite m i a P₀) (hJ : M.IsBandSite mJ J aJ PJ) {q q' : ℕ → ℤ}
    (hlev : (M.point J).1 = (M.point i).1)
    (hn : M.siteStrands (Function.update mJ J (mJ J + 2)) J = M.siteStrands m i)
    (hT : ∀ g x, M.siteTower (Function.update mJ J (mJ J + 2)) J PJ q q' g x =
      M.siteTower m i P₀ q q' g x)
    {μ β W : List PlanarPiece} (hWJ : M.IsSiteWord (Function.update mJ J (mJ J + 2)) J PJ W)
    (hW : M.IsSiteWord m i P₀ W)
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth' μ)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    {D₀ : Diagram (M.siteStrands (Function.update mJ J (mJ J + 2)) J)
      (M.siteStrands (Function.update mJ J (mJ J + 2)) J)}
    {D : Diagram (M.siteStrands m i) (M.siteStrands m i)}
    (hμD : HasSmoothing k _ ((M.endWord mJ J aJ PJ μ).map
      (move (M.siteOffset (Function.update mJ J (mJ J + 2)) J PJ))) D₀ 0) (eD : HEq D₀ D)
    (hE : HasSmoothing k _ ((M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀))) D 0)
    (g : ℤ) :
    (∃ θ : hJ.passArrow k hJ.passEnd q q' g hμ ⟶ h.passArrow k h.passStart q q' g hβ,
      IsStageMove (2 * (M.point J).1) _ _ (hJ.towerAfter_passTower hJ.passEnd hμ q q' g)
        (h.towerAfter_passTower h.passStart hβ q q' g) θ) ∧
    ∃ θ : h.passArrow k h.passStart q q' g hβ ⟶ hJ.passArrow k hJ.passEnd q q' g hμ,
      IsStageMove (2 * (M.point J).1) _ _ (h.towerAfter_passTower h.passStart hβ q q' g)
        (hJ.towerAfter_passTower hJ.passEnd hμ q q' g) θ := by
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, hpost, e, e', p, p', eh, eq, eS, eS'⟩ :=
    hJ.exists_cutPair hJ.passEnd _ (M.reachedMultiplicity_end mJ J) (M.endWord mJ J aJ PJ) q q'
      (hJ.endWin q q') (g := g) (g₁ := g) hWJ hμ
  obtain ⟨pre₁, post₁, C, C', hl₁, hlC, hlC', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ := h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i)
      (M.startWord m i a P₀) q q' (h.startWin q q') (g := g) (g₁ := g) hW hβ
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans ((hT g W).trans eT))
    (hl.trans ((congrArg (2 * ·) hlev).trans hl₁.symm))
  obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (hlB.trans hlC.symm)
  have move_congr : ∀ {n n' : ℕ} {x : List PlanarPiece} {E : Diagram n n} {E' : Diagram n' n'},
      n = n' → HEq E E' → HasSmoothing k n x E 0 → IsPlanarWord n n x →
      HasSmoothing k n' x E' 0 ∧ IsPlanarWord n' n' x := by
    rintro n _ x E E' rfl eE hx px
    exact ⟨eq_of_heq eE ▸ hx, px⟩
  obtain ⟨hs, ps⟩ := move_congr hn eD (e'.symm ▸ hμD) p'
  exact ⟨exists_localMove_planar (hS := hJ.towerAfter_passTower hJ.passEnd hμ q q' g)
      (hS' := h.towerAfter_passTower h.passStart hβ q q' g) eS' eT' hl hlB' hlC' hpre₁ hpost₁ ps
      p₁' hs (v₁'.symm ▸ hE) (isApart_birth D 0 0) (eh.symm.trans eh₁) (by push_cast; omega),
    exists_localMove_planar (hS := h.towerAfter_passTower h.passStart hβ q q' g)
      (hS' := hJ.towerAfter_passTower hJ.passEnd hμ q q' g) eT' eS' hl hlC' hlB' hpre₁ hpost₁ p₁'
      ps (v₁'.symm ▸ hE) hs (isApart_birth D 0 0) (eh₁.symm.trans eh) (by push_cast; omega)⟩

variable {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a₁ P₀ w j N : ℕ}
  (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (hm' : m' = Function.update m c (w + 2)) (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2)) {q q' : ℕ → ℤ}

include h hw hc hci hmc hm' h₁ hw₁

/-- **Rings of band sums exist.** -/
theorem exists_bandSumRing (hj : j ≤ w) (hN : w ≤ N) (g : ℤ) :
    ∃ F : h.bandArrow hw k q q' N w g ⟶ h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g,
      h.IsBandSumRing k hw h₁ hw₁ (c := c) q q' j N F := by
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
      q q' (hJ.startWin q q') (g := g) (g₁ := g - 1) hW hμ
  obtain ⟨mb, hmb⟩ := exists_localMove_planar (hS := hJ.towerAfter_siteTower q q' g hW)
    (hS' := hJ.towerAfter_passTower hJ.passStart hμ q q' (g - 1)) eS eS' hl hlB hlB' hpre hpost
    p p' (e.symm ▸ hE) (e'.symm ▸ hE') (isApart_birth E 0 1) eh (by push_cast; omega)
  obtain ⟨⟨θ, hθ⟩, -⟩ := h'.exists_turnAcross hJ (q := q) (q' := q') hlev
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC])
    (fun g x => by rw [(siteTower_beside hc _ g x).1, eC]) hWJ hT hμ hp.planar hB₀
    (heq_of_hasSmoothing (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC])
      (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, eC]) hB₀' hD)
    hS (g - 1)
  obtain ⟨pre₁, post₁, C, C', hl₁, hlC, hlC', hpre₁, hpost₁, v₁, v₁', p₁, p₁', eh₁, eq₁, eT,
    eT'⟩ := h'.exists_cutPair h'.passEnd _ (M.reachedMultiplicity_end _ i) (M.endWord _ i _ P₀)
      q q' (h'.endWin q q') (g := g) (g₁ := g - 1) hBp hp.planar
  obtain ⟨mc, hC⟩ := exists_localMove_planar
    (hS := h'.towerAfter_passTower h'.passEnd hp.planar q q' (g - 1))
    (hS' := h'.update.towerAfter_siteTower q q' g hBp) eT' eT hl₁ hlC' hlC hpre₁ hpost₁
    p₁' p₁ (v₁'.symm ▸ hD') (v₁.symm ▸ hDp) hap eh₁.symm (by omega)
  have e₀ : h.bandArrow hw k q q' N (j + o) g = hJ.siteArrow k q q' g hW :=
    towerArrow_congr (siteTower_beside hc _ g _).1.symm _ _
  have e₁ : h'.update.siteArrow k q q' g hBp =
      h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 2) g :=
    towerArrow_congr (by rw [Function.update_idem, Function.update_self]) _ _
  exact ⟨_, hJ, h', hW, hμ, hp.planar, hBp, e₀, e₁, mb, θ, mc, hmb, hθ, hC, rfl⟩

omit h₁ hw hw₁ hm' in
/-- The band beside the waiting cup, with the turn of the cup, is the band of all caps continued. -/
theorem ringWord_detourBand (hj : j ≤ w) {A b : ℕ}
    (H : M.IsForeignSite (Function.update m i N) i c A b P₀)
    (hb : b = M.ringPlace c P₀ j 0 (w - j)) :
    M.ringWord (Function.update m i N) c b P₀ (M.detourBand (Function.update m i N) i c P₀) =
      slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i)) N w j := by
  have ep := h.markPlace_beside hc hci hmc rfl H.turn hb hj
  have ec : Function.update m i N c = w := by simp [hci, hmc]
  rw [ec] at ep
  simp only [ringWord, detourBand, slidContinued, ec, bandStart, Function.update_self, H.dir]
  cases hu : M.runsUp (M.point i) <;>
    simp only [H.dir, hu, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      at ep ⊢ <;>
    simp [ep, decide_eq_true_eq]

omit h₁ hw hw₁ hm' in
/-- The band of all caps with the turn of the slid component is caps followed by cups. -/
theorem isCapsCups_besideBand (hN : w ≤ N) {b : ℕ}
    (hJ : M.IsBandSite (Function.update m i N) c b P₀) :
    IsCapsCups hJ.siteWidth
      (M.ringWord (Function.update m i N) c b P₀ (M.levelBand i P₀ N w w)) := by
  obtain ⟨n, f₁, -, -, en⟩ := hJ.exists_siteWidth
  obtain ⟨e₁, -, -, -⟩ := h.besideWidths hc hci hmc hJ
  have hp := hJ.planar_ringWord (β := M.levelBand i P₀ N w w) (by
    rw [← en, show n = N + w by omega, levelBand, if_pos ⟨hN, le_rfl⟩]
    refine isPlanarWord_bandWord ?_
    simp only [bandStart]
    split_ifs <;> omega)
  have hcr := hp.crossings
  have hf := hp.fits
  rw [ringWord, levelBand, if_pos (⟨hN, le_rfl⟩ : w ≤ N ∧ w ≤ w)] at hf hcr ⊢
  set s := M.bandStart i P₀ N w w
  have hu := forall_cap_map_move (forall_cap_nestedCaps w) s
  have hv := forall_cup_map_move (forall_cup_nestedCups w) s
  cases hr : M.runsUp (M.point c) <;>
    simp only [hr, Bool.false_eq_true, if_false, if_true, bandWord, List.map_append] at hf hcr ⊢
  · refine ⟨hcr, .cap _ :: (nestedCaps w).map (move s), _, ?_, hv, by simpa using hf,
      WordMove.of_eq (by simp)⟩
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    exacts [⟨_, rfl⟩, hu p hp]
  · refine ⟨hcr, _, (nestedCups w).map (move s) ++ [.cup _], hu, ?_,
      by simpa [List.append_assoc] using hf, WordMove.of_eq (by simp)⟩
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    exacts [hv p hp, ⟨_, by simpa using hp⟩]

/-- **A ring of a band sum is a chain at the states of an annulus**: a shift, a birth in the first
window, a chain, a map at the cut, a chain and a map at the cut. -/
theorem exists_bandSumRing_chain (hj : j ≤ w) (hN : w ≤ N) {A b : ℕ}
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
    (e : h.bandArrow hw k q q' N w g = H.turn.siteArrow k q q' g hW₀)
    (e' : H.site.update.siteArrow k q q' g hBp = h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g)
    (hst : IsPassState (M.path c).length 1 false) :
    ∃ F, h.IsBandSumRing k hw h₁ hw₁ (c := c) q q' j N F ∧
    ∃ (σ : H.turn.siteArrow k q q' g hW₀ ⟶ H.turn.siteArrow k
        (startShift (!M.runsUp (M.point c)) (M.point c).1 1 q)
        (startShift (M.runsUp (M.point c)) (M.point c).1 1 q') (g - 1) hW₀)
      (b' : H.turn.siteArrow k (startShift (!M.runsUp (M.point c)) (M.point c).1 1 q)
        (startShift (M.runsUp (M.point c)) (M.point c).1 1 q') (g - 1) hW₀ ⟶
        H.turn.straddledArrow k hst q q' (g - 1) hβ)
      (χ : H.turn.straddledArrow k hst q q' (g - 1) hβ ⟶
        H.turn.straddledArrow k H.turn.passEnd q q' (g - 1) hβ)
      (t : H.turn.straddledArrow k H.turn.passEnd q q' (g - 1) hβ ⟶
        H.foreignArrow k H.site.passStart q q' (g - 1) hγ)
      (χ' : H.foreignArrow k H.site.passStart q q' (g - 1) hγ ⟶
        H.foreignArrow k H.site.passEnd q q' (g - 1) hγ)
      (x : H.foreignArrow k H.site.passEnd q q' (g - 1) hγ ⟶
        H.site.update.siteArrow k q q' g hBp),
      IsWindowIso (2 * (M.point c).1) 3 3 σ ∧
      IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
        else 2 * M.stepLevel c 0 + 2) 3 b' ∧
      H.turn.IsStraddledChain k hβ (M.path c).length χ ∧ IsFreeLift (2 * (M.point i).1) 3 t ∧
      H.IsForeignChain k hγ (M.path i).length χ' ∧ IsFreeLift (2 * (M.point i).1) 3 x ∧
      EqUpToUnit k F (eqToHom e ≫ (σ ≫ b' ≫ χ ≫ t ≫ χ' ≫ x) ≫ eqToHom e') := by
  obtain ⟨F, hF⟩ := h.exists_bandSumRing hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q')
    hj hN g
  refine ⟨F, hF, ?_⟩
  obtain ⟨hJ, h', hW, hμ, hβ', hBp', e₀, e₁, B, θ, E, hB, hθ, hE, rfl⟩ := hF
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
      {θ : hJ.passArrow k hJ.passEnd q q' (g - 1) hμ ⟶
        h₂.passArrow k h₂.passStart q q' (g - 1) hβ₂}
      {E : h₂.passArrow k h₂.passEnd q q' (g - 1) hβ₂ ⟶ h₂.update.siteArrow k q q' g hB₂}
      (_ : IsStageMove (2 * (M.point c).1) _ _ (hJ.towerAfter_passTower hJ.passEnd hμ q q' (g - 1))
        (h₂.towerAfter_passTower h₂.passStart hβ₂ q q' (g - 1)) θ)
      (_ : IsStageMove (2 * (M.point i).1) _ _
        (h₂.towerAfter_passTower h₂.passEnd hβ₂ q q' (g - 1))
        (h₂.update.towerAfter_siteTower q q' g hB₂) E)
      (e₁ : h₂.update.siteArrow k q q' g hB₂ =
        h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 2) g),
      ∃ (σ : H.turn.siteArrow k q q' g hW₀ ⟶ H.turn.siteArrow k
          (startShift (!M.runsUp (M.point c)) (M.point c).1 1 q)
          (startShift (M.runsUp (M.point c)) (M.point c).1 1 q') (g - 1) hW₀)
        (b' : H.turn.siteArrow k (startShift (!M.runsUp (M.point c)) (M.point c).1 1 q)
          (startShift (M.runsUp (M.point c)) (M.point c).1 1 q') (g - 1) hW₀ ⟶
          H.turn.straddledArrow k hst q q' (g - 1) hβ)
        (χ : H.turn.straddledArrow k hst q q' (g - 1) hβ ⟶
          H.turn.straddledArrow k H.turn.passEnd q q' (g - 1) hβ)
        (t : H.turn.straddledArrow k H.turn.passEnd q q' (g - 1) hβ ⟶
          H.foreignArrow k H.site.passStart q q' (g - 1) hγ)
        (χ' : H.foreignArrow k H.site.passStart q q' (g - 1) hγ ⟶
          H.foreignArrow k H.site.passEnd q q' (g - 1) hγ)
        (x : H.foreignArrow k H.site.passEnd q q' (g - 1) hγ ⟶
          H.site.update.siteArrow k q q' g hBp),
        IsWindowIso (2 * (M.point c).1) 3 3 σ ∧
        IsFreeLift (if M.stepLevel c 0 < (M.point c).1 then 2 * M.stepLevel c 0
          else 2 * M.stepLevel c 0 + 2) 3 b' ∧
        H.turn.IsStraddledChain k hβ (M.path c).length χ ∧ IsFreeLift (2 * (M.point i).1) 3 t ∧
        H.IsForeignChain k hγ (M.path i).length χ' ∧ IsFreeLift (2 * (M.point i).1) 3 x ∧
      EqUpToUnit k
        (eqToHom e₀ ≫ (B ≫ hJ.wayFamily k q q' (g - 1) _ hμ ≫ θ ≫
          h₂.wayFamily k q q' (g - 1) β hβ₂ ≫ E) ≫ eqToHom e₁)
        (eqToHom e ≫ (σ ≫ b' ≫ χ ≫ t ≫ χ' ≫ x) ≫ eqToHom e') := by
    rintro _ rfl h₂ _ rfl hβ₂ hB₂ hcγ lγ lγ' lB θ E hθ hE e₁
    obtain ⟨σ, b', χ, t, χ', x, hσ, hb, hχ, ht, hχ', hx, s⟩ := H.exists_bandSumChain (hst := hst)
      (hβ := hβ) (hγ := hγ) (hW₀ := hW₀) (hBp := hBp)
      (h.isCapsCups_besideBand hc hci hmc hN hJ) hcγ ⟨_, _, hE₀⟩ ⟨_, _, hE₀'⟩ ⟨_, _, hB₀⟩
      lγ lγ' lB hB hθ hE
    exact ⟨σ, b', χ, t, χ', x, hσ, hb, hχ, ht, hχ', hx,
      (s.comp_right (eqToHom e')).comp_left (eqToHom e)⟩
  exact key (colour_beside (c := c) hci hmc hm' N).symm h' eγ.symm hp.capsCups ⟨_, _, hS⟩
    ⟨_, _, hD'⟩ ⟨_, _, hDp⟩ hθ hE e₁

end TangleMarking.IsBandSite

end FoamCat

end
