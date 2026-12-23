/-
The steps by which a cap of the slid component passes the saddles back.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBridgeDeaths
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidSites
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBeside

/-!
# The steps of a cap at the slid component

At a site with `w + 2` parallels beside the `N` of the component a step takes the band of
`p + o + 1` caps past two more parallels to the band of `p + o` caps in the cable with `w` parallels
beside: a bridge death to the band with the turnback in it, then the ring of the component beside
closed.  Steps pass the saddles back, the first is a saddle out, a ring of the component closed and
a ring of the one beside closed, and the last before the cap of the sum is the last saddle back.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsSlidStep`: the steps.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_slidStep`: they exist.
* `FoamCat.TangleMarking.IsBandSite.IsSlidStep.eqUpToUnit_saddle`: they pass the saddles back.
* `FoamCat.TangleMarking.IsBandSite.IsSlidStep.eqUpToUnit_zero`: the first step.
* `FoamCat.TangleMarking.IsBandSite.IsSlidStep.eqUpToUnit_top`: the last step.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ w p o : ℕ} {left : Bool} (h : M.IsBandSite m i a P₀)
  {c : Fin r} {mJ : Fin r → ℕ} {aJ : ℕ} (hJ : M.IsBandSite mJ c aJ P₀)
  {k : Type} [Field k] {q q' : ℕ → ℤ}

/-- **A step**: a bridge death to the band with the turnback in it and the ring of the component
beside, closed there. -/
def IsSlidStep (left : Bool) (w p o : ℕ) {g g₁ : ℤ} {Bt W₀ : List PlanarPiece}
    (hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt)
    (hW₀ : M.IsSiteWord mJ c P₀ W₀)
    (f : h.update.siteArrow k q q' g hBt ⟶ hJ.siteArrow k q q' g₁ hW₀) : Prop :=
  ∃ (hW : M.IsSiteWord m i P₀ (slidTurn left (m i) w p o))
    (hβ : IsPlanarWord h.siteWidth h.siteWidth'
      (slidBridge left (M.runsUp (M.point i)) (m i) w p o))
    (hWJ : M.IsSiteWord (Function.update mJ c (mJ c + 2)) c P₀ (slidTurn left (m i) w p o))
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth' (M.ringWord mJ c aJ P₀ W₀))
    (eX : h.siteArrow k q q' g₁ hW = hJ.update.siteArrow k q q' g₁ hWJ)
    (fb : h.update.siteArrow k q q' g hBt ⟶ h.siteArrow k q q' g₁ hW)
    (fJ : hJ.update.siteArrow k q q' g₁ hWJ ⟶ hJ.siteArrow k q q' g₁ hW₀),
    h.IsBridgeDeath hBt hβ hW fb ∧ hJ.IsRingDeath hW₀ hμ hWJ fJ ∧ f = fb ≫ eqToHom eX ≫ fJ

variable (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some (w + 2))
  (hl : decide ((M.point i).2 = P₀) = left) (hc : M.point c = ((M.point i).1, M.besidePlace i P₀))
  (hwJ : (M.siteLevel mJ c)[M.besidePlace c P₀]? = some (m i)) (hmJ : mJ c = w)
  (em : Function.update mJ c (mJ c + 2) = m) (haJ : aJ = M.ringPlace c P₀ p 0 (w - p))
  (ha : a = M.ringPlace i P₀ p 0 (m i - p))

include hc em in
/-- The two bundles past the turnback are those of the component. -/
theorem beside_ends (β : List PlanarPiece) (g : ℤ) :
    M.siteTower (Function.update mJ c (mJ c + 2)) c P₀ q q' g β = M.siteTower m i P₀ q q' g β ∧
      M.siteOffset (Function.update mJ c (mJ c + 2)) c P₀ = M.siteOffset m i P₀ ∧
      M.siteStrands (Function.update mJ c (mJ c + 2)) c = M.siteStrands m i := by
  rw [em]
  exact siteTower_beside hc m g β

include h hJ hw hl hc hwJ hmJ em haJ ha

omit hJ hw hwJ hmJ haJ ha in
/-- The component beside has a site in the cable with two parallels fewer. -/
theorem narrow : ∃ (_ : M.IsBandSite mJ i 0 P₀), c ≠ i ∧ Function.update mJ i (m i) = mJ := by
  have hci : c ≠ i := by
    rintro rfl
    have := congrArg Prod.snd hc
    simp only [besidePlace] at this
    rcases h.mark with e | e <;> simp [e] at this
  refine ⟨⟨Nat.zero_le _, h.pos, h.lt, h.inRange, h.mark, h.off⟩, hci, ?_⟩
  rw [← congrFun em i, Function.update_of_ne hci.symm, Function.update_eq_self]

omit hw hwJ ha in
/-- **The smoothings of a ring beside at a step.** -/
theorem exists_smoothings_step (hN : p + o ≤ m i) (hw' : p + o ≤ w) :
    let m₂ := Function.update mJ c (mJ c + 2)
    let μ := M.ringWord mJ c aJ P₀ (M.levelBand i P₀ (m i) w (p + o))
    ∃ (E : Diagram (M.siteStrands mJ c) (M.siteStrands mJ c))
      (D Dt : Diagram (M.siteStrands m₂ c) (M.siteStrands m₂ c)),
      HasSmoothing k _ ((M.levelBand i P₀ (m i) w (p + o)).map
        (move (M.siteOffset mJ c P₀))) E 0 ∧
      HasSmoothing k _ ((M.startWord mJ c aJ P₀ μ).map (move (M.siteOffset mJ c P₀))) E 1 ∧
      HasSmoothing k _ ((M.endWord mJ c aJ P₀ μ).map (move (M.siteOffset m₂ c P₀))) D 0 ∧
      HasSmoothing k _ ((slidTurn left (m i) w p (o + 1)).map
        (move (M.siteOffset m₂ c P₀))) D 0 ∧
      HasSmoothing k _ ((slidTurn left (m i) w p o).map (move (M.siteOffset m₂ c P₀))) Dt 0 ∧
      IsApart (-1) D 0 Dt 0 := by
  obtain ⟨h₀, hci, e⟩ := h.narrow hl hc em
  have F := h₀.exists_smoothings_besideRing hc hci hmJ hl (N := m i) (b := aJ)
    (by rwa [e]) k haJ hN hw'
  rwa [e] at F

omit h hc hl hw haJ ha em in
/-- The words of the rings beside at the steps fit on the bundles. -/
theorem planar_slidRing (hN : p + o ≤ m i) (hw' : p + o ≤ w) :
    IsPlanarWord hJ.siteWidth hJ.siteWidth'
      (M.ringWord mJ c aJ P₀ (M.levelBand i P₀ (m i) w (p + o))) := by
  refine hJ.planar_ringWord ?_
  obtain ⟨-, eb⟩ := hJ.bundles_colour hwJ w
  rw [show Function.update mJ c w = mJ by rw [← hmJ, Function.update_eq_self]] at eb
  rw [eb, levelBand, if_pos ⟨hN, hw'⟩]
  refine isPlanarWord_bandWord ?_
  simp only [bandStart]
  split_ifs <;> omega

variable {Bt W₀ : List PlanarPiece} {g g₁ : ℤ}
  {hBt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bt}
  {hW₀ : M.IsSiteWord mJ c P₀ W₀}

/-- **Steps exist.** -/
theorem exists_slidStep (hN : p + o ≤ m i) (hw' : p + o ≤ w)
    (eBt : Bt = M.levelBand i P₀ (m i + 2) (w + 2) (p + o + 1))
    (eW₀ : W₀ = M.levelBand i P₀ (m i) w (p + o)) (hg : g - g₁ = -1) :
    ∃ f : h.update.siteArrow k q q' g hBt ⟶ hJ.siteArrow k q q' g₁ hW₀,
      h.IsSlidStep hJ left w p o hBt hW₀ f := by
  subst eBt eW₀
  obtain ⟨D, hD, hE⟩ := h.exists_smoothing_start k hw hl (o := o) ha (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨D', Db, hD', hDb, hap, -⟩ := h.exists_smoothings_end k hw hl (o := o) ha (by omega)
    (by omega) (by omega) (by omega)
  have hβ : IsPlanarWord h.siteWidth h.siteWidth'
      (slidBridge left (M.runsUp (M.point i)) (m i) w p o) := by
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · exact (h.isApartPair_ring_siteBridge k hw hl ha (by omega) (by omega)).planar₁
    · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
      exact (h.isApartPair_siteBridge k hw (by omega) (by omega)).planar₁
  have hW := h.isSiteWord_slidTurn hw (left := left) (o := o) (show p ≤ m i by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨fb, hfb⟩ := h.exists_bridgeDeath (q := q) (q' := q') (hW := hW) (hBt := hBt) hβ hD hE
    hD' hDb hap.symm hg
  have hμ := planar_slidRing hJ hwJ hmJ hN hw'
  have hWJ : M.IsSiteWord (Function.update mJ c (mJ c + 2)) c P₀ (slidTurn left (m i) w p o) :=
    isSiteWord_beside hc (em.symm ▸ hW)
  obtain ⟨E, De, Dw, hE₀, hE₁, hDe, -, hDw, hap'⟩ :=
    h.exists_smoothings_step hJ (k := k) hl hc hmJ em haJ hN hw'
  obtain ⟨fJ, hfJ⟩ := hJ.exists_ringDeath (q := q) (q' := q') (g := g₁) (hβ := hW₀) (hβ' := hμ)
    (hW := hWJ) hE₀ hE₁ hDw hDe hap'
  exact ⟨_, hW, hβ, hWJ, hμ, towerArrow_congr (beside_ends hc em _ _).1.symm _ _, fb, fJ, hfb, hfJ,
    rfl⟩

omit h hJ hwJ in
variable {h : M.IsBandSite m i a P₀} {hJ : M.IsBandSite mJ c aJ P₀} in
/-- **Steps pass a saddle back.** -/
theorem IsSlidStep.eqUpToUnit_saddle {Bp W₁ : List PlanarPiece} {g₀ : ℤ}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp}
    {hW₁ : M.IsSiteWord mJ c P₀ W₁} (hN : p + o + 1 ≤ m i) (hw' : p + o + 1 ≤ w)
    (eBt : Bt = M.levelBand i P₀ (m i + 2) (w + 2) (p + o + 1))
    (eBp : Bp = M.levelBand i P₀ (m i + 2) (w + 2) (p + o + 2))
    (eW₀ : W₀ = M.levelBand i P₀ (m i) w (p + o))
    (eW₁ : W₁ = M.levelBand i P₀ (m i) w (p + o + 1))
    (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {VJ : siteStage k g₁ hW₀ ⟶ siteStage k g₀ hW₁}
    {RJ : hJ.siteArrow k q q' g₁ hW₀ ⟶ hJ.siteArrow k q q' g₀ hW₁}
    (hVJ : VJ ≠ 0) (hRJ : IsLift (2 * (M.point c).1 + 1) VJ RJ)
    {f : h.update.siteArrow k q q' g hBt ⟶ hJ.siteArrow k q q' g₁ hW₀}
    {f₁ : h.update.siteArrow k q q' g₁ hBp ⟶ hJ.siteArrow k q q' g₀ hW₁}
    (hf : h.IsSlidStep hJ left w p o hBt hW₀ f)
    (hf₁ : h.IsSlidStep hJ left w p (o + 1) hBp hW₁ f₁) :
    EqUpToUnit k (R ≫ f₁) (f ≫ RJ) := by
  subst eBt eBp eW₀ eW₁
  obtain ⟨hW, hβ, hWJ, hμ, eX, fb, fJ, hfb, hfJ, rfl⟩ := hf
  obtain ⟨hW', hβ', hWJ', hμ', eX', fb', fJ', hfb', hfJ', rfl⟩ := hf₁
  obtain ⟨D, hD, hE⟩ := h.exists_smoothing_start k hw hl (o := o) ha (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨D₁, hD₁, hE₁⟩ := h.exists_smoothing_start k hw hl (o := o + 1) ha (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨E, Db, hEo, hDb, -, -⟩ := h.exists_smoothings_end k hw hl (o := o) ha (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨E₁, Db₁, hE₁o, hDb₁, -, hne⟩ := h.exists_smoothings_end k hw hl (o := o + 1) ha
    (by omega) (by omega) (by omega) (by omega)
  rw [show p + (o + 1) + 1 = p + o + 2 by omega] at hDb₁
  rw [show p + (o + 1) = p + o + 1 by omega] at hne
  obtain ⟨S, S', hS, hS', hap⟩ := h.exists_smoothings_slidTurn k hw (left := left) (j := p)
    (o := o) (by omega) (by omega)
  have ht : IsTopPair (planarObj k hW g₁) (planarObj k hW' g₀) :=
    isTopPair_planarObj hS hS' hap hg₁
  obtain ⟨Rw, hRw⟩ := h.exists_siteLift (q := q) (q' := q') (topClass 0 ht)
  have e₁ : EqUpToUnit k (R ≫ fb') (fb ≫ Rw) :=
    IsBridgeDeath.eqUpToUnit_saddle (h.isApartPair_siteBridge k hw (left := left) (by omega)
      (by omega)) hD hE hD₁ hE₁ hE₁o hEo hDb₁ hDb (fun e => hne hDb e.symm) hg hg₁ hV hR
      (topClass_ne_zero 0 ht) hRw hfb hfb'
  obtain ⟨F, J', J, hF, hF', hJs', -, hJs, -⟩ := h.exists_smoothings_step hJ (k := k) hl hc
    hmJ em haJ (show p + o ≤ m i by omega) (show p + o ≤ w by omega)
  obtain ⟨F₁, J₁', J₁, hF₁, hF₁', hJs₁', -, hJs₁, -⟩ := h.exists_smoothings_step hJ (k := k) hl hc
    hmJ em haJ (o := o + 1) (by omega) (by omega)
  rw [show p + (o + 1) = p + o + 1 by omega] at hJs₁' hF₁ hF₁'
  obtain ⟨eT, eo, es⟩ := beside_ends (q := q) (q' := q') hc em
    (slidTurn left (m i) w p o) g₁
  obtain ⟨eT', -, -⟩ := beside_ends (q := q) (q' := q') hc em
    (slidTurn left (m i) w p (o + 1)) g₀
  obtain ⟨h₀, hci, e⟩ := h.narrow hl hc em
  have hne' : J ≠ J₁' := by
    have key : ∀ mm : Fin r → ℕ, mm = Function.update mJ i (m i) → M.IsBandSite mm c aJ P₀ →
        ∀ {A B : Diagram (M.siteStrands (Function.update mm c (mm c + 2)) c)
          (M.siteStrands (Function.update mm c (mm c + 2)) c)},
        HasSmoothing k _ ((slidTurn left (m i) w p o).map
          (move (M.siteOffset (Function.update mm c (mm c + 2)) c P₀))) A 0 →
        HasSmoothing k _ ((M.endWord mm c aJ P₀ (M.ringWord mm c aJ P₀
          (M.levelBand i P₀ (m i) w (p + o + 1)))).map
            (move (M.siteOffset (Function.update mm c (mm c + 2)) c P₀))) B 0 → A ≠ B := by
      rintro _ rfl hh A B hA hB
      exact (h₀.ne_besideRing hc hci hmJ hl hh k haJ hN hw' hB hA).symm
    exact key mJ e.symm hJ hJs hJs₁'
  have hpJ : IsApartPair k hJ.siteWidth hJ.siteWidth'
      (M.ringWord mJ c aJ P₀ (M.levelBand i P₀ (m i) w (p + o)))
      (M.ringWord mJ c aJ P₀ (M.levelBand i P₀ (m i) w (p + o + 1))) (-1) := by
    have key : ∀ (mm : Fin r → ℕ), mm = Function.update mJ i (m i) →
        ∀ hh : M.IsBandSite mm c aJ P₀, IsApartPair k hh.siteWidth hh.siteWidth'
          (M.ringWord mm c aJ P₀ (M.levelBand i P₀ (m i) w (p + o)))
          (M.ringWord mm c aJ P₀ (M.levelBand i P₀ (m i) w (p + o + 1))) (-1) := by
      rintro _ rfl hh
      exact (h₀.isApartPair_besideRing hc hci hmJ hh k hN hw').swap
    exact key mJ e.symm hJ
  have htJ : IsTopPair (planarObj k hWJ g₁) (planarObj k hWJ' g₀) := by
    have key : ∀ {z off : ℕ} (p₁ : IsPlanarWord z z ((slidTurn left (m i) w p o).map (move off)))
        (p₂ : IsPlanarWord z z ((slidTurn left (m i) w p (o + 1)).map (move off))),
        z = M.siteStrands m i → off = M.siteOffset m i P₀ →
        IsTopPair (planarObj k p₁ g₁) (planarObj k p₂ g₀) := by
      rintro _ _ p₁ p₂ rfl rfl
      exact ht
    exact key hWJ hWJ' es eo
  obtain ⟨Rw', hRw'⟩ := hJ.update.exists_siteLift (q := q) (q' := q') (topClass 0 htJ)
  have e₂ : EqUpToUnit k (fJ ≫ RJ) (Rw' ≫ fJ') :=
    IsRingDeath.eqUpToUnit_saddle hJ hF hF₁ hF' hF₁'
      hpJ hJs' hJs₁' hJs hJs₁ hg₁ hVJ hRJ
      (topClass_ne_zero 0 htJ) hRw' hne' hfJ hfJ'
  have eR : Rw ≫ eqToHom eX' = eqToHom eX ≫ Rw' :=
    IsLift.eq_topClass_congr es.symm (by rw [hc]) (by rw [eo]) (by rw [eo]) eT.symm eT'.symm
      hRw hRw'
  have k₁ := e₁.comp_right (eqToHom eX' ≫ fJ')
  have k₂ := e₂.symm.comp_left (fb ≫ eqToHom eX)
  simp only [Category.assoc, reassoc_of% eR] at k₁ k₂ ⊢
  exact k₁.trans k₂

omit h hJ hwJ in
variable {h : M.IsBandSite m i a P₀} {hJ : M.IsBandSite mJ c aJ P₀} in
/-- **The first step** is a saddle back, the ring of the component closed and the ring beside
closed. -/
theorem IsSlidStep.eqUpToUnit_zero {Bp W : List PlanarPiece}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp} (hN : p ≤ m i) (hp : p ≤ w)
    (eBt : Bt = M.levelBand i P₀ (m i + 2) (w + 2) (p + 1))
    (eBp : Bp = M.levelBand i P₀ (m i + 2) (w + 2) p)
    (eW : W = M.levelBand i P₀ (m i) (w + 2) p) (eW₀ : W₀ = M.levelBand i P₀ (m i) w p)
    (hg : g - g₁ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R) {hW : M.IsSiteWord m i P₀ W}
    {hμi : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ W)}
    {fi : h.update.siteArrow k q q' g₁ hBp ⟶ h.siteArrow k q q' g₁ hW}
    (hfi : h.IsRingDeath hW hμi hBp fi)
    {hWJ : M.IsSiteWord (Function.update mJ c (mJ c + 2)) c P₀ W}
    {hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth' (M.ringWord mJ c aJ P₀ W₀)}
    {fJ : hJ.update.siteArrow k q q' g₁ hWJ ⟶ hJ.siteArrow k q q' g₁ hW₀}
    (hfJ : hJ.IsRingDeath hW₀ hμ hWJ fJ)
    (eX : h.siteArrow k q q' g₁ hW = hJ.update.siteArrow k q q' g₁ hWJ)
    {f : h.update.siteArrow k q q' g hBt ⟶ hJ.siteArrow k q q' g₁ hW₀}
    (hf : h.IsSlidStep hJ left w p 0 hBt hW₀ f) :
    EqUpToUnit k f (R ≫ fi ≫ eqToHom eX ≫ fJ) := by
  have eS : W = slidTurn left (m i) w p 0 := by
    rw [eW, levelBand, if_pos ⟨hN, by omega⟩, bandStart, slidTurn_zero, ← hl]
    simp
  subst eS eBt eBp eW₀
  obtain ⟨hW', hβ, hWJ', hμ', eX', fb, fJ', hfb, hfJ', rfl⟩ := hf
  have hp₀ := h.isApartPair_ring_siteBridge k hw hl ha hN hp
  rw [← eW] at hp₀
  obtain ⟨D, hD, hE⟩ := h.exists_smoothing_start k hw hl (o := 0) ha hN hp (by omega) (by omega)
  obtain ⟨D₁, Db, hD₁, hDb, -, -⟩ := h.exists_smoothings_end k hw hl (o := 0) ha hN hp (by omega)
    (by omega)
  have eP : M.ringPlace i P₀ p 0 (m i - p) = a := ha.symm
  have facts := h.exists_smoothings_levelRingAt (k := k) hw
    (N := m i) (show p ≤ w + 2 by omega) (show 0 + (m i - p) + p = m i by omega) eP
  have hne := fun A B => h.ne_levelBand_of_endWord hw (k := k) (N := m i)
    (show p ≤ w + 2 by omega) (show p + 1 ≤ w + 2 by omega) le_rfl
    (show 0 + (m i - p) + p = m i by omega) eP (D := A) (D' := B)
  generalize e₀ : Function.update m i (m i) = m₀ at facts hne
  rw [Function.update_eq_self] at e₀
  subst e₀
  rw [← eW] at facts hne
  obtain ⟨E₀, D₂, Dp, hE₀, hE₀', hD₂, hDp⟩ := facts
  obtain ⟨rfl, -⟩ := hE₀.unique hD
  have e₁ : EqUpToUnit k fb (R ≫ fi) :=
    IsBridgeDeath.eqUpToUnit_ringDeath hp₀ hE₀ hE₀' hE hD₂ hD₁ hDp hDb (hne _ _ hD₂ hDb).symm
      hg hV hR hfi hfb
  obtain ⟨F, De, Dw, hF, hF', hDe, -, hDw, -⟩ := h.exists_smoothings_step hJ (k := k) hl hc
    hmJ em haJ (o := 0) hN hp
  have e₂ : EqUpToUnit k fJ' fJ :=
    hJ.eqUpToUnit_ringDeath ⟨_, _, hF⟩ ⟨_, _, hF'⟩ ⟨_, _, hDw⟩ ⟨_, _, hDe⟩ hfJ' hfJ
  have k₁ := e₁.comp_right (eqToHom eX' ≫ fJ')
  have k₂ := e₂.comp_left (R ≫ fi ≫ eqToHom eX')
  simp only [Category.assoc] at k₁ k₂ ⊢
  exact k₁.trans k₂

omit h hJ hwJ in
variable {h : M.IsBandSite m i a P₀} {hJ : M.IsBandSite mJ c aJ P₀} in
/-- **The last step before the cap of the sum**: the saddle back, out of the band of all caps,
back over both ways and closed. -/
theorem IsSlidStep.eqUpToUnit_top {Bp : List PlanarPiece} {g₀ : ℤ}
    {hBp : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Bp} (hwN : w ≤ m i) (hp : p ≤ w)
    (eBt : Bt = M.levelBand i P₀ (m i + 2) (w + 2) (w + 1))
    (eBp : Bp = M.levelBand i P₀ (m i + 2) (w + 2) (w + 2))
    (eW₀ : W₀ = M.levelBand i P₀ (m i) w w) (hg : g - g₁ = -1) (hg₁ : g₁ - g₀ = -1)
    {V : siteStage k g hBt ⟶ siteStage k g₁ hBp}
    {R : h.update.siteArrow k q q' g hBt ⟶ h.update.siteArrow k q q' g₁ hBp}
    (hV : V ≠ 0) (hR : IsLift (2 * (M.point i).1 + 1) V R)
    {hβ : IsPlanarWord h.siteWidth h.siteWidth'
      (slidContinued left (M.runsUp (M.point i)) (m i) w p)}
    {E : h.update.siteArrow k q q' g₁ hBp ⟶ h.passArrow k h.passEnd q q' g₀ hβ}
    (hE : IsStageMove (2 * (M.point i).1) _ _ (h.update.towerAfter_siteTower q q' g₁ hBp)
      (h.towerAfter_passTower h.passEnd hβ q q' g₀) E)
    {hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth' (M.ringWord mJ c aJ P₀ W₀)}
    {θ : h.passArrow k h.passStart q q' g₀ hβ ⟶ hJ.passArrow k hJ.passEnd q q' g₀ hμ}
    (hθ : IsStageMove (2 * (M.point c).1) _ _ (h.towerAfter_passTower h.passStart hβ q q' g₀)
      (hJ.towerAfter_passTower hJ.passEnd hμ q q' g₀) θ)
    {B : hJ.passArrow k hJ.passStart q q' g₀ hμ ⟶ hJ.siteArrow k q q' g₁ hW₀}
    (hB : IsStageMove (2 * (M.point c).1) _ _ (hJ.towerAfter_passTower hJ.passStart hμ q q' g₀)
      (hJ.towerAfter_siteTower q q' g₁ hW₀) B)
    {f : h.update.siteArrow k q q' g hBt ⟶ hJ.siteArrow k q q' g₁ hW₀}
    (hf : h.IsSlidStep hJ left w p (w - p) hBt hW₀ f) :
    EqUpToUnit k
      (R ≫ E ≫ inv (h.wayFamily k q q' g₀ _ hβ) ≫ θ ≫ inv (hJ.wayFamily k q q' g₀ _ hμ) ≫ B) f := by
  obtain ⟨o, rfl⟩ : ∃ o, w = p + o := ⟨w - p, by omega⟩
  subst eBt eBp eW₀
  obtain ⟨hW, hβ₁, hWJ, hμ', eX, fb, fJ, hfb, hfJ, rfl⟩ := hf
  obtain ⟨D, D', Db, hD, hS, hD', hDb, -, hne⟩ :=
    h.exists_smoothings_continued k hw hl (j := p) ha hwN (by omega)
  obtain ⟨D₁, hD₁, hE₁⟩ := h.exists_smoothing_start k hw hl (o := p + o - p) ha (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨D'', Dt, hD'', hDt, -, -⟩ := h.exists_smoothings_end k hw hl (o := p + o - p) ha
    (by omega) (by omega) (by omega) (by omega)
  rw [show p + (p + o - p) + 1 = p + o + 1 by omega] at hDt
  rw [show p + o + 1 - p = p + o - p + 1 by omega] at hD
  obtain ⟨F, D₀, -, hF, hF', hμD, hD₀, -, -⟩ := h.exists_smoothings_step hJ (k := k) hl hc
    hmJ em haJ (o := o) hwN le_rfl
  obtain ⟨-, eo, es⟩ := beside_ends (q := q) (q' := q') hc em [] g
  have eD : HEq D₀ D := by
    have key : ∀ {z off : ℕ} {A : Diagram z z}, z = M.siteStrands m i →
        off = M.siteOffset m i P₀ →
        HasSmoothing k z ((slidTurn left (m i) (p + o) p (o + 1)).map (move off)) A 0 →
          HEq A D := by
      rintro _ _ A rfl rfl hA
      rw [show p + o - p + 1 = o + 1 by omega] at hD
      exact heq_of_eq (hA.unique hD).1
    exact key es eo hD₀
  exact eqUpToUnit_bridgeDeath_top h hJ (by rw [hc]) es
    (fun g x => (beside_ends hc em x g).1) hμ ⟨_, _, hF⟩ ⟨_, _, hF'⟩
    (h.isApartPair_siteContinued k hw (left := left) hwN (by omega)).swap hμD eD hS hD₁ hE₁ hD'
    hD'' hDb hDt (fun e => hne hDt e.symm) hg hg₁ hV hR hE hθ hB hfJ hW hfb eX

end TangleMarking.IsBandSite

end FoamCat

end
