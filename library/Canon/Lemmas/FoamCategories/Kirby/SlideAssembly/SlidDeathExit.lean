/-
An annulus of the slid component dying is the ring of the band sum closed.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBandChainDeath
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidDeathShares
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidTransportDeath
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TopCut

/-!
# Deaths of the slid component at the levels of all caps

Read through the refinements of its two straight states, an annulus of the slid component dying
is a chain backwards at the states of the annulus, closed by a death in the window of the first
segment.  Such a chain, followed by a shift of the middle stage, is the ring of the band sum
closed; moved to the shifts of the cables, it is that ring there.

## Main results

* `FoamCat.BandFrame.exists_slidDeathExit`: **the ring closed through the refinements**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v}
  {i c : Fin r} {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW))
  (hJ : ∀ e, some c = some e → M.point e = (j₀, posZ))

include F hi hJ

variable {k : Type} [Field k] [CharZero k] {m m' : Fin r → ℕ} {a₀ a₁ a b W W' n : ℕ}
  (h : M.IsBandSite m i a₀ (min posZ posW))
  (hw : (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some W)
  (h₁ : M.IsBandSite m' i a₁ (min posZ posW))
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i (min posZ posW)]? = some W')

include h hw h₁ hw₁

/-- **An annulus of the slid component dying is the ring of the band sum closed**, read through
the refinements of the straight states at the shifts of the cables. -/
theorem exists_slidDeathExit (hm' : m' = Function.update m c W') (hab : a + b = W)
    (eW : W' = W + 2) {τ : Fin r → ℤ}
    {f : (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m' i n) ⟶
      (F.pushedMarking M hi hJ).colourArrow k τ (Function.update m i n)}
    (hf : IsDeathMovie (F.pushedMarking M hi hJ) τ τ (Function.update m' i n)
      (Function.update m i n) c a ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _)
      ((F.pushedMarking M hi hJ).towerAfter_colourTower _ _) f) :
    let qP := (F.pushedMarking M hi hJ).levelShift fun e => -τ e
    let bot := blockBottom (pushOffStrands i (some c) side false) T.layers
    let qB := fun l => qP (bot l)
    let qT := fun l => qP (bot l + 2)
    ∀ {mid : List (TangleLayer r)} {Ml₁ Mu₁ Ml Mu : List (List ℕ)}
      (hs₁ : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀
        (cableBase (Function.update m' i (n + W'))) (cableBase (Function.update m' i n))
        (grownMultiplicity T'.layers (Function.update m' i n) []) 0 qP
        (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m' i n) []))
        (chainTotal (pushOffStrands i (some c) side false) T.layers path
          (grownMultiplicity T'.layers (Function.update m' i n) [])) qB qT Ml₁ Mu₁)
      (hs : IsPushedState (pushOffStrands i (some c) side false) T T' mid j₀
        (cableBase (Function.update m i (n + W))) (cableBase (Function.update m i n))
        (grownMultiplicity T'.layers (Function.update m i n) []) 0 qP
        (chainMultiplicity path (grownMultiplicity T'.layers (Function.update m i n) []))
        (chainTotal (pushOffStrands i (some c) side false) T.layers path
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
      ∃ R, h.IsBandSumRingDeath k hw h₁ hw₂ (c := c) qB qT
          (M.ringPlace c (min posZ posW) 0 a b) (n + W) R ∧
        EqUpToUnit k (eqToHom e₂ ≫ θA₁ ≫ f) (R ≫ θA) := by
  intro qP bot qB qT mid Ml₁ Mu₁ Ml Mu hs₁ hs θA₁ θA hmid hA₁ hA hw₂ e₂
  have hcp := hJ c rfl
  have hci : c ≠ i := fun e => F.slid_ne (by rw [e])
  have hmc : m c = W := F.width_eq M hi hw
  have hcp' : M.point c = ((M.point i).1, M.besidePlace i (min posZ posW)) := by
    rw [F.besidePlace_eq M hi, hcp, hi]
  have hj : (M.point c).1 = j₀ := by rw [hcp]
  have hD := isDoubling_pushOffStrands i (some c) side false
  obtain ⟨-, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  -- the band of the wider state, and its refinement is invertible
  set γ₁ : TowerStage := (0, 0, (M.levelBand i (min posZ posW) (n + W') W' W').map
    (PlanarPiece.move (M.siteOffset (Function.update m' i (n + W')) i (min posZ posW))))
  have hγ₁ : IsStageBlock (sideTops (hs₁.lowerBundles j₀)).sum
      (sideBottoms (hs₁.upperBundles j₀)).sum [γ₁] hs₁.middle ∧
      blockShift [γ₁] hs₁.middle = 0 := by
    obtain rfl := F.width_eq M hi hw₁
    exact F.isStageBlock_topStage M hi hJ hs₁
  have hθi : IsIso θA₁ := by
    obtain ⟨eS₀, eT₀⟩ := hs₁.levelTower_eq_items hγ₁.1 hγ₁.2
    obtain ⟨eS, eT⟩ := hA₁.shape
    obtain ⟨θ₀, hθ₀⟩ := hs₁.exists_isRefinement (k := k) hγ₁.1 hγ₁.2
      ((eS.trans eS₀.symm) ▸ (h₁.colour (n + W')).towerAfter_siteTower qB qT 0
        (h₁.isSiteWord_levelBand hw₁ (n + W') W'))
      ((eT.trans eT₀.symm) ▸ (F.pushedMarking M hi hJ).towerAfter_colourTower τ _)
    obtain ⟨θ', hi', hθ'⟩ := hθ₀.exists_of_eq (eS₀.trans eS.symm) (eT₀.trans eT.symm)
    rwa [hA₁.unique hθ']
  subst eW
  simp only [eqToHom_refl, Category.id_comp]
  -- the places
  set mT := Function.update m i (n + W) with hmT
  set p := M.ringPlace c (min posZ posW) 0 a b with hpdef
  have hiT : mT i = n + W := Function.update_self ..
  have hcT : mT c = W := (Function.update_of_ne hci _ _).trans hmc
  obtain ⟨A, hA'⟩ : ∃ A, A = (bif side then 0 else Function.update m i n i) + a := ⟨_, rfl⟩
  have H : M.IsForeignSite mT i c A a (min posZ posW) :=
    F.isForeignSite M hi hcp (by rw [hcT]; omega)
      (by rw [hiT, hA', Function.update_self]; cases side <;> simp <;> omega)
  have hmir : M.isMirrored c (min posZ posW) = !side := F.isMirrored_slid M hcp
  have hp : p ≤ W := by
    simp only [hpdef, TangleMarking.ringPlace, hmir]
    cases side <;> simp <;> omega
  have hb : a = M.ringPlace c (min posZ posW) p 0 (W - p) := by
    simp only [hpdef, TangleMarking.ringPlace, hmir]
    all_goals cases side <;> simp
    all_goals omega
  have hAp : A = M.ringPlace i (min posZ posW) p 0 (n + W - p) := by
    simp only [hA', hpdef, TangleMarking.ringPlace, hmir, F.isMirrored_eq M hi,
      Function.update_self]
    all_goals cases side <;> simp
    all_goals omega
  -- the shifts
  set qf := (F.pushedMarking M hi hJ).levelShift fun e => -τ e + if e = c then 1 else 0 with hqf
  have hmark := F.mark_level M hi hJ hj
  have hqe : ∀ y, qf y = qP y + if ((F.pushedMarking M hi hJ).point c).1 = y then 1 else 0 :=
    fun y => (F.pushedMarking M hi hJ).levelShift_add_at (fun e => -τ e) c 1 y
  have hlo : ∀ l < j₀, qP (bot l) = qf (bot l) := fun l hl => by
    have : bot l < bot j₀ := blockBottom_lt hD T.layers hl hlt.le
    rw [hqe, hmark, if_neg (by split <;> simp only [bot] at this ⊢ <;> omega), add_zero]
  have hup : ∀ l, j₀ < l → qP (bot l + 2) = qf (bot l + 2) := fun l hl => by
    have := blockBottom_lt hD T.layers (show j₀ < j₀ + 1 by omega) hlt
    have := blockBottom_mono (D := pushOffStrands i (some c) side false) T.layers
      (show j₀ + 1 ≤ l from hl)
    rw [hqe, hmark, if_neg (by simp only [bot]; split <;> omega), add_zero]
  have hsum : qf (bot j₀) + (-1) + qf (bot j₀ + 2) = qP (bot j₀) + qP (bot j₀ + 2) := by
    rw [hqe, hqe, hmark]
    simp only [bot]
    split <;> simp
    all_goals ring
  -- the words at the sites
  have hoff : ∀ P, M.siteOffset mT c P = M.siteOffset mT i P := fun P => by
    simp [TangleMarking.siteOffset, hcp, hi]
  have hβ : IsPlanarWord
      (M.siteOffset mT c (min posZ posW + 2) - M.siteOffset mT c (min posZ posW))
      (M.siteOffset mT c (min posZ posW + 2) - M.siteOffset mT c (min posZ posW))
      (M.levelBand i (min posZ posW) (n + W) W W) := by
    rw [hoff, hoff, hmT, (h.bundles_colour hw (n + W)).2]
    exact TangleMarking.planar_levelBand rfl _
  have eC := TangleMarking.IsBandSite.colour_beside (c := c) hci hmc hm' (n + W)
  have hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord mT c a (min posZ posW) (M.detourBand mT i c (min posZ posW))) := by
    rw [h.ringWord_detourBand hcp' hci hmc hp H hb]
    have hwN := h₁.siteLevel_colour hw₁ (n + W)
    have key : ∀ {m₂ : Fin r → ℕ} (_ : m₂ = Function.update m' i (n + W))
        (h₂ : M.IsBandSite m₂ i A (min posZ posW)), IsPlanarWord h₂.siteWidth h₂.siteWidth'
          (slidContinued (decide ((M.point i).2 = min posZ posW))
            (M.runsUp (M.point i)) (n + W) W p) := by
      rintro _ rfl h₂
      have := (h₂.isApartPair_siteContinued k hwN
        (left := decide ((M.point i).2 = min posZ posW)) (j := p)
        (by rw [Function.update_self]; omega) hp).planar
      rwa [show Function.update m' i (n + W) i = n + W from Function.update_self ..] at this
    exact key eC H.site
  have hW₀ : M.IsSiteWord mT c (min posZ posW) (M.levelBand i (min posZ posW) (n + W) W W) :=
    TangleMarking.IsBandSite.isSiteWord_beside hcp' (h.isSiteWord_levelBand hw (n + W) W)
  have eC₂ : Function.update (addTwo mT c) i (addTwo mT c i + 2) =
      Function.update m' i (n + W + 2) := by
    rw [show addTwo mT c = Function.update m' i (n + W) from eC, Function.update_idem,
      Function.update_self]
  have hBp : M.IsSiteWord (Function.update (addTwo mT c) i (addTwo mT c i + 2)) i
      (min posZ posW) (M.levelBand i (min posZ posW) (n + W + 2) (W + 2) (W + 2)) := by
    rw [eC₂]
    exact h₁.isSiteWord_levelBand hw₂ (n + W + 2) (W + 2)
  have hst : IsPassState (M.path c).length 1 false := by
    have := M.one_lt_length_path c
    simp [IsPassState]; omega
  -- the ring closed at the states of the annulus
  obtain ⟨R₀, hR₀, x, χ', _, t, χ, _, dd, σ, hx, hχ', ht, hχ, hdd, hσ, hR₀e⟩ :=
    h.exists_bandSumRingDeath_chain hw hcp' hci hmc hm' h₁ hw₂ (k := k) hp (by omega : W ≤ n + W)
      (q := fun l => qf (bot l)) (q' := fun l => qf (bot l + 2)) H hb hAp (g := (-1 : ℤ))
      (hβ := hβ) (hγ := hγ) (hW₀ := hW₀) (hBp := hBp)
      (towerArrow_congr (TangleMarking.IsBandSite.siteTower_beside hcp' _ _ _).1 _ _)
      (towerArrow_congr (by rw [eC₂]) _ _) hst
  -- the middle stage at the shifts of the cables
  have eA : M.siteTower mT c (min posZ posW)
      (startShift (!M.runsUp (M.point c)) (M.point c).1 (-1) fun l => qf (bot l))
      (startShift (M.runsUp (M.point c)) (M.point c).1 (-1) fun l => qf (bot l + 2)) (-1 + 1)
      (M.levelBand i (min posZ posW) (n + W) W W) =
      M.siteTower mT i (min posZ posW) qB qT 0 (M.levelBand i (min posZ posW) (n + W) W W) := by
    rw [(TangleMarking.IsBandSite.siteTower_beside hcp' _ _ _).1, hj]
    simp only [TangleMarking.siteTower, middleTower, hi]
    rw [take_stateTower_congr hlt.le (fun _ _ => rfl) (Q := _) (s := qB) (fun l hl => ?_)
        fun _ _ _ => rfl,
      drop_stateTower_congr hlt.le (fun _ _ => rfl) (Q := _) (s := qT) (fun l hl => ?_)
        fun _ _ _ => rfl]
    · rfl
    · rcases hl.lt_or_eq with g | rfl
      · cases M.runsUp (M.point c) <;> simp [startShift, g.ne', qT, hup l g]
      · simp only [startShift, hqe, hmark, qT, bot]
        cases M.runsUp (M.point c) <;> simp
    · rcases hl.lt_or_eq with g | rfl
      · cases M.runsUp (M.point c) <;> simp [startShift, g.ne, qB, hlo l g]
      · simp only [startShift, hqe, hmark, qB, bot]
        cases M.runsUp (M.point c) <;> simp
  obtain ⟨Φ₁, hΦ₁⟩ := (h₁.colour (n + W + 2)).exists_isSiteShare (k := k)
    (q := fun l => qf (bot l)) (q' := fun l => qf (bot l + 2)) (p := qB) (p' := qT)
    (g := (-1 : ℤ)) (g' := 0) (hβ := h₁.isSiteWord_levelBand hw₂ (n + W + 2) (W + 2))
    (fun l hl => by rw [hi] at hl; exact (hlo l hl).symm)
    (fun l hl => by rw [hi] at hl; exact (hup l hl).symm)
    (by simp only [hi, qB, qT]; linarith [hsum])
  have := hΦ₁.isIso
  set eσ := towerArrow_congr (k := k) (n := u.length) (b := v.length) eA
    (H.turn.towerAfter_siteTower _ _ _ hW₀)
    ((h.colour (n + W)).towerAfter_siteTower qB qT 0 (h.isSiteWord_levelBand hw (n + W) W))
  have eb := TangleMarking.IsBandSite.siteTower_beside (q := fun l => qf (bot l))
    (q' := fun l => qf (bot l + 2)) hcp' mT (-1) (M.levelBand i (min posZ posW) (n + W) W W)
  set σ' := eqToHom eσ.symm ≫ σ ≫
    eqToHom (towerArrow_congr (k := k) eb.1 (H.turn.towerAfter_siteTower _ _ _ hW₀)
      ((h.colour (n + W)).towerAfter_siteTower _ _ (-1) (h.isSiteWord_levelBand hw (n + W) W)))
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hcp, hi]
  have hσ' : IsWindowIso (2 * (M.point i).1) 3 3 σ' := hlev ▸ hσ.conj_eqToHom eA.symm eb.1 _ _
  have := hσ'.isIso
  obtain ⟨R, hR, hRR⟩ := hR₀.exists_reshift h hw hcp' h₁ hw₂ (p := qB) (p' := qT) (g' := 0)
    (fun l hl => by rw [hi] at hl; exact hlo l hl) (fun l hl => by rw [hi] at hl; exact hup l hl)
    (by simp only [hi, qB, qT]; linarith [hsum]) hΦ₁.isWindowIso hσ'.inv
  refine ⟨R, hR, ?_⟩
  -- the death
  have eF : addTwo (Function.update m i n) c = Function.update m' i n :=
    TangleMarking.IsBandSite.colour_beside (c := c) hci hmc hm' n
  have eMid : (M.passRows mT c a (min posZ posW) 1 false).middle
      (M.levelBand i (min posZ posW) (n + W) W W) =
      (M.levelBand i (min posZ posW) (n + W) W W).map
        (PlanarPiece.move (M.siteOffset mT i (min posZ posW))) := by
    rw [H.turn.middle_passRows_one, hoff]
  have hcol : ∀ y : TangleStrand r, cableBase mT y.1 = cabledWidth
      (cableBase (Function.update m i n)) (pushOffStrands i (some c) side false y) := by
    rw [hmT, ← F.width_eq M hi hw]
    exact F.cabledWidth_update m n
  have death := @BandFrame.eqUpToUnit_slidDeath k _ r u v T T' i c side j₀ d path z w posZ posW
    placeZ placeY F M hi hcp hJ _ mT (Function.update m i n) hcol a A
    (by rw [Function.update_of_ne hci, hmc]; omega) hA' τ qP qf rfl hqf H
  rw [hiT, hcT, eMid, eF] at death
  have hd := death hs (fun s σ' hσ' l z₀ hl hz => F.chainMultiplicity_straight _ hσ' rfl hl hz)
    (fun y => ?_) hs₁ hγ₁ hA hA₁
    (x := inv Φ₁ ≫ eqToHom (towerArrow_congr (by rw [eC₂]) _ _) ≫ x)
    ((hx.eqToHom_comp (by rw [eC₂]) _).iso_comp hΦ₁.isWindowIso.inv) hχ' ht hχ
    (hdd.comp_eqToHom eA _) hf
  · have eI : σ ≫ eqToHom (towerArrow_congr (k := k) eb.1 (H.turn.towerAfter_siteTower _ _ _ hW₀)
        ((h.colour (n + W)).towerAfter_siteTower _ _ (-1) (h.isSiteWord_levelBand hw (n + W) W))) ≫
        inv σ' = eqToHom eσ := by
      rw [← Category.assoc, IsIso.comp_inv_eq]
      simp [σ']
    have s₁ := ((hR₀e.comp_right (inv σ')).comp_left (inv Φ₁)).comp_right θA
    have s₂ := (hRR.comp_left (inv Φ₁)).comp_right θA
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, eI] at s₁ s₂ hd ⊢
    exact hd.trans (s₁.symm.trans s₂)
  · rcases y with _ | y
    · simp [cableBase]
    · by_cases e₁ : y = i
      · subst e₁
        simp [cableBase, hmT, Nat.odd_add, Nat.even_add]
      · by_cases e₃ : y = c
        · subst e₃
          simp [cableBase, hmT, hm', hci, hmc, Nat.odd_add]
        · simp [cableBase, hmT, hm', e₁, e₃]

end FoamCat.BandFrame

end
