/-
The ring of a band sum at the slid component and the saddles out of its band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBeside
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidBridges

/-!
# A cup of the slid component at the levels

The ring of a band sum born at the slid component goes round that component, across the band and
round the other.  Followed by a saddle out it is a ring of the slid component at the band and a
bridge.  Such pairs pass the saddles out, and the last is the ring of the slid component next to
the band of `j` caps, the ring of the other at the free parallel beside it and a saddle back.  So
the ring of the band sum and the saddles out are saddles out, these two rings and the saddle back.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsBandSumRing`: the ring of the band sum.
* `FoamCat.TangleMarking.IsBandSite.IsBridgedRing`: a ring and a bridge.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_bridgedRing`: they exist.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_bridgedRing_saddle`: saddles pass.
* `FoamCat.TangleMarking.IsBandSite.eqUpToUnit_bandSumRing_saddles`: **the ring of the band sum
  and the saddles out**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k]

/-- Nonzero lifts move to equal stages of equal towers. -/
theorem exists_lift_congr {N b n n' pos pos' : ℕ} (en : n = n') (ep : pos = pos')
    {x y x' y' : List PlanarPiece} (ex : x = x') (ey : y = y') {hx : IsPlanarWord n n x}
    {hy : IsPlanarWord n n y} (hx' : IsPlanarWord n' n' x') (hy' : IsPlanarWord n' n' y')
    {g g' : ℤ} {S S' T T' : List TowerStage} {hS : towerAfter N S = b} {hS' : towerAfter N S' = b}
    {hT : towerAfter N T = b} {hT' : towerAfter N T' = b} (eS : S = S') (eT : T = T')
    {V : towerArrow k n [((0 : ℤ), g, x)] hx.after ⟶ towerArrow k n [((0 : ℤ), g', y)] hy.after}
    {f : towerArrow k N S hS ⟶ towerArrow k N T hT} (hV : V ≠ 0) (hf : IsLift pos V f) :
    ∃ (V' : towerArrow k n' [((0 : ℤ), g, x')] hx'.after ⟶
        towerArrow k n' [((0 : ℤ), g', y')] hy'.after)
      (f' : towerArrow k N S' hS' ⟶ towerArrow k N T' hT'), V' ≠ 0 ∧ IsLift pos' V' f' ∧
      f ≫ eqToHom (towerArrow_congr eT hT hT') = eqToHom (towerArrow_congr eS hS hS') ≫ f' := by
  subst en ep ex ey eS eT
  exact ⟨V, f, hV, hf, by simp⟩

/-- Equal words have equal smoothings, whatever names their strands have. -/
theorem heq_of_hasSmoothing {n n' l l' : ℕ} {x x' : List PlanarPiece} {D : Diagram n n}
    {D' : Diagram n' n'} (en : n = n') (ex : x = x') (h : HasSmoothing k n x D l)
    (h' : HasSmoothing k n' x' D' l') : HEq D D' := by
  subst en ex
  exact heq_of_eq (h.unique h').1

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m m' : Fin r → ℕ} {i c : Fin r} {a₀ a₁ P₀ w j o N : ℕ}

/-- A saddle of bands is a nonzero lift, whichever component of the level is marked. -/
theorem exists_lift_band (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) {q q' : ℕ → ℤ} {m₂ : Fin r → ℕ}
    {a₂ : ℕ} (h₂ : M.IsBandSite m₂ c a₂ P₀) (hlev : (M.point c).1 = (M.point i).1)
    (e : m₂ = Function.update m i N) {l l' : ℕ} (hl : l ≤ N ∧ l ≤ w) (hl' : l' ≤ N ∧ l' ≤ w)
    {g g' : ℤ} (hg : g - g' = -(((l : ℤ) - l').natAbs : ℤ))
    {hW : M.IsSiteWord m₂ c P₀ (M.levelBand i P₀ N w l)}
    {hW' : M.IsSiteWord m₂ c P₀ (M.levelBand i P₀ N w l')}
    (E : h₂.siteArrow k q q' g hW = h.bandArrow hw k q q' N l g)
    (E' : h₂.siteArrow k q q' g' hW' = h.bandArrow hw k q q' N l' g') :
    ∃ (V : siteStage k g hW ⟶ siteStage k g' hW')
      (R : h₂.siteArrow k q q' g hW ⟶ h₂.siteArrow k q q' g' hW'),
      V ≠ 0 ∧ IsLift (2 * (M.point c).1 + 1) V R ∧
      eqToHom E ≫ h.bandSaddle hw k q q' (rfl : N = N) l l' g g' = R ≫ eqToHom E' := by
  subst e
  have ht := h.isTopPair_levelBand hw (k := k) hl hl' hg
  obtain ⟨V', R', hV', hR', eR⟩ := exists_lift_congr (k := k)
    (n' := M.siteStrands (Function.update m i N) c) (pos' := 2 * (M.point c).1 + 1)
    (by simp [siteStrands, siteLevel, hlev]) (by rw [hlev])
    (x' := (M.levelBand i P₀ N w l).map (move (M.siteOffset (Function.update m i N) c P₀)))
    (y' := (M.levelBand i P₀ N w l').map (move (M.siteOffset (Function.update m i N) c P₀)))
    (by simp [siteOffset, hlev]) (by simp [siteOffset, hlev]) hW hW'
    (hS' := h₂.towerAfter_siteTower q q' g hW) (hT' := h₂.towerAfter_siteTower q q' g' hW')
    (by simp [siteTower, siteLevel, siteOffset, hlev])
    (by simp [siteTower, siteLevel, siteOffset, hlev])
    (hx := h.isSiteWord_levelBand hw N l) (hy := h.isSiteWord_levelBand hw N l')
    (topClass_ne_zero 0 ht) (h.isLift_bandSaddle hw (q := q) (q' := q') ht)
  refine ⟨V', R', hV', hR', ?_⟩
  have := congrArg (fun f => eqToHom E ≫ f ≫ eqToHom E') eR
  simpa using this

/-- **Two bridge maps differ by a unit**, where no word closes a circle. -/
theorem eqUpToUnit_bridgeMap (h : M.IsBandSite m i a₀ P₀) {q q' : ℕ → ℤ} {g g₁ : ℤ}
    {W β Wt : List PlanarPiece} {hW : M.IsSiteWord m i P₀ W}
    {hβ : IsPlanarWord h.siteWidth h.siteWidth' β}
    {hWt : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ Wt}
    (lW : HasLoops k (M.siteStrands m i) (W.map (move (M.siteOffset m i P₀))) 0)
    (lβ : HasLoops k (M.siteStrands m i)
      ((M.startWord m i a₀ P₀ β).map (move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a₀ P₀ β).map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lWt : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (Wt.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (hg : g - g₁ = -1) {f f' : h.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' g₁ hWt}
    (hf : h.IsBridgeMap hW hβ hWt f) (hf' : h.IsBridgeMap hW hβ hWt f') : EqUpToUnit k f f' := by
  obtain ⟨L₁, C₁, hL₁, hC₁, rfl⟩ := hf
  obtain ⟨L₂, C₂, hL₂, hC₂, rfl⟩ := hf'
  obtain ⟨pre, post, B, B', hl, hlB, hlB', hpre, -, e, e', p, p', eh, eq, eS, eS'⟩ :=
    h.exists_cutPair h.passStart m (M.reachedMultiplicity_start m i) (M.startWord m i a₀ P₀) q q'
      (h.startWin q q') (g := g) (g₁ := g) hW hβ
  obtain ⟨pre₁, post₁, E, E', hl₁, hlE, hlE', hpre₁, -, v₁, v₁', p₁, p₁', eh₁, eq₁, eT, eT'⟩ :=
    h.exists_cutPair h.passEnd _ (M.reachedMultiplicity_end m i) (M.endWord m i a₀ P₀) q q'
      (h.endWin q q') (g := g₁) (g₁ := g) hWt hβ
  refine (eqUpToUnit_localMoves hl hlB hlB' hpre ((wordAfter_stagesWord _ _).symm.trans p.after)
    ((wordAfter_stagesWord _ _).symm.trans p'.after) eS eS' p.crossings p'.crossings
    (e.symm ▸ lW) (e'.symm ▸ lβ) eh (δ := 0) (by omega) (by norm_num) hL₁ hL₂).comp
      ((eqUpToUnit_localMoves hl₁ hlE' hlE hpre₁ ((wordAfter_stagesWord _ _).symm.trans p₁'.after)
        ((wordAfter_stagesWord _ _).symm.trans p₁.after) eT' eT p₁'.crossings p₁.crossings
        (v₁'.symm ▸ lβ') (v₁.symm ▸ lWt) eh₁.symm (δ := -1) (by omega) (by norm_num) hC₁
        hC₂).comp_left _)

variable (h : M.IsBandSite m i a₀ P₀) (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (hm' : m' = Function.update m c (w + 2)) (h₁ : M.IsBandSite m' i a₁ P₀)
  (hw₁ : (M.siteLevel m' i)[M.besidePlace i P₀]? = some (w + 2))
  {q q' : ℕ → ℤ}

omit h in
include h₁ hw₁ in
/-- The parallels beside do not depend on those of the component. -/
theorem siteLevel_colour (N : ℕ) :
    (M.siteLevel (Function.update m' i N) i)[M.besidePlace i P₀]? = some (w + 2) := by
  obtain ⟨z, hz, hzw⟩ : ∃ z, (levelWord u T.layers (M.point i).1)[M.besidePlace i P₀]? = some z ∧
      cableBase m' z.1 = w + 2 := by simpa [siteLevel] using hw₁
  have hb : M.besidePlace i P₀ = P₀ ∨ M.besidePlace i P₀ = P₀ + 1 := by
    rw [besidePlace]
    split_ifs <;> omega
  have hbm : M.besidePlace i P₀ ≠ (M.point i).2 := by
    rw [besidePlace]
    rcases h₁.mark with e | e <;> split_ifs <;> omega
  have hne : z.1 ≠ some i := h₁.off _ _ hb hbm hz
  rw [siteLevel, List.getElem?_map, hz]
  simp only [Option.map_some, ← hzw, Option.some.injEq]
  match e : z.1 with
  | none => rfl
  | some c => simp [cableBase, show c ≠ i from fun e' => hne (by rw [e, e'])]

variable (k q q')

/-- **The ring of a band sum at the slid component**: round it, across the band and round the
other, from the band of all caps to that of two more. -/
def IsBandSumRing (j N : ℕ) {g : ℤ}
    (F : h.bandArrow hw k q q' N w g ⟶ h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g) : Prop :=
  ∃ (hJ : M.IsBandSite (Function.update m i N) c (M.ringPlace c P₀ j 0 (w - j)) P₀)
    (h' : M.IsBandSite (Function.update m' i N) i (M.ringPlace i P₀ j 0 (N - j)) P₀)
    (hW : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w w))
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth'
      (M.ringWord (Function.update m i N) c (M.ringPlace c P₀ j 0 (w - j)) P₀
        (M.levelBand i P₀ N w w)))
    (hβ : IsPlanarWord h'.siteWidth h'.siteWidth'
      (slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i)) N w j))
    (hBp : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ (M.levelBand i P₀ (N + 2) (w + 2) (w + 2)))
    (e : h.bandArrow hw k q q' N w g = hJ.siteArrow k q q' g hW)
    (e' : h'.update.siteArrow k q q' g hBp = h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g)
    (B : hJ.siteArrow k q q' g hW ⟶ hJ.passArrow k hJ.passStart q q' (g - 1) hμ)
    (θ : hJ.passArrow k hJ.passEnd q q' (g - 1) hμ ⟶
      h'.passArrow k h'.passStart q q' (g - 1) hβ)
    (E : h'.passArrow k h'.passEnd q q' (g - 1) hβ ⟶ h'.update.siteArrow k q q' g hBp),
    IsStageMove (2 * (M.point c).1) _ _ (hJ.towerAfter_siteTower q q' g hW)
      (hJ.towerAfter_passTower hJ.passStart hμ q q' (g - 1)) B ∧
    IsStageMove (2 * (M.point c).1) _ _ (hJ.towerAfter_passTower hJ.passEnd hμ q q' (g - 1))
      (h'.towerAfter_passTower h'.passStart hβ q q' (g - 1)) θ ∧
    IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_passTower h'.passEnd hβ q q' (g - 1))
      (h'.update.towerAfter_siteTower q q' g hBp) E ∧
    F = eqToHom e ≫ (B ≫ hJ.wayFamily k q q' (g - 1) _ hμ ≫ θ ≫
      h'.wayFamily k q q' (g - 1) _ hβ ≫ E) ≫ eqToHom e'

/-- **A ring of the slid component at the band of `j + o` caps and a bridge** to the band of one
more. -/
def IsBridgedRing (j N o : ℕ) {g g₁ : ℤ}
    (F : h.bandArrow hw k q q' N (j + o) g ⟶
      h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₁) : Prop :=
  ∃ (hJ : M.IsBandSite (Function.update m i N) c (M.ringPlace c P₀ j 0 (w - j)) P₀)
    (h' : M.IsBandSite (Function.update m' i N) i (M.ringPlace i P₀ j 0 (N - j)) P₀)
    (hW : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w (j + o)))
    (hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth'
      (M.ringWord (Function.update m i N) c (M.ringPlace c P₀ j 0 (w - j)) P₀
        (M.levelBand i P₀ N w (j + o))))
    (hWJ : M.IsSiteWord (Function.update (Function.update m i N) c
      (Function.update m i N c + 2)) c P₀ (slidTurn (decide ((M.point i).2 = P₀)) N w j o))
    (hT : M.IsSiteWord (Function.update m' i N) i P₀
      (slidTurn (decide ((M.point i).2 = P₀)) N w j o))
    (hβ : IsPlanarWord h'.siteWidth h'.siteWidth'
      (slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i)) N w j o))
    (hBt : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ (M.levelBand i P₀ (N + 2) (w + 2) (j + o + 1)))
    (e : h.bandArrow hw k q q' N (j + o) g = hJ.siteArrow k q q' g hW)
    (eX : hJ.update.siteArrow k q q' g hWJ = h'.siteArrow k q q' g hT)
    (e' : h'.update.siteArrow k q q' g₁ hBt = h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₁)
    (fJ : hJ.siteArrow k q q' g hW ⟶ hJ.update.siteArrow k q q' g hWJ)
    (f : h'.siteArrow k q q' g hT ⟶ h'.update.siteArrow k q q' g₁ hBt),
    hJ.IsRingBirth hW hμ hWJ fJ ∧ h'.IsBridgeMap hT hβ hBt f ∧
    F = eqToHom e ≫ fJ ≫ eqToHom eX ≫ f ≫ eqToHom e'

variable {k q q'}

include h hw hc hci hmc hm' h₁ hw₁

omit h hc hw hw₁ h₁ in
/-- The cable of the slid component with two parallels more. -/
theorem colour_beside (N : ℕ) :
    Function.update (Function.update m i N) c (Function.update m i N c + 2) =
      Function.update m' i N := by
  rw [hm', Function.update_of_ne hci, hmc, Function.update_comm hci.symm]

/-- **Rings followed by bridges exist.** -/
theorem exists_bridgedRing (hoN : j + o ≤ N) (ho : j + o ≤ w) {g g₁ : ℤ} (hg : g - g₁ = -1) :
    ∃ F : h.bandArrow hw k q q' N (j + o) g ⟶
      h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₁,
      h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j N o F := by
  have hwN := h₁.siteLevel_colour hw₁ N
  have hJ := h.beside hc hci (m' := Function.update m i N)
    (a' := M.ringPlace c P₀ j 0 (w - j)) (by
      simp only [ringPlace, Function.update_of_ne hci, hmc]; split_ifs <;> omega)
  have h' := h₁.colourAt N (M.ringPlace i P₀ j 0 (N - j)) (by
    simp only [ringPlace]; split_ifs <;> omega)
  have eC := colour_beside (c := c) hci hmc hm' N
  obtain ⟨E, D, Dt, hE, hE', hD, -, hDt, hap⟩ :=
    h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := o) rfl hoN ho
  have hT := h'.isSiteWord_slidTurn (left := decide ((M.point i).2 = P₀)) hwN (j := j) (o := o)
    (by simp; omega) (by omega) (by simp; omega) (by omega)
  rw [Function.update_self] at hT
  have hW : M.IsSiteWord (Function.update m i N) c P₀ (M.levelBand i P₀ N w (j + o)) :=
    isSiteWord_beside hc (h.isSiteWord_levelBand hw N (j + o))
  have hWJ : M.IsSiteWord (Function.update (Function.update m i N) c
      (Function.update m i N c + 2)) c P₀ (slidTurn (decide ((M.point i).2 = P₀)) N w j o) :=
    eC.symm ▸ isSiteWord_beside hc hT
  have hμ : IsPlanarWord hJ.siteWidth hJ.siteWidth'
      (M.ringWord (Function.update m i N) c (M.ringPlace c P₀ j 0 (w - j)) P₀
        (M.levelBand i P₀ N w (j + o))) := by
    refine hJ.planar_ringWord ?_
    obtain ⟨n, f₁, -, -, en⟩ := hJ.exists_siteWidth
    obtain ⟨e₁, -, -, -⟩ := h.besideWidths hc hci hmc hJ
    rw [← en, show n = N + w by omega, levelBand, if_pos ⟨hoN, ho⟩]
    refine isPlanarWord_bandWord ?_
    simp only [bandStart]
    split_ifs <;> omega
  obtain ⟨fJ, hfJ⟩ := hJ.exists_ringBirth (q := q) (q' := q') (g := g) (hβ := hW) (hβ' := hμ)
    (hW := hWJ) hE hE' hDt hD hap
  obtain ⟨D₁, hD₁, hE₁⟩ := h'.exists_smoothing_start k hwN rfl (j := j) (o := o) (by simp)
    (by simp; omega) (by omega) (by simp; omega) (by omega)
  obtain ⟨D₂, Db, hD₂, hDb, hap₂, -⟩ := h'.exists_smoothings_end k hwN rfl (j := j) (o := o)
    (by simp) (by simp; omega) (by omega) (by simp; omega) (by omega)
  have hβ : IsPlanarWord h'.siteWidth h'.siteWidth'
      (slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i)) N w j o) := by
    rcases Nat.eq_zero_or_pos o with rfl | hpos
    · have := (h'.isApartPair_ring_siteBridge k hwN rfl (j := j) (by simp) (by simp; omega)
        (by omega)).planar₁
      rwa [Function.update_self] at this
    · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
      have := (h'.isApartPair_siteBridge k hwN (left := decide ((M.point i).2 = P₀)) (j := j)
        (o := o) (by simp; omega) (by omega)).planar₁
      rwa [Function.update_self] at this
  have hBt : M.IsSiteWord (Function.update (Function.update m' i N) i
      (Function.update m' i N i + 2)) i P₀ (M.levelBand i P₀ (N + 2) (w + 2) (j + o + 1)) := by
    rw [Function.update_idem, Function.update_self]
    exact h₁.isSiteWord_levelBand hw₁ (N + 2) (j + o + 1)
  rw [show slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i N i) = slidBridge _ _ N
        from congrArg _ (Function.update_self ..)] at hE₁ hD₂
  rw [show slidTurn (decide ((M.point i).2 = P₀)) (Function.update m' i N i) = slidTurn _ N
        from congrArg _ (Function.update_self ..)] at hD₁
  rw [show M.levelBand i P₀ (Function.update m' i N i + 2) =
        M.levelBand i P₀ (N + 2) by simp] at hDb
  obtain ⟨f, hf⟩ := h'.exists_bridgeMap (q := q) (q' := q') (hW := hT) (hBt := hBt) hβ hD₁ hE₁
    hD₂ hDb hap₂ hg
  have e : h.bandArrow hw k q q' N (j + o) g = hJ.siteArrow k q q' g hW :=
    towerArrow_congr (siteTower_beside hc _ g _).1.symm _ _
  have eX : hJ.update.siteArrow k q q' g hWJ = h'.siteArrow k q q' g hT :=
    towerArrow_congr (by rw [(siteTower_beside hc _ g _).1, eC]) _ _
  have e' : h'.update.siteArrow k q q' g₁ hBt =
      h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₁ :=
    towerArrow_congr (by rw [Function.update_idem, Function.update_self]) _ _
  exact ⟨_, hJ, h', hW, hμ, hWJ, hT, hβ, hBt, e, eX, e', fJ, f, hfJ, hf, rfl⟩

/-- **A saddle out passes a ring followed by a bridge.** -/
theorem eqUpToUnit_bridgedRing_saddle (hoN : j + o + 1 ≤ N) (ho : j + o + 1 ≤ w) {g g₁ g₂ : ℤ}
    (hg : g - g₁ = -1) (hg₁ : g₁ - g₂ = -1)
    {F : h.bandArrow hw k q q' N (j + (o + 1)) g ⟶
      h₁.bandArrow hw₁ k q q' (N + 2) (j + (o + 1) + 1) g₁}
    {F' : h.bandArrow hw k q q' N (j + o) g₁ ⟶ h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₂}
    (hF : h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j N (o + 1) F)
    (hF' : h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j N o F') :
    EqUpToUnit k
      (F ≫ h₁.bandSaddle hw₁ k q q' (rfl : N + 2 = N + 2) (j + (o + 1) + 1) (j + o + 1) g₁ g₂)
      (h.bandSaddle hw k q q' (rfl : N = N) (j + (o + 1)) (j + o) g g₁ ≫ F') := by
  obtain ⟨hJ, h', hW, hμ, hWJ, hT, hβ, hBt, e, eX, e', fJ, f, hfJ, hf, rfl⟩ := hF
  obtain ⟨_, _, hW₁, hμ₁, hWJ₁, hT₁, hβ₁, hBt₁, e₁, eX₁, e₁', fJ₁, f₁, hfJ₁, hf₁, rfl⟩ := hF'
  have hwN := h₁.siteLevel_colour hw₁ N
  have eC := colour_beside (c := c) hci hmc hm' N
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hc]
  -- the words at the site of the other component
  obtain ⟨D, hD, hE⟩ := h'.exists_smoothing_start k hwN rfl (j := j) (o := o + 1) (by simp)
    (by simp; omega) (by omega) (by simp; omega) (by omega)
  obtain ⟨D₁, hD₁, hE₁⟩ := h'.exists_smoothing_start k hwN rfl (j := j) (o := o) (by simp)
    (by simp; omega) (by omega) (by simp; omega) (by omega)
  obtain ⟨D', Dp, hD', hDp, -, hne⟩ := h'.exists_smoothings_end k hwN rfl (j := j) (o := o + 1)
    (by simp) (by simp; omega) (by omega) (by simp; omega) (by omega)
  obtain ⟨D'', Dt, hD'', hDt, -, -⟩ := h'.exists_smoothings_end k hwN rfl (j := j) (o := o)
    (by simp) (by simp; omega) (by omega) (by simp; omega) (by omega)
  obtain ⟨A, A', hA, hA', hap⟩ := h'.exists_smoothings_slidTurn k hwN
    (left := decide ((M.point i).2 = P₀)) (j := j) (o := o) (by simp; omega) (by omega)
  have hp := (h'.isApartPair_siteBridge k hwN (left := decide ((M.point i).2 = P₀)) (j := j)
    (o := o) (by simp; omega) (by omega)).swap
  rw [show slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i N i) = slidBridge _ _ N
        from congrArg _ (Function.update_self ..)] at hE hE₁ hD' hD'' hp
  rw [show slidTurn (decide ((M.point i).2 = P₀)) (Function.update m' i N i) = slidTurn _ N
        from congrArg _ (Function.update_self ..)] at hD hD₁ hA hA'
  rw [show M.levelBand i P₀ (Function.update m' i N i + 2) =
        M.levelBand i P₀ (N + 2) by simp] at hDp hDt hne
  -- the saddle between the bands with the turnback
  have ht : IsTopPair (planarObj k hT g) (planarObj k hT₁ g₁) :=
    isTopPair_planarObj hA' hA hap.symm hg
  obtain ⟨RT, hRT⟩ := h'.exists_siteLift (q := q) (q' := q') (topClass 0 ht)
  obtain ⟨VJ, RJ, hVJ, hRJ, eRJ⟩ := exists_lift_congr (k := k)
    (n' := M.siteStrands (Function.update (Function.update m i N) c
      (Function.update m i N c + 2)) c) (pos' := 2 * (M.point c).1 + 1)
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC]) (by rw [hlev])
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, eC])
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, eC])
    (hx := hT) (hy := hT₁)
    hWJ hWJ₁ (hS' := hJ.update.towerAfter_siteTower q q' g hWJ)
    (hT' := hJ.update.towerAfter_siteTower q q' g₁ hWJ₁)
    (by rw [(siteTower_beside hc _ g _).1, eC]) (by rw [(siteTower_beside hc _ g₁ _).1, eC])
    (topClass_ne_zero 0 ht) hRT
  -- the saddles of the bands
  obtain ⟨Vw, Rw, hVw, hRw, eRw⟩ := h₁.exists_lift_band hw₁ (k := k) (q := q) (q' := q')
    h'.update rfl (N := N + 2) (by rw [Function.update_idem, Function.update_self])
    (show j + (o + 1) + 1 ≤ N + 2 ∧ j + (o + 1) + 1 ≤ w + 2 by omega)
    (show j + o + 1 ≤ N + 2 ∧ j + o + 1 ≤ w + 2 by omega) (g := g₁) (g' := g₂) (by omega) e' e₁'
  obtain ⟨Vn, Rn, hVn, hRn, eRn⟩ := h.exists_lift_band hw (k := k) (q := q) (q' := q') hJ hlev rfl
    (show j + (o + 1) ≤ N ∧ j + (o + 1) ≤ w by omega) (show j + o ≤ N ∧ j + o ≤ w by omega)
    (g := g) (g' := g₁) (by omega) e.symm e₁.symm
  -- a saddle passes the bridge
  have k₁ := hf.eqUpToUnit_saddle (W₁ := _) hp hD hE hD₁ hE₁ hD' hD'' hDp hDt
    (hne (by simpa [Nat.add_assoc] using hDt)) hg hg₁ (topClass_ne_zero 0 ht) hRT hVw hRw hf₁
  -- and the ring
  obtain ⟨E₀, B, Bt, hB₀, hB₀', hB, -, hBt', -⟩ :=
    h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := o + 1) rfl (by omega) (by omega)
  obtain ⟨E₁, B', Bt₁, hB₁, hB₁', hB', -, hBt₁', -⟩ :=
    h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := o) rfl (by omega) (by omega)
  have k₂ := hfJ.eqUpToUnit_saddle (h := hJ) hB₀ hB₁ hB₀' hB₁'
    (h.isApartPair_besideRing hc hci hmc hJ k hoN ho) hB hB' hBt' hBt₁' hg hVn hRn hVJ hRJ
    (h.ne_besideRing hc hci hmc rfl hJ k rfl hoN ho hB hBt₁') hfJ₁
  have eJ : eqToHom eX ≫ RT = RJ ≫ eqToHom eX₁ := by
    have := congrArg (fun x => eqToHom eX ≫ x ≫ eqToHom eX₁) eRJ
    simpa using this
  have eN : eqToHom e ≫ Rn = h.bandSaddle hw k q q' (rfl : N = N) (j + (o + 1)) (j + o) g g₁ ≫
      eqToHom e₁ := by
    have := congrArg (fun x => eqToHom e ≫ x ≫ eqToHom e₁) eRn
    simpa using this.symm
  have s₁ := ((k₁.comp_right (eqToHom e₁')).comp_left (eqToHom eX)).comp_left (eqToHom e ≫ fJ)
  have s₂ := (k₂.symm.comp_right (eqToHom eX₁ ≫ f₁ ≫ eqToHom e₁')).comp_left (eqToHom e)
  simp only [Category.assoc] at s₁ s₂ ⊢
  rw [eRw]
  rw [reassoc_of% eJ] at s₁
  rw [reassoc_of% eN] at s₂
  exact s₁.trans s₂

/-- **A ring followed by a bridge passes all saddles out.** -/
theorem eqUpToUnit_bridgedRing_saddles : ∀ {o : ℕ}, j + o ≤ N → j + o ≤ w →
    ∀ {g g₁ gj gj₁ : ℤ}, g - g₁ = -1 → gj - g = o → gj₁ - g₁ = o →
    ∀ {F : h.bandArrow hw k q q' N (j + o) g ⟶
        h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₁}
      {F₀ : h.bandArrow hw k q q' N (j + 0) gj ⟶
        h₁.bandArrow hw₁ k q q' (N + 2) (j + 0 + 1) gj₁},
      h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j N o F →
      h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j N 0 F₀ →
      EqUpToUnit k
        (F ≫ h₁.bandSaddle hw₁ k q q' (rfl : N + 2 = N + 2) (j + o + 1) (j + 0 + 1) g₁ gj₁)
        (h.bandSaddle hw k q q' (rfl : N = N) (j + o) (j + 0) g gj ≫ F₀) := by
  intro o
  induction o with
  | zero =>
    intro hoN ho g g₁ gj gj₁ hg hgj hgj₁ F F₀ hF hF₀
    obtain rfl : gj = g := by simpa [sub_eq_zero] using hgj
    obtain rfl : gj₁ = g₁ := by simpa [sub_eq_zero] using hgj₁
    rw [h.bandSaddle_self hw ⟨by omega, by omega⟩, h₁.bandSaddle_self hw₁ ⟨by omega, by omega⟩,
      Category.comp_id, Category.id_comp]
    obtain ⟨hJ, h', hW, hμ, hWJ, hT, hβ, hBt, e, eX, e', fJ, f, hfJ, hf, rfl⟩ := hF
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fJ₁, f₁, hfJ₁, hf₁, rfl⟩ := hF₀
    obtain ⟨E, D, Dt, hE, hE', hD, -, hDt, -⟩ :=
      h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := 0) rfl (by omega) (by omega)
    have hwN := h₁.siteLevel_colour hw₁ N
    obtain ⟨D₁, hD₁, hE₁⟩ := h'.exists_smoothing_start k hwN rfl (j := j) (o := 0) (by simp)
      (by simp; omega) (by omega) (by simp; omega) (by omega)
    obtain ⟨D₂, Db, hD₂, hDb, -, -⟩ := h'.exists_smoothings_end k hwN rfl (j := j) (o := 0)
      (by simp) (by simp; omega) (by omega) (by simp; omega) (by omega)
    rw [show slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
        (Function.update m' i N i) = slidBridge _ _ N
        from congrArg _ (Function.update_self ..)] at hE₁ hD₂
    rw [show slidTurn (decide ((M.point i).2 = P₀)) (Function.update m' i N i) = slidTurn _ N
        from congrArg _ (Function.update_self ..)] at hD₁
    rw [show M.levelBand i P₀ (Function.update m' i N i + 2) =
          M.levelBand i P₀ (N + 2) by simp] at hDb
    exact ((((hJ.eqUpToUnit_ringBirth ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDt⟩ ⟨_, _, hD⟩ hfJ
      hfJ₁).comp_right (eqToHom eX ≫ f ≫ eqToHom e')).trans
      ((((h'.eqUpToUnit_bridgeMap ⟨_, _, hD₁⟩ ⟨_, _, hE₁⟩ ⟨_, _, hD₂⟩ ⟨_, _, hDb⟩ hg hf
        hf₁).comp_right (eqToHom e')).comp_left (eqToHom eX)).comp_left fJ₁)).comp_left
          (eqToHom e))
  | succ o ih =>
    intro hoN ho g g₁ gj gj₁ hg hgj hgj₁ F F₀ hF hF₀
    obtain ⟨F', hF'⟩ := h.exists_bridgedRing hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q')
      (j := j) (o := o) (N := N) (g := g₁) (g₁ := g₁ + 1) (by omega) (by omega) (by ring)
    have s₁ := (h.eqUpToUnit_bridgedRing_saddle hw hc hci hmc hm' h₁ hw₁ (by omega) (by omega)
      hg (by ring) hF hF').comp_right
        (h₁.bandSaddle hw₁ k q q' (rfl : N + 2 = N + 2) (j + o + 1) (j + 0 + 1) (g₁ + 1) gj₁)
    have s₂ := (ih (by omega) (by omega) (show g₁ - (g₁ + 1) = -1 by ring)
      (show gj - g₁ = o by push_cast at hgj; omega)
      (show gj₁ - (g₁ + 1) = o by push_cast at hgj₁; omega) hF' hF₀).comp_left
        (h.bandSaddle hw k q q' (rfl : N = N) (j + (o + 1)) (j + o) g g₁)
    simp only [Category.assoc] at s₁
    rw [h₁.bandSaddle_comp hw₁ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (Or.inr ⟨by omega, by omega⟩) (by omega) (by push_cast at hgj₁; omega)] at s₁
    rw [← Category.assoc (h.bandSaddle hw k q q' _ _ _ _ _)
        (h.bandSaddle hw k q q' _ _ _ _ _), h.bandSaddle_comp hw _ _ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Or.inr ⟨by omega, by omega⟩) (by omega)
      (by push_cast at hgj; omega)] at s₂
    exact s₁.trans s₂

/-- **The ring of a band sum and one saddle out** are a ring followed by a bridge. -/
theorem eqUpToUnit_bandSumRing_saddle (hN : w ≤ N) (ho : j + o = w) {g g₁ : ℤ}
    (hg : g - g₁ = -1)
    {F : h.bandArrow hw k q q' N w g ⟶ h₁.bandArrow hw₁ k q q' (N + 2) (w + 2) g}
    (hF : h.IsBandSumRing k hw h₁ hw₁ (c := c) q q' j N F)
    {F' : h.bandArrow hw k q q' N (j + o) g ⟶ h₁.bandArrow hw₁ k q q' (N + 2) (j + o + 1) g₁}
    (hF' : h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j N o F') :
    EqUpToUnit k
      (F ≫ h₁.bandSaddle hw₁ k q q' (rfl : N + 2 = N + 2) (w + 2) (j + o + 1) g g₁)
      (eqToHom (by rw [ho]) ≫ F') := by
  subst ho
  obtain ⟨hJ, h', hW, hμ, hβ, hBp, e, e', B, θ, E, hB, hθ, hEm, rfl⟩ := hF
  obtain ⟨_, _, hW₁, hμ₁, hWJ, hT, hβ₁, hBt, e₁, eX, e₁', fJ, f, hfJ, hf, rfl⟩ := hF'
  rw [eqToHom_refl, Category.id_comp]
  have hwN := h₁.siteLevel_colour hw₁ N
  have eC := colour_beside (c := c) hci hmc hm' N
  have hlev : (M.point c).1 = (M.point i).1 := by rw [hc]
  have hp := h'.isApartPair_siteContinued k hwN (left := decide ((M.point i).2 = P₀)) (j := j)
    (by simp; omega) (by omega)
  obtain ⟨D, D', Dp, hD, hS, hD', hDp, -, hne⟩ := h'.exists_smoothings_continued k hwN rfl (j := j)
    (by simp) (by simp; omega) (by omega)
  obtain ⟨D₁, hD₁, hE₁⟩ := h'.exists_smoothing_start k hwN rfl (j := j) (o := o) (by simp)
    (by simp; omega) (by omega) (by simp; omega) (by omega)
  obtain ⟨D'', Dt, hD'', hDt, -, -⟩ := h'.exists_smoothings_end k hwN rfl (j := j) (o := o)
    (by simp) (by simp; omega) (by omega) (by simp; omega) (by omega)
  rw [show slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i N i) = slidBridge _ _ N
        from congrArg _ (Function.update_self ..)] at hp hE₁ hD''
  rw [show slidContinued (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i N i) = slidContinued _ _ N
        from congrArg _ (Function.update_self ..)] at hp hS hD'
  rw [show slidTurn (decide ((M.point i).2 = P₀)) (Function.update m' i N i) = slidTurn _ N
        from congrArg _ (Function.update_self ..)] at hD hD₁
  rw [show M.levelBand i P₀ (Function.update m' i N i + 2) =
        M.levelBand i P₀ (N + 2) by simp] at hDp hDt hne
  rw [show j + o - j = o by omega] at hp
  rw [show j + o + 1 - j = o + 1 by omega] at hD
  obtain ⟨E₀, B₀, Bt₀, hE₀, hE₀', hB₀, hB₀', -, -⟩ :=
    h.exists_smoothings_besideRing hc hci hmc rfl hJ k (o := o) rfl hN le_rfl
  obtain ⟨Vw, Rw, hVw, hRw, eRw⟩ := h₁.exists_lift_band hw₁ (k := k) (q := q) (q' := q')
    h'.update rfl (N := N + 2) (by rw [Function.update_idem, Function.update_self])
    (show j + o + 2 ≤ N + 2 ∧ j + o + 2 ≤ j + o + 2 by omega)
    (show j + o + 1 ≤ N + 2 ∧ j + o + 1 ≤ j + o + 2 by omega) (g := g) (g' := g₁) (by omega) e'
    e₁'
  have key := h'.eqUpToUnit_bridge_top hJ (q := q) (q' := q') hlev
    (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC])
    (fun g x => by rw [(siteTower_beside hc _ g x).1, eC])
    hμ ⟨_, _, hE₀⟩ ⟨_, _, hE₀'⟩ (hWJ := hWJ) hp hB₀
    (heq_of_hasSmoothing (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.2, eC])
      (by rw [(siteTower_beside (q := q) (q' := q') hc _ g []).2.1, eC]) hB₀' hD)
    hS hD₁ hE₁ hD' hD'' hDp hDt (hne hDt) (g₀ := g - 1) (by ring) hg hB hθ hEm hVw hRw hfJ hT hf
    eX
  have s := (key.comp_right (eqToHom e₁')).comp_left (eqToHom e)
  simp only [Category.assoc] at s ⊢
  rwa [eRw]

/-- **The last ring followed by a bridge** is the ring of the slid component next to the band, the
ring of the other one at the free parallel beside it and the saddle back. -/
theorem eqUpToUnit_bridgedRing_zero {n : ℕ} (hj : j ≤ w) {g₀ t s : ℤ} (hts : t - s = 1)
    (hJ : M.IsBandSite (Function.update m i (n + j)) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i (n + j)) c)[M.besidePlace c P₀]? = some (n + j))
    (E : h.bandArrow hw k q q' (n + j) j (g₀ - t) =
      hJ.bandLevel hwJ k q q' g₀ j t (w - j))
    (E' : hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2) =
      h₁.bandArrow hw₁ k q q' (n + j) j (g₀ - t))
    {R : hJ.bandLevel hwJ k q q' g₀ j t (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2)}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) R)
    {F : h.bandArrow hw k q q' (n + j) (j + 0) (g₀ - t) ⟶
      h₁.bandArrow hw₁ k q q' (n + j + 2) (j + 0 + 1) (g₀ - s)}
    (hF : h.IsBridgedRing k hw h₁ hw₁ (c := c) q q' j (n + j) 0 F) :
    EqUpToUnit k F
      ((eqToHom E ≫ R ≫ eqToHom E') ≫
        h₁.levelGen hw₁ k q q' g₀ j .cup 0 n (t := t) (s := t) (n := n) (n' := n + 2)
          (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
          (ShiftedDottedTL.degree_cup _) ≫
        h₁.levelBack hw₁ k q q' g₀ j (t := t) (s := s) (n := n + 1) (m' := n + 2) hts rfl ≫
        eqToHom (show h₁.bandArrow hw₁ k q q' (n + 1 + (j + 1)) (j + 1) (g₀ - s) = _ by
          rw [show n + 1 + (j + 1) = n + j + 2 by omega])) := by
  obtain ⟨hJ', h', hW, hμ, hWJ, hT, hβ, hBt, e, eX, e', fJ, f, hfJ, hf, rfl⟩ := hF
  have hwN := h₁.siteLevel_colour hw₁ (n + j)
  have eC := colour_beside (c := c) hci hmc hm' (n + j)
  have eT : slidTurn (decide ((M.point i).2 = P₀)) (n + j) w j 0 =
      M.levelBand i P₀ (n + j) (w + 2) j := by
    rw [slidTurn_zero, levelBand, if_pos (⟨by omega, by omega⟩ : j ≤ n + j ∧ j ≤ w + 2), bandStart]
    simp
  -- the ring of the slid component
  obtain ⟨haR, -, hμR, hWR, eR, fR, hfR, rfl⟩ := hR
  have eJ : ∀ {m₂ : Fin r → ℕ} {b : ℕ} (h₂ : M.IsBandSite m₂ c b P₀)
      (_ : m₂ = Function.update m i (n + j)) (_ : b = M.ringPlace c P₀ j 0 (w - j))
      {β W : List PlanarPiece} (_ : β = M.levelBand i P₀ (n + j) w (j + 0))
      (_ : W = slidTurn (decide ((M.point i).2 = P₀)) (n + j) w j 0)
      {hβ₂ : M.IsSiteWord m₂ c P₀ β}
      {hμ₂ : IsPlanarWord h₂.siteWidth h₂.siteWidth' (M.ringWord m₂ c b P₀ β)}
      {hW₂ : M.IsSiteWord (Function.update m₂ c (m₂ c + 2)) c P₀ W}
      {f₂ : h₂.siteArrow k q q' (g₀ - t) hβ₂ ⟶ h₂.update.siteArrow k q q' (g₀ - t) hW₂}
      (_ : h₂.IsRingBirth hβ₂ hμ₂ hW₂ f₂) {X Y : _}
      (E₁ : X = h₂.siteArrow k q q' (g₀ - t) hβ₂) (E₂ : h₂.update.siteArrow k q q' (g₀ - t) hW₂ = Y)
      (E₁' : X = hJ'.siteArrow k q q' (g₀ - t) hW)
      (E₂' : hJ'.update.siteArrow k q q' (g₀ - t) hWJ = Y),
      EqUpToUnit k (eqToHom E₁' ≫ fJ ≫ eqToHom E₂') (eqToHom E₁ ≫ f₂ ≫ eqToHom E₂) := by
    rintro m₂ b h₂ rfl rfl β W rfl rfl hβ₂ hμ₂ hW₂ f₂ hf₂ X Y E₁ E₂ E₁' E₂'
    obtain ⟨E₀, D, Dt, hE, hE', hD, -, hDt, -⟩ :=
      h.exists_smoothings_besideRing hc hci hmc rfl hJ' k (o := 0) rfl (by omega) (by omega)
    exact ((hJ'.eqUpToUnit_ringBirth ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDt⟩ ⟨_, _, hD⟩ hfJ
      hf₂).comp_right _).comp_left _
  -- the ring of the other component and the saddle back
  obtain ⟨ha, -, hβG, hWG, eG, fG, hfG, efG⟩ := h₁.isLevelCup_levelGen_cup hw₁ (k := k) (q := q)
    (q' := q') (g₀ := g₀) (j := j) (a := 0) (b := n) (n := n) (n' := n + 2) (t := t) (by omega)
    (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
    (ShiftedDottedTL.degree_cup _)
  obtain ⟨D, hD, hE₁⟩ := h'.exists_smoothing_start k hwN rfl (j := j) (o := 0) (by simp)
    (by simp) (by omega) (by simp; omega) (by omega)
  obtain ⟨D'', Dt, hD'', hDt, -, -⟩ := h'.exists_smoothings_end k hwN rfl (j := j) (o := 0)
    (by simp) (by simp) (by omega) (by simp; omega) (by omega)
  rw [show slidBridge (decide ((M.point i).2 = P₀)) (M.runsUp (M.point i))
      (Function.update m' i (n + j) i) = slidBridge _ _ (n + j)
        from congrArg _ (Function.update_self ..)] at hE₁ hD''
  rw [show slidTurn (decide ((M.point i).2 = P₀)) (Function.update m' i (n + j) i) =
      slidTurn _ (n + j)
        from congrArg _ (Function.update_self ..)] at hD
  rw [show M.levelBand i P₀ (Function.update m' i (n + j) i + 2) =
        M.levelBand i P₀ (n + j + 2) by simp] at hDt
  have eG' : ∀ {a : ℕ} (h₂ : M.IsBandSite (Function.update m' i (n + j)) i a P₀)
      (_ : a = M.ringPlace i P₀ j 0 (n + j - j)) {β W : List PlanarPiece}
      (_ : β = slidTurn (decide ((M.point i).2 = P₀)) (n + j) w j 0)
      (_ : W = M.levelBand i P₀ (n + j + 2) (w + 2) j)
      {hβ₂ : M.IsSiteWord (Function.update m' i (n + j)) i P₀ β}
      {hμ₂ : IsPlanarWord h₂.siteWidth h₂.siteWidth'
        (M.ringWord (Function.update m' i (n + j)) i a P₀ β)}
      {hW₂ : M.IsSiteWord (Function.update (Function.update m' i (n + j)) i
        (Function.update m' i (n + j) i + 2)) i P₀ W}
      {f₂ : h₂.siteArrow k q q' (g₀ - t) hβ₂ ⟶ h₂.update.siteArrow k q q' (g₀ - t) hW₂}
      (_ : h₂.IsRingBirth hβ₂ hμ₂ hW₂ f₂) {X Y : _}
      (E₁ : X = h₂.siteArrow k q q' (g₀ - t) hβ₂)
      (E₂ : h₂.update.siteArrow k q q' (g₀ - t) hW₂ = Y)
      (E₃ : h₁.bandArrow hw₁ k q q' (n + j + 2) j (g₀ - t) = Y)
      (E₁' : X = h'.siteArrow k q q' (g₀ - t) hT),
      EqUpToUnit k (eqToHom E₁' ≫ f ≫ eqToHom e')
        ((eqToHom E₁ ≫ f₂ ≫ eqToHom E₂) ≫ eqToHom E₃.symm ≫
          h₁.bandSaddle hw₁ k q q' (rfl : n + j + 2 = n + j + 2) j (j + 0 + 1) (g₀ - t)
            (g₀ - s)) := by
    rintro a h₂ rfl β W eβ rfl hβ₂ hμ₂ hW₂ f₂ hf₂ X Y E₁ E₂ E₃ E₁'
    subst eβ
    obtain ⟨Vb, Rb, hVb, hRb, eRb⟩ := h₁.exists_lift_band hw₁ (k := k) (q := q) (q' := q')
      h'.update rfl (N := n + j + 2) (by rw [Function.update_idem, Function.update_self])
      (show j ≤ n + j + 2 ∧ j ≤ w + 2 by omega)
      (show j + 0 + 1 ≤ n + j + 2 ∧ j + 0 + 1 ≤ w + 2 by omega) (g := g₀ - t) (g' := g₀ - s)
      (by omega) (E₂.trans E₃.symm) e'
    have hp := h'.isApartPair_ring_siteBridge k hwN rfl (j := j) (by simp) (by simp) (by omega)
    rw [Function.update_self] at hp
    have eb := eT.symm
    rw [eb] at hp
    obtain ⟨E₀, D₀, Dw, hE₀, hE₀', hD₀, hDw⟩ := h₁.exists_smoothings_levelRingAt (k := k) hw₁
      (N := n + j) (j := j) (a := 0) (b := n) (P := M.ringPlace i P₀ j 0 (n + j - j)) (by omega)
      (by omega) (by simp)
    simp only [eb] at hE₀ hE₀' hD₀
    obtain ⟨rfl, -⟩ := hE₀.unique hD
    have hne : D₀ ≠ Dt := h₁.ne_levelBand_of_endWord hw₁ (N := n + j) (j := j) (j' := j + 0 + 1)
      (a := 0) (b := n) (P := M.ringPlace i P₀ j 0 (n + j - j)) (by omega) (by omega) (by omega)
      (by omega) (by simp) (by rw [eb]; exact hD₀) hDt
    have key := hf.eqUpToUnit_ringBirth (h := h') hp hE₀ hE₀' hE₁ hD₀ hD'' hDw hDt hne
      (show g₀ - t - (g₀ - s) = -1 by omega) hVb hRb hf₂
    have s := (key.comp_right (eqToHom e')).comp_left (eqToHom E₁')
    simp only [Category.assoc, ← eRb, eqToHom_trans_assoc] at s ⊢
    exact s
  have kJ := eJ (hJ.colourAt (w - j + j) _ haR)
    (by rw [Nat.sub_add_cancel hj]; simp [← hmc, Function.update_comm hci.symm])
    rfl (by rw [levelBand_beside hc h.mark]; simp [Nat.sub_add_cancel hj])
    (by
      rw [levelBand_beside hc h.mark, eT, show w - j + 2 + j = w + 2 by omega])
    hfR E (eR.trans E') e (eX.trans (towerArrow_congr (by rw [eT]) _ _))
  have kG := eG' (h₁.colourAt (n + j) _ ha) (by simp)
    eT.symm
    (by rw [show n + 2 + j = n + j + 2 by omega]) hfG (rfl : h₁.bandArrow hw₁ k q q' (n + j) j
      (g₀ - t) = _) eG (show _ = h₁.bandArrow hw₁ k q q' (n + 2 + j) j (g₀ - t) by
        rw [show n + 2 + j = n + j + 2 by omega])
    (towerArrow_congr (by rw [eT]) _ _)
  have hback : ∀ {N' l' : ℕ} (e₂ : n + 2 + j = N') (el : j + 0 + 1 = l')
      (e₃ : h₁.bandArrow hw₁ k q q' N' l' (g₀ - s) =
        h₁.bandArrow hw₁ k q q' (n + j + 2) (j + 0 + 1) (g₀ - s)),
      h₁.bandSaddle hw₁ k q q' e₂ j l' (g₀ - t) (g₀ - s) ≫ eqToHom e₃ =
        eqToHom (by rw [show n + 2 + j = n + j + 2 by omega]) ≫
          h₁.bandSaddle hw₁ k q q' (rfl : n + j + 2 = n + j + 2) j (j + 0 + 1) (g₀ - t)
            (g₀ - s) := by
    intro N' l' e₂ el e₃
    subst e₂ el
    have : ∀ {N₂ : ℕ} (e₄ : n + 2 + j = N₂)
        (e₅ : h₁.bandArrow hw₁ k q q' (n + 2 + j) (j + 0 + 1) (g₀ - s) =
          h₁.bandArrow hw₁ k q q' N₂ (j + 0 + 1) (g₀ - s)),
        h₁.bandSaddle hw₁ k q q' (rfl : n + 2 + j = n + 2 + j) j (j + 0 + 1) (g₀ - t) (g₀ - s) ≫
          eqToHom e₅ = eqToHom (by rw [e₄]) ≫
            h₁.bandSaddle hw₁ k q q' (rfl : N₂ = N₂) j (j + 0 + 1) (g₀ - t) (g₀ - s) := by
      intro N₂ e₄ e₅
      subst e₄
      simp
    exact this (by omega) e₃
  have s₁ := kJ.comp_right (eqToHom (towerArrow_congr (by rw [eT]) _ _) ≫ f ≫ eqToHom e')
  have s₂ := kG.comp_left ((eqToHom E ≫ fR ≫ eqToHom (eR.trans E')))
  rw [efG]
  simp only [IsBandSite.levelBack, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at s₁ s₂ ⊢
  rw [hback (by omega) (by omega)]
  simp only [eqToHom_trans_assoc] at s₁ s₂ ⊢
  exact s₁.trans s₂

/-- **The ring of a band sum and the saddles out** are saddles out of the narrower band, the ring
of the slid component next to the band of `j` caps, the cup of the other component beside it and
the saddle back. -/
theorem eqUpToUnit_bandSumRing_saddles {n : ℕ} (hj : j ≤ w) (hN : w ≤ n + j) {g₀ tw t s : ℤ}
    (htw : t - tw = j - (w : ℤ)) (hts : t - s = 1)
    (hJ : M.IsBandSite (Function.update m i (n + j)) c 0 P₀)
    (hwJ : (M.siteLevel (Function.update m i (n + j)) c)[M.besidePlace c P₀]? = some (n + j))
    (E : h.bandArrow hw k q q' (n + j) j (g₀ - t) =
      hJ.bandLevel hwJ k q q' g₀ j t (w - j))
    (E' : hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2) =
      h₁.bandArrow hw₁ k q q' (n + j) j (g₀ - t))
    {R : hJ.bandLevel hwJ k q q' g₀ j t (w - j) ⟶ hJ.bandLevel hwJ k q q' g₀ j t (w - j + 2)}
    (hR : hJ.IsLevelCup hwJ k q q' g₀ j (M.ringPlace c P₀ j 0 (w - j)) R)
    {F : h.bandArrow hw k q q' (n + j) w (g₀ - tw) ⟶
      h₁.bandArrow hw₁ k q q' (n + j + 2) (w + 2) (g₀ - tw)}
    (hF : h.IsBandSumRing k hw h₁ hw₁ (c := c) q q' j (n + j) F) :
    EqUpToUnit k
      (F ≫ h₁.bandSaddle hw₁ k q q' (show n + j + 2 = n + 1 + (j + 1) by omega) (w + 2) (j + 1)
        (g₀ - tw) (g₀ - s))
      (h.bandSaddle hw k q q' (rfl : n + j = n + j) w j (g₀ - tw) (g₀ - t) ≫
        (eqToHom E ≫ R ≫ eqToHom E') ≫
        h₁.levelGen hw₁ k q q' g₀ j .cup 0 n (t := t) (s := t) (n := n) (n' := n + 2)
          (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod, Nat.add_comm])
          (ShiftedDottedTL.degree_cup _) ≫
        h₁.levelBack hw₁ k q q' g₀ j (t := t) (s := s) (n := n + 1) (m' := n + 2) hts rfl) := by
  obtain ⟨o, rfl⟩ : ∃ o, w = j + o := ⟨w - j, by omega⟩
  obtain ⟨Fo, hFo⟩ := h.exists_bridgedRing hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q')
    (j := j) (o := o) (N := n + j) (g := g₀ - tw) (g₁ := g₀ - tw + 1) hN le_rfl (by ring)
  obtain ⟨Fz, hFz⟩ := h.exists_bridgedRing hw hc hci hmc hm' h₁ hw₁ (k := k) (q := q) (q' := q')
    (j := j) (o := 0) (N := n + j) (g := g₀ - t) (g₁ := g₀ - s) (by omega) (by omega) (by omega)
  have a₁ := (h.eqUpToUnit_bandSumRing_saddle hw hc hci hmc hm' h₁ hw₁ hN rfl
    (show g₀ - tw - (g₀ - tw + 1) = -1 by ring) hF hFo).comp_right
      (h₁.bandSaddle hw₁ k q q' (rfl : n + j + 2 = n + j + 2) (j + o + 1) (j + 0 + 1)
        (g₀ - tw + 1) (g₀ - s))
  have a₂ := h.eqUpToUnit_bridgedRing_saddles hw hc hci hmc hm' h₁ hw₁ hN le_rfl
    (show g₀ - tw - (g₀ - tw + 1) = -1 by ring)
    (show g₀ - t - (g₀ - tw) = o by push_cast at htw; omega)
    (show g₀ - s - (g₀ - tw + 1) = o by push_cast at htw; omega) hFo hFz
  have a₃ := (h.eqUpToUnit_bridgedRing_zero hw hc hci hmc hm' h₁ hw₁ hj hts hJ hwJ E E' hR
    hFz).comp_left (h.bandSaddle hw k q q' (rfl : n + j = n + j) (j + o) (j + 0) (g₀ - tw)
      (g₀ - t))
  simp only [eqToHom_refl, Category.id_comp, Category.assoc] at a₁
  rw [h₁.bandSaddle_comp hw₁ _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (Or.inr ⟨by omega, by omega⟩) (by omega) (by push_cast at htw; omega)] at a₁
  have main := a₁.trans (a₂.trans a₃)
  have cast : ∀ {N' l' : ℕ} (e : n + j + 2 = N') (el : j + 0 + 1 = l')
      (e₂ : h₁.bandArrow hw₁ k q q' (n + j + 2) (j + 0 + 1) (g₀ - s) =
        h₁.bandArrow hw₁ k q q' N' l' (g₀ - s)),
      h₁.bandSaddle hw₁ k q q' e (j + o + 2) l' (g₀ - tw) (g₀ - s) =
        h₁.bandSaddle hw₁ k q q' (rfl : n + j + 2 = n + j + 2) (j + o + 2) (j + 0 + 1) (g₀ - tw)
          (g₀ - s) ≫ eqToHom e₂ := by
    intro N' l' e el e₂
    subst e el
    simp
  have back := main.comp_right (eqToHom (by
    rw [show n + 1 + (j + 1) = n + j + 2 by omega] :
      h₁.bandArrow hw₁ k q q' (n + j + 2) (j + 0 + 1) (g₀ - s) =
        h₁.bandArrow hw₁ k q q' (n + 1 + (j + 1)) (j + 1) (g₀ - s)))
  rw [Category.assoc, ← cast (by omega) rfl] at back
  simpa using back

end TangleMarking.IsBandSite

end FoamCat

end
