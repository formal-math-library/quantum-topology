/-
Annuli born and dying beside the mark, through the cut at the level of the mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloGenMap
import Canon.Lemmas.FoamCategories.Kirby.AnnulusUnique
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassSteps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteJunctions
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleRetraction

/-!
# Annuli through the cut

At the level of the mark the movie of an annulus is read in the towers cut there.  A turnback is
born beside the mark with the cup at the mark in the middle stage, goes round the component as a
turnback past the middle stage, and at the other side the middle stage has the saddle.  Up to a
unit this composite is the annulus, whatever moves of the three stages are taken at the two ends.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.IsWayChain`: composites of the slides and the steps.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_startRetract`: births and deaths beside the mark.
* `FoamCat.TangleMarking.IsBandSite.exists_wayMovie`: the way as local moves.
* `FoamCat.TangleMarking.IsBandSite.exists_annulusWay`: annuli born and dying.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
  {hS' : towerAfter n S' = b}

/-- A nonzero map of one stage, lifted where a canonical move is, is a unit times that move. -/
theorem IsTopMove.eqUpToUnit_lift {f f' : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsTopMove pos f) {m c : ℕ} {B B' : List TowerStage} {hB : towerAfter m B = c}
    {hB' : towerAfter m B' = c} {G : towerArrow k m B hB ⟶ towerArrow k m B' hB'}
    (hG : IsLift pos G f') (hl : B.length = 1) (hl' : B'.length = 1) (hne : G ≠ 0) :
    EqUpToUnit k f' f := by
  obtain ⟨m₁, c₁, h, q, q', w, w', hp, hp', ht, hlift⟩ := hf
  obtain ⟨pre, post, hpre, -, eS, eS', hlp, -⟩ := id hG
  obtain ⟨pre₁, post₁, hpre₁, -, eT, eT', hlp₁, -⟩ := id hlift
  obtain ⟨rfl, e⟩ := List.append_inj (eS.symm.trans eT) (hlp.trans hlp₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e (by simpa using hl)
  obtain ⟨-, e'⟩ := List.append_inj (eS'.symm.trans eT') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e' (by simpa using hl')
  obtain rfl : m = m₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hB.symm.trans hp.after
  exact hG.eqUpToUnit hlift (eqUpToUnit_topClass h ht hne)

/-- `f` is the lift at `pos` of a map of windows of `l` and `l'` stages that is not zero. -/
def IsNonzeroLift (pos l l' : ℕ) (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (m c : ℕ) (B B' : List TowerStage) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (G : towerArrow k m B hB ⟶ towerArrow k m B' hB'),
    B.length = l ∧ B'.length = l' ∧ G ≠ 0 ∧ IsLift pos G f

namespace IsNonzeroLift

variable {l l' l'' : ℕ} {S'' : List TowerStage} {hS'' : towerAfter n S'' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
  {g : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''}

/-- A local move is one. -/
theorem of_isStageMove (h : IsStageMove pos S S' hS hS' f) : IsNonzeroLift pos 3 3 f := by
  obtain ⟨x, y, z, x', y', z', m, c, hB, hB', G, hG, hlift⟩ := h.exists_isLift
  exact ⟨m, c, _, _, hB, hB', G, rfl, rfl, hG, hlift⟩

/-- With three stages it is a local move. -/
theorem isStageMove (h : IsNonzeroLift pos 3 3 f) : IsStageMove pos S S' hS hS' f := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := h
  exact hlift.isStageMove_of_length hl hl' hG

/-- An isomorphism of windows before it. -/
theorem iso_comp (h : IsNonzeroLift pos l' l'' g) (hf : IsWindowIso pos l l' f) :
    IsNonzeroLift pos l l'' (f ≫ g) := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := hf
  obtain ⟨m₁, c₁, C, C', hC, hC', H, hk, hk', hH, hlift'⟩ := h
  obtain ⟨pre, post, hpre, -, -, eS', hlp, -⟩ := id hlift
  obtain ⟨pre₁, post₁, hpre₁, -, eS₁, -, hlp₁, -⟩ := id hlift'
  obtain ⟨rfl, e₁⟩ := List.append_inj (eS'.symm.trans eS₁) (hlp.trans hlp₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hl'.trans hk.symm)
  obtain rfl : m = m₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hB'.symm.trans hC
  exact ⟨m, c, B, C', hB, hC', G ≫ H, hl, hk',
    fun e => hH ((cancel_epi G).1 (e.trans Limits.comp_zero.symm)), hlift.comp hlift'⟩

/-- An isomorphism of windows after it. -/
theorem comp_iso (h : IsNonzeroLift pos l l' f) (hg : IsWindowIso pos l' l'' g) :
    IsNonzeroLift pos l l'' (f ≫ g) := by
  obtain ⟨m, c, B, B', hB, hB', G, hl, hl', hG, hlift⟩ := h
  obtain ⟨m₁, c₁, C, C', hC, hC', H, hk, hk', hH, hlift'⟩ := hg
  obtain ⟨pre, post, hpre, -, -, eS', hlp, -⟩ := id hlift
  obtain ⟨pre₁, post₁, hpre₁, -, eS₁, -, hlp₁, -⟩ := id hlift'
  obtain ⟨rfl, e₁⟩ := List.append_inj (eS'.symm.trans eS₁) (hlp.trans hlp₁.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hl'.trans hk.symm)
  obtain rfl : m = m₁ := hpre.symm.trans hpre₁
  obtain rfl : c = c₁ := hB'.symm.trans hC
  exact ⟨m, c, B, C', hB, hC', G ≫ H, hl, hk',
    fun e => hG ((cancel_mono H).1 (e.trans Limits.zero_comp.symm)), hlift.comp hlift'⟩

end IsNonzeroLift

/-- **Two moves of three planar stages differ by a unit** where no room is left for a dot. -/
theorem eqUpToUnit_localMoves {pre post B B' : List TowerStage} {m c l l' : ℕ} {δ : ℤ}
    (hl : pre.length = pos) (hlB : B.length = 3) (hlB' : B'.length = 3)
    (hpre : towerAfter n pre = m) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post))
    (hc : wordCrossings (stagesWord B) = 0) (hc' : wordCrossings (stagesWord B') = 0)
    (hL : HasLoops k m (stagesWord B) l) (hL' : HasLoops k m (stagesWord B') l')
    (eh : stagesHShift B = stagesHShift B') (eq : stagesQShift B - stagesQShift B' = δ)
    (hd : (l : ℤ) + l' ≤ δ + 1) {f g : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsStageMove pos S S' hS hS' f) (hg : IsStageMove pos S S' hS hS' g) :
    EqUpToUnit k f g := by
  have key : ∀ {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'},
      IsStageMove pos S S' hS hS' f → ∃ G : towerArrow k m B hB ⟶ towerArrow k m B' hB',
        G ≠ 0 ∧ IsLift pos G f := by
    intro f hf
    obtain ⟨x, y, z, x', y', z', m₁, c₁, hD, hD', G, hG, hGl⟩ := hf.exists_isLift
    obtain ⟨P, Q, hP, -, e, e', hl₁, -⟩ := id hGl
    obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans e) (hl.trans hl₁.symm)
    obtain ⟨d, -⟩ := List.append_inj e₂ (by simp [hlB])
    obtain ⟨-, e₂'⟩ := List.append_inj (eS'.symm.trans e') rfl
    obtain ⟨d', -⟩ := List.append_inj e₂' (by simp [hlB'])
    obtain ⟨G', hG', hne⟩ := hGl.exists_congr_window (hD := hB) (hD' := hB')
      (hP.symm.trans hpre) (by rw [← hD, ← d, hP.symm.trans hpre, hB]) d.symm d'.symm
    exact ⟨G', hne hG, hG'⟩
  obtain ⟨F, hF, hFl⟩ := key hf
  obtain ⟨F', hF', hFl'⟩ := key hg
  exact hFl.eqUpToUnit hFl' (eqUpToUnit_planarStages hc hc' hL hL' eh eq hd hF hF')

/-- A lift at one stage is a unit times a canonical move there, out of an equal tower. -/
theorem IsTopMove.eqUpToUnit_eqToHom_comp {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsTopMove pos f) {R : List TowerStage} {hR : towerAfter n R = b}
    {F : towerArrow k n R hR ⟶ towerArrow k n S' hS'} (e : R = S) (hF : IsNonzeroLift pos 1 1 F) :
    EqUpToUnit k F (eqToHom (towerArrow_congr e hR hS) ≫ f) := by
  subst e
  obtain ⟨_, _, _, _, _, _, _, l, l', hne, hG⟩ := hF
  simpa using hf.eqUpToUnit_lift hG l l' hne

/-- A lift at one stage is a unit times a canonical move there, into an equal tower. -/
theorem IsTopMove.eqUpToUnit_comp_eqToHom {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsTopMove pos f) {R : List TowerStage} {hR : towerAfter n R = b}
    {F : towerArrow k n S hS ⟶ towerArrow k n R hR} (e : S' = R) (hF : IsNonzeroLift pos 1 1 F) :
    EqUpToUnit k F (f ≫ eqToHom (towerArrow_congr e hS' hR)) := by
  subst e
  obtain ⟨_, _, _, _, _, _, _, l, l', hne, hG⟩ := hF
  simpa using hf.eqUpToUnit_lift hG l l' hne

/-- A nonzero lift out of an equal tower. -/
theorem IsNonzeroLift.eqToHom_comp {l l' : ℕ} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (h : IsNonzeroLift pos l l' f) {R : List TowerStage} (e : R = S) (hR : towerAfter n R = b) :
    IsNonzeroLift pos l l' (eqToHom (towerArrow_congr e hR hS) ≫ f) := by
  subst e
  simpa using h

/-- A nonzero lift into an equal tower. -/
theorem IsNonzeroLift.comp_eqToHom {l l' : ℕ} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (h : IsNonzeroLift pos l l' f) {R : List TowerStage} (e : S' = R) (hR : towerAfter n R = b) :
    IsNonzeroLift pos l l' (f ≫ eqToHom (towerArrow_congr e hS' hR)) := by
  subst e
  simpa using h

namespace TangleMarking

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}

/-- The mark is at the layer of the first segment of its component or above it. -/
theorem point_level_first (M : TangleMarking T) (i : Fin r) :
    (M.point i).1 = M.stepLevel i 0 ∨ (M.point i).1 = M.stepLevel i 0 + 1 := by
  have h0 := M.one_lt_length_path i
  obtain ⟨σ, hσ, -, tσ, -⟩ := M.exists_pathSegment i (x := 0) (by omega)
  obtain ⟨l, -, hσ'⟩ := segmentAt_eq_some.1 hσ
  rw [← M.pathPoint_zero i, ← tσ, M.stepLevel_eq (show 0 < (M.path i).length by omega)]
  rcases ((isEnd_layerSegments hσ').1 σ.tail).1 (Or.inl rfl) with ⟨e, -⟩ | ⟨e, -⟩
  exacts [Or.inl e, Or.inr e]

/-- Lowering the colours at the component by one raises the shift in the middle. -/
theorem IsCutShift.add_single {τ : Fin r → ℤ} {q q' : ℕ → ℤ} {g : ℤ} (e : ℤ)
    (he : e = 1 ∨ e = -1) (hs : M.IsCutShift i (τ - e • Pi.single i 1) q q' g) :
    M.IsCutShift i τ q q' (g - e) := by
  have key : ∀ l, M.levelShift (fun c => -(τ - e • Pi.single i 1 : Fin r → ℤ) c) l =
      M.levelShift (fun c => -τ c) l + if (M.point i).1 = l then e else 0 := by
    intro l
    rcases he with rfl | rfl
    · rw [one_smul]
      exact M.levelShift_sub_single τ l
    · rw [show τ - (-1 : ℤ) • Pi.single i 1 = τ + Pi.single i 1 by simp,
        levelShift_add_single (i := i) τ l]
      split_ifs <;> simp
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rw [hs.1 l hl, key, if_neg hl.ne', add_zero]
  · rw [hs.2.1 l hl, key, if_neg hl.ne, add_zero]
  · have := hs.2.2
    rw [key, if_pos rfl] at this
    omega

variable (h : M.IsBandSite m i a P₀) (q q' : ℕ → ℤ)

include h

/-- **A composite of the steps of the way**: one isomorphism of three stages at each slide, and
one at the cut between two slides. -/
def IsBandSite.IsWayChain {k : Type} [Field k] {g : ℤ} {β : List PlanarPiece}
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' β) {hst : IsPassState (M.path i).length 0 true} :
    ∀ (y : ℕ) {hst' : IsPassState (M.path i).length y false},
      (h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst' q q' g hβ) → Prop
  | 0, _, _ => False
  | 1, _, φ => IsWindowIso (if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
      else 2 * M.stepLevel i 0 + 2) 3 3 φ
  | y + 2, hst', φ => ∃ (s₁ : IsPassState (M.path i).length (y + 1) false)
      (s₂ : IsPassState (M.path i).length (y + 1) true)
      (ψ : h.passArrow k hst q q' g hβ ⟶ h.passArrow k s₁ q q' g hβ)
      (τ : h.passArrow k s₁ q q' g hβ ⟶ h.passArrow k s₂ q q' g hβ)
      (χ : h.passArrow k s₂ q q' g hβ ⟶ h.passArrow k hst' q q' g hβ),
      IsBandSite.IsWayChain hβ (y + 1) ψ ∧ IsWindowIso (2 * (M.point i).1) 3 3 τ ∧
      IsWindowIso (if M.stepLevel i (y + 1) < (M.point i).1 then 2 * M.stepLevel i (y + 1)
        else 2 * M.stepLevel i (y + 1) + 2) 3 3 χ ∧
      φ = ψ ≫ τ ≫ χ

/-- The windows at the start of the way: straight strands, and a circle at the mark. -/
theorem IsBandSite.exists_startCut (g g₁ : ℤ) :
    ∃ (pre post : List TowerStage) (n p : ℕ) (B B' : List TowerStage),
      pre.length = 2 * (M.point i).1 ∧ B.length = 3 ∧ B'.length = 3 ∧ p ≤ n ∧
      towerAfter n B = n ∧ towerAfter n B' = n ∧ stagesWord B = [] ∧
      stagesWord B' = [PlanarPiece.cup p, PlanarPiece.cap p] ∧
      stagesHShift B = stagesHShift B' ∧ stagesQShift B - stagesQShift B' = g - g₁ ∧
      towerAfter u.length pre = n ∧ towerAfter n post = v.length ∧
      M.siteTower m i P₀ q q' g [] = pre ++ (B ++ post) ∧
      M.passTower m i a P₀ 0 true q q' g₁ (M.ringWord m i a P₀ []) = pre ++ (B' ++ post) := by
  obtain ⟨pre, post, X, Z, X₀, Z₀, up, hl, hup, e₁, e₂, e₃, e₄, e₅, e₆, eX, eZ, eS, eS₀⟩ :=
    h.exists_startWindow q q' g₁ g (M.ringWord m i a P₀ []) []
  obtain ⟨pre', post', hl', hpre', e', -⟩ := middleTower_surgery_middle
    (γ := (0, g, ([] : List PlanarPiece))) (γ₁ := (0, g, ([] : List PlanarPiece)))
    (μ := segmentBase T.layers m) (base := cableBase m)
    (P := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1)
    (Q := lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1) (q := q) (s := q)
    (P' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1)
    (Q' := upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) (M.point i).1) (q' := q') (s' := q') h.lt
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨rfl, -⟩ := List.append_inj
    (e'.symm.trans (show middleTower _ _ _ _ _ _ _ _ _ = _ from eS₀)) (hl'.trans hl.symm)
  have hn : towerAfter u.length pre' = M.siteStrands m i := hpre' ▸ h.towerAfter_below_cut q
  set p := M.siteOffset m i (M.point i).2 + if up then a else m i - a
  have hp : p ≤ M.siteStrands m i := by
    obtain ⟨y, hy, hyi, -⟩ := M.exists_markStrand i
    have ha := h.place_le
    have hy' : (M.siteLevel m i)[(M.point i).2]? = some (m i) := by
      simp [siteLevel, hy, hyi, cableBase]
    have key : M.siteOffset m i (M.point i).2 + m i ≤ M.siteStrands m i := by
      rw [siteStrands, ← List.take_append_drop ((M.point i).2 + 1) (M.siteLevel m i),
        List.take_add_one, hy']
      simp [siteOffset, siteLevel, List.map_take]
    simp only [p]
    split_ifs <;> omega
  have wordB : stagesWord [X, ((0 : ℤ), g₁, (M.ringWord m i a P₀ []).map
      (move (M.siteOffset m i P₀))), Z] = [PlanarPiece.cup p, PlanarPiece.cap p] := by
    simp only [stagesWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, TowerStage.word]
    simp only [TowerStage.word] at eX eZ
    rw [eX, eZ, h.siteOffset_mark, ringWord, hup]
    simp only [p, h.siteOffset_mark]
    cases up <;> simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, Nat.add_assoc]
  have hB : towerAfter (M.siteStrands m i) [X₀, ((0 : ℤ), g, ([] : List PlanarPiece)), Z₀] =
      M.siteStrands m i := by
    rw [towerAfter_three, e₁, e₂]
    rfl
  have hB' : towerAfter (M.siteStrands m i) [X, ((0 : ℤ), g₁, (M.ringWord m i a P₀ []).map
      (move (M.siteOffset m i P₀))), Z] = M.siteStrands m i := by
    rw [← wordAfter_stagesWord, wordB]
    simp [wordAfter, PlanarPiece.after]
  have hpost : towerAfter (M.siteStrands m i) post = v.length := by
    have := h.towerAfter_siteTower q q' g (show M.IsSiteWord m i P₀ [] from ⟨trivial, rfl, rfl⟩)
    rwa [eS₀, towerAfter_append, hn, List.map_nil, towerAfter_append, hB] at this
  refine ⟨pre', post, _, p, _, _, hl', rfl, rfl, hp, hB, hB', ?_, wordB, ?_, ?_, hn, hpost,
    eS₀, eS⟩
  · simp [stagesWord, e₁, e₂, TowerStage.word] at e₁ e₂ ⊢
  · simp [stagesHShift, TowerStage.hShift] at e₃ e₄ ⊢
    omega
  · simp [stagesQShift, TowerStage.qShift] at e₅ e₆ ⊢
    omega

variable {k : Type} [Field k]

/-- **Births and deaths beside the mark**: maps of three stages with retractions. -/
theorem IsBandSite.exists_startRetract {g g₁ : ℤ} (hg : g - g₁ = 1 ∨ g - g₁ = -1)
    (hst : IsPassState (M.path i).length 0 true)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ []))
    (hn : M.IsSiteWord m i P₀ []) :
    ∃ (B : h.siteArrow k q q' g hn ⟶ h.passArrow k hst q q' g₁ hβ)
      (R : h.passArrow k hst q q' g₁ hβ ⟶ h.siteArrow k q q' g hn),
      IsWindowRetract (2 * (M.point i).1) 3 3 B R := by
  obtain ⟨pre, post, n, p, B, B', hl, hlB, hlB', hp, hB, hB', w, w', eh, eq, hpre, hpost, eS,
    eS'⟩ := h.exists_startCut q q' g g₁
  obtain ⟨f, f', hf⟩ := exists_retraction_insert (k := k) (S := B) (S' := B') (v := []) (x := [])
    (j := p) (by rw [w]; exact .refl _ _) (by rw [w']; exact .refl _ _) hp hB hB'
    (by rw [w, w', eh]; simp [PlanarPiece.crossings]) (δ := g - g₁) hg
    (by rw [eh, eq]; ring)
  obtain ⟨F, hF⟩ := exists_isLift f (hS := h.towerAfter_siteTower q q' g hn)
    (hS' := h.towerAfter_passTower hst hβ q q' g₁) eS eS' hpre hpost
  obtain ⟨F', hF'⟩ := exists_isLift f' (hS := h.towerAfter_passTower hst hβ q q' g₁)
    (hS' := h.towerAfter_siteTower q q' g hn) eS' eS hpre hpost
  exact ⟨F, F', hl ▸ ⟨n, n, B, B', hB, hB', f, f', hlB, hlB', hf, hF, hF'⟩⟩

/-- **Two moves of the three stages at the start differ by a unit**, born or dying. -/
theorem IsBandSite.eqUpToUnit_startMoves {g g₁ : ℤ}
    {hst : IsPassState (M.path i).length 0 true}
    {hβ : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ [])}
    {hn : M.IsSiteWord m i P₀ []} :
    (g - g₁ = 1 → ∀ {B B₁ : h.siteArrow k q q' g hn ⟶ h.passArrow k hst q q' g₁ hβ},
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hn)
          (h.towerAfter_passTower hst hβ q q' g₁) B →
        IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_siteTower q q' g hn)
          (h.towerAfter_passTower hst hβ q q' g₁) B₁ → EqUpToUnit k B B₁) ∧
    (g₁ - g = 1 → ∀ {D D₁ : h.passArrow k hst q q' g₁ hβ ⟶ h.siteArrow k q q' g hn},
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hβ q q' g₁)
          (h.towerAfter_siteTower q q' g hn) D →
        IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hβ q q' g₁)
          (h.towerAfter_siteTower q q' g hn) D₁ → EqUpToUnit k D D₁) := by
  obtain ⟨pre, post, n, p, B, B', hl, hlB, hlB', hp, hB, hB', w, w', eh, eq, hpre, hpost, eS,
    eS'⟩ := h.exists_startCut q q' g g₁
  have l₀ : HasLoops k n (stagesWord B) 0 := w ▸ ⟨_, _, HasSmoothing.nil n⟩
  have l₁ : HasLoops k n (stagesWord B') 1 := by
    rw [w']
    simpa using HasLoops.circle_above (k := k) (w := []) ⟨_, _, HasSmoothing.nil n⟩
      (show p ≤ wordAfter n [] from hp)
  have c₀ : wordCrossings (stagesWord B) = 0 := by rw [w]; rfl
  have c₁ : wordCrossings (stagesWord B') = 0 := by rw [w']; rfl
  constructor <;> intro hg D D₁ hD hD₁
  · exact eqUpToUnit_localMoves hl hlB hlB' hpre hB hB' eS eS' c₀ c₁ l₀ l₁ eh
      (δ := 1) (by omega) (by norm_num) hD hD₁
  · exact eqUpToUnit_localMoves hl hlB' hlB hpre hB' hB eS' eS c₁ c₀ l₁ l₀ eh.symm
      (δ := 1) (by omega) (by norm_num) hD hD₁

/-- **The way as local moves.** -/
theorem IsBandSite.exists_wayMovie (S : M.SoloMoves k m i a h.place_le) {x : ℕ}
    (hx : x + 1 < (M.path i).length) (hst : IsPassState (M.path i).length 0 true)
    (hst' : IsPassState (M.path i).length (x + 1) false)
    (hβ : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ [])) :
    ∃ φ : h.PassFamily k hst hst' q q',
      (∀ g β hβ, IsIso (φ g β hβ)) ∧ h.IsNaturalPass φ ∧ h.IsDotPass φ ∧
      (∀ g β hβ, h.IsWayChain q q' (g := g) hβ (x + 1) (φ g β hβ)) ∧
      ∀ (τ : Fin r → ℤ) (g : ℤ), M.IsCutShift i τ q q' g →
      ∀ {Y : List TowerStage} {hY : towerAfter u.length Y = v.length}
        {st : towerArrow k u.length Y hY ⟶ h.passArrow k hst q q' g hβ}
        {sp : h.passArrow k hst q q' g hβ ⟶ towerArrow k u.length Y hY},
      IsWindowRetract (2 * (M.point i).1) 1 3 st sp →
      ((∃ F : towerArrow k u.length Y hY ⟶ M.soloObj k h.place_le 1 τ,
          IsStageMove (2 * M.stepLevel i 0) _ _ hY (M.towerAfter_turnTower
            (M.isTurnOn_soloPairs h.place_le h.place_le 1).1
            (M.isTurnOn_soloPairs h.place_le h.place_le 1).2 τ) F) ∨
        ∃ F : M.soloObj k h.place_le 1 τ ⟶ towerArrow k u.length Y hY,
          IsStageMove (2 * M.stepLevel i 0) _ _ (M.towerAfter_turnTower
            (M.isTurnOn_soloPairs h.place_le h.place_le 1).1
            (M.isTurnOn_soloPairs h.place_le h.place_le 1).2 τ) hY F) →
      ∃ (θ : M.soloObj k h.place_le (x + 1) τ ⟶ h.passArrow k hst' q q' g hβ)
        (f : ∀ n, M.soloObj k h.place_le (n + 1) τ ⟶ M.soloObj k h.place_le (n + 2) τ)
        (f' : ∀ n, M.soloObj k h.place_le (n + 2) τ ⟶ M.soloObj k h.place_le (n + 1) τ)
        (st' : towerArrow k u.length Y hY ⟶ M.soloObj k h.place_le 1 τ)
        (sp' : M.soloObj k h.place_le 1 τ ⟶ towerArrow k u.length Y hY),
        IsWindowIso (2 * (M.point i).1) 1 3 θ ∧
        IsStageMove (2 * M.stepLevel i 0) _ _ hY (M.towerAfter_turnTower
          (M.isTurnOn_soloPairs h.place_le h.place_le 1).1
          (M.isTurnOn_soloPairs h.place_le h.place_le 1).2 τ) st' ∧
        IsStageMove (2 * M.stepLevel i 0) _ _ (M.towerAfter_turnTower
          (M.isTurnOn_soloPairs h.place_le h.place_le 1).1
          (M.isTurnOn_soloPairs h.place_le h.place_le 1).2 τ) hY sp' ∧
        (∀ n < x, f n ≫ f' n = 𝟙 _ ∧ f' n ≫ f n = 𝟙 _ ∧
          IsStageMove (2 * M.stepLevel i (n + 1)) _ _ (M.towerAfter_turnTower
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 1)).1
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 1)).2 τ) (M.towerAfter_turnTower
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 2)).1
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 2)).2 τ) (f n) ∧
          IsStageMove (2 * M.stepLevel i (n + 1)) _ _ (M.towerAfter_turnTower
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 2)).1
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 2)).2 τ) (M.towerAfter_turnTower
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 1)).1
            (M.isTurnOn_soloPairs h.place_le h.place_le (n + 1)).2 τ) (f' n)) ∧
        st' ≫ seqComp (X := fun n => M.soloObj k h.place_le (n + 1) τ) f x ≫ θ =
          st ≫ φ g _ hβ ∧
        ∀ R, φ g _ hβ ≫ R = 𝟙 _ →
          seqComp (X := fun n => M.soloObj k h.place_le (n + 1) τ) f x ≫ θ ≫ R ≫ sp = sp' := by
  induction x with
  | zero =>
    obtain ⟨pos, B, B', n, c, hB, hB', G, χ, hG, hχG, hχ, hn, hd, hlB, hlB', epos⟩ :=
      h.exists_passSlide (k := k) q q' (x := 0) (by omega) hst hst'
    refine ⟨χ, hχ, hn, hd, fun g β hβ' => ?_, fun τ g hs Y hY st sp hsp hF => ?_⟩
    · show IsWindowIso _ 3 3 _
      rw [M.stepLevel_eq (show 0 < (M.path i).length by omega)]; subst epos
      exact ⟨n, c, B, B', hB, hB', G, hlB, hlB', hG, hχG g β hβ'⟩
    obtain ⟨θ, hθ⟩ := h.exists_turnCut (k := k) (x := 1) le_rfl (by omega) hst' hs
    have := hθ.isIso
    have hχ₀ := hχ g _ hβ
    have wχ : IsWindowIso pos 3 3 (χ g _ hβ) :=
      ⟨n, c, B, B', hB, hB', G, hlB, hlB', hG, hχG g _ hβ⟩
    replace epos : pos = if M.stepLevel i 0 < (M.point i).1 then 2 * M.stepLevel i 0
        else 2 * M.stepLevel i 0 + 2 := by
      rw [M.stepLevel_eq (show 0 < (M.path i).length by omega)]; exact epos
    set p₀ := 2 * M.stepLevel i 0 with hp₀
    have hj : p₀ ≤ 2 * (M.point i).1 ∧ 2 * (M.point i).1 ≤ p₀ + 2 ∧ p₀ ≤ pos ∧ pos ≤ p₀ + 2 := by
      have := M.point_level_first i
      split_ifs at epos <;> omega
    have hlenY : p₀ + 3 ≤ Y.length := by
      rcases hF with ⟨F, hF⟩ | ⟨F, hF⟩ <;>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, P, Q, -, -, e, e', hl, -⟩ :=
          hF.exists_isLift
      · simp [e]; omega
      · simp [e']; omega
    have hlen : (M.passTower m i a P₀ 0 true q q' g (M.ringWord m i a P₀ [])).length =
        Y.length + 2 := by
      obtain ⟨_, _, C, C', _, _, _, _, hC, hC', -, hl, -⟩ := hsp
      obtain ⟨P, Q, -, -, e, e', -, -⟩ := hl
      simp [e, e']; omega
    have hlen' : (M.passTower m i a P₀ 1 false q q' g (M.ringWord m i a P₀ [])).length =
        Y.length + 2 := by
      obtain ⟨P, Q, -, -, e, e', -, -⟩ := hχG g _ hβ
      rw [← hlen, e, e']
      simp; omega
    have w₁ := hsp.widen (lo := p₀) (L := 3) (L' := 5) hj.1 (by omega) hlenY rfl
    have w₂ := wχ.retract.widen (lo := p₀) (L := 5) (L' := 5) hj.2.2.1 (by omega) (by omega) rfl
    have w₃ := hθ.retract_symm.widen (lo := p₀) (L := 5) (L' := 3) hj.1 (by omega) (by omega) rfl
    obtain ⟨l₁, l₂⟩ := ((w₁.comp w₂).comp w₃).isStageMove_of_source hF
    refine ⟨θ, fun _ => 0, fun _ => 0, _, _, hθ, l₁, l₂, fun n hn => absurd hn n.not_lt_zero,
      by simp [seqComp], fun R hR => ?_⟩
    obtain rfl : R = inv (χ g _ hβ) := IsIso.eq_inv_of_hom_inv_id hR
    simp [seqComp]
  | succ x ih =>
    have s₁ : IsPassState (M.path i).length (x + 1) false := by simp [IsPassState]; omega
    have s₂ : IsPassState (M.path i).length (x + 1) true := by simp [IsPassState]; omega
    obtain ⟨φ, hφ, hn, hd, hw₀, hmovie⟩ := ih (by omega) s₁
    obtain ⟨ψ, hψ, hn', hd', hψG⟩ :=
      h.exists_passTransfer (k := k) q q' (x := x + 1) (by omega) (by omega) s₁ s₂
    obtain ⟨pos, B, B', n, c, hB, hB', G, χ, hG, hχG, hχ, hn'', hd'', hlB, hlB', epos⟩ :=
      h.exists_passSlide (k := k) q q' (x := x + 1) (by omega) s₂ hst'
    refine ⟨fun g β hβ => (φ g β hβ ≫ ψ g β hβ) ≫ χ g β hβ, fun g β hβ => ?_,
      IsNaturalPass.comp (φ := fun g β hβ => φ g β hβ ≫ ψ g β hβ) (ψ := χ)
        (IsNaturalPass.comp (φ := φ) (ψ := ψ) hn hn') hn'',
      IsDotPass.comp (φ := fun g β hβ => φ g β hβ ≫ ψ g β hβ) (ψ := χ)
        (IsDotPass.comp (φ := φ) (ψ := ψ) hd hd') hd'', fun g β hβ' => ?_,
      fun τ g hs Y hY st sp hsp hF => ?_⟩
    · have := hφ g β hβ; have := hψ g β hβ; have := hχ g β hβ
      infer_instance
    · obtain ⟨C, C', n', c', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩ := hψG g _ hβ'
      refine ⟨s₁, s₂, φ g β hβ', ψ g β hβ', χ g β hβ', hw₀ g β hβ',
        ⟨n', c', C, C', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩, ?_, Category.assoc _ _ _⟩
      rw [M.stepLevel_eq (show x + 1 < (M.path i).length by omega)]; subst epos
      exact ⟨n, c, B, B', hB, hB', G, hlB, hlB', hG, hχG g β hβ'⟩
    obtain ⟨θ, f, f', st', sp', hθ, hst₁, hsp₁, hf, e₁, e₂⟩ := hmovie τ g hs hsp hF
    obtain ⟨θ₀, hθ₀⟩ := h.exists_turnCut (k := k) (x := x + 2) (by omega) (by omega) hst' hs
    obtain ⟨C, C', n', c', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩ := hψG g _ hβ
    have wψ : IsWindowIso (2 * (M.point i).1) 3 3 (ψ g _ hβ) :=
      ⟨n', c', C, C', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩
    have wχ : IsWindowIso pos 3 3 (χ g _ hβ) :=
      ⟨n, c, B, B', hB, hB', G, hlB, hlB', hG, hχG g _ hβ⟩
    replace epos : pos = if M.stepLevel i (x + 1) < (M.point i).1 then 2 * M.stepLevel i (x + 1)
        else 2 * M.stepLevel i (x + 1) + 2 := by
      rw [M.stepLevel_eq (show x + 1 < (M.path i).length by omega)]; exact epos
    obtain ⟨w, θ₁, hw, hθ₁, ew⟩ := exists_windowStep (pos := 2 * M.stepLevel i (x + 1))
      (S.isRun.slide_move x τ (by omega)) (hθ.comp wψ) hθ₀ wχ (by split_ifs at epos <;> omega)
    have := hw.isIso
    obtain ⟨l₁, l₂⟩ := hw.retract.isStageMove_of_source
      (Or.inl ⟨_, S.isRun.slide_move x τ (by omega)⟩)
    refine ⟨θ₁, Function.update f x w, Function.update f' x (inv w), st', sp', hθ₁, hst₁, hsp₁,
      fun n hn => ?_, ?_, fun R hR => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · rw [Function.update_of_ne hn.ne, Function.update_of_ne hn.ne]
        exact hf n hn
      · rw [Function.update_self, Function.update_self]
        exact ⟨IsIso.hom_inv_id w, IsIso.inv_hom_id w, l₁, l₂⟩
    · rw [seqComp, Function.update_self,
        seqComp_congr fun p hp => Function.update_of_ne hp.ne _ _]
      simp only [Category.assoc] at ew e₁ ⊢
      rw [ew, reassoc_of% e₁]
    · rw [seqComp, Function.update_self,
        seqComp_congr fun p hp => Function.update_of_ne hp.ne _ _]
      simp only [Category.assoc] at ew e₂ hR ⊢
      rw [reassoc_of% ew]
      simpa only [Category.assoc] using e₂ (ψ g _ hβ ≫ χ g _ hβ ≫ R) hR

omit h in
/-- Moves round the component and the saddle at the mark are an annulus born. -/
theorem SoloMoves.isBirthMovie_way {ha : a ≤ m i} (S₀ : M.SoloMoves k m i a ha) {N : ℕ}
    (hN : (M.path i).length = N + 2) (τ : Fin r → ℤ)
    {hX : towerAfter u.length (M.colourTower (τ - Pi.single i 1) m) = v.length}
    {hY : towerAfter u.length
      (M.colourTower (τ - Pi.single i 1) (Function.update m i (m i + 2))) = v.length}
    {st : towerArrow k u.length _ hX ⟶ M.soloObj k ha 1 τ}
    (hst : IsStageMove (2 * M.stepLevel i 0) _ _ hX (M.towerAfter_turnTower
      (M.isTurnOn_soloPairs ha ha 1).1 (M.isTurnOn_soloPairs ha ha 1).2 τ) st)
    {fs : ∀ q, M.soloObj k ha (q + 1) τ ⟶ M.soloObj k ha (q + 2) τ}
    (hfs : ∀ q < N, IsStageMove (2 * M.stepLevel i (q + 1)) _ _ (M.towerAfter_turnTower
      (M.isTurnOn_soloPairs ha ha (q + 1)).1 (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 2)).1
        (M.isTurnOn_soloPairs ha ha (q + 2)).2 τ) (fs q))
    {w : M.soloObj k ha (N + 1) τ ⟶ M.soloObj k ha (N + 2) τ}
    (hw : IsWindowIso (2 * M.stepLevel i (N + 1)) 3 3 w) :
    IsBirthMovie M (τ - Pi.single i 1) (τ - Pi.single i 1) m (Function.update m i (m i + 2))
      i a hX hY (st ≫ seqComp (X := fun q => M.soloObj k ha (q + 1) τ) fs N ≫ w ≫
        (eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm) _ _) :
          M.soloObj k ha (N + 2) τ ⟶ M.fullObj k ha τ) ≫ S₀.up τ) := by
  let e : M.soloObj k ha (N + 2) τ ⟶ M.fullObj k ha τ :=
    eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm) _ _)
  let m' := Function.update m i (m i + 2)
  have hlast : IsStageMove (2 * M.stepLevel i (N + 1)) _ _
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (N + 1)).1
        (M.isTurnOn_soloPairs ha ha (N + 1)).2 τ) hY (w ≫ e ≫ S₀.up τ) :=
    ((IsNonzeroLift.eqToHom_comp (S₀.exists_markWindows τ hN.symm).1
      (fullTower_eq_last τ hN.symm) _).iso_comp hw).isStageMove
  let P : ℕ → List TowerStage := fun q =>
    M.turnTower (M.soloPairs m i a a (q + 1)).1 (M.soloPairs m i a a (q + 1)).2 m τ
  let hP : ∀ q, towerAfter u.length (P q) = v.length := fun q =>
    M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
      (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ
  let tw := M.birthTower (τ - Pi.single i 1) (τ - Pi.single i 1) m m' i a
  have hpos : ∀ q, junctionPosition (((M.path i)[q]?).getD (0, 0)).1 = 2 * M.stepLevel i q :=
    fun q => by rw [M.stepLevel_eq_getD]
  exact
    M.isBirthMovie_of_moves i ha rfl rfl <| exists_isMoveSequence_forward (k := k) (X := P) (hX := hP) (f := fs)
      (g := st) (g' := w ≫ e ≫ S₀.up τ) (N := N) (S := tw)
      (pos := fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1)
      (M.towerAfter_birthTower _ _ _ _ i a) (by simp [tw, birthTower]) hN
      (by simp [tw, birthTower, hN, m', addTwo])
      (fun q hq => by
        have h := M.turnTower_soloPairs (m := m) ha (p := q + 1) (by omega)
          (τ - Pi.single i 1) (-1 : ℤ)
        rw [Pi.single_neg, sub_neg_eq_add, sub_add_cancel] at h
        simp only [tw, birthTower, P, if_neg (Nat.succ_ne_zero q),
          if_neg (show ¬ (M.path i).length ≤ q + 1 by omega), ← h])
      (by rw [hpos]; exact hst)
      (fun q hq => by rw [hpos]; exact hfs q hq)
      (by rw [hpos]; exact hlast)
      (seqComp_towerObj (hS := hP) fs N ▸ rfl)

omit h in
/-- The saddle at the mark and moves back round the component are an annulus dying. -/
theorem SoloMoves.isDeathMovie_way {ha : a ≤ m i} (S₀ : M.SoloMoves k m i a ha) {N : ℕ}
    (hN : (M.path i).length = N + 2) (τ : Fin r → ℤ)
    {hX : towerAfter u.length (M.colourTower (τ + Pi.single i 1) m) = v.length}
    {hY : towerAfter u.length
      (M.colourTower (τ + Pi.single i 1) (Function.update m i (m i + 2))) = v.length}
    {sp : M.soloObj k ha 1 τ ⟶ towerArrow k u.length _ hX}
    (hsp : IsStageMove (2 * M.stepLevel i 0) _ _ (M.towerAfter_turnTower
      (M.isTurnOn_soloPairs ha ha 1).1 (M.isTurnOn_soloPairs ha ha 1).2 τ) hX sp)
    {fs : ∀ q, M.soloObj k ha (q + 1) τ ⟶ M.soloObj k ha (q + 2) τ}
    {fs' : ∀ q, M.soloObj k ha (q + 2) τ ⟶ M.soloObj k ha (q + 1) τ}
    (hid : ∀ q < N, fs q ≫ fs' q = 𝟙 _)
    (hfs : ∀ q < N, IsStageMove (2 * M.stepLevel i (q + 1)) _ _ (M.towerAfter_turnTower
      (M.isTurnOn_soloPairs ha ha (q + 2)).1 (M.isTurnOn_soloPairs ha ha (q + 2)).2 τ)
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
        (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ) (fs' q))
    {back : M.soloObj k ha (N + 1) τ ⟶ M.soloObj k ha 1 τ}
    (hback : back ≫ seqComp (X := fun q => M.soloObj k ha (q + 1) τ) fs N = 𝟙 _)
    {w : M.soloObj k ha (N + 2) τ ⟶ M.soloObj k ha (N + 1) τ}
    (hw : IsWindowIso (2 * M.stepLevel i (N + 1)) 3 3 w) :
    IsDeathMovie M (τ + Pi.single i 1) (τ + Pi.single i 1) (Function.update m i (m i + 2)) m
      i a hY hX (((S₀.down τ ≫
        (eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm).symm _ _) :
          M.fullObj k ha τ ⟶ M.soloObj k ha (N + 2) τ)) ≫ w) ≫
          back ≫ sp) := by
  let e : M.fullObj k ha τ ⟶ M.soloObj k ha (N + 2) τ :=
    eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm).symm _ _)
  let m' := Function.update m i (m i + 2)
  have hlast : IsStageMove (2 * M.stepLevel i (N + 1)) _ _ hY
      (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (N + 1)).1
        (M.isTurnOn_soloPairs ha ha (N + 1)).2 τ) ((S₀.down τ ≫ e) ≫ w) :=
    ((IsNonzeroLift.comp_eqToHom (S₀.exists_markWindows τ hN.symm).2
      (fullTower_eq_last τ hN.symm).symm _).comp_iso hw).isStageMove
  let P : ℕ → List TowerStage := fun q =>
    M.turnTower (M.soloPairs m i a a (q + 1)).1 (M.soloPairs m i a a (q + 1)).2 m τ
  let hP : ∀ q, towerAfter u.length (P q) = v.length := fun q =>
    M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
      (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ
  let tw := M.deathTower (τ + Pi.single i 1) (τ + Pi.single i 1) m' m i a
  have hpos : ∀ p q, q + p = N + 1 →
      junctionPosition (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1 =
        2 * M.stepLevel i q := fun p q hq => by
    rw [M.stepLevel_eq_getD, show (M.path i).length - 1 - p = q by omega]
  exact
    M.isDeathMovie_of_moves i ha rfl rfl <| exists_isMoveSequence_backward (k := k) (X := P) (hX := hP) (f := fs)
      (f' := fs') (g := (S₀.down τ ≫ e) ≫ w) (g' := sp) (N := N) (S := tw)
      (back := back)
      (pos := fun p => junctionPosition
        (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1)
      (M.towerAfter_deathTower _ _ _ _ i a) (by simp [tw, deathTower, m', addTwo]) hN
      (by simp [tw, deathTower, hN, m']) hid
      (seqComp_towerObj (hS := hP) fs N ▸ hback)
      (fun p q hq => by
        have h := M.turnTower_soloPairs (m := m) ha (p := q + 1) (by omega)
          (τ + Pi.single i 1) (1 : ℤ)
        rw [add_sub_cancel_right] at h
        simp only [tw, deathTower, P, if_neg (Nat.succ_ne_zero p),
          if_neg (show ¬ (M.path i).length ≤ p + 1 by omega),
          show (M.path i).length - (p + 1) = q + 1 by omega, ← h])
      (by rw [hpos 0 (N + 1) rfl]; exact hlast)
      (fun p q hq => by rw [hpos (p + 1) (q + 1) (by omega)]; exact hfs q (by omega))
      (by rw [hpos (N + 1) 0 (Nat.zero_add _)]; exact hsp)
      rfl

/-- The last step of the way, read at the cut. -/
theorem IsBandSite.exists_lastStep (S₀ : M.SoloMoves k m i a h.place_le) {x : ℕ}
    (hx : x + 1 < (M.path i).length) (s₁ : IsPassState (M.path i).length (x + 1) false)
    (hst' : IsPassState (M.path i).length (x + 2) false) :
    ∃ ψ : h.PassFamily k s₁ hst' q q',
      (∀ g β hβ, IsIso (ψ g β hβ)) ∧ h.IsNaturalPass ψ ∧ h.IsDotPass ψ ∧
      (∀ {hst₀ : IsPassState (M.path i).length 0 true} g β hβ
          (φ : h.passArrow k hst₀ q q' g hβ ⟶ h.passArrow k s₁ q q' g hβ),
        h.IsWayChain q q' (g := g) hβ (x + 1) φ →
          h.IsWayChain q q' (g := g) hβ (x + 2) (φ ≫ ψ g β hβ)) ∧
      ∀ {τ : Fin r → ℤ} {g : ℤ}, M.IsCutShift i τ q q' g →
      ∀ (hβ : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ []))
        {θN : M.soloObj k h.place_le (x + 1) τ ⟶ h.passArrow k s₁ q q' g hβ},
      IsWindowIso (2 * (M.point i).1) 1 3 θN →
      ∃ (w : M.soloObj k h.place_le (x + 1) τ ⟶ M.soloObj k h.place_le (x + 2) τ)
        (θ₁ : M.soloObj k h.place_le (x + 2) τ ⟶ h.passArrow k hst' q q' g hβ),
        IsWindowIso (2 * M.stepLevel i (x + 1)) 3 3 w ∧
        IsWindowIso (2 * (M.point i).1) 1 3 θ₁ ∧ w ≫ θ₁ = θN ≫ ψ g _ hβ := by
  have s₂ : IsPassState (M.path i).length (x + 1) true := by simp [IsPassState]; omega
  obtain ⟨ψ, hψ, hn, hd, hψG⟩ :=
    h.exists_passTransfer (k := k) q q' (x := x + 1) (by omega) hx s₁ s₂
  obtain ⟨pos, B, B', n, c, hB, hB', G, χ, hG, hχG, hχ, hn', hd', hlB, hlB', epos⟩ :=
    h.exists_passSlide (k := k) q q' (x := x + 1) hx s₂ hst'
  replace epos : pos = if M.stepLevel i (x + 1) < (M.point i).1 then 2 * M.stepLevel i (x + 1)
      else 2 * M.stepLevel i (x + 1) + 2 := by
    rw [M.stepLevel_eq hx]; exact epos
  refine ⟨fun g β hβ => ψ g β hβ ≫ χ g β hβ, fun g β hβ => ?_,
    IsNaturalPass.comp (φ := ψ) (ψ := χ) hn hn', IsDotPass.comp (φ := ψ) (ψ := χ) hd hd',
    fun {hst₀} g β hβ φ hφ => ?_, fun {τ g} hs hβ {θN} hθN => ?_⟩
  · have := hψ g β hβ; have := hχ g β hβ
    infer_instance
  · obtain ⟨C, C', n', c', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩ := hψG g _ hβ
    refine ⟨s₁, s₂, φ, ψ g β hβ, χ g β hβ, hφ,
      ⟨n', c', C, C', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩, ?_, rfl⟩
    rw [← epos]
    exact ⟨n, c, B, B', hB, hB', G, hlB, hlB', hG, hχG g β hβ⟩
  obtain ⟨θ₀, hθ₀⟩ := h.exists_turnCut (k := k) (x := x + 2) (by omega) (by omega) hst' hs
  obtain ⟨C, C', n', c', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩ := hψG g _ hβ
  have wψ : IsWindowIso (2 * (M.point i).1) 3 3 (ψ g _ hβ) :=
    ⟨n', c', C, C', hC, hC', Gψ, hlC, hlC', hGψ, hψl⟩
  have wχ : IsWindowIso pos 3 3 (χ g _ hβ) :=
    ⟨n, c, B, B', hB, hB', G, hlB, hlB', hG, hχG g _ hβ⟩
  obtain ⟨w, θ₁, hw, hθ₁, ew⟩ := exists_windowStep (pos := 2 * M.stepLevel i (x + 1))
    (S₀.isRun.slide_move x τ hx) (hθN.comp wψ) hθ₀ wχ (by split_ifs at epos <;> omega)
  exact ⟨w, θ₁, hw, hθ₁, ew.trans (Category.assoc _ _ _)⟩

/-- **Annuli through the cut.**  With the colours read at the cut, the map of an annulus born is a
move to the turnback beside the mark, the way, and a move back; one dying is the same backwards. -/
theorem IsBandSite.exists_annulusWay {y : ℕ} (hy : y = (M.path i).length)
    (hst : IsPassState (M.path i).length 0 true) (hst' : IsPassState (M.path i).length y false) :
    let j := (M.point i).1
    let m' := Function.update m i (m i + 2)
    ∃ φ : h.PassFamily k hst hst' q q',
      (∀ g β hβ, IsIso (φ g β hβ)) ∧ h.IsNaturalPass φ ∧ h.IsDotPass φ ∧
      (∀ g β hβ, h.IsWayChain q q' (g := g) hβ y (φ g β hβ)) ∧
      ∀ (t : Fin r → ℤ) (g₀ : ℤ), M.IsCutShift i t q q' g₀ →
      ∀ (hβ : IsPlanarWord h.siteWidth h.siteWidth' (M.ringWord m i a P₀ []))
        {hX : towerAfter u.length (M.colourTower t m) = v.length}
        {hY : towerAfter u.length (M.colourTower t m') = v.length}
        {hn : M.IsSiteWord m i P₀ []} {hn' : M.IsSiteWord m' i P₀ []}
        {θ : towerArrow k u.length _ hX ⟶ h.siteArrow k q q' g₀ hn}
        {θ' : towerArrow k u.length _ hY ⟶ h.update.siteArrow k q q' g₀ hn'},
      IsWindowIso (2 * j) 1 3 θ → IsWindowIso (2 * j) 1 3 θ' →
      (∀ {f : towerArrow k u.length _ hX ⟶ towerArrow k u.length _ hY}
          {B : h.siteArrow k q q' g₀ hn ⟶ h.passArrow k hst q q' (g₀ - 1) hβ}
          {S : h.passArrow k hst' q q' (g₀ - 1) hβ ⟶ h.update.siteArrow k q q' g₀ hn'},
        IsBirthMovie M t t m m' i a hX hY f →
        IsStageMove (2 * j) _ _ (h.towerAfter_siteTower q q' g₀ hn)
          (h.towerAfter_passTower hst hβ q q' (g₀ - 1)) B →
        IsStageMove (2 * j) _ _ (h.towerAfter_passTower hst' hβ q q' (g₀ - 1))
          (h.update.towerAfter_siteTower q q' g₀ hn') S →
        EqUpToUnit k (f ≫ θ') (θ ≫ B ≫ φ (g₀ - 1) _ hβ ≫ S)) ∧
      (∀ {f : towerArrow k u.length _ hY ⟶ towerArrow k u.length _ hX}
          {S : h.update.siteArrow k q q' g₀ hn' ⟶ h.passArrow k hst' q q' (g₀ + 1) hβ}
          {D : h.passArrow k hst q q' (g₀ + 1) hβ ⟶ h.siteArrow k q q' g₀ hn},
        IsDeathMovie M t t m' m i a hY hX f →
        IsStageMove (2 * j) _ _ (h.update.towerAfter_siteTower q q' g₀ hn')
          (h.towerAfter_passTower hst' hβ q q' (g₀ + 1)) S →
        IsStageMove (2 * j) _ _ (h.towerAfter_passTower hst hβ q q' (g₀ + 1))
          (h.towerAfter_siteTower q q' g₀ hn) D →
        ∀ R, φ (g₀ + 1) _ hβ ≫ R = 𝟙 _ →
          EqUpToUnit k (f ≫ θ) (θ' ≫ S ≫ R ≫ D)) := by
  intro j m'
  obtain ⟨N, hN⟩ : ∃ N, (M.path i).length = N + 2 :=
    ⟨(M.path i).length - 2, by have := M.one_lt_length_path i; omega⟩
  obtain rfl : y = N + 2 := hy.trans hN
  have ha := h.place_le
  let S₀ := M.soloChoice k m i a h.place_le
  have s₁ : IsPassState (M.path i).length (N + 1) false := by simp [IsPassState]; omega
  have hi : m' i = m i + 2 := Function.update_self i _ m
  obtain ⟨φ, hφ, hnat, hd, hchain, hmovie⟩ := h.exists_wayMovie q q' S₀ (x := N) (by omega) hst s₁
    h.planar_ringWord_nil
  obtain ⟨ψ, hψ, hnat', hd', hstep, hlast⟩ :=
    h.exists_lastStep (k := k) q q' S₀ (x := N) (by omega) s₁ hst'
  refine ⟨fun g β hβ => φ g β hβ ≫ ψ g β hβ,
    fun g β hβ => have := hφ g β hβ; have := hψ g β hβ; inferInstance,
    IsNaturalPass.comp (φ := φ) (ψ := ψ) hnat hnat', IsDotPass.comp (φ := φ) (ψ := ψ) hd hd',
    fun g β hβ => hstep g β hβ _ (hchain g β hβ), fun t g₀ hs hβ hX hY hn hn' θ θ' hθ hθ' => ?_⟩
  have := hθ.isIso
  have := hθ'.isIso
  refine ⟨fun {f B S} hf hB hS => ?_, fun {f S D} hf hS hD R hR => ?_⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ, t = τ - Pi.single i 1 := ⟨t + _, (add_sub_cancel_right _ _).symm⟩
    have hs₁ : M.IsCutShift i τ q q' (g₀ - 1) :=
      IsCutShift.add_single 1 (Or.inl rfl) (by rwa [one_smul])
    obtain ⟨B₀, R₀, hBR⟩ := h.exists_startRetract (k := k) q q' (g := g₀) (g₁ := g₀ - 1)
      (Or.inl (by ring)) hst hβ hn
    have hB₀ := (hBR.isStageMove_of_source (Or.inl ⟨B, hB⟩)).1
    obtain ⟨θN, fs, fs', st, sp, hθN, hst₁, -, hfs, e₁, -⟩ :=
      hmovie τ (g₀ - 1) hs₁ (hθ.retract.comp hBR) (Or.inl ⟨_,
        (S₀.isRun.birth_move τ).eqToHom_comp
          (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm hX⟩)
    obtain ⟨w, θ₁, hw, hθ₁, ew⟩ := hlast hs₁ hβ hθN
    let e : M.soloObj k ha (N + 2) τ ⟶ M.fullObj k ha τ :=
      eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm) _ _)
    -- the saddle at the mark is the move of the three stages at the end
    have hi' := IsWindowIso.inv (f := θ') hθ'
    have hl : IsNonzeroLift (2 * j) 1 1 (θ₁ ≫ S ≫ inv θ') :=
      ((IsNonzeroLift.of_isStageMove hS).comp_iso hi').iso_comp hθ₁
    have hup : EqUpToUnit k (θ₁ ≫ S ≫ inv θ') (e ≫ S₀.up τ) :=
      (S₀.isTopMove_up τ).eqUpToUnit_eqToHom_comp (fullTower_eq_last τ hN.symm) hl
    have hF := S₀.isBirthMovie_way hN τ (hY := hY) hst₁ (fun q hq => (hfs q hq).2.2.1) hw
    obtain ⟨c₁, hc₁⟩ := M.exists_unit_of_isBirthMovie i ha hi rfl
      (fun c hc => ⟨rfl, Function.update_of_ne hc _ _⟩) hf hF
    have key : (st ≫ seqComp (X := fun q => M.soloObj k ha (q + 1) τ) fs N ≫
        w ≫ θ₁ ≫ S ≫ inv θ') ≫ θ' = θ ≫ B₀ ≫ (φ _ _ hβ ≫ ψ _ _ hβ) ≫ S := by
      simp only [Category.assoc] at e₁ ew ⊢
      rw [IsIso.inv_hom_id, Category.comp_id, reassoc_of% ew, reassoc_of% e₁]
    exact (EqUpToUnit.comp_right ⟨c₁, hc₁⟩ θ').trans
      ((((((hup.symm.comp_left w).comp_left _).comp_left st).comp_right θ').trans
        (.of_eq key)).trans ((((h.eqUpToUnit_startMoves q q').1 (by ring) hB₀ hB).comp_right
          _).comp_left θ))
  · obtain ⟨τ, rfl⟩ : ∃ τ, t = τ + Pi.single i 1 := ⟨t - _, (sub_add_cancel _ _).symm⟩
    have hs₁ : M.IsCutShift i τ q q' (g₀ + 1) := by
      have := IsCutShift.add_single (τ := τ) (-1) (Or.inr rfl)
        (show M.IsCutShift i (τ - (-1 : ℤ) • Pi.single i 1) q q' g₀ by simpa using hs)
      rwa [sub_neg_eq_add] at this
    obtain ⟨B₀, R₀, hBR⟩ := h.exists_startRetract (k := k) q q' (g := g₀) (g₁ := g₀ + 1)
      (Or.inr (by ring)) hst hβ hn
    have hR₀ := (hBR.isStageMove_of_source (Or.inr ⟨D, hD⟩)).2
    obtain ⟨θN, fs, fs', st, sp, hθN, -, hsp₁, hfs, -, e₂⟩ :=
      hmovie τ (g₀ + 1) hs₁ (hθ.retract.comp hBR) (Or.inr ⟨_,
        (S₀.isRun.death_move τ).comp_eqToHom
          (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _) hX⟩)
    obtain ⟨w, θ₁, hw, hθ₁, ew⟩ := hlast hs₁ hβ hθN
    have := hθ₁.isIso
    have := hw.isIso
    have hseq : IsIso (seqComp (X := fun q => M.soloObj k ha (q + 1) τ) fs N) :=
      isIso_seqComp N fun q hq => ⟨fs' q, (hfs q hq).1, (hfs q hq).2.1⟩
    let e : M.fullObj k ha τ ⟶ M.soloObj k ha (N + 2) τ :=
      eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm).symm _ _)
    have hi' := IsWindowIso.inv (f := θ₁) hθ₁
    have hl : IsNonzeroLift (2 * j) 1 1 (θ' ≫ S ≫ inv θ₁) :=
      ((IsNonzeroLift.of_isStageMove hS).comp_iso hi').iso_comp hθ'
    have hdown : EqUpToUnit k (θ' ≫ S ≫ inv θ₁) (S₀.down τ ≫ e) :=
      (S₀.isTopMove_down τ).eqUpToUnit_comp_eqToHom (fullTower_eq_last τ hN.symm).symm hl
    have hF := S₀.isDeathMovie_way hN τ (hY := hY) hsp₁ (fun q hq => (hfs q hq).1)
      (fun q hq => (hfs q hq).2.2.2)
      (IsIso.inv_hom_id (seqComp (X := fun q => M.soloObj k ha (q + 1) τ) fs N)) hw.inv
    obtain ⟨c₁, hc₁⟩ := M.exists_unit_of_isDeathMovie i ha hi rfl
      (fun c hc => ⟨rfl, Function.update_of_ne hc _ _⟩) hf hF
    have hsp₂ := e₂ (ψ _ _ hβ ≫ R) (by simpa only [Category.assoc] using hR)
    have key : (((θ' ≫ S ≫ inv θ₁) ≫ inv w) ≫
        inv (seqComp (X := fun q => M.soloObj k ha (q + 1) τ) fs N) ≫ sp) ≫ θ =
          θ' ≫ S ≫ R ≫ R₀ := by
      simp only [Category.assoc] at hsp₂ ew ⊢
      rw [← hsp₂, ← reassoc_of% ew]
      simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (EqUpToUnit.comp_right ⟨c₁, hc₁⟩ θ).trans
      (((((hdown.symm.comp_right (inv w)).comp_right _).comp_right θ).trans (.of_eq key)).trans
        ((((h.eqUpToUnit_startMoves q q').2 (by ring) hR₀ hD).comp_left R).comp_left S
          |>.comp_left θ'))

end TangleMarking

end FoamCat

end
