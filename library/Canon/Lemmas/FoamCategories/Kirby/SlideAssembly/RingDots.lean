/-
Dots pass the rings at a site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteFingers
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteRings

/-!
# Dots and rings

Maps of two planar windows that leave no room for a dot are multiples of one class at all shifts,
so a dot that runs to an end of the windows passes them up to a unit.  The windows at the mark
are of this kind and the family round the component passes dots exactly: a dot on the two bundles
passes a ring up to a unit, its place moved past the two new strands.

## Main results

* `FoamCat.exists_windowDot`: dots pass maps of windows without room for a dot.
* `FoamCat.TangleMarking.IsBandSite.exists_ringBirth_dot`,
  `FoamCat.TangleMarking.IsBandSite.exists_ringDeath_dot`: **dots pass rings**.
* `FoamCat.TangleMarking.IsBandSite.exists_levelRing_dot`,
  `FoamCat.TangleMarking.IsBandSite.exists_levelCap_dot`: the same at the levels of a band.
* `FoamCat.TangleMarking.IsBandSite.exists_levelDot_cap`,
  `FoamCat.TangleMarking.IsBandSite.exists_levelDot_cup`,
  `FoamCat.TangleMarking.IsBandSite.exists_levelDot_dot`: the dot of the band passes the generators.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

/-- **Dots pass maps of windows without room for a dot**, up to a unit, from one point of the ends
of the windows. -/
theorem exists_windowDot {k : Type} [Field k] {n c m₁ m₂ m₁' m₂' l l' : ℕ}
    {hx qx hy hz qz g g₁ : ℤ} {u w v u' w' v' : List PlanarPiece} (pu : IsPlanarWord n m₁ u)
    (pw : IsPlanarWord m₁ m₂ w) (pv : IsPlanarWord m₂ c v) (pu' : IsPlanarWord n m₁' u')
    (pw' : IsPlanarWord m₁' m₂' w') (pv' : IsPlanarWord m₂' c v') {E E' : Diagram n c}
    (hE : HasSmoothing k n (u ++ w ++ v) E l) (hE' : HasSmoothing k n (u' ++ w' ++ v') E' l')
    (hl : (l + l' : ℤ) ≤ g - g₁ + 1) {p : Fin (m₁ + m₂)} {p' : Fin (m₁' + m₂')} {x : Fin (n + c)}
    (hp : LeavesAt (k := k) hx hy hz pu.after pw.after pv.after p x)
    (hp' : LeavesAt (k := k) hx hy hz pu'.after pw'.after pv'.after p' x)
    {f : towerArrow k n [(hx, qx, u), (hy, g, w), (hz, qz, v)]
        (towerAfter_triple hx hy hz pu.after pw.after pv.after qx g qz) ⟶
      towerArrow k n [(hx, qx, u'), (hy, g₁, w'), (hz, qz, v')]
        (towerAfter_triple hx hy hz pu'.after pw'.after pv'.after qx g₁ qz)} (hf : f ≠ 0)
    {f' : towerArrow k n [(hx, qx, u), (hy, g + 2, w), (hz, qz, v)]
        (towerAfter_triple hx hy hz pu.after pw.after pv.after qx (g + 2) qz) ⟶
      towerArrow k n [(hx, qx, u'), (hy, g₁ + 2, w'), (hz, qz, v')]
        (towerAfter_triple hx hy hz pu'.after pw'.after pv'.after qx (g₁ + 2) qz)} (hf' : f' ≠ 0) :
    ∃ s : kˣ, innerDot hx hy hz pu.after pw.after pv.after qx g qz p ≫ f' =
      (s : k) • (f ≫ innerDot hx hy hz pu'.after pw'.after pv'.after qx g₁ qz p') := by
  have P := (pu.append pw).append pv
  have P' := (pu'.append pw').append pv'
  obtain ⟨i⟩ := nonempty_iso_stages (k := k) (n := n) (c := c)
    (S := [(hz + hy + hx, qz + g + qx, u ++ w ++ v)]) (S' := [(hx, qx, u), (hy, g, w), (hz, qz, v)])
    (IsotopyMove.of_eq (by simp [stagesWord, TowerStage.word])) P.after
    (towerAfter_triple hx hy hz pu.after pw.after pv.after qx g qz)
    (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift]; omega)
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift]; omega)
  obtain ⟨i'⟩ := nonempty_iso_stages (k := k) (n := n) (c := c)
    (S := [(hz + hy + hx, qz + g₁ + qx, u' ++ w' ++ v')])
    (S' := [(hx, qx, u'), (hy, g₁, w'), (hz, qz, v')])
    (IsotopyMove.of_eq (by simp [stagesWord, TowerStage.word])) P'.after
    (towerAfter_triple hx hy hz pu'.after pw'.after pv'.after qx g₁ qz)
    (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift]; omega)
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift]; omega)
  let G₀ : towerArrow k n [(hz + hy + hx, qz + g + qx, u ++ w ++ v)] P.after ≅
      towerArrow k n [(hx, qx, u), (hy, g, w), (hz, qz, v)]
        (towerAfter_triple hx hy hz pu.after pw.after pv.after qx g qz) := tangleKomIso i
  let G₀' : towerArrow k n [(hz + hy + hx, qz + g₁ + qx, u' ++ w' ++ v')] P'.after ≅
      towerArrow k n [(hx, qx, u'), (hy, g₁, w'), (hz, qz, v')]
        (towerAfter_triple hx hy hz pu'.after pw'.after pv'.after qx g₁ qz) := tangleKomIso i'
  obtain ⟨G, hG, hdot, -⟩ := exists_stackFamily hx hy hz pu.after pw.after pv.after P.after G₀.hom
  obtain ⟨G', hG', hdot', -⟩ := exists_stackFamily hx hy hz pu'.after pw'.after pv'.after P'.after
    G₀'.hom
  have := hG qx g qz _ rfl
  have := hG' qx g₁ qz _ rfl
  have := hG qx (g + 2) qz (qz + g + qx + 2) (by omega)
  have := hG' qx (g₁ + 2) qz (qz + g₁ + qx + 2) (by omega)
  obtain ⟨ht, s, e⟩ := exists_smul_topClass_of_ne_zero (hx := P) (hx' := P')
    (δ := G qx g qz _ rfl ≫ f ≫ inv (G' qx g₁ qz _ rfl)) hE hE'
    (isIso_comp_ne_zero _ (comp_isIso_ne_zero hf _)) (by omega)
  obtain ⟨ht', s', e'⟩ := exists_smul_topClass_of_ne_zero (hx := P) (hx' := P')
    (δ := G qx (g + 2) qz (qz + g + qx + 2) _ ≫ f' ≫
      inv (G' qx (g₁ + 2) qz (qz + g₁ + qx + 2) _)) hE hE'
    (isIso_comp_ne_zero _ (comp_isIso_ne_zero hf' _)) (by omega)
  refine ⟨s' * s⁻¹, ?_⟩
  rw [← cancel_epi (G qx g qz _ rfl), ← cancel_mono (inv (G' qx (g₁ + 2) qz
    (qz + g₁ + qx + 2) _))]
  simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp]
  rw [← reassoc_of% hdot hp qx g qz _ rfl, e', Linear.comp_smul, stageDot_topClass _ ht ht' x]
  have e₂ : innerDot hx hy hz pu'.after pw'.after pv'.after qx g₁ qz p' ≫
      inv (G' qx (g₁ + 2) qz (qz + g₁ + qx + 2) _) =
      inv (G' qx g₁ qz _ rfl) ≫ stageDot (hz + hy + hx) (qz + g₁ + qx) _ P'.after x := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (hdot' hp' qx g₁ qz _ rfl).symm
  have e₁ : G qx g qz _ rfl ≫ f ≫ inv (G' qx g₁ qz _ rfl) ≫
      stageDot (hz + hy + hx) (qz + g₁ + qx) _ P'.after x =
      (s : k) • (topClass _ ht ≫ stageDot (hz + hy + hx) (qz + g₁ + qx) _ P'.after x) := by
    rw [← Linear.smul_comp, ← e]
    simp
  rw [e₂, e₁, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

namespace TangleMarking.IsBandSite

open PlanarPiece (move)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {m : Fin r → ℕ}
  {i : Fin r} {a P₀ x : ℕ} {e : Bool} (h : M.IsBandSite m i a P₀) {k : Type} [Field k]

include h

/-- **Dots on the two bundles pass local moves at the cut**, up to units, from the strands of
the stages below and above the middle one. -/
theorem exists_cutDot (hst : IsPassState (M.path i).length x e) {m' : Fin r → ℕ}
    (h' : M.IsBandSite m' i a P₀) (hν : M.reachedMultiplicity m i x = segmentBase T.layers m')
    (W : List PlanarPiece → List PlanarPiece) (q q' : ℕ → ℤ) (x₀ x₁ z₀ z₁ : ℕ → ℕ)
    (win : ∀ (g g₁ : ℤ) (β β₀ : List PlanarPiece),
      ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
        pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
        Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
        (∀ t, strandAfter X.word (M.siteOffset m' i P₀ + x₀ t) =
            some (M.siteOffset m' i P₀ + x₁ t) ∧
          strandAfter Z.word (M.siteOffset m' i P₀ + z₁ t) =
            some (M.siteOffset m' i P₀ + z₀ t)) ∧
        X.word ++ β.map (move (M.siteOffset m' i P₀)) ++ Z.word =
          (W β).map (move (M.siteOffset m' i P₀)) ∧
        M.passTower m i a P₀ x e q q' g β = pre ++
          ([X, (0, g, β.map (move (M.siteOffset m' i P₀))), Z] ++ post) ∧
        M.siteTower m' i P₀ q q' g₁ β₀ = pre ++
          ([X₀, (0, g₁, β₀.map (move (M.siteOffset m' i P₀))), Z₀] ++ post))
    {g g₁ : ℤ} {β β' : List PlanarPiece} (hβ : M.IsSiteWord m' i P₀ β)
    (hβ' : IsPlanarWord h.siteWidth h.siteWidth' β') {l l' : ℕ}
    (lE : HasLoops k (M.siteStrands m' i) (β.map (move (M.siteOffset m' i P₀))) l)
    (lE' : HasLoops k (M.siteStrands m' i) ((W β').map (move (M.siteOffset m' i P₀))) l')
    (P : ℕ ⊕ ℕ)
    {D : h'.siteArrow k q q' g hβ ⟶ h'.siteArrow k q q' (g + 2) hβ}
    (hD : IsPointDot (2 * (M.point i).1 + 1)
      (Sum.map (M.siteOffset m' i P₀ + x₀ ·) (M.siteOffset m' i P₀ + z₀ ·) P) D)
    {g₂ : ℤ} (hg₂ : g₂ = g₁ + 2)
    {D' : h.passArrow k hst q q' g₁ hβ' ⟶ h.passArrow k hst q q' g₂ hβ'}
    (hD' : IsPointDot (2 * (M.point i).1 + 1) (M.passPoint m i a P₀ x e (Sum.map x₁ z₁ P)) D') :
    (∀ {f : h'.siteArrow k q q' g hβ ⟶ h.passArrow k hst q q' g₁ hβ'}
      {f' : h'.siteArrow k q q' (g + 2) hβ ⟶ h.passArrow k hst q q' g₂ hβ'},
      (l + l' : ℤ) ≤ g - g₁ + 1 →
      IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_siteTower q q' g hβ)
        (h.towerAfter_passTower hst hβ' q q' g₁) f →
      IsStageMove (2 * (M.point i).1) _ _ (h'.towerAfter_siteTower q q' (g + 2) hβ)
        (h.towerAfter_passTower hst hβ' q q' g₂) f' →
      ∃ s : kˣ, D ≫ f' = (s : k) • (f ≫ D')) ∧
    ∀ {f : h.passArrow k hst q q' g₁ hβ' ⟶ h'.siteArrow k q q' g hβ}
      {f' : h.passArrow k hst q q' g₂ hβ' ⟶ h'.siteArrow k q q' (g + 2) hβ},
      (l + l' : ℤ) ≤ g₁ - g + 1 →
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hβ' q q' g₁)
        (h'.towerAfter_siteTower q q' g hβ) f →
      IsStageMove (2 * (M.point i).1) _ _ (h.towerAfter_passTower hst hβ' q q' g₂)
        (h'.towerAfter_siteTower q q' (g + 2) hβ) f' →
      ∃ s : kˣ, D' ≫ f' = (s : k) • (f ≫ D) := by
  subst hg₂
  obtain ⟨pre, post, hX, qX, hZ, qZ, wX, wZ, hl, hstr, cuts⟩ := h.exists_passCuts hst m' hν W q q'
    (fun X Z => ∀ t, strandAfter X (M.siteOffset m' i P₀ + x₀ t) =
        some (M.siteOffset m' i P₀ + x₁ t) ∧
      strandAfter Z (M.siteOffset m' i P₀ + z₁ t) = some (M.siteOffset m' i P₀ + z₀ t)) win
  set o := M.siteOffset m' i P₀
  set n := M.siteStrands m' i
  obtain ⟨eS, eT, em, ew, cut⟩ := cuts g₁ β'
  obtain ⟨px, py, pz, hpre, hpost⟩ := cut hβ'
  have pn : IsPlanarWord n n ([] : List PlanarPiece) := ⟨trivial, rfl, rfl⟩
  obtain ⟨b₀, E, hE⟩ := lE
  obtain rfl : b₀ = n := hE.wordAfter_eq.symm.trans hβ.after
  obtain ⟨b₁, E', hE'⟩ := lE'
  obtain rfl : b₁ = n := hE'.wordAfter_eq.symm.trans (ew ▸ (px.append py).append pz).after
  have eo : (sideTops (M.passRows m i a P₀ x e).lowLeft).sum = o := by
    have := (cuts 0 [PlanarPiece.cap 0]).2.2.1
    simpa [PassRows.middle, PlanarPiece.move] using this
  simp only [passPoint, eo] at hD'
  obtain ⟨m₀, c₀, h₀, q₀, w₀, hw₀, y, hy, lD⟩ := id hD
  obtain ⟨m₁, c₁, h₁, q₁, w₁, hw₁, y', hy', lD'⟩ := id hD'
  obtain ⟨A, R, hA, -, eA, -, hlA, -⟩ := id lD
  obtain ⟨B, R', hB, -, eB, -, hlB, -⟩ := id lD'
  obtain ⟨rfl, k₀, -⟩ := cut_stage (y := (h₀, q₀, w₀))
    (show (pre ++ [(hX, qX, ([] : List PlanarPiece))]) ++
        ([(0, g, β.map (move o))] ++ ((hZ, qZ, ([] : List PlanarPiece)) :: post)) = _ from
      (by simp [(cuts g β).1] : _ = M.siteTower m' i P₀ q q' g β).trans eA)
    (by simp [hl, hlA])
  obtain ⟨rfl, k₁, -⟩ := cut_stage (y := (h₁, q₁, w₁))
    (show (pre ++ [(hX, qX, wX)]) ++
        ([(0, g₁, β'.map (move o))] ++ ((hZ, qZ, wZ) :: post)) = _ from
      (by simp [eT] : _ = M.passTower m i a P₀ x e q q' g₁ β').trans eB)
    (by simp [hl, hlB])
  simp only [Prod.mk.injEq] at k₀ k₁
  obtain ⟨-, -, rfl⟩ := k₀
  obtain ⟨-, -, rfl⟩ := k₁
  simp only [towerAfter_append, hpre] at hA hB
  obtain rfl : m₀ = n := hA.symm.trans pn.after
  obtain rfl : c₀ = n := hw₀.symm.trans hβ.after
  obtain rfl : m₁ = (M.midBelow m i x e).sum := hB.symm.trans px.after
  obtain rfl : c₁ = (M.midAbove m i x e).sum := hw₁.symm.trans py.after
  rw [← hl] at hD hD'
  have l₀ := hD.isLift_innerDot hX 0 hZ pn.after hβ.after pn.after hy (cuts g β).1
    (cuts (g + 2) β).1 hpre hpost
  have l₁ := hD'.isLift_innerDot hX 0 hZ px.after py.after pz.after hy' eT (cuts (g₁ + 2) β').2.1
    hpre hpost
  obtain ⟨y, rfl⟩ := (boundaryEquiv _ _).surjective y
  obtain ⟨y', rfl⟩ := (boundaryEquiv _ _).surjective y'
  obtain ⟨x', L₀, L₁⟩ : ∃ x', LeavesAt (k := k) hX 0 hZ pn.after hβ.after pn.after
        (boundaryEquiv _ _ y) x' ∧
      LeavesAt (k := k) hX 0 hZ px.after py.after pz.after (boundaryEquiv _ _ y') x' := by
    simp only [IsPointAt, Equiv.symm_apply_apply, Sum.map_map] at hy hy'
    rcases P with t | t <;> rcases y with ⟨z, hz⟩ | ⟨z, hz⟩ <;>
      rcases y' with ⟨z', hz'⟩ | ⟨z', hz'⟩ <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        Function.comp_apply] at hy hy'
    · subst hy hy'
      exact ⟨_, leavesAt_strandAfter_below _ _ _ _ _ _ pn.fits hz hz rfl,
        leavesAt_strandAfter_below _ _ _ _ _ _ px.fits hz hz' (hstr t).1⟩
    · subst hy hy'
      exact ⟨_, leavesAt_strandAfter_above _ _ _ _ _ _ pn.fits hz hz rfl,
        leavesAt_strandAfter_above _ _ _ _ _ _ pz.fits hz' hz (hstr t).2⟩
  constructor <;> intro f f' hdeg hf hf'
  · obtain ⟨α, hα, hαL⟩ := hf.exists_window_lift (cuts g β).1 eT hl rfl rfl
      (towerAfter_triple hX 0 hZ pn.after hβ.after pn.after qX g qZ)
      (towerAfter_triple hX 0 hZ px.after py.after pz.after qX g₁ qZ) hpre
    obtain ⟨α', hα', hαL'⟩ := hf'.exists_window_lift (cuts (g + 2) β).1 (cuts (g₁ + 2) β').2.1 hl
      rfl rfl (towerAfter_triple hX 0 hZ pn.after hβ.after pn.after qX (g + 2) qZ)
      (towerAfter_triple hX 0 hZ px.after py.after pz.after qX (g₁ + 2) qZ) hpre
    obtain ⟨s, hs⟩ := exists_windowDot pn hβ pn px py pz (by simpa using hE) (ew ▸ hE') hdeg L₀ L₁
      hα hα'
    refine ⟨s, ?_⟩
    have key := l₀.comp (hl ▸ hαL')
    rw [hs] at key
    exact key.eq (((hl ▸ hαL).comp l₁).smul (s : k))
  · obtain ⟨α, hα, hαL⟩ := hf.exists_window_lift eT (cuts g β).1 hl rfl rfl
      (towerAfter_triple hX 0 hZ px.after py.after pz.after qX g₁ qZ)
      (towerAfter_triple hX 0 hZ pn.after hβ.after pn.after qX g qZ) hpre
    obtain ⟨α', hα', hαL'⟩ := hf'.exists_window_lift (cuts (g₁ + 2) β').2.1 (cuts (g + 2) β).1 hl
      rfl rfl (towerAfter_triple hX 0 hZ px.after py.after pz.after qX (g₁ + 2) qZ)
      (towerAfter_triple hX 0 hZ pn.after hβ.after pn.after qX (g + 2) qZ) hpre
    obtain ⟨s, hs⟩ := exists_windowDot px py pz pn hβ pn (ew ▸ hE') (by simpa using hE)
      (by omega) L₁ L₀ hα hα'
    refine ⟨s, ?_⟩
    have key := l₁.comp (hl ▸ hαL')
    rw [hs] at key
    exact key.eq (((hl ▸ hαL).comp l₀).smul (s : k))

/-- The dot at a point of the two bundles in a state of the way. -/
theorem exists_bundleDot (hst : IsPassState (M.path i).length x e) (q q' : ℕ → ℤ) {g g₁ : ℤ}
    (hg : g₁ = g + 2) {β : List PlanarPiece} (hβ : IsPlanarWord h.siteWidth h.siteWidth' β)
    {P : ℕ ⊕ ℕ} (hP : Sum.elim (· < h.siteWidth) (· < h.siteWidth') P) :
    ∃ D : h.passArrow k hst q q' g hβ ⟶ h.passArrow k hst q q' g₁ hβ,
      IsPointDot (2 * (M.point i).1 + 1) (M.passPoint m i a P₀ x e P) D := by
  subst hg
  obtain ⟨y, hy⟩ := h.exists_passPoint hst hP
  obtain ⟨D, hD, -⟩ := h.exists_passDot (k := k) hst q q' hβ (g := g)
    (h.planar_passMiddle hst hβ).after rfl rfl rfl hy
  exact ⟨D, hD⟩

variable {q q' : ℕ → ℤ} {g : ℤ} {β β' W : List PlanarPiece} {hβ : M.IsSiteWord m i P₀ β}
  {hβ' : IsPlanarWord h.siteWidth h.siteWidth' β'}
  {hW : M.IsSiteWord (Function.update m i (m i + 2)) i P₀ W}

/-- The strands past the turnback on the two bundles. -/
theorem startStrands (q q' : ℕ → ℤ) (g g₁ : ℤ) (β β₀ : List PlanarPiece) :
    let up := M.runsUp (M.point i)
    let past := fun t => if t < M.markOffset m i P₀ + (if up then a else m i - a) then t else t + 2
    ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
      pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
      Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
      (∀ t, strandAfter X.word (M.siteOffset m i P₀ + t) =
          some (M.siteOffset m i P₀ + if up then t else past t) ∧
        strandAfter Z.word (M.siteOffset m i P₀ + if up then past t else t) =
          some (M.siteOffset m i P₀ + t)) ∧
      X.word ++ β.map (move (M.siteOffset m i P₀)) ++ Z.word =
        (M.startWord m i a P₀ β).map (move (M.siteOffset m i P₀)) ∧
      M.passTower m i a P₀ 0 true q q' g β = pre ++
        ([X, (0, g, β.map (move (M.siteOffset m i P₀))), Z] ++ post) ∧
      M.siteTower m i P₀ q q' g₁ β₀ = pre ++
        ([X₀, (0, g₁, β₀.map (move (M.siteOffset m i P₀))), Z₀] ++ post) := by
  intro up past
  obtain ⟨pre, post, X, Z, X₀, Z₀, up', hl, hup, e₁, e₂, e₃, e₄, e₅, e₆, eX, eZ, eS, eS₀⟩ :=
    h.exists_startWindow q q' g g₁ β β₀
  refine ⟨pre, post, X, Z, X₀, Z₀, hl, e₁, e₂, e₃, e₄, e₅, e₆, fun t => ?_, ?_, eS, eS₀⟩
  · rw [eX, eZ, h.siteOffset_mark]
    simp only [past, up, hup]
    cases up' <;>
      simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, strandAfter, Nat.add_assoc] <;>
      split_ifs <;> first | omega | (simp <;> omega)
  · rw [eX, eZ, h.siteOffset_mark, startWord, hup]
    cases up' <;> simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, Nat.add_assoc]

/-- The same at the end of the way. -/
theorem endStrands (q q' : ℕ → ℤ) (g g₁ : ℤ) (β β₀ : List PlanarPiece) :
    let up := M.runsUp (M.point i)
    let past := fun t => if t < M.markOffset m i P₀ + (if up then a else m i - a) then t else t + 2
    let o := M.siteOffset (Function.update m i (m i + 2)) i P₀
    ∃ (pre post : List TowerStage) (X Z X₀ Z₀ : TowerStage),
      pre.length = 2 * (M.point i).1 ∧ X₀.word = [] ∧ Z₀.word = [] ∧ X.hShift = X₀.hShift ∧
      Z.hShift = Z₀.hShift ∧ X.qShift = X₀.qShift ∧ Z.qShift = Z₀.qShift ∧
      (∀ t, strandAfter X.word (o + past t) = some (o + if up then t else past t) ∧
        strandAfter Z.word (o + if up then past t else t) = some (o + past t)) ∧
      X.word ++ β.map (move o) ++ Z.word = (M.endWord m i a P₀ β).map (move o) ∧
      M.passTower m i a P₀ (M.path i).length false q q' g β = pre ++
        ([X, (0, g, β.map (move o)), Z] ++ post) ∧
      M.siteTower (Function.update m i (m i + 2)) i P₀ q q' g₁ β₀ = pre ++
        ([X₀, (0, g₁, β₀.map (move o)), Z₀] ++ post) := by
  intro up past o
  obtain ⟨pre, post, X, Z, X₀, Z₀, up', hl, hup, e₁, e₂, e₃, e₄, e₅, e₆, eX, eZ, eS, eS₀⟩ :=
    h.exists_endWindow q q' g g₁ β β₀
  refine ⟨pre, post, X, Z, X₀, Z₀, hl, e₁, e₂, e₃, e₄, e₅, e₆, fun t => ?_, ?_, eS, eS₀⟩
  · rw [eX, eZ, h.update.siteOffset_mark, h.siteOffset_update]
    simp only [past, o, up, hup]
    cases up' <;>
      simp [pointPiece, turnWord, turnPiece, PlanarPiece.move, strandAfter, Nat.add_assoc] <;>
      split_ifs <;> first | omega | (simp <;> omega)
  · rw [eX, eZ, h.update.siteOffset_mark, h.siteOffset_update, endWord, hup]
    cases up' <;> simp [o, pointPiece, turnWord, turnPiece, PlanarPiece.move, Nat.add_assoc]

/-- **A dot on the two bundles passes a birth**, up to a unit: on the bundles after the birth it
is at the same end of the same strand, counted past the two new ones. -/
theorem exists_ringBirth_dot {f : h.siteArrow k q q' g hβ ⟶ h.update.siteArrow k q q' g hW}
    (hf : h.IsRingBirth hβ hβ' hW f)
    {f' : h.siteArrow k q q' (g + 2) hβ ⟶ h.update.siteArrow k q q' (g + 2) hW}
    (hf' : h.IsRingBirth hβ hβ' hW f')
    (lβ : HasLoops k (M.siteStrands m i) (β.map (move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m i)
      ((M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀))) 1)
    (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (W.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a P₀ β').map
        (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0) {P : ℕ ⊕ ℕ} :
    let up := M.runsUp (M.point i)
    let past := fun t => if t < M.markOffset m i P₀ + (if up then a else m i - a) then t else t + 2
    Sum.elim id id P < M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀ →
    ∀ {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' (g + 2) hβ}
      {D' : h.update.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' (g + 2) hW},
      IsPointDot (2 * (M.point i).1 + 1) 
        (Sum.map (M.siteOffset m i P₀ + ·) (M.siteOffset m i P₀ + ·) P) D →
      IsPointDot (2 * (M.point i).1 + 1)
        (Sum.map (M.siteOffset (Function.update m i (m i + 2)) i P₀ + past ·)
          (M.siteOffset (Function.update m i (m i + 2)) i P₀ + past ·) P) D' →
      ∃ s : kˣ, D ≫ f' = (s : k) • (f ≫ D') := by
  intro up past hp₀ D D' hD hD'
  set mid := Sum.map (fun t => if up then t else past t) (fun t => if up then past t else t) P
    with hmid
  have hp : Sum.elim (· < h.siteWidth) (· < h.siteWidth') mid := by
    obtain ⟨n, e₁, e₂, -, e₃⟩ := h.exists_siteWidth
    rw [← e₃] at hp₀
    rw [e₁, e₂, hmid]
    cases P <;> simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq, up,
      past] at hp₀ ⊢ <;> split_ifs <;> omega
  obtain ⟨B, C, hB, hC, rfl⟩ := hf
  obtain ⟨B', C', hB', hC', rfl⟩ := hf'
  obtain ⟨Ds, hDs⟩ := h.exists_bundleDot (k := k) h.passStart q q' (g := g - 1)
    (g₁ := g + 2 - 1) (by omega) hβ' hp
  obtain ⟨De, hDe⟩ := h.exists_bundleDot (k := k) h.passEnd q q' (g := g - 1)
    (g₁ := g + 2 - 1) (by omega) hβ' hp
  obtain ⟨s, hs⟩ := (h.exists_cutDot h.passStart h (M.reachedMultiplicity_start m i) _ q q' id _
    id _
    (h.startStrands q q') hβ hβ' lβ lβ' P hD (by omega) hDs).1 (by omega) hB hB'
  obtain ⟨s', hs'⟩ := (h.exists_cutDot h.passEnd h.update (M.reachedMultiplicity_end m i) _ q q'
    past _ past _ (h.endStrands q q') hW hβ' lW lW' P hD' (by omega) hDe).2 (by omega) hC hC'
  refine ⟨s * s', ?_⟩
  rw [← Category.assoc, hs, Linear.smul_comp, Category.assoc, ← Category.assoc Ds,
    h.isDotPass_wayFamily k q q' (P := mid) hp hDs hDe, Category.assoc, hs',
    Linear.comp_smul, Linear.comp_smul, smul_smul]
  simp [Category.assoc]

/-- **A dot on the two bundles passes a death**, up to a unit. -/
theorem exists_ringDeath_dot {f : h.update.siteArrow k q q' g hW ⟶ h.siteArrow k q q' g hβ}
    (hf : h.IsRingDeath hβ hβ' hW f)
    {f' : h.update.siteArrow k q q' (g + 2) hW ⟶ h.siteArrow k q q' (g + 2) hβ}
    (hf' : h.IsRingDeath hβ hβ' hW f')
    (lβ : HasLoops k (M.siteStrands m i) (β.map (move (M.siteOffset m i P₀))) 0)
    (lβ' : HasLoops k (M.siteStrands m i)
      ((M.startWord m i a P₀ β').map (move (M.siteOffset m i P₀))) 1)
    (lW : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      (W.map (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0)
    (lW' : HasLoops k (M.siteStrands (Function.update m i (m i + 2)) i)
      ((M.endWord m i a P₀ β').map
        (move (M.siteOffset (Function.update m i (m i + 2)) i P₀))) 0) {P : ℕ ⊕ ℕ} :
    let up := M.runsUp (M.point i)
    let past := fun t => if t < M.markOffset m i P₀ + (if up then a else m i - a) then t else t + 2
    Sum.elim id id P < M.siteOffset m i (P₀ + 2) - M.siteOffset m i P₀ →
    ∀ {D : h.siteArrow k q q' g hβ ⟶ h.siteArrow k q q' (g + 2) hβ}
      {D' : h.update.siteArrow k q q' g hW ⟶ h.update.siteArrow k q q' (g + 2) hW},
      IsPointDot (2 * (M.point i).1 + 1) 
        (Sum.map (M.siteOffset m i P₀ + ·) (M.siteOffset m i P₀ + ·) P) D →
      IsPointDot (2 * (M.point i).1 + 1)
        (Sum.map (M.siteOffset (Function.update m i (m i + 2)) i P₀ + past ·)
          (M.siteOffset (Function.update m i (m i + 2)) i P₀ + past ·) P) D' →
      ∃ s : kˣ, D' ≫ f' = (s : k) • (f ≫ D) := by
  intro up past hp₀ D D' hD hD'
  set mid := Sum.map (fun t => if up then t else past t) (fun t => if up then past t else t) P
    with hmid
  have hp : Sum.elim (· < h.siteWidth) (· < h.siteWidth') mid := by
    obtain ⟨n, e₁, e₂, -, e₃⟩ := h.exists_siteWidth
    rw [← e₃] at hp₀
    rw [e₁, e₂, hmid]
    cases P <;> simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq, up,
      past] at hp₀ ⊢ <;> split_ifs <;> omega
  obtain ⟨C, B, hC, hB, rfl⟩ := hf
  obtain ⟨C', B', hC', hB', rfl⟩ := hf'
  obtain ⟨Ds, hDs⟩ := h.exists_bundleDot (k := k) h.passStart q q' (g := g + 1)
    (g₁ := g + 2 + 1) (by omega) hβ' hp
  obtain ⟨De, hDe⟩ := h.exists_bundleDot (k := k) h.passEnd q q' (g := g + 1)
    (g₁ := g + 2 + 1) (by omega) hβ' hp
  obtain ⟨s, hs⟩ := (h.exists_cutDot h.passEnd h.update (M.reachedMultiplicity_end m i) _ q q'
    past _ past _ (h.endStrands q q') hW hβ' lW lW' P hD' (by omega) hDe).1 (by omega) hC hC'
  obtain ⟨s', hs'⟩ := (h.exists_cutDot h.passStart h (M.reachedMultiplicity_start m i) _ q q' id _
    id _
    (h.startStrands q q') hβ hβ' lβ lβ' P hD (by omega) hDs).2 (by omega) hB hB'
  have e := h.isDotPass_wayFamily k q q' (P := mid) hp hDs hDe
  have e' : De ≫ inv (h.wayFamily k q q' (g + 2 + 1) β' hβ') =
      inv (h.wayFamily k q q' (g + 1) β' hβ') ≫ Ds := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, e]
  refine ⟨s * s', ?_⟩
  rw [← Category.assoc, hs, Linear.smul_comp, Category.assoc, ← Category.assoc De, e',
    Category.assoc, hs', Linear.comp_smul, Linear.comp_smul, smul_smul]
  simp [Category.assoc]

/-! ### The levels -/

variable {a₀ w : ℕ}

omit h in
/-- **A dot on the two bundles of a level passes a ring there**, up to a unit, its place moved past
the two new parallels. -/
theorem exists_levelRing_dot {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) {g₀ t s : ℤ} (hd : t = s + 2)
    {j a b n n' : ℕ} (hj : j ≤ w) (hn : a + b = n) {P : ℕ ⊕ ℕ}
    (hP : Sum.elim id id P < n + j + w)
    {D : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j s n}
    {D' : h.bandLevel hw k q q' g₀ j t n' ⟶ h.bandLevel hw k q q' g₀ j s n'} :
    let c := if (M.point i).2 = P₀ then b else w + j + a
    let past := fun x => if x < c then x else x + 2
    let o := M.siteOffset (Function.update m i (n + j)) i P₀
    let o' := M.siteOffset (Function.update m i (n' + j)) i P₀
    IsPointDot (2 * (M.point i).1 + 1) (Sum.map (o + ·) (o + ·) P) D →
    IsPointDot (2 * (M.point i).1 + 1) (Sum.map (o' + past ·) (o' + past ·) P) D' →
    (∀ {f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n'}
      {f' : h.bandLevel hw k q q' g₀ j s n ⟶ h.bandLevel hw k q q' g₀ j s n'},
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f →
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f' →
      ∃ e : kˣ, D ≫ f' = (e : k) • (f ≫ D')) ∧
    ∀ {f : h.bandLevel hw k q q' g₀ j t n' ⟶ h.bandLevel hw k q q' g₀ j t n}
      {f' : h.bandLevel hw k q q' g₀ j s n' ⟶ h.bandLevel hw k q q' g₀ j s n},
      h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f →
      h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f' →
      ∃ e : kˣ, D' ≫ f' = (e : k) • (f ≫ D) := by
  intro c past o o' hD hD'
  subst hn
  obtain ⟨-, E, Dl, Dw, hE, hE', hDw, hDl, -⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := a) (b := b) hj
  rw [show a + b + j + 2 = a + b + 2 + j by omega] at hDw
  obtain ⟨ha, hp⟩ := h.ringPlace_spec hw (j := j) (a := a) (b := b)
  set N := a + b + j with hN
  have hA := h.colourAt N _ ha
  have eN : Function.update m i N i = N := Function.update_self i N m
  have hwid : Sum.elim id id P < M.siteOffset (Function.update m i N) i (P₀ + 2) -
      M.siteOffset (Function.update m i N) i P₀ := by
    rw [(h.bundles_colour hw N).2]
    exact hP
  have hc : M.markOffset (Function.update m i N) i P₀ + (if M.runsUp (M.point i) then
      M.ringPlace i P₀ j a b else Function.update m i N i - M.ringPlace i P₀ j a b) = c := by
    rw [eN, hp]
  have past_eq : past = fun x => if x < M.markOffset (Function.update m i N) i P₀ +
      (if M.runsUp (M.point i) then M.ringPlace i P₀ j a b
        else Function.update m i N i - M.ringPlace i P₀ j a b) then x else x + 2 := by
    rw [hc]
  rw [past_eq] at hD'
  have eg : g₀ - t + 2 = g₀ - s := by omega
  constructor <;> intro f f' hf hf'
  · obtain ⟨_, hn', hβ', hW, e, f₀, hr, rfl⟩ := hf
    obtain ⟨_, _, _, _, e', f₁, hr', rfl⟩ := hf'
    subst hn'
    have key : ∀ (m₂ : Fin r → ℕ), m₂ = Function.update (Function.update m i N) i
          (Function.update m i N i + 2) →
        ∀ (h₂ : M.IsBandSite m₂ i 0 P₀) (g : ℤ), g₀ - t + 2 = g →
        ∀ (hW₂ : M.IsSiteWord m₂ i P₀ (M.levelBand i P₀ (a + b + 2 + j) w j))
          {D : hA.siteArrow k q q' (g₀ - t) (h.isSiteWord_levelBand hw N j) ⟶
            hA.siteArrow k q q' g (h.isSiteWord_levelBand hw N j)}
          {D' : h₂.siteArrow k q q' (g₀ - t) hW₂ ⟶ h₂.siteArrow k q q' g hW₂}
          {f₁ : hA.siteArrow k q q' g (h.isSiteWord_levelBand hw N j) ⟶
            hA.update.siteArrow k q q' g hW}
          (e : hA.update.siteArrow k q q' (g₀ - t) hW = h₂.siteArrow k q q' (g₀ - t) hW₂)
          (e' : hA.update.siteArrow k q q' g hW = h₂.siteArrow k q q' g hW₂),
          IsPointDot (2 * (M.point i).1 + 1) (Sum.map (o + ·) (o + ·) P) D →
          IsPointDot (2 * (M.point i).1 + 1) (Sum.map
            (fun x => M.siteOffset m₂ i P₀ + if x < M.markOffset (Function.update m i N) i P₀ +
              (if M.runsUp (M.point i) then M.ringPlace i P₀ j a b
                else Function.update m i N i - M.ringPlace i P₀ j a b) then x else x + 2)
            (fun x => M.siteOffset m₂ i P₀ + if x < M.markOffset (Function.update m i N) i P₀ +
              (if M.runsUp (M.point i) then M.ringPlace i P₀ j a b
                else Function.update m i N i - M.ringPlace i P₀ j a b) then x else x + 2) P) D' →
          hA.IsRingBirth (h.isSiteWord_levelBand hw N j) hβ' hW f₁ →
          ∃ c : kˣ, D ≫ f₁ ≫ eqToHom e' = (c : k) • ((f₀ ≫ eqToHom e) ≫ D') := by
      rintro _ rfl h₂ g rfl hW₂ D D' f₁ e e' hD hD' hr'
      obtain ⟨c, hc⟩ := hA.exists_ringBirth_dot hr hr' ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDw⟩
        ⟨_, _, hDl⟩ hwid hD hD'
      exact ⟨c, by simpa using hc⟩
    exact key _ (by rw [Function.update_idem, Function.update_self]; congr 1; omega) (h.colour _)
      _ eg (h.isSiteWord_levelBand hw _ j) e e' hD hD' hr'
  · obtain ⟨_, hn', hβ', hW, e, f₀, hr, rfl⟩ := hf
    obtain ⟨_, _, _, _, e', f₁, hr', rfl⟩ := hf'
    subst hn'
    have key : ∀ (m₂ : Fin r → ℕ), m₂ = Function.update (Function.update m i N) i
          (Function.update m i N i + 2) →
        ∀ (h₂ : M.IsBandSite m₂ i 0 P₀) (g : ℤ), g₀ - t + 2 = g →
        ∀ (hW₂ : M.IsSiteWord m₂ i P₀ (M.levelBand i P₀ (a + b + 2 + j) w j))
          {D : hA.siteArrow k q q' (g₀ - t) (h.isSiteWord_levelBand hw N j) ⟶
            hA.siteArrow k q q' g (h.isSiteWord_levelBand hw N j)}
          {D' : h₂.siteArrow k q q' (g₀ - t) hW₂ ⟶ h₂.siteArrow k q q' g hW₂}
          {f₁ : hA.update.siteArrow k q q' g hW ⟶
            hA.siteArrow k q q' g (h.isSiteWord_levelBand hw N j)}
          (e : h₂.siteArrow k q q' (g₀ - t) hW₂ = hA.update.siteArrow k q q' (g₀ - t) hW)
          (e' : h₂.siteArrow k q q' g hW₂ = hA.update.siteArrow k q q' g hW),
          IsPointDot (2 * (M.point i).1 + 1) (Sum.map (o + ·) (o + ·) P) D →
          IsPointDot (2 * (M.point i).1 + 1) (Sum.map
            (fun x => M.siteOffset m₂ i P₀ + if x < M.markOffset (Function.update m i N) i P₀ +
              (if M.runsUp (M.point i) then M.ringPlace i P₀ j a b
                else Function.update m i N i - M.ringPlace i P₀ j a b) then x else x + 2)
            (fun x => M.siteOffset m₂ i P₀ + if x < M.markOffset (Function.update m i N) i P₀ +
              (if M.runsUp (M.point i) then M.ringPlace i P₀ j a b
                else Function.update m i N i - M.ringPlace i P₀ j a b) then x else x + 2) P) D' →
          hA.IsRingDeath (h.isSiteWord_levelBand hw N j) hβ' hW f₁ →
          ∃ c : kˣ, D' ≫ eqToHom e' ≫ f₁ = (c : k) • ((eqToHom e ≫ f₀) ≫ D) := by
      rintro _ rfl h₂ g rfl hW₂ D D' f₁ e e' hD hD' hr'
      obtain ⟨c, hc⟩ := hA.exists_ringDeath_dot hr hr' ⟨_, _, hE⟩ ⟨_, _, hE'⟩ ⟨_, _, hDw⟩
        ⟨_, _, hDl⟩ hwid hD hD'
      exact ⟨c, by simpa using hc⟩
    exact key _ (by rw [Function.update_idem, Function.update_self]; congr 1; omega) (h.colour _)
      _ eg (h.isSiteWord_levelBand hw _ j) e e' hD hD' hr'

omit h in
/-- **A cap at the band passes a dot at a free parallel**, counted past the two closed. -/
theorem exists_levelCap_dot {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (g₀ : ℤ) {j : ℕ} (hj : j < w)
    {t s : ℤ} {n m' a b : ℕ} (hc₁ : 0 + DottedTLGen.cap.dom + m' = n)
    (hc₂ : 0 + DottedTLGen.cap.cod + m' = m') (hd₁ : a + DottedTLGen.dot.dom + b = m')
    (hd₂ : a + DottedTLGen.dot.cod + b = m') (hd₃ : a + 2 + DottedTLGen.dot.dom + b = n)
    (hd₄ : a + 2 + DottedTLGen.dot.cod + b = n) (hd : DottedTLGen.dot.degree = t - s) :
    ∃ c : kˣ, h.levelGen hw k q q' g₀ j .cap 0 m' hc₁ hc₂ (by simp [DottedTLGen.degree]) ≫
        h.levelGen hw k q q' g₀ j .dot a b hd₁ hd₂ hd =
      (c : k) • (h.levelGen hw k q q' g₀ j .dot (a + 2) b hd₃ hd₄ hd ≫
        h.levelGen hw k q q' g₀ j .cap 0 m' hc₁ hc₂ (by simp [DottedTLGen.degree])) := by
  have d₀ := hd
  have d₁ := hd₁
  have d₂ := hc₁
  simp only [DottedTLGen.degree] at d₀
  simp only [DottedTLGen.dom] at d₁ d₂
  have dot : ∀ {n : ℕ} (x : ℕ), x < n + j + w → ∀ {g g' : ℤ}, g + 2 = g' →
      IsPointDot (2 * (M.point i).1 + 1)
        (Sum.inl (M.siteOffset (Function.update m i (n + j)) i P₀ + x))
        (h.bandDotAt hw k q q' (n + j) j g g' x) := by
    rintro n x hx g _ rfl
    have hle := h.offset_add_le hw (n + j)
    have hx' : M.siteOffset (Function.update m i (n + j)) i P₀ + x <
        M.siteStrands (Function.update m i (n + j)) i := by omega
    exact ⟨_, _, _, _, _, (h.isSiteWord_levelBand hw (n + j) j).after, _, isPointAt_below hx',
      h.isLift_bandDotAt hw hx'⟩
  have hb : M.parallelStrand i P₀ (m' + j) w j a < m' + j + w ∧
      M.parallelStrand i P₀ (n + j) w j (a + 2) < n + j + w := by
    simp only [parallelStrand]
    split_ifs <;> omega
  have hpast : M.parallelStrand i P₀ (n + j) w j (a + 2) =
      if M.parallelStrand i P₀ (m' + j) w j a < (if (M.point i).2 = P₀ then m' else w + j + 0)
      then M.parallelStrand i P₀ (m' + j) w j a
      else M.parallelStrand i P₀ (m' + j) w j a + 2 := by
    simp only [parallelStrand]
    split_ifs <;> omega
  obtain ⟨c, hc⟩ := (h.exists_levelRing_dot (k := k) (q := q) (q' := q') hw
    (show t = s + 2 by omega) hj.le (Nat.zero_add m')
    (P := Sum.inl (M.parallelStrand i P₀ (m' + j) w j a)) hb.1
    (n' := n) (dot _ hb.1 (g := g₀ - t) (g' := g₀ - s) (by omega))
    (by
      simp only [Sum.map_inl]
      rw [← hpast]
      exact dot _ hb.2 (g := g₀ - t) (g' := g₀ - s) (by omega))).2
    (h.isLevelCap_levelGen_cap hw hj.le hc₁ hc₂ (by simp [DottedTLGen.degree]))
    (h.isLevelCap_levelGen_cap hw hj.le hc₁ hc₂ (by simp [DottedTLGen.degree]))
  refine ⟨c⁻¹, ?_⟩
  have hdot : ∀ {n : ℕ} (x y : ℕ) (h₁ : x + DottedTLGen.dot.dom + y = n)
      (h₂ : x + DottedTLGen.dot.cod + y = n), h.levelGen hw k q q' g₀ j .dot x y h₁ h₂ hd =
        h.bandDotAt hw k q q' (n + j) j (g₀ - t) (g₀ - s)
          (M.parallelStrand i P₀ (n + j) w j x) := fun _ _ _ _ => rfl
  rw [hdot, hdot, hc, smul_smul, Units.inv_mul, one_smul]

omit h in
/-- **The dot of the band at a level is the dot at a point** of the strand beside `i`. -/
theorem exists_isPointDot_levelDot {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (g₀ : ℤ) :
    ∃ F : ℕ → ℕ ⊕ ℕ, (F = Sum.inl ∨ F = Sum.inr) ∧
      ∀ {j p n : ℕ}, p < w → ∀ {t s : ℤ} (hd : DottedTLGen.dot.degree = t - s),
      IsPointDot (2 * (M.point i).1 + 1)
        (F (M.siteOffset (Function.update m i (n + j)) i P₀ + M.besideStrand i P₀ (n + j) w p))
        (h.levelDot hw k q q' g₀ j p (n := n) hd) := by
  refine ⟨bif M.runsUp (M.point i) then Sum.inl else Sum.inr,
    by cases M.runsUp (M.point i) <;> simp, fun {j p n} hp {t s} hd => ?_⟩
  have d₀ := hd
  simp only [DottedTLGen.degree] at d₀
  have hle := h.offset_add_le hw (n + j)
  have hx : M.siteOffset (Function.update m i (n + j)) i P₀ + M.besideStrand i P₀ (n + j) w p <
      M.siteStrands (Function.update m i (n + j)) i := by
    simp only [besideStrand]
    split_ifs <;> omega
  rw [levelDot, show g₀ - s = g₀ - t + 2 by omega]
  refine ⟨_, _, _, _, _, (h.isSiteWord_levelBand hw (n + j) j).after, _, ?_,
    h.isLift_bandDotAt hw hx _⟩
  cases M.runsUp (M.point i) <;> first | exact isPointAt_below hx | exact isPointAt_above hx

omit h in
/-- **The dot of the band passes the rings**, up to units. -/
theorem exists_levelRing_levelDot {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) {g₀ t s : ℤ}
    (hd : DottedTLGen.dot.degree = t - s) {j a b n n' p : ℕ} (hj : j ≤ w) (hp : p < w)
    (hn : a + b = n) (hn' : n' = n + 2) :
    (∀ {f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n'}
      {f' : h.bandLevel hw k q q' g₀ j s n ⟶ h.bandLevel hw k q q' g₀ j s n'},
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f →
      h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f' →
      ∃ e : kˣ, h.levelDot hw k q q' g₀ j p hd ≫ f' =
        (e : k) • (f ≫ h.levelDot hw k q q' g₀ j p hd)) ∧
    ∀ {f : h.bandLevel hw k q q' g₀ j t n' ⟶ h.bandLevel hw k q q' g₀ j t n}
      {f' : h.bandLevel hw k q q' g₀ j s n' ⟶ h.bandLevel hw k q q' g₀ j s n},
      h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f →
      h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f' →
      ∃ e : kˣ, h.levelDot hw k q q' g₀ j p hd ≫ f' =
        (e : k) • (f ≫ h.levelDot hw k q q' g₀ j p hd) := by
  have d₀ := hd
  simp only [DottedTLGen.degree] at d₀
  have hpast : M.besideStrand i P₀ (n' + j) w p =
      if M.besideStrand i P₀ (n + j) w p < (if (M.point i).2 = P₀ then b else w + j + a)
      then M.besideStrand i P₀ (n + j) w p else M.besideStrand i P₀ (n + j) w p + 2 := by
    simp only [besideStrand]
    split_ifs <;> omega
  obtain ⟨F, hF, dot⟩ := h.exists_isPointDot_levelDot (k := k) (q := q) (q' := q') hw g₀
  have hlt : M.besideStrand i P₀ (n + j) w p < n + j + w := by
    simp only [besideStrand]
    split_ifs <;> omega
  rcases hF with rfl | rfl <;>
    [refine h.exists_levelRing_dot hw (show t = s + 2 by omega) hj hn
      (P := Sum.inl (M.besideStrand i P₀ (n + j) w p)) hlt (dot hp hd) ?_;
    refine h.exists_levelRing_dot hw (show t = s + 2 by omega) hj hn
      (P := Sum.inr (M.besideStrand i P₀ (n + j) w p)) hlt (dot hp hd) ?_] <;>
    simpa only [Sum.map_inl, Sum.map_inr, ← hpast] using dot (n := n') hp hd

omit h in
/-- **The dot of the band passes the cap next to it.** -/
theorem exists_levelDot_cap {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (g₀ : ℤ) {j p : ℕ} (hj : j < w)
    (hp : p < w) {t s : ℤ} {n m' : ℕ} (hc₁ : 0 + DottedTLGen.cap.dom + m' = n)
    (hc₂ : 0 + DottedTLGen.cap.cod + m' = m') (hd : DottedTLGen.dot.degree = t - s) :
    ∃ e : k, h.levelGen hw k q q' g₀ j .cap 0 m' hc₁ hc₂ (by simp [DottedTLGen.degree]) ≫
        h.levelDot hw k q q' g₀ j p hd =
      e • (h.levelDot hw k q q' g₀ j p hd ≫
        h.levelGen hw k q q' g₀ j .cap 0 m' hc₁ hc₂ (by simp [DottedTLGen.degree])) := by
  have d₁ := hc₁
  simp only [DottedTLGen.dom] at d₁
  obtain ⟨e, he⟩ := (h.exists_levelRing_levelDot (k := k) (q := q) (q' := q') (g₀ := g₀) hw hd
    hj.le hp (Nat.zero_add m') (show n = m' + 2 by omega)).2
    (h.isLevelCap_levelGen_cap hw hj.le hc₁ hc₂ (by simp [DottedTLGen.degree]))
    (h.isLevelCap_levelGen_cap hw hj.le hc₁ hc₂ (by simp [DottedTLGen.degree]))
  exact ⟨(e⁻¹ : kˣ), by rw [he, smul_smul, Units.inv_mul, one_smul]⟩

omit h in
/-- **The dot of the band passes the cups.** -/
theorem exists_levelDot_cup {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (g₀ : ℤ) {j p : ℕ} (hj : j ≤ w)
    (hp : p < w) {t s : ℤ} {n m' a b : ℕ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = m') (hd : DottedTLGen.dot.degree = t - s) :
    ∃ e : k, h.levelGen hw k q q' g₀ j .cup a b hn hm (by simp [DottedTLGen.degree]) ≫
        h.levelDot hw k q q' g₀ j p hd =
      e • (h.levelDot hw k q q' g₀ j p hd ≫
        h.levelGen hw k q q' g₀ j .cup a b hn hm (by simp [DottedTLGen.degree])) := by
  have d₁ := hn
  have d₂ := hm
  simp only [DottedTLGen.dom, DottedTLGen.cod] at d₁ d₂
  obtain ⟨e, he⟩ := (h.exists_levelRing_levelDot (k := k) (q := q) (q' := q') (g₀ := g₀) hw hd
    hj hp (show a + b = n by omega) (show m' = n + 2 by omega)).1
    (h.isLevelCup_levelGen_cup hw hj hn hm (by simp [DottedTLGen.degree]))
    (h.isLevelCup_levelGen_cup hw hj hn hm (by simp [DottedTLGen.degree]))
  exact ⟨(e⁻¹ : kˣ), by rw [he, smul_smul, Units.inv_mul, one_smul]⟩

omit h in
/-- **The dots at a level commute.** -/
theorem exists_levelDot_dot {m : Fin r → ℕ} (h : M.IsBandSite m i a₀ P₀)
    (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) (g₀ : ℤ) {j p : ℕ}
    (hp : p < w) {t x x' s : ℤ} {n a b : ℕ} (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = n) (h₁ : DottedTLGen.dot.degree = t - x)
    (h₂ : DottedTLGen.dot.degree = x - s) (h₃ : DottedTLGen.dot.degree = t - x')
    (h₄ : DottedTLGen.dot.degree = x' - s) :
    ∃ e : k, h.levelGen hw k q q' g₀ j .dot a b hn hm h₁ ≫ h.levelDot hw k q q' g₀ j p h₂ =
      e • (h.levelDot hw k q q' g₀ j p h₃ ≫ h.levelGen hw k q q' g₀ j .dot a b hn hm h₄) := by
  have d := hn
  simp only [DottedTLGen.dom] at d
  have hle := h.offset_add_le hw (n + j)
  have hx : M.siteOffset (Function.update m i (n + j)) i P₀ +
      M.parallelStrand i P₀ (n + j) w j a < M.siteStrands (Function.update m i (n + j)) i := by
    simp only [parallelStrand]
    split_ifs <;> omega
  have dot : ∀ {g g' : ℤ}, g + 2 = g' → IsPointDot (2 * (M.point i).1 + 1)
      (Sum.inl (M.siteOffset (Function.update m i (n + j)) i P₀ +
        M.parallelStrand i P₀ (n + j) w j a))
      (h.bandDotAt hw k q q' (n + j) j g g' (M.parallelStrand i P₀ (n + j) w j a)) := by
    rintro g _ rfl
    exact ⟨_, _, _, _, _, (h.isSiteWord_levelBand hw (n + j) j).after, _, isPointAt_below hx,
      h.isLift_bandDotAt hw hx⟩
  have e₁ := h₁
  have e₄ := h₄
  simp only [DottedTLGen.degree] at e₁ e₄
  have hdot : ∀ {y z : ℤ} (hy : DottedTLGen.dot.degree = y - z),
      h.levelGen hw k q q' g₀ j .dot a b hn hm hy =
        h.bandDotAt hw k q q' (n + j) j (g₀ - y) (g₀ - z)
          (M.parallelStrand i P₀ (n + j) w j a) := fun _ => rfl
  refine ⟨1, ?_⟩
  rw [one_smul, hdot h₁, hdot h₄]
  obtain ⟨F, -, beside⟩ := h.exists_isPointDot_levelDot (k := k) (q := q) (q' := q') hw g₀
  exact (dot (g := g₀ - t) (g' := g₀ - x) (by omega)).comm (beside hp h₂) (beside hp h₃)
    (dot (g := g₀ - x') (g' := g₀ - s) (by omega))

end TangleMarking.IsBandSite

end FoamCat

end
