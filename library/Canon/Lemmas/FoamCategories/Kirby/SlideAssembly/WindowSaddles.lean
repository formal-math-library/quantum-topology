/-
Saddles, births and deaths between windows of planar stages.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPlanar
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.JunctionWindows
import Canon.Lemmas.FoamCategories.Kirby.Windows.BlockTop
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops

/-!
# Saddles between windows of planar stages

A window of planar stages that closes no circle is one stage with its diagram.  So maps of degree
zero between windows of one diagram that are not zero are isomorphisms, and two saddles in a row
between different diagrams compose to the same map up to a unit, which is not zero, whatever the
stages.  A birth followed by a saddle of the middle stage is not zero either, whether the saddle
merges the circle or leaves it.

## Main definitions

* `FoamCat.IsPlainWindow`: planar stages without circles, with their diagram and total shifts.

## Main results

* `FoamCat.IsPlainWindow.isIso_of_ne_zero`, `FoamCat.IsPlainWindow.eqUpToUnit_id`: degree zero.
* `FoamCat.IsPlainWindow.eqUpToUnit_saddles`: two saddles in a row.
* `FoamCat.comp_middleSaddle_ne_zero`, `FoamCat.middleSaddle_comp_ne_zero`: a birth or a death and
  a saddle of the middle stage.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {n m p c : ℕ}

variable (k) in
/-- **Planar stages that close no circle**, with their diagram and their shifts in all. -/
structure IsPlainWindow (n c : ℕ) (S : List TowerStage) (D : Diagram n c) (H Q : ℤ) : Prop where
  /-- The word of the stages is planar. -/
  planar : IsPlanarWord n c (stagesWord S)
  /-- It has the diagram and no circle. -/
  smoothing : HasSmoothing k n (stagesWord S) D 0
  /-- The homological shifts. -/
  hShift_eq : stagesHShift S = H
  /-- The quantum shifts. -/
  qShift_eq : stagesQShift S = Q

namespace IsPlainWindow

variable {S S' S'' S₁ : List TowerStage} {D D' D'' D₁ : Diagram n c} {H Q Q' Q'' Q₁ : ℤ}

/-- The strands above. -/
theorem after (h : IsPlainWindow k n c S D H Q) : towerAfter n S = c :=
  (wordAfter_stagesWord n S).symm.trans h.planar.after

/-- Three stages. -/
theorem triple {x y z : List PlanarPiece} {hx qx hy g hz qz : ℤ} (px : IsPlanarWord n m x)
    (py : IsPlanarWord m p y) (pz : IsPlanarWord p c z)
    (hs : HasSmoothing k n (x ++ y ++ z) D 0) (eH : hx + hy + hz = H) (eQ : qx + g + qz = Q) :
    IsPlainWindow k n c [(hx, qx, x), (hy, g, y), (hz, qz, z)] D H Q := by
  have e : stagesWord [(hx, qx, x), (hy, g, y), (hz, qz, z)] = x ++ y ++ z := by
    simp [stagesWord, TowerStage.word]
  refine ⟨e ▸ (px.append py).append pz, e ▸ hs, ?_, ?_⟩
  · simp [stagesHShift, TowerStage.hShift]
    omega
  · simp [stagesQShift, TowerStage.qShift]
    omega

/-- The window is one stage. -/
theorem exists_iso (h : IsPlainWindow k n c S D H Q) :
    Nonempty (towerArrow k n S h.after ≅
      towerArrow k n [(H, Q, stagesWord S)] h.planar.after) := by
  obtain ⟨i⟩ := exists_planarStagesIso (K := k) h.after h.planar (.refl _ _) h.planar.crossings
  obtain ⟨pS, sS, rfl, rfl⟩ := h
  exact ⟨i⟩

/-- A map that is not zero is a unit times the canonical class of the one stages. -/
theorem exists_conj (h : IsPlainWindow k n c S D H Q) (h' : IsPlainWindow k n c S' D' H Q')
    (hl : -1 ≤ Q - Q')
    (i : towerArrow k n S h.after ≅ towerArrow k n [(H, Q, stagesWord S)] h.planar.after)
    (i' : towerArrow k n S' h'.after ≅ towerArrow k n [(H, Q', stagesWord S')] h'.planar.after)
    {f : towerArrow k n S h.after ⟶ towerArrow k n S' h'.after} (hf : f ≠ 0) :
    ∃ (ht : IsTopPair (planarObj k h.planar Q) (planarObj k h'.planar Q')) (s : kˣ),
      f = i.hom ≫ ((s : k) • topClass H ht) ≫ i'.inv := by
  obtain ⟨ht, s, e⟩ := exists_smul_topClass_of_ne_zero (hx := h.planar) (hx' := h'.planar)
    (δ := i.inv ≫ f ≫ i'.hom) h.smoothing h'.smoothing (inv_comp_comp_hom_ne_zero i i' hf)
    (by omega)
  exact ⟨ht, s, by rw [← e]; simp⟩

/-- **Maps of degree zero between windows of one diagram are isomorphisms**, if not zero. -/
theorem isIso_of_ne_zero (h : IsPlainWindow k n c S D H Q) (h' : IsPlainWindow k n c S' D H Q)
    {f : towerArrow k n S h.after ⟶ towerArrow k n S' h'.after} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨i⟩ := h.exists_iso
  obtain ⟨i'⟩ := h'.exists_iso
  obtain ⟨ht, s, rfl⟩ := h.exists_conj h' (by omega) i i' hf
  have ht' : IsTopPair (planarObj k h'.planar Q) (planarObj k h.planar Q) :=
    isTopPair_planarObj h'.smoothing h.smoothing (isApart_birth D 0 0) (by simp)
  have : IsIso (topClass (hp := h.planar) (hp' := h'.planar) H ht) :=
    ⟨topClass H ht', topClass_comp_symm H ht ht' h.smoothing h'.smoothing,
      topClass_comp_symm H ht' ht h'.smoothing h.smoothing⟩
  have : IsIso ((s : k) • topClass (hp := h.planar) (hp' := h'.planar) H ht) :=
    ⟨((s⁻¹ : kˣ) : k) • inv (topClass (hp := h.planar) (hp' := h'.planar) H ht), by
      simp [Linear.smul_comp, Linear.comp_smul, smul_smul], by
      simp [Linear.smul_comp, Linear.comp_smul, smul_smul]⟩
  infer_instance

/-- **Of one window they are units.** -/
theorem eqUpToUnit_id (h : IsPlainWindow k n c S D H Q)
    {f : towerArrow k n S h.after ⟶ towerArrow k n S h.after} (hf : f ≠ 0) :
    EqUpToUnit k f (𝟙 _) := by
  obtain ⟨i⟩ := h.exists_iso
  obtain ⟨ht, s, rfl⟩ := h.exists_conj h (by omega) i i hf
  refine ⟨s, ?_⟩
  rw [topClass_self H h.smoothing, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.hom_inv_id]

/-- Two saddles in a row are one canonical class of the one stages. -/
theorem exists_conj_saddles (h : IsPlainWindow k n c S D H Q)
    (h' : IsPlainWindow k n c S' D' H Q') (h'' : IsPlainWindow k n c S'' D'' H Q'')
    (e : Q - Q' = -1) (e' : Q' - Q'' = -1) (hne : D ≠ D'')
    (i : towerArrow k n S h.after ≅ towerArrow k n [(H, Q, stagesWord S)] h.planar.after)
    (i'' : towerArrow k n S'' h''.after ≅
      towerArrow k n [(H, Q'', stagesWord S'')] h''.planar.after)
    {f : towerArrow k n S h.after ⟶ towerArrow k n S' h'.after} (hf : f ≠ 0)
    {g : towerArrow k n S' h'.after ⟶ towerArrow k n S'' h''.after} (hg : g ≠ 0) :
    ∃ (ht : IsTopPair (planarObj k h.planar Q) (planarObj k h''.planar Q'')) (s : kˣ),
      f ≫ g = i.hom ≫ ((s : k) • topClass H ht) ≫ i''.inv := by
  obtain ⟨i'⟩ := h'.exists_iso
  obtain ⟨ht₁, s₁, rfl⟩ := h.exists_conj h' (by omega) i i' hf
  obtain ⟨ht₂, s₂, rfl⟩ := h'.exists_conj h'' (by omega) i' i'' hg
  obtain ⟨ht, hc⟩ := topClass_comp_of_diagram_ne H ht₁ ht₂ h.smoothing h'.smoothing h''.smoothing
    hne (by omega)
  refine ⟨ht, s₁ * s₂, ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.smul_comp, Linear.comp_smul,
    smul_smul, Units.val_mul]
  rw [reassoc_of% hc]
  exact congrArg (fun x => x • _) (mul_comm _ _)

/-- **Two saddles in a row agree up to a unit**, whatever the stages between. -/
theorem eqUpToUnit_saddles (h : IsPlainWindow k n c S D H Q)
    (h' : IsPlainWindow k n c S' D' H Q') (h₁ : IsPlainWindow k n c S₁ D₁ H Q₁)
    (h'' : IsPlainWindow k n c S'' D'' H Q'')
    (e : Q - Q' = -1) (e' : Q' - Q'' = -1) (e₁ : Q - Q₁ = -1) (hne : D ≠ D'')
    {f : towerArrow k n S h.after ⟶ towerArrow k n S' h'.after} (hf : f ≠ 0)
    {g : towerArrow k n S' h'.after ⟶ towerArrow k n S'' h''.after} (hg : g ≠ 0)
    {f₁ : towerArrow k n S h.after ⟶ towerArrow k n S₁ h₁.after} (hf₁ : f₁ ≠ 0)
    {g₁ : towerArrow k n S₁ h₁.after ⟶ towerArrow k n S'' h''.after} (hg₁ : g₁ ≠ 0) :
    EqUpToUnit k (f ≫ g) (f₁ ≫ g₁) := by
  obtain ⟨i⟩ := h.exists_iso
  obtain ⟨i''⟩ := h''.exists_iso
  obtain ⟨ht, s, he⟩ := h.exists_conj_saddles h' h'' e e' hne i i'' hf hg
  obtain ⟨_, s', he'⟩ := h.exists_conj_saddles h₁ h'' e₁ (by omega) hne i i'' hf₁ hg₁
  refine ⟨s * s'⁻¹, ?_⟩
  rw [he, he']
  simp [Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- A plain window as straight strands below one stage. -/
theorem exists_iso_straightBelow (h : IsPlainWindow k n c S D H Q) (h₀ s₀ : ℤ) :
    ∃ (_ : IsPlainWindow k n c [(H - h₀, Q - s₀, stagesWord S)] D (H - h₀) (Q - s₀))
      (e : towerAfter n (straightStage h₀ s₀ :: [(H - h₀, Q - s₀, stagesWord S)]) = c),
      Nonempty (towerArrow k n S h.after ≅
        towerArrow k n (straightStage h₀ s₀ :: [(H - h₀, Q - s₀, stagesWord S)]) e) := by
  have w : IsPlainWindow k n c [(H - h₀, Q - s₀, stagesWord S)] D (H - h₀) (Q - s₀) :=
    ⟨by simpa [stagesWord, TowerStage.word] using h.planar,
      by simpa [stagesWord, TowerStage.word] using h.smoothing,
      by simp [stagesHShift, TowerStage.hShift], by simp [stagesQShift, TowerStage.qShift]⟩
  have w' : IsPlainWindow k n c (straightStage h₀ s₀ :: [(H - h₀, Q - s₀, stagesWord S)]) D H Q :=
    ⟨by simpa [stagesWord, TowerStage.word] using h.planar,
      by simpa [stagesWord, TowerStage.word] using h.smoothing,
      by simp [stagesHShift, TowerStage.hShift], by simp [stagesQShift, TowerStage.qShift]⟩
  obtain ⟨i⟩ := h.exists_iso
  obtain ⟨i'⟩ := w'.exists_iso
  exact ⟨w, w'.after, ⟨i ≪≫ eqToIso (towerArrow_congr
    (by simp [stagesWord, TowerStage.word]) _ _) ≪≫ i'.symm⟩⟩

/-- A plain window as one stage below straight strands. -/
theorem exists_iso_straightAbove (h : IsPlainWindow k n c S D H Q) (h₀ s₀ : ℤ) :
    ∃ (_ : IsPlainWindow k n c [(H - h₀, Q - s₀, stagesWord S)] D (H - h₀) (Q - s₀))
      (e : towerAfter n ([(H - h₀, Q - s₀, stagesWord S)] ++ [straightStage h₀ s₀]) = c),
      Nonempty (towerArrow k n S h.after ≅
        towerArrow k n ([(H - h₀, Q - s₀, stagesWord S)] ++ [straightStage h₀ s₀]) e) := by
  have w : IsPlainWindow k n c [(H - h₀, Q - s₀, stagesWord S)] D (H - h₀) (Q - s₀) :=
    ⟨by simpa [stagesWord, TowerStage.word] using h.planar,
      by simpa [stagesWord, TowerStage.word] using h.smoothing,
      by simp [stagesHShift, TowerStage.hShift], by simp [stagesQShift, TowerStage.qShift]⟩
  have w' : IsPlainWindow k n c ([(H - h₀, Q - s₀, stagesWord S)] ++ [straightStage h₀ s₀]) D H Q :=
    ⟨by simpa [stagesWord, TowerStage.word] using h.planar,
      by simpa [stagesWord, TowerStage.word] using h.smoothing,
      by simp [stagesHShift, TowerStage.hShift], by simp [stagesQShift, TowerStage.qShift]⟩
  obtain ⟨i⟩ := h.exists_iso
  obtain ⟨i'⟩ := w'.exists_iso
  exact ⟨w, w'.after, ⟨i ≪≫ eqToIso (towerArrow_congr
    (by simp [stagesWord, TowerStage.word]) _ _) ≪≫ i'.symm⟩⟩

end IsPlainWindow

/-! ### A birth or death and a saddle of the middle stage -/

section Middle

variable {hx qx h g g₁ hz qz : ℤ} {x y y₁ z : List PlanarPiece} {S₀ : List TowerStage}
  {E E₁ D : Diagram n c} {H Q : ℤ} {l : ℕ}

/-- Two stages, the saddle on the lower one. -/
theorem comp_lowerSaddle_ne_zero (py : IsPlanarWord n m y) (py₁ : IsPlanarWord n m y₁)
    (pz : IsPlanarWord m c z) (w₀ : IsPlainWindow k n c S₀ D H Q) {A A₁ : Diagram n m}
    (sy : HasSmoothing k n y A 0) (sy₁ : HasSmoothing k n y₁ A₁ 0)
    (s₁ : HasSmoothing k n (y ++ z) E 1) (s₂ : HasSmoothing k n (y₁ ++ z) E₁ l) (hl : l ≤ 1)
    (eH : H = hz + h) (eQ : Q = qz + g + 1) (hg : g - g₁ = -1)
    {α : towerArrow k n S₀ w₀.after ⟶ towerArrow k n ([(h, g, y)] ++ [(hz, qz, z)])
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)} (hα : α ≠ 0)
    {U : towerArrow k n [(h, g, y)] py.after ⟶ towerArrow k n [(h, g₁, y₁)] py₁.after}
    (hU : U ≠ 0) :
    α ≫ extendAbove (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hz, qz, z)] py.after py₁.after pz.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after) (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after) U ≠ 0 := by
  obtain ⟨i⟩ := w₀.exists_iso
  intro H0
  refine comp_whiskerRight_ne_zero (hx := py) (hx' := py₁) pz (hu := w₀.planar) (r := hz) (r' := h)
    (t := qz) (H := H) (Q := Q) sy sy₁ hU (by omega) w₀.smoothing s₁ s₂ eH (by push_cast; omega)
    (by push_cast; omega)
    (α := i.inv ≫ α ≫ (joinIso [(h, g, y)] [(hz, qz, z)] py.after pz.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)).hom)
    (inv_comp_comp_hom_ne_zero i _ hα) ?_
  simp only [extendAbove, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] at H0
  simp only [Category.assoc] at H0 ⊢
  rw [H0, Limits.comp_zero]

/-- Two stages, the saddle on the upper one. -/
theorem comp_upperSaddle_ne_zero (px : IsPlanarWord n m x) (py : IsPlanarWord m c y)
    (py₁ : IsPlanarWord m c y₁) (w₀ : IsPlainWindow k n c S₀ D H Q) {A A₁ : Diagram m c}
    (sy : HasSmoothing k m y A 0) (sy₁ : HasSmoothing k m y₁ A₁ 0)
    (s₁ : HasSmoothing k n (x ++ y) E 1) (s₂ : HasSmoothing k n (x ++ y₁) E₁ l) (hl : l ≤ 1)
    (eH : H = h + hx) (eQ : Q = g + qx + 1) (hg : g - g₁ = -1)
    {α : towerArrow k n S₀ w₀.after ⟶ towerArrow k n ([(hx, qx, x)] ++ [(h, g, y)])
      (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after)} (hα : α ≠ 0)
    {U : towerArrow k m [(h, g, y)] py.after ⟶ towerArrow k m [(h, g₁, y₁)] py₁.after}
    (hU : U ≠ 0) :
    α ≫ extendBelow (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hx, qx, x)] px.after py.after py₁.after
      (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after) (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g₁, y₁)]) py₁.after) U ≠ 0 := by
  obtain ⟨i⟩ := w₀.exists_iso
  intro H0
  refine comp_whiskerLeft_ne_zero (hp := py) (hp' := py₁) px (hu := w₀.planar) (r := h) (r' := hx)
    (q := qx) (H := H) (Q := Q) sy sy₁ hU (by omega) w₀.smoothing s₁ s₂ eH (by push_cast; omega)
    (by push_cast; omega)
    (α := i.inv ≫ α ≫ (joinIso [(hx, qx, x)] [(h, g, y)] px.after py.after
      (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after)).hom)
    (inv_comp_comp_hom_ne_zero i _ hα) ?_
  simp only [extendBelow, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero] at H0
  simp only [Category.assoc] at H0 ⊢
  rw [H0, Limits.comp_zero]

/-- Two stages, a saddle on the lower one before a death. -/
theorem lowerSaddle_comp_ne_zero (py : IsPlanarWord n m y) (py₁ : IsPlanarWord n m y₁)
    (pz : IsPlanarWord m c z) (w₀ : IsPlainWindow k n c S₀ D H Q) {A A₁ : Diagram n m}
    (sy : HasSmoothing k n y A 0) (sy₁ : HasSmoothing k n y₁ A₁ 0)
    (s₁ : HasSmoothing k n (y ++ z) E 1) (s₂ : HasSmoothing k n (y₁ ++ z) E₁ l) (hl : l ≤ 1)
    (eH : H = hz + h) (eQ : Q + 1 = qz + g) (hg : g₁ - g = -1)
    {α : towerArrow k n ([(h, g, y)] ++ [(hz, qz, z)])
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after) ⟶ towerArrow k n S₀ w₀.after} (hα : α ≠ 0)
    {U : towerArrow k n [(h, g₁, y₁)] py₁.after ⟶ towerArrow k n [(h, g, y)] py.after}
    (hU : U ≠ 0) :
    extendAbove (B := [(h, g₁, y₁)]) (B' := [(h, g, y)]) [(hz, qz, z)] py₁.after py.after pz.after
      (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after) (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after) U ≫ α ≠ 0 := by
  obtain ⟨i⟩ := w₀.exists_iso
  intro H0
  refine whiskerRight_comp_ne_zero (hx := py₁) (hx' := py) pz (hu := w₀.planar) (r := hz) (r' := h)
    (t := qz) (H := H) (Q := Q) sy₁ sy hU (by omega) w₀.smoothing s₂ s₁ eH (by push_cast; omega)
    (by push_cast; omega)
    (α := (joinIso [(h, g, y)] [(hz, qz, z)] py.after pz.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)).inv ≫ α ≫ i.hom)
    (inv_comp_comp_hom_ne_zero _ i hα) ?_
  simp only [extendAbove, Category.assoc, Preadditive.IsIso.comp_left_eq_zero] at H0
  rw [reassoc_of% H0, Limits.zero_comp]

/-- Two stages, a saddle on the upper one before a death. -/
theorem upperSaddle_comp_ne_zero (px : IsPlanarWord n m x) (py : IsPlanarWord m c y)
    (py₁ : IsPlanarWord m c y₁) (w₀ : IsPlainWindow k n c S₀ D H Q) {A A₁ : Diagram m c}
    (sy : HasSmoothing k m y A 0) (sy₁ : HasSmoothing k m y₁ A₁ 0)
    (s₁ : HasSmoothing k n (x ++ y) E 1) (s₂ : HasSmoothing k n (x ++ y₁) E₁ l) (hl : l ≤ 1)
    (eH : H = h + hx) (eQ : Q + 1 = g + qx) (hg : g₁ - g = -1)
    {α : towerArrow k n ([(hx, qx, x)] ++ [(h, g, y)])
      (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after) ⟶ towerArrow k n S₀ w₀.after} (hα : α ≠ 0)
    {U : towerArrow k m [(h, g₁, y₁)] py₁.after ⟶ towerArrow k m [(h, g, y)] py.after}
    (hU : U ≠ 0) :
    extendBelow (B := [(h, g₁, y₁)]) (B' := [(h, g, y)]) [(hx, qx, x)] px.after py₁.after py.after
      (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g₁, y₁)]) py₁.after) (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after) U ≫ α ≠ 0 := by
  obtain ⟨i⟩ := w₀.exists_iso
  intro H0
  refine whiskerLeft_comp_ne_zero (hp := py₁) (hp' := py) px (hu := w₀.planar) (r := h) (r' := hx)
    (q := qx) (H := H) (Q := Q) sy₁ sy hU (by omega) w₀.smoothing s₂ s₁ eH (by push_cast; omega)
    (by push_cast; omega)
    (α := (joinIso [(hx, qx, x)] [(h, g, y)] px.after py.after
      (towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after)).inv ≫ α ≫ i.hom)
    (inv_comp_comp_hom_ne_zero _ i hα) ?_
  simp only [extendBelow, Category.assoc, Preadditive.IsIso.comp_left_eq_zero] at H0
  rw [reassoc_of% H0, Limits.zero_comp]

variable (px : IsPlanarWord n m x) (py : IsPlanarWord m p y) (py₁ : IsPlanarWord m p y₁)
  (pz : IsPlanarWord p c z) (w₀ : IsPlainWindow k n c S₀ D H Q) (hside : x = [] ∨ z = [])
  {A A₁ : Diagram m p} (sy : HasSmoothing k m y A 0) (sy₁ : HasSmoothing k m y₁ A₁ 0)
  (s₁ : HasSmoothing k n (x ++ y ++ z) E 1) (s₂ : HasSmoothing k n (x ++ y₁ ++ z) E₁ l)
  (hl : l ≤ 1) (eH : H = hx + h + hz)

include px py py₁ pz w₀ hside sy sy₁ s₁ s₂ hl eH

/-- **A birth into a window, then a saddle of its middle stage**, is not zero. -/
theorem comp_middleSaddle_ne_zero (eQ : Q = qx + g + qz + 1) (hg : g - g₁ = -1)
    {α : towerArrow k n S₀ w₀.after ⟶ towerArrow k n [(hx, qx, x), (h, g, y), (hz, qz, z)]
      (towerAfter_planarWindow px py pz)} (hα : α ≠ 0)
    {U : towerArrow k m [(h, g, y)] py.after ⟶ towerArrow k m [(h, g₁, y₁)] py₁.after}
    (hU : U ≠ 0) :
    α ≫ extendBelow [(hx, qx, x)] px.after
        (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)
        (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after)
        (towerAfter_planarWindow px py pz) (towerAfter_planarWindow px py₁ pz)
        (extendAbove (B := [(h, g, y)]) (B' := [(h, g₁, y₁)]) [(hz, qz, z)] py.after py₁.after
          pz.after _ _ U) ≠ 0 := by
  rcases hside with rfl | rfl
  · -- the straight stage below splits off
    obtain rfl : n = m := px.after
    obtain ⟨w₁, e₁, ⟨i₀⟩⟩ := w₀.exists_iso_straightBelow hx qx
    obtain ⟨α', hα'⟩ := (extendBelow_straight_bijective (k := k) hx qx px.after w₁.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after) e₁
      (towerAfter_planarWindow px py pz)).2 (i₀.inv ≫ α)
    beta_reduce at hα'
    have hα'0 : α' ≠ 0 := fun e => hα (by
      rw [← cancel_epi i₀.inv, ← hα', e]
      simp [extendBelow])
    intro H0
    refine comp_lowerSaddle_ne_zero py py₁ pz w₁ sy sy₁ (by simpa using s₁) (by simpa using s₂) hl
      (h := h) (g := g) (hz := hz) (qz := qz) (by omega) (by omega) hg hα'0 hU ?_
    refine (extendBelow_straight_bijective (k := k) hx qx px.after w₁.after
      (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after) e₁
      (towerAfter_planarWindow px py₁ pz)).1 ?_
    have H1 := (Category.assoc i₀.inv α _).trans
      ((congrArg (i₀.inv ≫ ·) H0).trans Limits.comp_zero)
    rw [← hα'] at H1
    erw [extendBelow_comp] at H1
    exact H1.trans (by simp [extendBelow])
  · -- the straight stage above splits off
    obtain rfl : p = c := pz.after
    obtain ⟨w₁, e₁, ⟨i₀⟩⟩ := w₀.exists_iso_straightAbove hz qz
    have hxy : towerAfter n ([(hx, qx, x)] ++ [(h, g, y)]) = p :=
      towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after
    have hxy₁ : towerAfter n ([(hx, qx, x)] ++ [(h, g₁, y₁)]) = p :=
      towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g₁, y₁)]) py₁.after
    obtain ⟨α', hα'⟩ := (extendAbove_straight_bijective (k := k) hz qz pz.after w₁.after
      hxy e₁ (towerAfter_planarWindow px py pz)).2 (i₀.inv ≫ α)
    beta_reduce at hα'
    have hα'0 : α' ≠ 0 := fun e => hα (by
      rw [← cancel_epi i₀.inv, ← hα', e]
      simp [extendAbove])
    intro H0
    refine comp_upperSaddle_ne_zero px py py₁ w₁ sy sy₁ (by simpa using s₁) (by simpa using s₂) hl
      (h := h) (g := g) (hx := hx) (qx := qx) (by omega) (by omega) hg hα'0 hU ?_
    refine (extendAbove_straight_bijective (k := k) hz qz pz.after w₁.after hxy₁ e₁
      (towerAfter_planarWindow px py₁ pz)).1 ?_
    have key := extendAbove_extendBelow (k := k) (B := [(h, g, y)]) (B' := [(h, g₁, y₁)])
      [(hx, qx, x)] [(hz, qz, ([] : List PlanarPiece))] px.after py.after py₁.after pz.after U
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at key
    rw [← key] at H0
    have H1 := (Category.assoc i₀.inv α _).trans
      ((congrArg (i₀.inv ≫ ·) H0).trans Limits.comp_zero)
    rw [← hα'] at H1
    erw [extendAbove_comp] at H1
    exact H1.trans (by simp [extendAbove])

/-- **A saddle of the middle stage, then a death of the window**, is not zero. -/
theorem middleSaddle_comp_ne_zero (eQ : Q + 1 = qx + g + qz) (hg : g₁ - g = -1)
    {α : towerArrow k n [(hx, qx, x), (h, g, y), (hz, qz, z)]
      (towerAfter_planarWindow px py pz) ⟶ towerArrow k n S₀ w₀.after} (hα : α ≠ 0)
    {U : towerArrow k m [(h, g₁, y₁)] py₁.after ⟶ towerArrow k m [(h, g, y)] py.after}
    (hU : U ≠ 0) :
    extendBelow [(hx, qx, x)] px.after
        (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after)
        (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after)
        (towerAfter_planarWindow px py₁ pz) (towerAfter_planarWindow px py pz)
        (extendAbove (B := [(h, g₁, y₁)]) (B' := [(h, g, y)]) [(hz, qz, z)] py₁.after py.after
          pz.after _ _ U) ≫ α ≠ 0 := by
  rcases hside with rfl | rfl
  · -- the straight stage below splits off
    obtain rfl : n = m := px.after
    obtain ⟨w₁, e₁, ⟨i₀⟩⟩ := w₀.exists_iso_straightBelow hx qx
    obtain ⟨α', hα'⟩ := (extendBelow_straight_bijective (k := k) hx qx px.after
      (towerAfter_window (B := [(h, g, y)]) py.after (post := [(hz, qz, z)]) pz.after) w₁.after
      (towerAfter_planarWindow px py pz) e₁).2 (α ≫ i₀.hom)
    beta_reduce at hα'
    have hα'0 : α' ≠ 0 := fun e => hα (by
      rw [← cancel_mono i₀.hom, ← hα', e]
      simp [extendBelow])
    intro H0
    refine lowerSaddle_comp_ne_zero py py₁ pz w₁ sy sy₁ (by simpa using s₁) (by simpa using s₂) hl
      (h := h) (g := g) (hz := hz) (qz := qz) (by omega) (by omega) hg hα'0 hU ?_
    refine (extendBelow_straight_bijective (k := k) hx qx px.after
      (towerAfter_window (B := [(h, g₁, y₁)]) py₁.after (post := [(hz, qz, z)]) pz.after) w₁.after
      (towerAfter_planarWindow px py₁ pz) e₁).1 ?_
    have H1 := (Category.assoc _ α i₀.hom).symm.trans
      ((congrArg (· ≫ i₀.hom) H0).trans Limits.zero_comp)
    rw [← hα'] at H1
    erw [extendBelow_comp] at H1
    exact H1.trans (by simp [extendBelow])
  · -- the straight stage above splits off
    obtain rfl : p = c := pz.after
    obtain ⟨w₁, e₁, ⟨i₀⟩⟩ := w₀.exists_iso_straightAbove hz qz
    have hxy : towerAfter n ([(hx, qx, x)] ++ [(h, g, y)]) = p :=
      towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g, y)]) py.after
    have hxy₁ : towerAfter n ([(hx, qx, x)] ++ [(h, g₁, y₁)]) = p :=
      towerAfter_window (B := [(hx, qx, x)]) px.after (post := [(h, g₁, y₁)]) py₁.after
    obtain ⟨α', hα'⟩ := (extendAbove_straight_bijective (k := k) hz qz pz.after hxy w₁.after
      (towerAfter_planarWindow px py pz) e₁).2 (α ≫ i₀.hom)
    beta_reduce at hα'
    have hα'0 : α' ≠ 0 := fun e => hα (by
      rw [← cancel_mono i₀.hom, ← hα', e]
      simp [extendAbove])
    intro H0
    refine upperSaddle_comp_ne_zero px py py₁ w₁ sy sy₁ (by simpa using s₁) (by simpa using s₂) hl
      (h := h) (g := g) (hx := hx) (qx := qx) (by omega) (by omega) hg hα'0 hU ?_
    refine (extendAbove_straight_bijective (k := k) hz qz pz.after hxy₁ w₁.after
      (towerAfter_planarWindow px py₁ pz) e₁).1 ?_
    have key := extendAbove_extendBelow (k := k) (B := [(h, g₁, y₁)]) (B' := [(h, g, y)])
      [(hx, qx, x)] [(hz, qz, ([] : List PlanarPiece))] px.after py₁.after py.after pz.after U
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at key
    rw [← key] at H0
    have H1 := (Category.assoc _ α i₀.hom).symm.trans
      ((congrArg (· ≫ i₀.hom) H0).trans Limits.zero_comp)
    rw [← hα'] at H1
    erw [extendAbove_comp] at H1
    exact H1.trans (by simp [extendAbove])

end Middle

end FoamCat

end
