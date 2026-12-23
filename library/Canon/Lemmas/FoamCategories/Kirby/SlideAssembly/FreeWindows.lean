/-
Windows without circles and the free maps on them.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CutMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteAnnuli

/-!
# Free maps of windows without circles

An isomorphism of windows on whose source the maps are free on one is the lift of a free map, and
so are its inverse and the local moves between planar windows that leave no room for a dot.  Around
a layer of a state cut at a level the maps are free on one, if the words through the segments of
the layer are caps followed by cups.

## Main results

* `FoamCat.IsWindowIso.isFreeLift`, `FoamCat.IsFreeLift.comp_iso`: isomorphisms of windows.
* `FoamCat.isFreeLift_planar`: local moves of planar windows.
* `FoamCat.IsCutConfig.hasFreeHom_lower`, `FoamCat.IsCutConfig.hasFreeHom_upper`:
  **windows around a layer of a cut state**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b pos l : ℕ} {S S' R : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {hR : towerAfter n R = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **An isomorphism of windows** with free maps on its source. -/
theorem IsWindowIso.isFreeLift (hf : IsWindowIso pos l l f) {pre B post : List TowerStage}
    {m c : ℕ} (eS : S = pre ++ (B ++ post)) (hl : pre.length = pos) (hlB : B.length = l)
    (hpre : towerAfter n pre = m) (hB : towerAfter m B = c)
    (hfree : HasFreeHom (k := k) (towerArrow k m B hB) (towerArrow k m B hB)) :
    IsFreeLift pos l f := by
  obtain ⟨m₁, c₁, B₁, B', hB₁, hB', G, hlB₁, hlB', hG, hlift⟩ := hf
  obtain ⟨P, Q, hP, -, e, -, hlP, -⟩ := id hlift
  obtain ⟨rfl, e₁⟩ := List.append_inj (e.symm.trans eS) (hlP.trans hl.symm)
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (hlB₁.trans hlB.symm)
  obtain rfl : m₁ = m := hP.symm.trans hpre
  obtain rfl : c₁ = c := hB₁.symm.trans hB
  have hfree' : HasFreeHom (k := k) (towerArrow k m₁ B₁ hB₁) (towerArrow k m₁ B' hB') :=
    hasFreeHom_of_bijective (φ := fun g => g ≫ CategoryTheory.inv G)
      ⟨fun g g' e => by simpa using e, fun g => ⟨g ≫ G, by simp⟩⟩
      (fun s g => Linear.smul_comp _ _ _ s g _) hfree
  exact ⟨_, _, _, B', hB₁, hB', G, hlB₁, hlB', hfree',
    hfree'.ne_zero_of_retraction (IsIso.hom_inv_id G), hlift⟩

/-- The identity of a window. -/
theorem IsWindowIso.refl {pre B post : List TowerStage} {m c : ℕ} (eS : S = pre ++ (B ++ post))
    (hl : pre.length = pos) (hlB : B.length = l) (hpre : towerAfter n pre = m)
    (hB : towerAfter m B = c) : IsWindowIso pos l l (𝟙 (towerArrow k n S hS)) := by
  have hpost : towerAfter c post = b := by
    have := hS
    rwa [eS, towerAfter_append, hpre, towerAfter_append, hB] at this
  exact ⟨m, c, B, B, hB, hB, 𝟙 _, hlB, hlB, inferInstance, hl ▸ IsLift.id_lift eS hpre hpost⟩

/-- **An isomorphism of windows after a free map.** -/
theorem IsFreeLift.comp_iso {g : towerArrow k n S' hS' ⟶ towerArrow k n R hR}
    (hf : IsFreeLift pos l f) (hg : IsWindowIso pos l l g) : IsFreeLift pos l (f ≫ g) := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', hfree, hG, hlift⟩ := id hf
  obtain ⟨pre, post, hpre, -, eS, -, hl, -⟩ := id hlift
  simpa using hf.conj (IsWindowIso.refl eS hl hlB hpre hB) hg

/-- **An isomorphism of windows before a free map.** -/
theorem IsFreeLift.iso_comp {g : towerArrow k n R hR ⟶ towerArrow k n S hS}
    (hf : IsFreeLift pos l f) (hg : IsWindowIso pos l l g) : IsFreeLift pos l (g ≫ f) := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', hfree, hG, hlift⟩ := id hf
  obtain ⟨pre, post, hpre, -, -, eS', hl, -⟩ := id hlift
  have := hg.isIso
  simpa using hf.conj hg.inv (IsWindowIso.refl eS' hl hlB' hpre hB')

/-- **A local move of planar windows** that leave no room for a dot. -/
theorem isFreeLift_planar {pre post B B' : List TowerStage} {m c l l' : ℕ} {δ : ℤ}
    (hl : pre.length = pos) (hlB : B.length = 3) (hlB' : B'.length = 3)
    (hpre : towerAfter n pre = m) (hB : towerAfter m B = c) (hB' : towerAfter m B' = c)
    (eS : S = pre ++ (B ++ post)) (eS' : S' = pre ++ (B' ++ post))
    (hc : wordCrossings (stagesWord B) = 0) (hc' : wordCrossings (stagesWord B') = 0)
    (hL : HasLoops k m (stagesWord B) l) (hL' : HasLoops k m (stagesWord B') l')
    (eh : stagesHShift B = stagesHShift B') (eq : stagesQShift B - stagesQShift B' = δ)
    (hd : (l : ℤ) + l' ≤ δ + 1) (hf : IsStageMove pos S S' hS hS' f) :
    IsFreeLift pos 3 f := by
  obtain ⟨x, y, z, x', y', z', m₁, c₁, hD, hD', G, hG, hGl⟩ := hf.exists_isLift
  obtain ⟨P, Q, hP, -, e, e', hl₁, -⟩ := id hGl
  obtain ⟨rfl, e₂⟩ := List.append_inj (eS.symm.trans e) (hl.trans hl₁.symm)
  obtain ⟨d, -⟩ := List.append_inj e₂ (by simp [hlB])
  obtain ⟨-, e₂'⟩ := List.append_inj (eS'.symm.trans e') rfl
  obtain ⟨d', -⟩ := List.append_inj e₂' (by simp [hlB'])
  obtain ⟨G', hG', hne⟩ := hGl.exists_congr_window (hD := hB) (hD' := hB')
    (hP.symm.trans hpre) (by rw [← hD, ← d, hP.symm.trans hpre, hB]) d.symm d'.symm
  exact ⟨m, c, B, B', hB, hB', G', hlB, hlB', hasFreeHom_of_spanned
    (exists_spanned_planarStages hc hc' hL hL' eh eq hd) (hne hG), hne hG, hG'⟩

/-- The maps of a planar window without circles. -/
theorem hasFreeHom_planarWindow {n c : ℕ} {x y z : TowerStage}
    (hb : towerAfter n [x, y, z] = c)
    (hp : IsPlanarWord n c (x.word ++ y.word ++ z.word)) {E : TemperleyLiebB.Diagram n c}
    (hE : HasSmoothing k n (x.word ++ y.word ++ z.word) E 0) :
    HasFreeHom (k := k) (towerArrow k n [x, y, z] hb) (towerArrow k n [x, y, z] hb) :=
  hasFreeHom_block ⟨c, _, _, [], E, E, 0, 0, isCrossingWord_nil c,
      WordMove.of_eq (List.append_nil _).symm, WordMove.of_eq (List.append_nil _).symm, hE, hE,
      isApart_birth E 0 0⟩
    hb hb hp.after hp.after (by rw [hp.crossings]) (by rw [hp.crossings]; push_cast; omega)

variable {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {ν : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {M M' : List ℕ} {i j : ℕ} {q : ℕ → ℤ}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b)))
  (h : IsCutConfig u ls base ν W W' M M' j)

/-- The words through a layer are caps followed by cups. -/
theorem isCapsCups_through {l : TangleLayer r} {A B : List ℕ} {μ : ℕ → ℕ}
    (hA : IsLevel (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) W i)
    (hC : IsLevel (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B W (i + 1))
    (hword : ∀ σ ∈ layerSegments l i, ∃ x y, W σ.tail ++ W σ.head = x ++ y ∧
      (∀ p ∈ x, ∃ t, p = PlanarPiece.cap t) ∧ ∀ p ∈ y, ∃ t, p = PlanarPiece.cup t) :
    ∀ p ∈ layerThrough l (levelPieces (l.dom TangleStrand.reverse PEmpty.elim) A
        ((bottomSlots l).map μ) W i)
      (levelPieces (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) B W (i + 1)),
      IsCapsCups p.1 p.2 := by
  intro p hp
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hp
  obtain ⟨σ, hσ⟩ : ∃ σ, (layerSegments l i)[t]? = some σ := by
    have h := (List.getElem?_eq_some_iff.1 ht).1
    simp only [layerThrough, List.length_map, List.length_range, segmentCount_eq l i] at h
    exact ⟨_, List.getElem?_eq_getElem h⟩
  obtain ⟨g, f, f', g'⟩ := getElem?_layerThrough hA hC hσ
  obtain rfl := Option.some_injective _ (ht.symm.trans g)
  obtain ⟨x, y, e, hx, hy⟩ := hword σ (List.mem_of_getElem? hσ)
  rw [e]
  exact isCapsCups_orientWord hx hy (e ▸ fits_append.2 ⟨f, by rw [f']; exact g'⟩) _

include hp h

/-- **The window around a layer below the cut.** -/
theorem IsCutConfig.hasFreeHom_lower (hij : i < j) (hil : i < ls.length)
    (hword : ∀ σ ∈ layerSegments ls[i] i, ∃ x y, W σ.tail ++ W σ.head = x ++ y ∧
      (∀ p ∈ x, ∃ t, p = PlanarPiece.cap t) ∧ ∀ p ∈ y, ∃ t, p = PlanarPiece.cup t)
    {m c : ℕ} (hm : (sideBottoms (lowerPieces u ls base ν W M j i)).sum = m)
    (hb : towerAfter m [stateStage ls base (lowerPieces u ls base ν W M j) q i,
      layerStage ν ls[i] i, stateStage ls base (lowerPieces u ls base ν W M j) q (i + 1)] = c) :
    HasFreeHom (k := k) (towerArrow k m _ hb) (towerArrow k m _ hb) := by
  have hl := List.getElem?_eq_getElem hil
  have s := h.lowerSides hij hil
  refine (hasFreeHom_stateBlock (k := k) (ls := ls) (base := base) (q := q) (q' := q) s s hm hm
    hb hb (List.forall₂_same.2 fun _ _ => ⟨rfl, WordMove.refl _ _⟩) ?_ rfl).1
  have l₁ := h.lower i hij.le
  have l₂ := h.lower (i + 1) hij
  have d := (levelWord_eq hp).1 i _ hl
  have d' : levelWord u ls (i + 1) = ls[i].cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  have a₀ : aboveMultiplicities u ls base ν i = (bottomSlots ls[i]).map fun t => ν (i, t) := by
    simp [aboveMultiplicities, hl]
  have b₀ : belowMultiplicities u ls base ν (i + 1) =
      (topSlots ls[i]).map fun t => ν (i, t) := by
    simp [belowMultiplicities, hl]
  rw [if_neg (show ¬ i = j by omega), d, a₀] at l₁
  rw [d', b₀] at l₂
  simp only [lowerPieces, if_neg (show ¬ i = j by omega), d, d', a₀, b₀]
  exact isCapsCups_through l₁ l₂ hword

/-- **The window around a layer above the cut.** -/
theorem IsCutConfig.hasFreeHom_upper (hij : j ≤ i) (hil : i < ls.length)
    (hword : ∀ σ ∈ layerSegments ls[i] i, ∃ x y, W' σ.tail ++ W' σ.head = x ++ y ∧
      (∀ p ∈ x, ∃ t, p = PlanarPiece.cap t) ∧ ∀ p ∈ y, ∃ t, p = PlanarPiece.cup t)
    {m c : ℕ} (hm : (sideBottoms (upperPieces u ls base ν W' M' j i)).sum = m)
    (hb : towerAfter m [stateStage ls base (upperPieces u ls base ν W' M' j) q i,
      layerStage ν ls[i] i, stateStage ls base (upperPieces u ls base ν W' M' j) q (i + 1)] = c) :
    HasFreeHom (k := k) (towerArrow k m _ hb) (towerArrow k m _ hb) := by
  have hl := List.getElem?_eq_getElem hil
  have s := h.upperSides hij hil
  refine (hasFreeHom_stateBlock (k := k) (ls := ls) (base := base) (q := q) (q' := q) s s hm hm
    hb hb (List.forall₂_same.2 fun _ _ => ⟨rfl, WordMove.refl _ _⟩) ?_ rfl).1
  have l₁ := h.upper i hij hil.le
  have l₂ := h.upper (i + 1) (by omega) hil
  have d := (levelWord_eq hp).1 i _ hl
  have d' : levelWord u ls (i + 1) = ls[i].cod TangleStrand.reverse PEmpty.elim := by
    simp [levelWord, hl]
  have a₀ : aboveMultiplicities u ls base ν i = (bottomSlots ls[i]).map fun t => ν (i, t) := by
    simp [aboveMultiplicities, hl]
  have b₀ : belowMultiplicities u ls base ν (i + 1) =
      (topSlots ls[i]).map fun t => ν (i, t) := by
    simp [belowMultiplicities, hl]
  rw [d, a₀] at l₁
  rw [if_neg (show ¬ i + 1 = j by omega), d', b₀] at l₂
  simp only [upperPieces, if_neg (show ¬ i + 1 = j by omega), d, d', a₀, b₀]
  exact isCapsCups_through l₁ l₂ hword

end FoamCat

end
