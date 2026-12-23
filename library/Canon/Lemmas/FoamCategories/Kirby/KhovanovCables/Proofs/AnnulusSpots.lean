/-
An annulus between two parallels can be stretched in such a way that the old parallels are kept.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.BlockSpots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.KeptSteps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OldSpots

/-!
# Annuli that keep the old parallels

The movie of an annulus between two parallels stretches a small circle along a component.  The
homotopy equivalences of its steps can be chosen in such a way that they keep the crossings of the
old parallels, the points at the corners of these crossings and a point of each old parallel at each
level.

## Main results

* `FoamCat.exists_isStretching_isKeptIso`: isotopies that keep the old parallels.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r a : ℕ} {u v : List Bool}

section Marking

variable {T : FramedTangle r u v} (M : TangleMarking T) (m : Fin r → ℕ) (i : Fin r)

/-- Old parallels pass a junction in the movie of an annulus. -/
theorem annulusRow_straight (ha : a ≤ m i) {q j : ℕ} (hq : q ≤ (M.path i).length)
    (hj : j ≤ T.layers.length) :
    (∀ t ∈ annulusRow M m i a q j, t.crossings = 0) ∧
      Fits (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j).sum
        (annulusRow M m i a q j) ∧
      wordAfter (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j).sum
          (annulusRow M m i a q j) =
        (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j).sum ∧
      ∀ {s U : ℕ} {x : TangleStrand r}, (levelWord u T.layers j)[s]? = some x →
        U < cableBase m x.1 → RunsStraight (annulusRow M m i a q j)
          (rowPlace a (cableBase m) (levelWord u T.layers j)
            (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j) s U)
          (rowPlace a (cableBase m) (levelWord u T.layers j)
            (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) j) s
              U) := by
  obtain ⟨B, gB, e⟩ := exists_annulusRow M m i (a := a) hq hj
  have gD := forall₂_below (u := u) (M.isGrown_reached m i q) hj
  have gU := forall₂_above (j := j) T.isPath (M.isGrown_reached m i q)
  have h₁ := isRow_of_isGrown ha gD gB
  have h₂ := isRow_of_isGrown ha gB gU
  obtain ⟨f₁, f₁'⟩ := fits_rowWord h₁
  obtain ⟨f₂, f₂'⟩ := fits_rowWord h₂
  rw [e, fits_append, wordAfter_append, f₁', f₂']
  refine ⟨List.forall_mem_append.2 ⟨isTurnWord_rowWord h₁, isTurnWord_rowWord h₂⟩, ⟨f₁, f₂⟩, rfl,
    fun hx hU => ?_⟩
  have old : ∀ {A : List ℕ}, List.Forall₂ (fun x A => IsGrown (cableBase m) i x.1 A)
      (levelWord u T.layers j) A → List.Forall₂ (fun x A => IsOldCount a (cableBase m x.1) A)
        (levelWord u T.layers j) A := fun h => h.imp fun _ _ => isOldCount_of_isGrown ha
  exact (runsStraight_rowWord (old gD) (old gB) hx hU).append
    (runsStraight_rowWord (old gB) (old gU) hx hU)

variable (k : Type) [CommRing k]

/-- The multiplicities of the other layers stay. -/
theorem TangleMarking.reachedMultiplicity_succ_of_ne {p : ℕ} (hp : p < (M.path i).length) {j : ℕ}
    (hj : j ≠ ((M.path i)[p]).1) (s : ℕ) :
    M.reachedMultiplicity m i (p + 1) (j, s) = M.reachedMultiplicity m i p (j, s) := by
  simp only [TangleMarking.reachedMultiplicity, TangleMarking.mem_take_succ_iff hp (s := (j, s)) hj]

/-- A point of an old parallel below a layer that does not change. -/
theorem OldSpot.place_point {b : Option (Fin r) → ℕ} {μ μ' : ℕ × ℕ → ℕ} {j s : ℕ}
    {x : TangleStrand r} {hx : (levelWord u T.layers j)[s]? = some x} {U : Fin (b x.1)}
    (h : ∀ c t, c + 1 = j → μ (c, t) = μ' (c, t)) :
    (OldSpot.point j s x hx U).place a μ = (OldSpot.point j s x hx U).place a μ' := by
  rw [place, place, belowMultiplicities_congr h]

theorem wordAfter_layerStage {ls : List (TangleLayer r)} {b : Option (Fin r) → ℕ} (μ : ℕ × ℕ → ℕ)
    {l : TangleLayer r} {j : ℕ} (hl : ls[j]? = some l) :
    wordAfter (aboveMultiplicities u ls b μ j).sum (layerStage μ l j).word =
      (belowMultiplicities u ls b μ (j + 1)).sum := by
  have e := wordAfter_cableLayer
    (fun t => ((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (μ (j, t)) σ.strand) l
  rw [map_length_layerParallels (map_bottomSlots _ j),
    map_length_layerParallels (map_topSlots _ j)] at e
  simpa [aboveMultiplicities, belowMultiplicities, hl, layerStage, TowerStage.balanced,
    TowerStage.word] using e

/-- The points of old parallels above a layer, in the movie of an annulus. -/
theorem towerSpot_annulusRow {q j : ℕ} (ha : a ≤ m i) (hq : q ≤ (M.path i).length)
    {l : TangleLayer r} (hl : T.layers[j]? = some l) {n : ℕ} (hn : n = (belowMultiplicities u
      T.layers (cableBase m) (M.reachedMultiplicity m i q) j).sum) {x y z : TowerStage}
    (hx : x.word = annulusRow M m i a q j)
    (hy : y.word = (layerStage (M.reachedMultiplicity m i q) l j).word)
    (hz : z.word = annulusRow M m i a q (j + 1)) {s U : ℕ} {x₁ : TangleStrand r}
    (hs : (levelWord u T.layers (j + 1))[s]? = some x₁) (hU : U < cableBase m x₁.1) :
    towerSpot k n [x, y, z] 2 (.inr (0, rowPlace a (cableBase m) (levelWord u T.layers (j + 1))
      (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) (j + 1)) s U)) =
      .inr (topRimDot _ (rowPlace a (cableBase m) (levelWord u T.layers (j + 1))
        (aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i q) (j + 1)) s
          U)) := by
  have hjl := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨-, -, h₁, -⟩ := annulusRow_straight M m i ha hq hjl.le
  obtain ⟨h₂, h₃, -, h₄⟩ := annulusRow_straight M m i ha hq (Nat.succ_le_of_lt hjl)
  have e : wordAfter (wordAfter n x.word) y.word = (belowMultiplicities u T.layers (cableBase m)
      (M.reachedMultiplicity m i q) (j + 1)).sum := by
    rw [hn, hx, h₁, hy, wordAfter_layerStage _ hl]
  rw [← hz] at h₂ h₃ h₄
  refine towerSpot_last (h₄ hs hU) (e ▸ h₃) h₂ (e ▸ rowPlace_lt ?_ hs hU)
  exact (forall₂_below (u := u) (M.isGrown_reached m i q) (Nat.succ_le_of_lt hjl)).imp fun _ _ =>
    isOldCount_of_isGrown ha

/-- **Each step of the movie keeps the old parallels**, their crossings and their points. -/
theorem exists_annulus_step_keeps (t : Fin r → ℤ) (ha : a ≤ m i) {p : ℕ}
    (hp : p < (M.path i).length) (δ : ℤ) (ν : Option (ℤ → ℤ × ℤ)) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : M.movieTower t m i a δ p ν = pre ++ x :: y :: z :: post)
      (_ : M.movieTower t m i a δ (p + 1) ν = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter u.length pre) [x', y', z'] =
        towerAfter (towerAfter u.length pre) [x, y, z]),
      pre.length = 2 * ((M.path i)[p]).1 ∧
      AreIsotopic (towerAfter u.length pre) [x, y, z] [x', y', z'] ∧
      ∃ Ψ : HomotopyEquiv (towerComplex k (towerAfter u.length pre) [x, y, z]).1
          (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])).1,
        ∀ c : OldSpot T (cableBase m), IsStepSpot pre post Ψ
          (c.place a (M.reachedMultiplicity m i p))
          (c.place a (M.reachedMultiplicity m i (p + 1))) := by
  have hl := List.getElem?_eq_getElem (M.path_layer i hp).1
  obtain ⟨pre, post, x, y, z, x', y', z', hw, hw', hB, ⟨hpre, hpost, hn⟩, hi, hx, hx', hh, hq⟩ :=
    exists_annulus_stages M t m i ha hp δ ν rfl hl
  obtain ⟨Ψ, hΨ⟩ := exists_blockEquiv_keeps (k := k) (x := x) (z := z) (x' := x') (z' := z')
    (n := towerAfter u.length pre)
    ((word_markedLayer (isGrownLayer_reached M m i p hl)).trans hx.2.1.symm)
    ((word_markedLayer (isGrownLayer_reached M m i (p + 1) hl)).trans hx'.2.1.symm) hB (by
      have := exists_spotEquiv_window M m i k ha hp rfl hl hn
      rw [hx.1, hx.2.2, hx'.1, hx'.2.2]
      exact this) hh hq
  refine ⟨pre, post, x, y, z, x', y', z', hw, hw', hB, hpre, hi, Ψ, fun c => ?_⟩
  have hμ := fun {j} h => M.reachedMultiplicity_succ_of_ne m i hp (j := j) h
  cases c with
  | crossing j pw qw x₁ x₂ o hl' U V c =>
    have hjl := (List.getElem?_eq_some_iff.1 hl').1
    have e : j ≠ ((M.path i)[p]).1 → (OldSpot.crossing j pw qw x₁ x₂ o hl' U V c).place a
        (M.reachedMultiplicity m i (p + 1)) = (OldSpot.crossing j pw qw x₁ x₂ o hl' U V c).place a
          (M.reachedMultiplicity m i p) := fun h => by
      simp only [OldSpot.place, oldCrossing, hμ h]
    rcases lt_trichotomy j ((M.path i)[p]).1 with h | rfl | h
    · rw [e h.ne]
      exact .below _ (by omega)
    · obtain ⟨⟨σ, h₁, h₂⟩, τ, h₃, h₄⟩ := segmentAt_cross hl'
      have hA := fun q => isOldCount_of_isGrown ha (M.isGrown_reached m i q _ _ h₁)
      have hB := fun q => isOldCount_of_isGrown ha (M.isGrown_reached m i q _ _ h₃)
      rw [h₂] at hA
      rw [h₄] at hB
      rw [Option.some_injective _ (hl.symm.trans hl')] at hΨ
      obtain ⟨h, h'⟩ := hΨ _ _ (Or.inl ⟨_, c, _, _, marks_markedLayer (hA p) (hB p) U.2 V.2,
        marks_markedLayer (hA (p + 1)) (hB (p + 1)) U.2 V.2, rfl, rfl⟩)
      rw [OldSpot.place, OldSpot.place, ← hpre]
      exact .block one_le_two one_le_two h h'
    · rw [e h.ne']
      exact .above _ (by omega) (by omega)
  | point j s x₁ hs U =>
    have hj := le_length_of_getElem?_levelWord hs
    have e : j ≠ ((M.path i)[p]).1 + 1 → (OldSpot.point j s x₁ hs U).place a
        (M.reachedMultiplicity m i (p + 1)) = (OldSpot.point j s x₁ hs U).place a
          (M.reachedMultiplicity m i p) := fun h =>
      OldSpot.place_point fun c t hc => hμ (by omega) t
    rcases lt_trichotomy j (((M.path i)[p]).1 + 1) with h | rfl | h
    · rw [e h.ne]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact .below _ (by omega)
      · rw [OldSpot.place, ← hpre]
        obtain ⟨h, h'⟩ := hΨ _ _ (Or.inr (.bottom _))
        have e₁ := towerSpot_bottom (k := k) (towerAfter u.length pre) x [y, z]
        have e₂ := towerSpot_bottom (k := k) (towerAfter u.length pre) x' [y', z']
        exact .block (i := 0) (i' := 0) (Nat.zero_le _) (Nat.zero_le _) (by rwa [e₁, e₂])
          (by rwa [e₁, e₂])
    · have hC : aboveMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i (p + 1))
          (((M.path i)[p]).1 + 1) = aboveMultiplicities u T.layers (cableBase m)
            (M.reachedMultiplicity m i p) (((M.path i)[p]).1 + 1) :=
        aboveMultiplicities_congr_level fun t => hμ (by omega) t
      have hD : belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i (p + 1))
          ((M.path i)[p]).1 = belowMultiplicities u T.layers (cableBase m)
            (M.reachedMultiplicity m i p) ((M.path i)[p]).1 :=
        belowMultiplicities_congr fun c t hc => hμ (by omega) t
      rw [OldSpot.place, OldSpot.place, Nat.mul_succ, ← hpre]
      have e₁ := towerSpot_annulusRow M m i k ha hp.le hl hn hx.1 hx.2.1 hx.2.2 hs U.2
      have e₂ := towerSpot_annulusRow M m i k ha hp hl (hD ▸ hn) hx'.1 hx'.2.1 hx'.2.2 hs U.2
      rw [hC] at e₂
      obtain ⟨h, h'⟩ := hΨ _ _ (Or.inr (.top _))
      exact .block (i := 2) (i' := 2) le_rfl le_rfl (e₁ ▸ e₂ ▸ h) (e₁ ▸ e₂ ▸ h')
    · rw [e h.ne']
      exact .above _ (by omega) (by omega)

/-- **A small circle can be stretched along a component so that the old parallels are kept**: the
isotopies from the cable with a small circle to the cable with two parallels more, cut at the marked
point, and their inverse are the classes of chain maps that keep all crossings of old parallels with
their corners, and the old parallels at every level. -/
theorem exists_isStretching_isKeptIso (t : Fin r → ℤ) (ha : a ≤ m i) (δ : ℤ)
    (ν : Option (ℤ → ℤ × ℤ))
    (h : ∀ p, towerAfter u.length (M.movieTower t m i a δ p ν) = v.length) :
    ∃ φ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p),
      IsStretching (M.path i) h φ ∧ IsKeptIso (φ (M.path i).length) fun s s' =>
        ∃ c : OldSpot T (cableBase m), c.place a (segmentBase T.layers m) = s ∧
          c.place a (segmentBase T.layers (addTwo m i)) = s' := by
  have H := exists_isStretching_keeps_of_steps k h (ι := OldSpot T (cableBase m))
    (fun p c => c.place a (M.reachedMultiplicity m i p))
    (fun p hp => exists_annulus_step_keeps M m i k t ha hp δ ν) fun p hp => by
      have e := fun p => (M.isHeadShift_movieTower none ν t (m := m) rfl i a δ p).2
      rw [e, e, movieTower_last M hp, movieTower_last M (hp.trans (Nat.le_succ p))]
  rw [M.reachedMultiplicity_start, M.reachedMultiplicity_end] at H
  exact H

end Marking

end FoamCat

end
