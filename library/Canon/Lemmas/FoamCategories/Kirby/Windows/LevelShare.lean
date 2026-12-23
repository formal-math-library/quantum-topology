/-
Quantum degrees shared between two levels of a state, exactly commuting with dots.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.StaticDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftShare

/-!
# Shifts shared between two levels

States with the same words whose shifts differ only at the two levels of a layer, with one sum,
are isomorphic in the window of the layer by sharing the degrees.  This passes the dots at other
levels, below the lower junction and above the upper one, and takes a dot on top of the lower
junction along its strand to the upper one, all exactly.

## Main definitions

* `FoamCat.IsLevelShare`: the sharing.

## Main results

* `FoamCat.IsPointDot.isLevelDot`: dots of points at junctions are dots of levels.
* `FoamCat.exists_isLevelShare`: it exists and is an isomorphism.
* `FoamCat.IsLevelShare.dot_comm`, `FoamCat.IsLevelShare.dot_pass`: it passes dots.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {P : ℕ → List (ℕ × List PlanarPiece)}
  {q q' : ℕ → ℤ} {b j : ℕ} {l : TangleLayer r}

/-- **Dots of points at a junction are dots of its level.** -/
theorem IsPointDot.isLevelDot (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hj : j ≤ ls.length) {hS : towerAfter u.length (stateTower ls base μ P q) = b}
    {hS' : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b} {x : ℕ ⊕ ℕ}
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) hS'}
    (hf : IsPointDot (2 * j) x f) : IsLevelDot j x f := by
  obtain ⟨m, c, h, s, w, hw, y, hy, l⟩ := id hf
  obtain ⟨pre, post, hpre, -, eS, -, hl, -⟩ := l
  obtain ⟨pre', post', hlen, hpre', e', -⟩ := stateTower_surgery_junction (μ := μ) (P := P)
    (P' := P) (q := q) (q' := q) (base := base) hj (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨rfl, est, -⟩ := cut_stage (eS.symm.trans e') (hl.trans hlen.symm)
  simp only [stateStage, Prod.mk.injEq] at est
  obtain ⟨rfl, rfl, rfl⟩ := est
  obtain rfl : m = (sideBottoms (P j)).sum := by
    rw [← hpre, hpre', towerAfter_stateLevels hst hbase hj]
  obtain rfl : c = (sideTops (P j)).sum := hw.symm.trans (fits_sideWord (hst.fits j hj)).2
  obtain ⟨g, hg⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hst hbase hj
    ((boundaryEquiv _ _).symm y)
  rw [show Sum.map Fin.val Fin.val ((boundaryEquiv _ _).symm y) = x from hy] at hg
  rwa [hf.eq hg.isPointDot]

/-- **A strand that turns back in the layer above**: one dot up to sign, from its places. -/
theorem IsPointDot.exists_turn_below (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hl : ls[j]? = some l) {hS : towerAfter u.length (stateTower ls base μ P q) = b}
    {q₁ : ℕ → ℤ} (eq₁ : q₁ = bumpShift q j)
    {hS' : towerAfter u.length (stateTower ls base μ P q₁) = b} {i i' x : ℕ}
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
      (.inl i) (.inl i') x)
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P q₁) hS'}
    (hf : IsPointDot (2 * j) (.inr i) f) :
    ∃ g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
        towerArrow k u.length (stateTower ls base μ P q₁) hS',
      IsPointDot (2 * j) (.inr i') g ∧ f = (-1 : k) ^ x • g := by
  subst eq₁
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  obtain ⟨z, z', hz, hz', -⟩ := W.exists_middleDot hd
  rcases z' with i₁ | i₁
  swap
  · simp at hz'
  obtain ⟨g, hg⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hst hbase
    (List.getElem?_eq_some_iff.1 hl).1.le (Sum.inr i₁)
  simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq] at hg hz'
  rw [hz'] at hg
  exact ⟨g, hg.isPointDot, IsLevelDot.eq_smul_turn_below hS hst hbase hl hd
    (hf.isLevelDot hst hbase (List.getElem?_eq_some_iff.1 hl).1.le) hg⟩

/-- **A strand that turns back in the layer below**: one dot up to sign, from its places. -/
theorem IsPointDot.exists_turn_above (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hl : ls[j]? = some l) {hS : towerAfter u.length (stateTower ls base μ P q) = b}
    {q₁ : ℕ → ℤ} (eq₁ : q₁ = bumpShift q (j + 1))
    {hS' : towerAfter u.length (stateTower ls base μ P q₁) = b} {i i' x : ℕ}
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
      (.inr i) (.inr i') x)
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P q₁) hS'}
    (hf : IsPointDot (2 * (j + 1)) (.inl i) f) :
    ∃ g : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
        towerArrow k u.length (stateTower ls base μ P q₁) hS',
      IsPointDot (2 * (j + 1)) (.inl i') g ∧ f = (-1 : k) ^ x • g := by
  subst eq₁
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  obtain ⟨z, z', hz, hz', -⟩ := W.exists_middleDot hd
  rcases z' with i₁ | i₁
  · simp at hz'
  obtain ⟨g, hg⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hst hbase
    (j := j + 1) (List.getElem?_eq_some_iff.1 hl).1 (Sum.inl i₁)
  simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq] at hg hz'
  rw [hz'] at hg
  exact ⟨g, hg.isPointDot, IsLevelDot.eq_smul_turn_above hS hst hbase hl hd
    (hf.isLevelDot hst hbase (List.getElem?_eq_some_iff.1 hl).1) hg⟩

/-- The map shares the shifts of the levels `j` and `j + 1` anew through the layer between. -/
def IsLevelShare (j : ℕ) (l : TangleLayer r)
    {hS : towerAfter u.length (stateTower ls base μ P q) = b}
    {hS' : towerAfter u.length (stateTower ls base μ P q') = b}
    (e : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P q') hS') : Prop :=
  ∀ pre post : List TowerStage, IsLayerWindow q j l u ls base μ P b pre post →
    ∀ (qx qz rx rz p : ℤ) (hu : wordAfter (sideBottoms (P j)).sum (sideWord (P j)) =
        (sideTops (P j)).sum)
      (hw : wordAfter (sideTops (P j)).sum (layerWord μ l j) = (sideBottoms (P (j + 1))).sum)
      (hv : wordAfter (sideBottoms (P (j + 1))).sum (sideWord (P (j + 1))) =
        (sideTops (P (j + 1))).sum)
      (hyz : ∀ z, towerAfter (sideTops (P j)).sum (upperStages z ls base μ P j l) =
        (sideTops (P (j + 1))).sum)
      (hB : ∀ s t, towerAfter (sideBottoms (P j)).sum (windowStages s t ls base μ P j l) =
        (sideTops (P (j + 1))).sum)
      (e₁ : p + rx = (layerStage μ l j).qShift + qx)
      (e₂ : rz + (layerStage μ l j).qShift = qz + p),
      qx = junctionBalance ls base j + q j → qz = junctionBalance ls base (j + 1) + q (j + 1) →
      rx = junctionBalance ls base j + q' j → rz = junctionBalance ls base (j + 1) + q' (j + 1) →
      IsLift (2 * j) (blockShareIso (k := k) (hₓ := junctionBalance ls base j)
        (hy := (layerStage μ l j).hShift) (hz := junctionBalance ls base (j + 1)) hu hw hv hyz hB
        e₁ e₂).hom e

variable {hS : towerAfter u.length (stateTower ls base μ P q) = b}
  {hS' : towerAfter u.length (stateTower ls base μ P q') = b}

/-- **Shifts can be shared anew**, isomorphically in the window of the layer. -/
theorem exists_isLevelShare (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hl : ls[j]? = some l) (hout : ∀ i, i ≠ j → i ≠ j + 1 → q i = q' i)
    (hsum : q j + q (j + 1) = q' j + q' (j + 1)) :
    ∃ e : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
        towerArrow k u.length (stateTower ls base μ P q') hS',
      IsIso e ∧ IsLevelShare j l e ∧ ∀ {m c : ℕ}
        (hB : towerAfter m [stateStage ls base P q j, layerStage μ l j,
          stateStage ls base P q (j + 1)] = c)
        (hB' : towerAfter m [stateStage ls base P q' j, layerStage μ l j,
          stateStage ls base P q' (j + 1)] = c),
        (sideBottoms (P j)).sum = m → ∃ G : towerArrow k m _ hB ⟶ towerArrow k m _ hB',
          IsIso G ∧ IsLift (2 * j) G e := by
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  set Θ := blockShareIso (k := k) (hₓ := junctionBalance ls base j)
    (qx := junctionBalance ls base j + q j) (rx := junctionBalance ls base j + q' j)
    (hy := (layerStage μ l j).hShift) (qy := (layerStage μ l j).qShift)
    (hz := junctionBalance ls base (j + 1)) (qz := junctionBalance ls base (j + 1) + q (j + 1))
    (rz := junctionBalance ls base (j + 1) + q' (j + 1))
    (p := (layerStage μ l j).qShift + (q j - q' j))
    W.below W.middle W.above W.towerAfter_upper W.towerAfter_window (by ring)
    (by linarith)
  obtain ⟨e, he⟩ := exists_isLift (k := k) Θ.hom (hS := hS) (hS' := hS')
    (W.tower_eq q fun _ _ _ => rfl) (W.tower_eq q' hout) W.pre_eq W.post_eq
  rw [W.length_pre] at he
  have := Iso.isIso_hom Θ
  refine ⟨e, he.isIso, fun pre' post' W' qx qz rx rz p hu hw hv hyz hB e₁ e₂ hqx hqz hrx hrz => ?_,
    fun {m c} hB hB' hm => exists_iso_lift_congr hm rfl rfl (Iso.isIso_hom Θ) he⟩
  subst hqx hqz hrx hrz
  obtain rfl : p = (layerStage μ l j).qShift + (q j - q' j) := by linarith
  exact he

variable {e : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
    towerArrow k u.length (stateTower ls base μ P q') hS'}

/-- **A dot on top of the lower junction** goes along its strand to the upper one. -/
theorem IsLevelShare.dot_pass (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hl : ls[j]? = some l) (hsum : q j + q (j + 1) = q' j + q' (j + 1))
    {h₁ : towerAfter u.length (stateTower ls base μ P (bumpShift q j)) = b}
    {h₂ : towerAfter u.length (stateTower ls base μ P (bumpShift q' (j + 1))) = b}
    {e' : towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁ ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q' (j + 1))) h₂}
    (he : IsLevelShare j l e) (he' : IsLevelShare j l e') {i i' x : ℕ}
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
      (.inl i) (.inr i') x)
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q j)) h₁}
    {g : towerArrow k u.length (stateTower ls base μ P q') hS' ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q' (j + 1))) h₂}
    (hf : IsLevelDot j (.inr i) f) (hg : IsLevelDot (j + 1) (.inl i') g) :
    f ≫ e' = (-1 : k) ^ x • (e ≫ g) := by
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  obtain ⟨pre₁, post₁, W₁⟩ := exists_isLayerWindow h₁ hst hbase hl
  obtain ⟨pre₂, post₂, W₂⟩ := exists_isLayerWindow hS' hst hbase hl
  rw [W.width] at hd
  obtain ⟨z, z', hz, hz', hdot⟩ := hd.exists_stageDot (h := (layerStage μ l j).hShift)
    (q := (layerStage μ l j).qShift + (q j - q' j)) (hw := W.middle)
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one] at hdot
  rcases z with i₀ | i₀
  swap
  · simp at hz
  rcases z' with i₁ | i₁
  · simp at hz'
  obtain ⟨y₁, hy₁, hf⟩ := W.lift_below hf
  obtain ⟨y₂, hy₂, hg⟩ := W₂.lift_above hg
  obtain rfl : y₁ = Sum.inr i₀ := place_injective (hy₁.trans (congrArg Sum.inr
    (Sum.inl_injective hz).symm))
  obtain rfl : y₂ = Sum.inl i₁ := place_injective (hy₂.trans (congrArg Sum.inl
    (Sum.inr_injective hz').symm))
  have l₀ := he pre post W (junctionBalance ls base j + q j)
    (junctionBalance ls base (j + 1) + q (j + 1)) (junctionBalance ls base j + q' j)
    (junctionBalance ls base (j + 1) + q' (j + 1)) W.below W.middle W.above W.towerAfter_upper
    W.towerAfter_window (p := (layerStage μ l j).qShift + (q j - q' j)) (by ring)
    (by linarith) rfl rfl rfl rfl
  have l₁ := he' pre₁ post₁ W₁ (junctionBalance ls base j + q j + 2)
    (junctionBalance ls base (j + 1) + q (j + 1)) (junctionBalance ls base j + q' j)
    (junctionBalance ls base (j + 1) + q' (j + 1) + 2) W.below W.middle W.above W.towerAfter_upper
    W.towerAfter_window (p := (layerStage μ l j).qShift + (q j - q' j) + 2) (by ring)
    (by linarith) (by simp [bumpShift, add_assoc]) (by simp [bumpShift])
    (by simp [bumpShift]) (by simp [bumpShift, add_assoc])
  exact (blockShare_dot_pass W.below W.middle W.above W.towerAfter_upper W.towerAfter_lower
    W.towerAfter_window _ _ _ _ hdot ▸ hf.comp l₁).eq ((l₀.comp hg).smul _)

/-- **A dot outside passes**: below the lower junction, above the upper one, at other levels. -/
theorem IsLevelShare.dot_comm (hst : IsState u ls base μ P) (hbase : base none = 1)
    (hl : ls[j]? = some l) (hout : ∀ i, i ≠ j → i ≠ j + 1 → q i = q' i)
    (hsum : q j + q (j + 1) = q' j + q' (j + 1)) {J : ℕ}
    {h₁ : towerAfter u.length (stateTower ls base μ P (bumpShift q J)) = b}
    {h₂ : towerAfter u.length (stateTower ls base μ P (bumpShift q' J)) = b}
    {e' : towerArrow k u.length (stateTower ls base μ P (bumpShift q J)) h₁ ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q' J)) h₂}
    (he : IsLevelShare j l e) (he' : IsLevelShare j l e') {x : ℕ ⊕ ℕ}
    (hxL : J = j → x.isLeft) (hxR : J = j + 1 → x.isRight)
    {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q J)) h₁}
    {g : towerArrow k u.length (stateTower ls base μ P q') hS' ⟶
      towerArrow k u.length (stateTower ls base μ P (bumpShift q' J)) h₂}
    (hf : IsLevelDot J x f) (hg : IsLevelDot J x g) :
    f ≫ e' = e ≫ g := by
  obtain ⟨pre, post, W⟩ := exists_isLayerWindow hS hst hbase hl
  obtain ⟨pre₁, post₁, W₁⟩ := exists_isLayerWindow h₁ hst hbase hl
  obtain ⟨pre₂, post₂, W₂⟩ := exists_isLayerWindow hS' hst hbase hl
  have l₀ := he pre post W (junctionBalance ls base j + q j)
    (junctionBalance ls base (j + 1) + q (j + 1)) (junctionBalance ls base j + q' j)
    (junctionBalance ls base (j + 1) + q' (j + 1)) W.below W.middle W.above W.towerAfter_upper
    W.towerAfter_window (p := (layerStage μ l j).qShift + (q j - q' j)) (by ring)
    (by linarith) rfl rfl rfl rfl
  by_cases hJ : J = j
  · subst hJ
    obtain ⟨x, rfl⟩ := Sum.isLeft_iff.1 (hxL rfl)
    obtain ⟨y₁, hy₁, hf⟩ := W.lift_below hf
    obtain ⟨y₂, hy₂, hg⟩ := W₂.lift_below hg
    obtain rfl := place_injective (hy₁.trans hy₂.symm)
    rcases y₁ with i | i
    swap
    · simp at hy₁
    have l₁ := he' pre₁ post₁ W₁ (junctionBalance ls base J + q J + 2)
      (junctionBalance ls base (J + 1) + q (J + 1)) (junctionBalance ls base J + q' J + 2)
      (junctionBalance ls base (J + 1) + q' (J + 1)) W.below W.middle W.above W.towerAfter_upper
      W.towerAfter_window (p := (layerStage μ l J).qShift + (q J - q' J)) (by ring)
      (by linarith) (by simp [bumpShift, add_assoc]) (by simp [bumpShift])
      (by simp [bumpShift, add_assoc]) (by simp [bumpShift])
    exact (blockShare_dot_below (k := k) W.below W.middle W.above W.towerAfter_upper
      W.towerAfter_window _ _ _ i ▸ hf.comp l₁).eq (l₀.comp hg)
  by_cases hJ' : J = j + 1
  · subst hJ'
    obtain ⟨x, rfl⟩ := Sum.isRight_iff.1 (hxR rfl)
    obtain ⟨y₁, hy₁, hf⟩ := W.lift_above hf
    obtain ⟨y₂, hy₂, hg⟩ := W₂.lift_above hg
    obtain rfl := place_injective (hy₁.trans hy₂.symm)
    rcases y₁ with i | i
    · simp at hy₁
    have l₁ := he' pre₁ post₁ W₁ (junctionBalance ls base j + q j)
      (junctionBalance ls base (j + 1) + q (j + 1) + 2) (junctionBalance ls base j + q' j)
      (junctionBalance ls base (j + 1) + q' (j + 1) + 2) W.below W.middle W.above
      W.towerAfter_upper W.towerAfter_window
      (p := (layerStage μ l j).qShift + (q j - q' j)) (by ring)
      (by linarith) (by simp [bumpShift]) (by simp [bumpShift, add_assoc])
      (by simp [bumpShift]) (by simp [bumpShift, add_assoc])
    exact (blockShare_dot_above (k := k) W.below W.middle W.above W.towerAfter_upper
      W.towerAfter_lower W.towerAfter_window _ _ _ i ▸ hf.comp l₁).eq (l₀.comp hg)
  -- at another level the windows are apart
  have l₁ := he' pre₁ post₁ W₁ (junctionBalance ls base j + q j)
    (junctionBalance ls base (j + 1) + q (j + 1)) (junctionBalance ls base j + q' j)
    (junctionBalance ls base (j + 1) + q' (j + 1)) W.below W.middle W.above W.towerAfter_upper
    W.towerAfter_window (p := (layerStage μ l j).qShift + (q j - q' j)) (by ring)
    (by linarith) (by simp [bumpShift, Ne.symm hJ])
    (by simp [bumpShift, Ne.symm hJ']) (by simp [bumpShift, Ne.symm hJ])
    (by simp [bumpShift, Ne.symm hJ'])
  obtain ⟨hw, y, hy, hf⟩ := hf
  obtain ⟨_, y', hy', hg⟩ := hg
  obtain rfl := place_injective (hy.trans hy'.symm)
  have hq : q J = q' J := hout J hJ hJ'
  rw [← hq] at hg
  rcases Nat.lt_or_gt_of_ne hJ with h | h
  · exact IsLift.comm hf l₁ l₀ hg rfl (by simp; omega)
  · exact (IsLift.comm l₀ hg hf l₁ rfl (by simp; omega)).symm

variable (hst : IsState u ls base μ P) (hbase : base none = 1) (hl : ls[j]? = some l)
  (hout : ∀ i, i ≠ j → i ≠ j + 1 → q i = q' i) (hsum : q j + q (j + 1) = q' j + q' (j + 1))
  {q₁ q₁' : ℕ → ℤ} {h₁ : towerAfter u.length (stateTower ls base μ P q₁) = b}
  {h₂ : towerAfter u.length (stateTower ls base μ P q₁') = b}
  {e' : towerArrow k u.length (stateTower ls base μ P q₁) h₁ ⟶
    towerArrow k u.length (stateTower ls base μ P q₁') h₂}
  {f : towerArrow k u.length (stateTower ls base μ P q) hS ⟶
    towerArrow k u.length (stateTower ls base μ P q₁) h₁}
  {g : towerArrow k u.length (stateTower ls base μ P q') hS' ⟶
    towerArrow k u.length (stateTower ls base μ P q₁') h₂}

include hst hbase hl hout hsum

omit hout in
/-- **A dot on top of the lower junction** goes along its strand, from its place. -/
theorem IsLevelShare.pointDot_pass (eq₁ : q₁ = bumpShift q j) (eq₁' : q₁' = bumpShift q' (j + 1))
    (he : IsLevelShare j l e) (he' : IsLevelShare j l e') {i i' x : ℕ}
    (hd : SlidesPlaces (wordComplex k ((bottomSlots l).map fun s => μ (j, s)).sum (layerWord μ l j))
      (.inl i) (.inr i') x)
    (hf : IsPointDot (2 * j) (.inr i) f) (hg : IsPointDot (2 * (j + 1)) (.inl i') g) :
    f ≫ e' = (-1 : k) ^ x • (e ≫ g) := by
  subst eq₁ eq₁'
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
  exact he.dot_pass hst hbase hl hsum he' hd (hf.isLevelDot hst hbase hj.le)
    (hg.isLevelDot hst hbase hj)

/-- **A dot outside passes**, from its place. -/
theorem IsLevelShare.pointDot_comm {J : ℕ} (hJ : J ≤ ls.length) (eq₁ : q₁ = bumpShift q J)
    (eq₁' : q₁' = bumpShift q' J) (he : IsLevelShare j l e) (he' : IsLevelShare j l e')
    {x : ℕ ⊕ ℕ} (hxL : J = j → x.isLeft) (hxR : J = j + 1 → x.isRight)
    (hf : IsPointDot (2 * J) x f) (hg : IsPointDot (2 * J) x g) : f ≫ e' = e ≫ g := by
  subst eq₁ eq₁'
  exact he.dot_comm hst hbase hl hout hsum he' hxL hxR (hf.isLevelDot hst hbase hJ)
    (hg.isLevelDot hst hbase hJ)

end FoamCat

end
