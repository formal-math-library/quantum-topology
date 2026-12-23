/-
Values of glued surfaces.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.GluedBlock
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.BlockBase

/-!
# Values of glued surfaces

The value of a glued surface at classes of its cone points is the value of the outer surface with
the value of the inner one, put in place, as the class at the cone point of the block.  This holds
at heights that are good for the three systems, and such heights exist.

## Main definitions and results

* `IsGlued.GoodHeights`: the heights at which classes are given.
* `IsGlued.exists_goodHeights`: they exist.
* `IsGlued.value_eq_outer`: the value.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.IsGlued

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {X : ConedSurface P (ι₁ ⊕ ι₂)}
  {Y : ConedSurface P (Option ι₂)} {Z : ConedSurface P ι₁} {b δ : P → ℝ} (h : IsGlued X Y Z b δ)

/-- Heights for the classes of the cone points and of the cone point of the block, good for the
three systems. -/
structure GoodHeights (p : P) (τ : ℝ) (aZ : ι₁ → ℝ) (aY : Option ι₂ → ℝ) : Prop where
  /-- They are in the caps of the whole. -/
  mem_whole : ∀ q, (p, Sum.elim aZ (fun i => aY (some i)) q) ∈ (X.toCapped.sect q).dom
  /-- They are in those of the outer system. -/
  mem_outer : ∀ q, (p, aY q) ∈ (Y.toCapped.sect q).dom
  /-- They are in those of the inner one. -/
  mem_inner : ∀ j, (p, aZ j) ∈ (h.innerSystem.sect j).dom
  /-- They are good. -/
  good : ∀ a ∈ range aZ ∪ range aY,
    X.toCapped.IsGood (p, a) ∧ Y.toCapped.IsGood (p, a) ∧ h.innerSystem.IsGood (p, a)
  /-- The class at the cone point of the block is given where both regions meet. -/
  top : aY none ∈ Ioo ((Y.centre none p).2 + b p * (1 + δ p * (3 / 4)))
    ((Y.centre none p).2 + b p * (1 + δ p))
  /-- Some good height is below the inner ones and just below that cone point. -/
  bottom : ∃ b₀ ∈ Ioo ((Y.centre none p).2 - Y.eta p / 2) (Y.centre none p).2,
    (X.toCapped.IsGood (p, b₀) ∧ Y.toCapped.IsGood (p, b₀) ∧ h.innerSystem.IsGood (p, b₀)) ∧
      ∀ j, b₀ ≤ aZ j
  /-- The inner heights are below the top. -/
  le_top : ∀ j, aZ j ≤ aY none
  /-- Their balls are in that of the block. -/
  ball_subset : ∀ j, closedBall (h.innerSystem.centre j p) (h.innerSystem.radius j (p, aZ j)) ⊆
    ball (Y.centre none p).1 (Y.eta p / 2)
  /-- The outer ones are below the last height. -/
  le_finish : ∀ i, aY (some i) ≤ τ

include h

/-- Every interval has a height good for the three systems. -/
theorem exists_good (p : P) {u v : ℝ} (huv : u < v) :
    ∃ t ∈ Ioo u v,
      X.toCapped.IsGood (p, t) ∧ Y.toCapped.IsGood (p, t) ∧ h.innerSystem.IsGood (p, t) := by
  by_contra! hne
  have h0 : volume (Ioo u v) = 0 := measure_mono_null (fun t ht => ?_)
    (measure_union_null (measure_union_null (X.toCapped.volume_not_isGood_eq_zero p)
      (Y.toCapped.volume_not_isGood_eq_zero p)) (h.innerSystem.volume_not_isGood_eq_zero p))
  · simp [Real.volume_Ioo] at h0
    exact absurd h0 (not_le.2 huv)
  · simp only [mem_union, mem_ofPred_eq]
    by_cases hX : X.toCapped.IsGood (p, t)
    · by_cases hY : Y.toCapped.IsGood (p, t)
      · exact Or.inr (hne t ht hX hY)
      · exact Or.inl (Or.inr hY)
    · exact Or.inl (Or.inl hX)

/-- **Good heights exist.** -/
theorem exists_goodHeights {p : P} {τ : ℝ} (hτ : X.toCapped.IsLevel ∅ (p, τ)) :
    ∃ aZ aY, h.GoodHeights p τ aZ aY := by
  classical
  set c := Y.centre none p
  have hb := h.size_pos p
  have hδ := (h.ratio_pos p).1
  have hη := Y.eta_pos' p
  have hcap := Y.capOf_pos p
  obtain ⟨s, hs, hgs⟩ := h.exists_good p
    (show c.2 + b p * (1 + δ p * (3 / 4)) < c.2 + b p * (1 + δ p) by nlinarith [mul_pos hb hδ])
  have hcs : c.2 < s := by nlinarith [hs.1, mul_pos hb hδ]
  -- the inner points
  have hj : ∀ j, (c.2 - Y.eta p / 2 < h.innerSystem.height j p) ∧ h.innerSystem.height j p < s ∧
      dist (h.innerSystem.centre j p) c.1 < Y.eta p / 2 := fun j => by
    have hn := h.centre_near p j
    rw [← h.centre_inl, Prod.dist_eq] at hn
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hn
    rw [Real.dist_eq, abs_lt] at h₂
    refine ⟨by rw [h.innerSystem_height]; linarith, ?_, by rwa [h.innerSystem_centre]⟩
    rw [h.innerSystem_height, h.centre_inl]
    have : (Z.centre j p).2 < 0 := by linarith [h.centre_neg p j, Z.eta_pos' p]
    show c.2 + b p * (1 + δ p * (Z.centre j p).2) < s
    nlinarith [hs.1, mul_pos hb hδ, mul_neg_of_pos_of_neg (mul_pos hb hδ) this]
  obtain ⟨m, hm, hmc, hmj⟩ : ∃ m, c.2 - Y.eta p / 2 < m ∧ m ≤ c.2 ∧
      ∀ j, m ≤ h.innerSystem.height j p := by
    rcases isEmpty_or_nonempty ι₁ with he | hne
    · exact ⟨c.2, by linarith, le_rfl, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => h.innerSystem.height j p
      exact ⟨min c.2 (h.innerSystem.height j₀ p), lt_min (by linarith) (hj j₀).1, min_le_left _ _,
        fun j => (min_le_right _ _).trans (hj₀ j)⟩
  obtain ⟨b₀, hb₀, hgb⟩ := h.exists_good p hm
  have hcapZ : ∀ j, 0 < h.innerSystem.cap j p := fun j => h.innerSystem.cap_pos' j p
  choose aZ haZ hgZ using fun j => h.exists_good p
    (show h.innerSystem.height j p < min (min (h.innerSystem.height j p + h.innerSystem.cap j p)
        (h.innerSystem.height j p + X.capOf p))
        (min s (h.innerSystem.height j p +
          (Y.eta p / 2 - dist (h.innerSystem.centre j p) c.1) * Z.tilt p / 2)) from
      lt_min (lt_min (lt_add_of_pos_right _ (hcapZ j)) (lt_add_of_pos_right _ (X.capOf_pos p)))
        (lt_min (hj j).2.1 (lt_add_of_pos_right _
          (div_pos (mul_pos (sub_pos.2 (hj j).2.2) (Z.tilt_pos' p)) two_pos))))
  have htop := ((X.toCapped.dom_family' ∅ _).1 hτ.mem).2
  choose aI haI hgI using fun i : ι₂ => h.exists_good p
    (show (Y.centre (some i) p).2 < min (min ((Y.centre (some i) p).2 + Y.capOf p)
        ((Y.centre (some i) p).2 + X.capOf p)) τ from
      lt_min (lt_min (lt_add_of_pos_right _ hcap) (lt_add_of_pos_right _ (X.capOf_pos p)))
        (by
          have := htop (.inr i) (by simp)
          change (X.centre (.inr i) p).2 < τ at this
          rwa [h.centre_inr] at this))
  refine ⟨aZ, fun q => q.elim s aI, ⟨fun q => ?_, fun q => ?_, fun j => ?_, ?_, hs,
    ⟨b₀, ⟨hb₀.1, hb₀.2.trans_le hmc⟩, hgb, fun j => ?_⟩, fun j => ?_, fun j => ?_, fun i => ?_⟩⟩
  · rcases q with j | i
    · refine ⟨?_, ?_⟩
      · show (X.centre (.inl j) p).2 < aZ j
        rw [← h.innerSystem_height]
        exact (haZ j).1
      · show aZ j < (X.centre (.inl j) p).2 + X.capOf p
        rw [← h.innerSystem_height]
        exact (lt_min_iff.1 (lt_min_iff.1 (haZ j).2).1).2
    · refine ⟨?_, ?_⟩
      · show (X.centre (.inr i) p).2 < aI i
        rw [h.centre_inr]
        exact (haI i).1
      · show aI i < (X.centre (.inr i) p).2 + X.capOf p
        rw [h.centre_inr]
        exact (lt_min_iff.1 (lt_min_iff.1 (haI i).2).1).2
  · rcases q with _ | i
    · exact ⟨hcs, hs.2.trans (by linarith [h.size_lt p])⟩
    · exact ⟨(haI i).1, (lt_min_iff.1 (lt_min_iff.1 (haI i).2).1).1⟩
  · rw [h.innerSystem.dom_sect']
    exact ⟨(haZ j).1, (lt_min_iff.1 (lt_min_iff.1 (haZ j).2).1).1⟩
  · rintro a (⟨j, rfl⟩ | ⟨_ | i, rfl⟩)
    exacts [hgZ j, hgs, hgI i]
  · exact (hb₀.2.trans_le (hmj j)).le.trans (haZ j).1.le
  · exact (lt_min_iff.1 (lt_min_iff.1 (haZ j).2).2).1.le
  · refine closedBall_subset_ball' ?_
    have ha := (lt_min_iff.1 (lt_min_iff.1 (haZ j).2).2).2
    have e : h.innerSystem.radius j (p, aZ j) =
        2 * (aZ j - h.innerSystem.height j p) / Z.tilt p := by
      show b p * δ p * (2 * ((aZ j - ((Y.centre none p).2 + b p)) / (b p * δ p) -
          (Z.centre j p).2) / Z.tilt p) =
        2 * (aZ j - ((Y.centre none p).2 + b p + b p * δ p * (Z.centre j p).2)) / Z.tilt p
      field_simp
      ring
    rw [e, ← lt_sub_iff_add_lt, div_lt_iff₀ (Z.tilt_pos' p)]
    linarith
  · exact (lt_min_iff.1 (haI i).2).2.le

variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
theorem lt_top {p : P} {τ : ℝ} (hτ : (Y.centre none p).2 + b p * (1 + δ p) ≤ τ) :
    (p, τ) ∈ h.highSet := by
  show (Y.centre none p).2 + b p * (1 + δ p * (3 / 4)) < τ
  nlinarith [mul_pos (h.size_pos p) (h.ratio_pos p).1]

/-- An inner section's link parametrises that of the whole. -/
theorem sectLink_inl {p : P} {j : ι₁} {u : ℝ} (hX : (p, u) ∈ (X.toCapped.sect (.inl j)).dom)
    (hZ : (p, u) ∈ (h.innerSystem.sect j).dom) :
    (X.toCapped.sect (.inl j)).IsLevelLink (p, u) (h.innerSystem.sectLink hZ) :=
  (h.agreeOn_inl j).isLevelLink ⟨hX, hZ⟩ (h.innerSystem.sect_regular' _ _ hZ)
    (h.innerSystem.isLevelLink_sectLink _)

/-- An outer section's link parametrises that of the whole. -/
theorem sectLink_inr {p : P} {i : ι₂} {u : ℝ} (hX : (p, u) ∈ (X.toCapped.sect (.inr i)).dom)
    (hY : (p, u) ∈ (Y.toCapped.sect (some i)).dom) :
    (X.toCapped.sect (.inr i)).IsLevelLink (p, u) (Y.toCapped.sectLink hY) :=
  (h.agreeOn_inr i).isLevelLink ⟨hX, hY⟩ (Y.toCapped.sect_regular' _ _ hY)
    (Y.toCapped.isLevelLink_sectLink _)

/-- The top of the inner system parametrises the section at the cone point of the block. -/
theorem sectLink_none {p : P} {u : ℝ}
    (hu : u ∈ Ioo ((Y.centre none p).2 + b p * (1 + δ p * (3 / 4)))
      ((Y.centre none p).2 + b p * (1 + δ p)))
    (hY : (p, u) ∈ (Y.toCapped.sect none).dom) (hZ : h.innerSystem.IsLevel ∅ (p, u)) :
    (Y.toCapped.sect none).IsLevelLink (p, u) (h.innerSystem.link hZ) :=
  h.agreeOn_none.isLevelLink
    ⟨⟨⟨by
      show (Y.centre none p).2 - Y.eta p / 2 < u
      nlinarith [hu.1, Y.eta_pos' p, mul_pos (h.size_pos p) (h.ratio_pos p).1, h.size_pos p],
      hu.2⟩, hu.1⟩, hY, hZ.mem⟩ hZ.isRegular (h.innerSystem.isLevelLink_link hZ)

/-- The top level of the outer system parametrises that of the whole. -/
theorem topLink {p : P} {τ : ℝ} (hτ : (Y.centre none p).2 + b p * (1 + δ p) ≤ τ)
    (hX : X.toCapped.IsLevel ∅ (p, τ)) (hY : Y.toCapped.IsLevel ∅ (p, τ)) :
    (X.toCapped.family ∅).IsLevelLink (p, τ) (Y.toCapped.link hY) :=
  (h.agreeOn_high ∅ (JX := ∅) (JY := ∅) rfl rfl).isLevelLink ⟨h.lt_top hτ, hX.mem, hY.mem⟩
    hY.isRegular (Y.toCapped.isLevelLink_link hY)

omit [FiniteDimensional ℝ P] in
/-- The inner level at the cone point of the block. -/
theorem GoodHeights.isLevel_inner {p : P} {τ : ℝ} {aZ : ι₁ → ℝ} {aY : Option ι₂ → ℝ}
    (H : h.GoodHeights p τ aZ aY) : h.innerSystem.IsLevel ∅ (p, aY none) :=
  h.innerSystem.isLevel_of_isGood (H.good _ (Or.inr ⟨none, rfl⟩)).2.2
    ((h.innerSystem.dom_family' _ _).2 ⟨by simp, fun j _ => by
      have hm := H.mem_inner j
      rw [h.innerSystem.dom_sect'] at hm
      exact hm.1.trans_le (H.le_top j)⟩)

/-- **The value of a glued surface.**  The inner value is the class at the cone point of the
block. -/
theorem value_eq_outer {p : P} {τ : ℝ} {aZ : ι₁ → ℝ} {aY : Option ι₂ → ℝ}
    (H : h.GoodHeights p τ aZ aY) (hτ : (Y.centre none p).2 + b p * (1 + δ p) ≤ τ) {k : Type}
    [Field k] {A : SpaceTheory k} (B : BallProduct A) {d₁ : ι₁ → ℤ} {dY : Option ι₂ → ℤ}
    (vX : ∀ q, A.space (X.toCapped.sectLink (H.mem_whole q))
      (Sum.elim d₁ (fun i => dY (some i)) q))
    (vY : ∀ q, A.space (Y.toCapped.sectLink (H.mem_outer q)) (dY q))
    (vZ : ∀ j, A.space (h.innerSystem.sectLink (H.mem_inner j)) (d₁ j))
    (hvl : ∀ j, vX (.inl j) =
      A.relabel (X.toCapped.sect_regular' (.inl j) _ (H.mem_whole (.inl j)))
        (h.sectLink_inl (H.mem_whole (.inl j)) (H.mem_inner j))
        (X.toCapped.isLevelLink_sectLink (H.mem_whole (.inl j))) _ (vZ j))
    (hvr : ∀ i, vX (.inr i) =
      A.relabel (X.toCapped.sect_regular' (.inr i) _ (H.mem_whole (.inr i)))
        (h.sectLink_inr (H.mem_whole (.inr i)) (H.mem_outer (some i)))
        (X.toCapped.isLevelLink_sectLink (H.mem_whole (.inr i))) _ (vY (some i)))
    {r : ι₁ ⊕ ι₂ → ℕ} {rY : Option ι₂ → ℕ} {rZ : ι₁ → ℕ}
    (hr : Function.Injective r) (hrY : Function.Injective rY) (hrZ : Function.Injective rZ)
    (hrl : ∀ j j', r (.inl j) < r (.inl j') ↔ rZ j < rZ j')
    (hrr : ∀ i i', r (.inr i) < r (.inr i') ↔ rY (some i) < rY (some i'))
    (hrm : ∀ j i, r (.inl j) < r (.inr i) ↔ rY none < rY (some i))
    (hX : X.toCapped.IsLevel ∅ (p, τ)) (hY : Y.toCapped.IsLevel ∅ (p, τ)) {m : ℤ}
    (eX : ∑ q, Sum.elim d₁ (fun i => dY (some i)) q = m) (eY : ∑ q, dY q = m)
    (eZ : ∑ j, d₁ j = dY none)
    (hκ : vY none = A.relabel (Y.toCapped.sect_regular' none _ (H.mem_outer none))
      (h.sectLink_none H.top (H.mem_outer none) (H.isLevel_inner h))
      (Y.toCapped.isLevelLink_sectLink (H.mem_outer none)) _
      (h.innerSystem.value B H.mem_inner (H.isLevel_inner h) rZ eZ vZ)) :
    X.toCapped.value B H.mem_whole hX r eX vX =
      A.relabel hX.isRegular (h.topLink hτ hX hY) (X.toCapped.isLevelLink_link hX) m
        (Y.toCapped.value B H.mem_outer hY rY eY vY) := by
  obtain ⟨b₀, hb₀, hgb, hbZ⟩ := H.bottom
  have hblock := h.isBlock hb₀.1 hb₀.2 H.top.1 H.top.2
  have hbs : b₀ ≤ aY none := hb₀.2.le.trans (by
    have := (H.mem_outer none).1
    exact this.le)
  exact hblock.value_eq_outer B H.mem_whole H.mem_outer H.mem_inner vX vY vZ rfl hvl hvr hr hrY hrZ
    hrl hrr hrm H.good hgb hbs hbZ H.le_top H.ball_subset
    (fun i hlo hhi => h.disjoint_closedBall (H.mem_outer (some i))
      ⟨hb₀.1.trans_le hlo, hhi.trans_lt H.top.2⟩)
    (H.top.2.le.trans hτ) H.le_finish hX hY (H.isLevel_inner h) eX eY eZ hκ

end Lasagna.GlTwo.IsGlued

end
