/-
The picture before a handle slide, with a coupon in the box.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.BoxLegs
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxFrames

/-!
# The picture before a handle slide with a coupon in the box

Before a handle slide two strands run upwards side by side in the box.  When a coupon takes their
place, the picture still shows the framed link apart from the coupon.

## Main results

* `FurtherNotions.KirbySlide.showsBox_of_figure_eq`: the picture with a coupon in the box.
-/

open Set Function Skein CategoryTheory
open RibbonGraphB hiding strands
open scoped Manifold

noncomputable section

namespace FurtherNotions.KirbySlide

open RelativeHandlebody RelativeHandlebody.OneHandlebody

/-- Before the slide the ribbons at the coupon are parts of the strands in the box. -/
theorem boxLegs_subset {C : Type*} [Category* C] (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : C) :
    boxLegs Φ false X ⊆ ((boxFigure X false).map Φ).1 := by
  have hd : ∀ c r : ℝ, deriv (fun t : ℝ => ((1 / 2 : ℝ), c, t)) r = (0, 0, 1) := fun c r =>
    ((hasDerivAt_const r (1 / 2 : ℝ)).prodMk ((hasDerivAt_const r c).prodMk
      (hasDerivAt_id r))).deriv
  rintro _ ⟨top, x, hx, h, hh, a, ha, b, hb, k, rfl⟩
  have hh' : h ∈ Icc (0 : ℝ) 1 := by
    cases top <;> norm_num at hh ⊢ <;> constructor <;> linarith [hh.1, hh.2]
  refine ⟨((1 / 2, x.1, h), (0, 0, a * outward x.2), (b, 0, k), X), mem_boxFigure.2 ?_, rfl⟩
  rcases hx with rfl | rfl
  · exact ⟨_, Or.inl rfl, h, hh', a, ha, b, hb, k, by rw [hd]; simp [outward]⟩
  · exact ⟨_, Or.inr rfl, h, hh', a, ha, b, hb, k, by rw [hd]; simp [outward]⟩

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {s t n : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {p₀ : Space} {δ : ℝ}

/-- **The picture before a handle slide with a coupon in the box.** -/
theorem showsBox_of_figure_eq (hδ : 0 < δ) (hg : IsBandGerm (𝓡 3) g)
    (hs : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, slidePoint p₀ δ q ∈ V.cut ρ) {i j : Fin n} (hij : i ≠ j)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, ∃ y, slidePoint p₀ δ (1 / 2, 1 / 4, r) ∈ V.region.trace {g i (y, 0)})
    (hj : ∀ r ∈ Icc (0 : ℝ) 1, ∃ y, slidePoint p₀ δ (1 / 2, 3 / 4, r) ∈ V.region.trace {g j (y, 0)})
    {X : C} {u : AttachingMap → Bool → Arrow C}
    (hT : ShowsCurves (toCube V.height ∘ slidePoint p₀ δ) false X (V.picture ρ g X u)) {a : Arrow C}
    {D : Diagram A B} (hD : D.figure = boxed (toCube V.height ∘ slidePoint p₀ δ) false X a
      (V.picture ρ g X u)) :
    V.ShowsBox ρ g j (boxPlaque (toCube V.height ∘ slidePoint p₀ δ)) D := by
  set Φ := toCube V.height ∘ slidePoint p₀ δ with hΦ
  have hbox : IsUprightBox Φ := isUprightBox_slidePoint hδ V.height_pos fun q hq => by
    have h := V.mem_region_carrier.1 (mem_cut.1 (hs q hq)).1
    exact (toCube_mem_openCube_iff V.height_pos).2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmem : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ),
      1 / 8 + a * (7 / 8 - 1 / 8), 1 / 3 + b * (2 / 3 - 1 / 3)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    intro a ha b hb
    refine ⟨⟨by norm_num, ?_, ?_⟩, by norm_num, ?_, ?_⟩ <;> simp <;>
      linarith [ha.1, ha.2, hb.1, hb.2]
  have hsub : D.figure.1 ⊆ (V.picture ρ g X u).1 := by
    rw [hD]
    rintro z (hz | hz)
    exacts [hz.1, (hT.fst_eq.ge (boxLegs_subset _ _ hz)).1]
  have hwsub : boxPlaque Φ '' (Icc 0 1 ×ˢ Ioo 0 1) ⊆ Φ '' Icc 0 1 := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hmem _ ha.1 _ (Ioo_subset_Icc_self ha.2), rfl⟩
  have hlegs : ∀ z ∈ D.figure.1, z.1 ∈ Φ '' Icc 0 1 → z ∈ boxLegs Φ false X := by
    rw [hD]
    rintro z (hz | hz) h
    exacts [absurd h hz.2, hz]
  have hw : ∀ (top : Bool) (x : ℝ), boxPlaque Φ ((x - 1 / 8) * (4 / 3), level top) =
      Φ (1 / 2, x, 1 / 3 + level top * (2 / 3 - 1 / 3)) := fun top x => by
    rw [boxPlaque]
    congr 3
    ring
  have hl : ∀ top, 1 / 3 + level top * (2 / 3 - 1 / 3) ∈ Icc (if top then 2 / 3 else 0 : ℝ)
      (if top then 1 else 1 / 3) := fun top => by cases top <;> norm_num [level]
  have hl' : ∀ top, 1 / 3 + level top * (2 / 3 - 1 / 3) ∈ Icc (0 : ℝ) 1 := fun top => by
    cases top <;> norm_num [level]
  have hleg : ∀ x ∈ boxPlaces false, ∀ r, ∀ top : Bool, r ∈ Icc (if top then 2 / 3 else 0 : ℝ)
      (if top then 1 else 1 / 3) → ((1 / 2 : ℝ), x.1, r) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ x.2 = true := by
    intro x hx r top hr
    have h : x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 = true := by rcases hx with rfl | rfl <;> norm_num
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      cases top
      exacts [⟨hr.1, hr.2.trans (by norm_num)⟩, ⟨le_trans (by norm_num) hr.1, hr.2⟩]
    exact ⟨⟨⟨by norm_num, h.1.1, hr'.1⟩, by norm_num, h.1.2, hr'.2⟩, h.2⟩
  refine ⟨shows_of_figure (Y := X) (u := u) (fun z hz => ?_) (fun z hz hzw => ?_)
    (fun z hz => ⟨z.2, hD ▸ Or.inr hz⟩) fun φ hφ e q hq h => ?_, ?_, fun top a ha => ?_,
    (1 / 4 - 1 / 8) * (4 / 3), (3 / 4 - 1 / 8) * (4 / 3), by norm_num, by norm_num, by norm_num,
    fun top => ⟨fun a ha => ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩ := hsub hz
    exact ⟨_, p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
  · by_cases h : z.1 ∈ Φ '' Icc 0 1
    · obtain ⟨y, hy, e'⟩ := hT.fst_eq.le ⟨hz, h⟩
      obtain ⟨x, hx, r, hr, _, _, _, _, _, rfl⟩ := mem_boxFigure.1 hy
      have e' : Φ (x.1 r) = z.1 := congrArg Prod.fst e'
      obtain ⟨c, hc, hc', e⟩ : ∃ c, (c, true) ∈ boxPlaces false ∧ c ∈ Ioo (1 / 8 : ℝ) (7 / 8) ∧
          x.1 r = (1 / 2, c, r) := by
        rcases hx with rfl | rfl
        exacts [⟨_, Or.inl rfl, by norm_num, rfl⟩, ⟨_, Or.inr rfl, by norm_num, rfl⟩]
      obtain ⟨top, hr'⟩ : ∃ top : Bool, r ∈ Icc (if top then 2 / 3 else 0 : ℝ)
          (if top then 1 else 1 / 3) := by
        by_contra! h1
        have h2 : 1 / 3 < r := by
          by_contra! h2
          exact h1 false ⟨hr.1, h2⟩
        have h3 : r < 2 / 3 := by
          by_contra! h3
          exact h1 true ⟨h3, hr.2⟩
        refine hzw ⟨((c - 1 / 8) * (4 / 3), 3 * r - 1), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
        · linarith [hc'.1]
        · linarith [hc'.2]
        · linarith
        · linarith
        · rw [boxPlaque, ← e', e]
          congr 3 <;> ring
      have h4 : (Φ (1 / 2, c, r), fderiv ℝ Φ (1 / 2, c, r) (0, 0, 1 * outward true),
          fderiv ℝ Φ (1 / 2, c, r) (1, 0, 0), X) ∈ D.figure.1 := by
        rw [hD]
        exact Or.inr ⟨top, _, hc, r, hr', 1, one_pos, 1, one_pos, 0, rfl⟩
      exact ⟨_, h4, by rw [← e', e]⟩
    · refine ⟨z, ?_, rfl⟩
      rw [hD]
      exact Or.inl ⟨hz, h⟩
  · refine disjoint_left.1 (hT.disjoint _ ⟨φ, hφ, e, rfl⟩) ⟨⟨q, hq⟩, rfl⟩ (hwsub h)
  · obtain ⟨y, hy⟩ := hj (1 / 2) (by norm_num)
    refine ⟨y, _, hs _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hy, (5 / 6, 1 / 2), by norm_num, ?_⟩ <;>
      norm_num [boxPlaque, hΦ]
  · simp [boxPlaque, hΦ, toCube, slidePoint, boxVector_apply, slidePlane]
  · constructor
    · rintro ⟨z, hz, e⟩
      have hq := hmem a (Ioo_subset_Icc_self ha) (level top) (by cases top <;> norm_num [level])
      obtain ⟨top', x, hx, r, hr, _, _, _, _, _, rfl⟩ := hlegs z hz (e ▸ ⟨_, hq, rfl⟩)
      have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
        (hbox.injOn (hleg x hx r top' hr).1 hq e)
      simp only at h2
      rcases hx with rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · have h1 : ∀ x, (x, true) ∈ boxPlaces false →
          boxPlaque Φ ((x - 1 / 8) * (4 / 3), level top) ∈ Prod.fst '' D.figure.1 := fun x hx => by
        rw [hw, hD]
        exact ⟨_, Or.inr ⟨top, _, hx, _, hl top, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
      rintro (rfl | rfl)
      exacts [h1 _ (Or.inl rfl), h1 _ (Or.inr rfl)]
  · rw [hw]
    intro h
    obtain ⟨y, hy⟩ := toCube_mem_coreSet_iff.1 h
    obtain ⟨y', hy'⟩ := hi _ (hl' top)
    exact hij (hg.2.2.2.1 _ _ _ _ (hy'.2.symm.trans hy.2)).1
  · rw [hw]
    exact toCube_mem_coreSet_iff.2 (hj _ (hl' top))
  · rintro z hz e
    obtain ⟨top', x, hx, r, hr, a, ha, _, _, _, rfl⟩ := hlegs z hz (by
      rw [e, hw]
      exact ⟨_, (hleg _ (Or.inr rfl) _ _ (hl top)).1, rfl⟩)
    obtain ⟨h1, h2⟩ := hleg x hx r top' hr
    have h3 : ((0 : ℝ), (0 : ℝ), a * outward x.2) = a • (0, 0, 1) := by simp [h2, outward]
    show 0 < (fderiv ℝ Φ (1 / 2, x.1, r) (0, 0, a * outward x.2)).2.2
    rw [h3, map_smul]
    exact mul_pos ha (hbox.up_pos _ h1)

end FurtherNotions.KirbySlide

end
