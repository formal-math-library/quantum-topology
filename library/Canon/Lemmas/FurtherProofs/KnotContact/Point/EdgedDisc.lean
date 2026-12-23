/-
Discs of the quadric with one boundary arc on the fibre over the origin, as edged paths.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Point.EdgedPath
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryPath
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Sides

/-!
# Discs with an edge on the fibre

A disc of the quadric on the link of a knot and the origin whose last boundary arc lies over the
origin has an edged path on its boundary, in the coordinates of the torus.

## Main result

* `KnotContact.IsDisc.exists_isEdgedPath`
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {S : LinkCoordinates K 0}

/-- The point of the quadric is real if its line contains the origin. -/
theorem im_quadricPoint_eq_zero {x : Phase} (hx : x.1 = 0) (i : Fin 3) :
    (quadricPoint x i).im = 0 := by
  have h1 : foot x = 0 := by simp [foot, level, hx]
  simp [quadricPoint, h1]

/-- The point of the quadric as a continuous function of the coordinates. -/
theorem LinkCoordinates.continuous_quadricPoint (S : LinkCoordinates K 0) :
    Continuous fun v : Fin 3 → ℝ => quadricPoint (torusPoint K S.normal (v 0) (v 1)) := by
  refine continuous_iff_continuousAt.2 fun v => ContinuousAt.comp
    (f := fun v : Fin 3 → ℝ => torusPoint K S.normal (v 0) (v 1)) (continuousAt_quadricPoint ?_)
    (S.isSeifertNormal.continuous_torusPoint.comp
      (f := fun v : Fin 3 → ℝ => (v 0, v 1)) (by fun_prop)).continuousAt
  refine norm_ne_zero_iff.1 ?_
  rw [show ‖(torusPoint K S.normal (v 0) (v 1)).2‖ = 1 from
    norm_tangent (isUnitPair_unitTangent S.isSeifertNormal (v 0)) (v 1)]
  exact one_ne_zero

/-- **The boundary of a disc with an edge over the origin.**  The framed chords of its ends have
their left edges over the knot, and the last one has its right edge over the origin. -/
theorem IsDisc.exists_isEdgedPath {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : 0 ≤ R) (hK : ∀ s, ‖K 0 s‖ ≤ R)
    (h1 : ∀ a ≤ R ^ 2, k₀ a = 1) {l : ℕ} {x : Fin (l + 1) → ℝ} {u : ℂ → Phase} {c : LinkChord K 0}
    {e : Fin (l + 1) → LinkChord K 0} {b : Fin (l + 1) → Bool}
    (hu : IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
      (c.cylinder false) fun i => (e i).cylinder (b i))
    (hb : ∀ i, b i = true → (i : ℕ) + 1 = l + 1 ∧ c.IsToKnot ∧ (e i).IsFromKnot ∧
      ∀ j, j ≠ i → (e j).IsPure) {f : S.FramedChord} (hf : f.IsOver (c.cylinder false))
    {g : Fin (l + 1) → S.FramedChord}
    (hg : ∀ i, (g i).IsOver ((e i).cylinder (b i))) (hl : ∀ i, ((g i).curve Real.pi).1 ≠ 0)
    (hr : ((g (Fin.last l)).curve 0).1 = 0) {A : Fin (l + 2) → Fin 3 → ℤ}
    (hA : S.HasClasses u x g f A) :
    ∃ w lift, IsEdgedPath w x (fun v => quadricPoint (torusPoint K S.normal (v 0) (v 1))) lift
      (Fin.cons f.left fun i : Fin l => (g i.castSucc).right)
      (fun j => (g j).left + turns (A j.castSucc)) ∧
      (∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) ∧ (∀ y : ℂ, 0 < y.im → w y = quadricPoint (u y)) ∧
      ∀ y : ℝ, y < x (Fin.last l) → (∀ i, y ≠ x i) → K 0 (lift y 0) = (u y).1 := by
  obtain ⟨w, hw, hw', hw1, hwu, -, hwt⟩ := (LinkDisc.ofIsDisc (isCylindrical_quadricStructure
    (hk.comp (contDiff_id.norm_sq ℝ)) fun q => hk₀ _) hu hb).exists_quadricCurve hk hk₀ hK
      (by simpa using hR) h1
  have hF := hu.isFramedDisc hf hg
  obtain ⟨G, lift, -, -, -, -, hlift, hbot, htop, hpunc⟩ := hA
  set Q : (Fin 3 → ℝ) → Fin 3 → ℂ := fun v => quadricPoint (torusPoint K S.normal (v 0) (v 1))
  have hQ : Continuous Q := S.continuous_quadricPoint
  have hle (i) : x i ≤ x (Fin.last l) := hu.strictMono.monotone (Fin.le_last i)
  have hmem {y : ℝ} (hy : ∀ i, y ≠ x i) : (y : ℂ) ∈ puncturedHalf x :=
    ⟨by simp, fun i e => hy i (Complex.ofReal_injective e)⟩
  have hpt {y : ℝ} (hy : y < x (Fin.last l)) (hy' : ∀ i, y ≠ x i) :
      u y ∈ conormalCone K ∧ torusPoint K S.normal (lift y 0) (lift y 1) = unitCovector (u y) := by
    have h2 := hF.mem_conormalCone hl hy' hy
    refine ⟨h2, ((hlift y hy').2.resolve_left fun h => ?_).1⟩
    obtain ⟨-, s, hs, -⟩ := h2
    exact S.ne s (hs.trans h.1)
  have heq {y : ℝ} (hy : y < x (Fin.last l)) (hy' : ∀ i, y ≠ x i) : w y = Q (lift y) := by
    obtain ⟨h2, h3⟩ := hpt hy hy'
    refine (hwu y (hmem hy')).trans ?_
    show quadricPoint (u y) = quadricPoint (torusPoint K S.normal (lift y 0) (lift y 1))
    rw [h3, quadricPoint_unitCovector h2.1]
  -- limits along the boundary
  have hside (y : ℝ) {s : Set ℝ} : Tendsto ((↑) : ℝ → ℂ) (𝓝[s] y) (𝓝[upperHalf] y) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousWithinAt,
      .of_forall fun t => by simp [upperHalf]⟩
  have hlim (y : ℝ) {s : Set ℝ} : Tendsto (fun t : ℝ => w t) (𝓝[s] y) (𝓝 (w y)) :=
    (hw y (by simp [upperHalf])).tendsto.comp (hside y)
  have hne (y : ℝ) {s : Set ℝ} (hs : y ∉ s) : ∀ᶠ t in 𝓝[s] y, ∀ i, t ≠ x i := by
    refine eventually_all.2 fun i => ?_
    rcases eq_or_ne y (x i) with rfl | h2
    · filter_upwards [self_mem_nhdsWithin] with t ht using fun e => hs (e ▸ ht)
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h2)
  refine ⟨w, lift, ?_, hw1, fun y hy => hwu y ⟨hy.le, fun i e => by simp [e] at hy⟩,
    fun y hy hy' => congrArg Prod.fst (hpt hy hy').2⟩
  exact {
    continuousAt := fun y _ hy' => (hlift y hy').1
    tendsto_atBot := hbot
    tendsto_left := fun i => (hpunc i).1
    tendsto_right := fun i => (hpunc i.castSucc).2
    strictMono := hu.strictMono
    continuousOn := hw
    differentiableOn := hw'
    tendsto := by
      refine (tendsto_nhds_unique (hwt.comp (tendsto_ofReal_cocompact tendsto_abs_atBot_atTop))
        (((hQ.tendsto _).comp hbot).congr' ?_)) ▸ hwt
      filter_upwards [eventually_lt_atBot (x (Fin.last l)),
        eventually_all.2 fun i => eventually_ne_atBot (x i)] with y hy hy' using (heq hy hy').symm
    im_eq_zero := by
      have h2 {y : ℝ} (hy : x (Fin.last l) < y) (i) : (w y i).im = 0 := by
        rw [hwu y (hmem fun j => ((hle j).trans_lt hy).ne')]
        exact im_quadricPoint_eq_zero (hF.mem_fibreCone hle hr hy).1 i
      intro y hy i
      rcases hy.lt_or_eq with h3 | rfl
      · exact h2 h3 i
      · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp
          (((continuous_apply i).tendsto _).comp
            (hlim (x (Fin.last l)) (s := Ioi (x (Fin.last l)))))) (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with y hy using (h2 hy i).symm
    eq := fun y hy hy' => heq hy hy'
    eq_cut := fun i => by
      refine tendsto_nhds_unique (hlim (x i) (s := Iio (x i)))
        (((hQ.tendsto _).comp (hpunc i).1).congr' ?_)
      filter_upwards [self_mem_nhdsWithin, hne (x i) self_notMem_Iio] with y hy hy'
      exact (heq (lt_of_lt_of_le hy (hle i)) hy').symm }

end KnotContact
