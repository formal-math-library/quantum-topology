/-
The triangulation of a bipyramid by two tetrahedra, with its dual spine.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.BipyramidShrink

/-!
# The triangulation of a bipyramid by two tetrahedra

`Canon.GluingSpines.twoSide` gives coordinates on one bipyramid, `BipyramidSpines.model`: the
barycentric coordinates in the two tetrahedra on its middle triangle.  Its spine is the official
dual spine of this bipyramid.  Every official bipyramid `b` is parametrised by the model: the point
of the model with given coordinates goes to the combination of the corners of `b` with these
coordinates.  This is a piecewise affine bijection of the two solids, and it carries the spine of
`twoSide` to the dual spine `b.dualTwo`.

## Main results

* `Published2.Links.BipyramidSide.bijOn_toBipyramid`: the bijection of the solids.
* `Published2.Links.BipyramidSide.image_spine_twoSide`: the dual spines.
-/

noncomputable section

open Set Geometry.SimplicialComplex BipyramidSpines Canon.GluingSpines

namespace Published2.Links.BipyramidSide

/-- The corners of a bipyramid: those of the middle triangle, then the two apices. -/
def corners (b : Bipyramid) : Fin 5 → Fin 3 → ℝ :=
  ![b.a, b.c, b.d, b.p, b.q]

/-- The combination of the corners of a bipyramid with given coefficients. -/
def combination (b : Bipyramid) : (Fin 5 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  Fintype.linearCombination ℝ (corners b)

/-- The point of the bipyramid `b` whose coordinates are those of the point `v` of the model. -/
def toBipyramid (b : Bipyramid) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  combination b (twoSide.coord v)

/-- The combination written out. -/
theorem combination_apply (b : Bipyramid) (w : Fin 5 → ℝ) :
    combination b w = w 0 • b.a + w 1 • b.c + w 2 • b.d + w 3 • b.p + w 4 • b.q := by
  simp [combination, Fintype.linearCombination_apply, Fin.sum_univ_five, corners]

/-- For the model this is the combination of the five points. -/
theorem combination_model (w : Fin 5 → ℝ) : combination model w = combine w := by
  rw [combination_apply, combine, Fin.sum_univ_five]
  rfl

/-- The solid bipyramid consists of the combinations of its corners. -/
theorem solid_eq_image (b : Bipyramid) : b.solid = combination b '' {w | IsWeight w} := by
  have h : {w : Fin 5 → ℝ | IsWeight w} = stdSimplex ℝ (Fin 5) := rfl
  rw [h, ← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp,
    Bipyramid.solid]
  congr 1
  ext v
  simp only [mem_insert_iff, mem_singleton_iff, mem_range, Function.comp_apply]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by simp [combination_apply]⟩, ⟨1, by simp [combination_apply]⟩,
      ⟨2, by simp [combination_apply]⟩, ⟨3, by simp [combination_apply]⟩,
      ⟨4, by simp [combination_apply]⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [combination_apply]

/-- Every point of a bipyramid lies in one of the two tetrahedra on the middle triangle. -/
theorem exists_inTwo {b : Bipyramid} {x : Fin 3 → ℝ} (hx : x ∈ b.solid) :
    ∃ w, InTwo w ∧ combination b w = x := by
  rw [solid_eq_image] at hx
  obtain ⟨w, ⟨hw, hs⟩, rfl⟩ := hx
  obtain ⟨t, α, β, γ, ht0, ht1, hα, hβ, hγ, habc, h⟩ := b.crosses
  have h1 : 0 < 1 - t := sub_pos.2 ht1
  set s := min (w 3 / (1 - t)) (w 4 / t) with hsdef
  have hs0 : 0 ≤ s := le_min (div_nonneg (hw 3) h1.le) (div_nonneg (hw 4) ht0.le)
  have hs3 : s * (1 - t) ≤ w 3 := (le_div_iff₀ h1).1 (min_le_left _ _)
  have hs4 : s * t ≤ w 4 := (le_div_iff₀ ht0).1 (min_le_right _ _)
  refine ⟨![w 0 + s * α, w 1 + s * β, w 2 + s * γ, w 3 - s * (1 - t), w 4 - s * t],
    ⟨⟨fun i => ?_, ?_⟩, ?_⟩, ?_⟩
  · have := hw 0
    have := hw 1
    have := hw 2
    fin_cases i <;> simp <;> first | positivity | linarith
  · simp only [Fin.sum_univ_five] at hs ⊢
    simp
    linear_combination hs + s * habc
  · rcases min_choice (w 3 / (1 - t)) (w 4 / t) with h' | h'
    · left
      simp [hsdef, h', div_mul_cancel₀ _ h1.ne']
    · right
      simp [hsdef, h', div_mul_cancel₀ _ ht0.ne']
  · rw [combination_apply, combination_apply]
    simp
    linear_combination (norm := module) (-s) • h

/-- The coordinates of a point in one of the two tetrahedra are unique. -/
theorem injOn_combination (b : Bipyramid) : InjOn (combination b) {w | InTwo w} := by
  rintro w ⟨⟨hw, hs⟩, hz⟩ w' ⟨⟨hw', hs'⟩, hz'⟩ h
  obtain ⟨t, α, β, γ, ht0, ht1, hα, hβ, hγ, habc, hc⟩ := b.crosses
  have h1 : 0 < 1 - t := sub_pos.2 ht1
  rw [combination_apply, combination_apply] at h
  simp only [Fin.sum_univ_five] at hs hs'
  set u := w - w' with hu
  have hui : ∀ i, u i = w i - w' i := fun i => rfl
  have key : ∀ i, ![t * u 3 - u 4 * (1 - t), t * u 0 + u 4 * α, t * u 1 + u 4 * β,
      t * u 2 + u 4 * γ] i = 0 := by
    have hi := affineIndependent_iff.1 b.affineIndependent Finset.univ
      ![t * u 3 - u 4 * (1 - t), t * u 0 + u 4 * α, t * u 1 + u 4 * β, t * u 2 + u 4 * γ] (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hui]
        linear_combination t * hs - t * hs' + (w 4 - w' 4) * habc) (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hui]
        linear_combination (norm := module) t • h - (w 4 - w' 4) • hc)
    exact fun i => hi i (Finset.mem_univ i)
  have k0 : t * u 3 - u 4 * (1 - t) = 0 := key 0
  have k1 : t * u 0 + u 4 * α = 0 := key 1
  have k2 : t * u 1 + u 4 * β = 0 := key 2
  have k3 : t * u 2 + u 4 * γ = 0 := key 3
  have h4 : u 4 = 0 := by
    have a3 := hw 3
    have a4 := hw 4
    have b3 := hw' 3
    have b4 := hw' 4
    have e3 := hui 3
    have e4 := hui 4
    have hr : 0 < (1 - t) / t := div_pos h1 ht0
    have hu3 : u 3 = u 4 * ((1 - t) / t) := by
      field_simp
      linarith
    rcases lt_trichotomy (u 4) 0 with hn | hn | hn
    · have := mul_neg_of_neg_of_pos hn hr
      rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;> linarith
    · exact hn
    · have := mul_pos hn hr
      rcases hz with hz | hz <;> rcases hz' with hz' | hz' <;> linarith
  have hall : ∀ i, u i = 0 := by
    intro i
    rw [h4, zero_mul] at k0 k1 k2 k3
    simp only [add_zero, sub_zero, mul_eq_zero, ht0.ne', false_or] at k0 k1 k2 k3
    fin_cases i
    exacts [k1, k2, k3, k0, h4]
  exact sub_eq_zero.1 (funext hall)

/-- The map to a bipyramid undoes the coordinates. -/
theorem toBipyramid_combine (b : Bipyramid) {w : Fin 5 → ℝ} (h : InTwo w) :
    toBipyramid b (combine w) = combination b w :=
  congrArg (combination b) (twoCoords_combine h)

/-- **The solids.** The map of the model to a bipyramid is a bijection. -/
theorem bijOn_toBipyramid (b : Bipyramid) : BijOn (toBipyramid b) model.solid b.solid := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' h => ?_, fun x hx => ?_⟩
  · rw [solid_eq_image]
    exact ⟨_, (isWeight_twoCoords hv).1.1, rfl⟩
  · rw [← (isWeight_twoCoords hv).2, ← (isWeight_twoCoords hv').2]
    exact congrArg combine (injOn_combination b (isWeight_twoCoords hv).1
      (isWeight_twoCoords hv').1 h)
  · obtain ⟨w, hw, rfl⟩ := exists_inTwo hx
    refine ⟨combine w, ?_, toBipyramid_combine b hw⟩
    rw [solid_eq_image]
    exact ⟨w, hw.1, combination_model w⟩

/-- The map of the model to a bipyramid is piecewise affine. -/
theorem isPiecewiseAffineOn_toBipyramid (b : Bipyramid) :
    Canon.IsPiecewiseAffineOn (toBipyramid b) model.solid :=
  (Canon.isPiecewiseAffineOn_continuousAffineMap
    (combination b).toContinuousLinearMap.toContinuousAffineMap univ).comp
      (twoSide.isPiecewiseAffineOn _) (mapsTo_univ _ _)

/-- The butterfly of a tetrahedron with four of the five corners, in coordinates. -/
def weightButterfly (e : Fin 4 → Fin 5) : Set (Fin 5 → ℝ) :=
  ⋃ (i : Fin 4) (j : Fin 4) (k : Fin 4) (_ : i ≠ j ∧ i ≠ k ∧ j ≠ k),
    convexHull ℝ {(1 / 4 : ℝ) • (Pi.single (e 0) 1 + Pi.single (e 1) 1 + Pi.single (e 2) 1 +
      Pi.single (e 3) 1), (1 / 3 : ℝ) • (Pi.single (e i) 1 + Pi.single (e j) 1 +
        Pi.single (e k) 1), (1 / 2 : ℝ) • (Pi.single (e i) 1 + Pi.single (e j) 1)}

/-- The combinations of the corners with the coordinates of a butterfly are its points. -/
theorem image_weightButterfly (b : Bipyramid) (e : Fin 4 → Fin 5) :
    combination b '' weightButterfly e = butterfly fun k => corners b (e k) := by
  have hs : ∀ i, combination b (Pi.single i 1) = corners b i := fun i => by
    simp [combination]
  simp only [weightButterfly, butterfly, image_iUnion, LinearMap.image_convexHull, image_insert_eq,
    image_singleton, map_smul, map_add, hs]

/-- The coordinates of a butterfly are weights on its tetrahedron. -/
theorem weightButterfly_subset {e : Fin 4 → Fin 5} {n : Fin 5} (hn : ∀ k, e k ≠ n) :
    weightButterfly e ⊆ {w | IsWeight w ∧ w n = 0} := by
  have hc : Convex ℝ {w : Fin 5 → ℝ | IsWeight w ∧ w n = 0} :=
    (convex_stdSimplex ℝ (Fin 5)).inter
      (convex_hyperplane (LinearMap.proj n : (Fin 5 → ℝ) →ₗ[ℝ] ℝ).isLinear 0)
  have h0 : ∀ k i, (0 : ℝ) ≤ Pi.single (M := fun _ : Fin 5 => ℝ) (e k) 1 i := fun k i =>
    (Pi.single_nonneg.2 zero_le_one : (0 : Fin 5 → ℝ) ≤ Pi.single (e k) 1) i
  refine iUnion₂_subset fun i j => iUnion₂_subset fun k _ => convexHull_min ?_ hc
  rintro w (rfl | rfl | rfl) <;>
    refine ⟨⟨fun l => ?_, ?_⟩, ?_⟩ <;>
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, if_true, Pi.single_eq_of_ne (hn _).symm]
  all_goals first
    | linarith [h0 0 l, h0 1 l, h0 2 l, h0 3 l, h0 i l, h0 j l, h0 k l]
    | norm_num

/-- **The dual spines.** The map of the model to a bipyramid carries the spine of
`Canon.GluingSpines.twoSide` to the official dual spine of the triangulation by two tetrahedra. -/
theorem image_spine_twoSide (b : Bipyramid) : toBipyramid b '' twoSide.spine = b.dualTwo := by
  have h : ∀ (e : Fin 4 → Fin 5) (n : Fin 5), (∀ k, e k ≠ n) → (n = 3 ∨ n = 4) →
      toBipyramid b '' butterfly (fun k => corners model (e k)) =
        butterfly fun k => corners b (e k) := fun e n he hn => by
    rw [← image_weightButterfly, ← image_weightButterfly, image_image]
    refine image_congr fun w hw => ?_
    have hw' := weightButterfly_subset he hw
    rw [combination_model]
    refine toBipyramid_combine b ⟨hw'.1, ?_⟩
    rcases hn with rfl | rfl
    exacts [.inl hw'.2, .inr hw'.2]
  have hf : ∀ (c : Bipyramid) (i : Fin 5), (fun k => corners c (![i, 0, 1, 2] k)) =
      ![corners c i, c.a, c.c, c.d] := fun c i => by
    funext k
    fin_cases k <;> rfl
  have h3 := h ![3, 0, 1, 2] 4 (by decide) (.inr rfl)
  have h4 := h ![4, 0, 1, 2] 3 (by decide) (.inl rfl)
  rw [hf, hf] at h3 h4
  change toBipyramid b '' (_ ∪ _) = _
  rw [image_union]
  exact congrArg₂ _ h3 h4

end Published2.Links.BipyramidSide
