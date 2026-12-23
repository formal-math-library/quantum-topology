/-
Combinations of functions which carry one singular connection to another one.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Holonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Cone
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.LineMonodromy

/-!
# Combinations of intertwiners

Near a link with an arc two singular connections are intertwined by functions which do not continue
to the link and the arc.  Their inner products are constant, and so the inner products of their
combinations with smooth real coefficients continue smoothly.  As the link and the arc have
dimension one, a combination has no zeros there after a change, if near each point there are two
orthonormal intertwiners.

## Main definitions

* `FurtherProofs.InstantonKnot.Model.IsCombination`: combinations of intertwiners near a point.
* `FurtherProofs.InstantonKnot.Model.IsNonzero`: functions without zeros near a point.

## Main results

* `FurtherProofs.InstantonKnot.Model.IsCombination.exists_inner`: inner products.
* `FurtherProofs.InstantonKnot.Model.exists_isNonzero`: combinations with fewer zeros.
* `FurtherProofs.InstantonKnot.Model.IsCombination.normalize`: division by the norm.
-/

open scoped ContDiff Quaternion Topology RealInnerProductSpace
open Metric Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : F → F →L[ℝ] ℍ[ℝ]} {W : Set F}
  {u v : F → ℍ[ℝ]}

theorem _root_.FurtherProofs.PropertyP.IsIntertwiner.mono {W' : Set F}
    (h : IsIntertwiner α β W u) (hW : W' ⊆ W) : IsIntertwiner α β W' u :=
  ⟨h.contDiffOn.mono hW, fun x w hx => h.fderiv_eq x w (hW hx)⟩

/-- **The inner product of two intertwiners** is constant. -/
theorem exists_inner_eq (hu : IsIntertwiner α β W u) (hv : IsIntertwiner α β W v) (hW : IsOpen W)
    (hc : IsPreconnected W) (hα : ∀ x ∈ W, ∀ w, (α x w).re = 0)
    (hβ : ∀ x ∈ W, ∀ w, (β x w).re = 0) : ∃ c : ℝ, ∀ x ∈ W, ⟪u x, v x⟫ = c := by
  have hd {u} (hu : IsIntertwiner α β W u) {x} (hx : x ∈ W) : DifferentiableAt ℝ u x :=
    (hu.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have h1 : ∀ x ∈ W, fderiv ℝ (fun y => ⟪u y, v y⟫) x = 0 := fun x hx => by
    refine ContinuousLinearMap.ext fun w => ?_
    have h2 : u x * (-β x w * star (v x) - star (v x) * -α x w) +
        (u x * β x w - α x w * u x) * star (v x) =
        u x * star (v x) * α x w - α x w * (u x * star (v x)) := by noncomm_ring
    rw [fderiv_inner_apply ℝ (hd hu hx) (hd hv hx), hu.fderiv_eq x w hx, hv.fderiv_eq x w hx,
      zero_apply, Quaternion.inner_def, Quaternion.inner_def, star_sub, star_mul, star_mul,
      Quaternion.star_eq_neg.2 (hα x hx w), Quaternion.star_eq_neg.2 (hβ x hx w),
      ← Quaternion.re_add, h2, Quaternion.re_sub, sub_eq_zero]
    exact SingularInstanton.re_mul_comm _ _
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  · exact ⟨_, fun x hx => hW.is_const_of_fderiv_eq_zero hc
      (fun x hx => ((hd hu hx).inner ℝ (hd hv hx)).differentiableWithinAt) h1 hx hx₀⟩

end

/-! ### Combinations of intertwiners -/

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A A' : Form} {x : ℍ[ℝ]}

variable (Γ A A') in
/-- Near `x` the function `s` is a combination of intertwiners of the connections `d + A` and
`d + A'` with smooth real coefficients. -/
def IsCombination (s : ℍ[ℝ] → ℍ[ℝ]) (x : ℍ[ℝ]) : Prop :=
  ∃ r > 0, ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℍ[ℝ] → ℝ) (u : ι → ℍ[ℝ] → ℍ[ℝ]),
    (∀ i, ContDiffOn ℝ ∞ (c i) (ball x r)) ∧
    (∀ i, IsIntertwiner (radialForm A) (radialForm A') (conePart Γ x r) (u i)) ∧
    ∀ y ∈ conePart Γ x r, s y = ∑ i, c i y • u i y

variable {s t u : ℍ[ℝ] → ℍ[ℝ]} {r : ℝ}

/-- An intertwiner times a smooth function. -/
theorem isCombination_smul (hu : IsIntertwiner (radialForm A) (radialForm A') (conePart Γ x r) u)
    {z : ℍ[ℝ]} (hz : z ∈ ball x r) {c : ℍ[ℝ] → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsCombination Γ A A' (fun y => c y • u y) z := by
  obtain ⟨r', hr', h⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
  exact ⟨r', hr', Unit, inferInstance, fun _ => c, fun _ => u, fun _ => hc.contDiffOn,
    fun _ => hu.mono (conePart_mono h), by simp⟩

theorem IsCombination.congr (h : IsCombination Γ A A' s x) (hst : t =ᶠ[𝓝[cone Γ] x] s) :
    IsCombination Γ A A' t x := by
  obtain ⟨r, hr, ι, _, c, u, hc, hu, hs⟩ := h
  obtain ⟨r', hr', h⟩ := Metric.mem_nhdsWithin_iff.1 hst
  have h1 := ball_subset_ball (x := x) (min_le_left r r')
  refine ⟨min r r', lt_min hr hr', ι, inferInstance, c, u, fun i => (hc i).mono h1,
    fun i => (hu i).mono (conePart_mono h1), fun y hy => ?_⟩
  rw [← hs y (conePart_mono h1 hy)]
  exact h ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩

theorem IsCombination.add (h : IsCombination Γ A A' s x) (h' : IsCombination Γ A A' t x) :
    IsCombination Γ A A' (fun y => s y + t y) x := by
  obtain ⟨r, hr, ι, _, c, u, hc, hu, hs⟩ := h
  obtain ⟨r', hr', ι', _, c', u', hc', hu', hs'⟩ := h'
  have h1 := ball_subset_ball (x := x) (min_le_left r r')
  have h2 := ball_subset_ball (x := x) (min_le_right r r')
  refine ⟨min r r', lt_min hr hr', ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim u u', ?_, ?_,
    fun y hy => ?_⟩
  · rintro (i | i)
    exacts [(hc i).mono h1, (hc' i).mono h2]
  · rintro (i | i)
    exacts [(hu i).mono (conePart_mono h1), (hu' i).mono (conePart_mono h2)]
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ _ (hs y (conePart_mono h1 hy)) (hs' y (conePart_mono h2 hy))

/-- **The inner product of two combinations** continues smoothly over the link and the arc. -/
theorem IsCombination.exists_inner (hA : ∀ a, ∀ x ∈ Γ.complement, (A a x).re = 0)
    (hA' : ∀ a, ∀ x ∈ Γ.complement, (A' a x).re = 0) (h : IsCombination Γ A A' s x)
    (h' : IsCombination Γ A A' t x) : ∃ r > 0, ∃ h : ℍ[ℝ] → ℝ, ContDiffOn ℝ ∞ h (ball x r) ∧
      ∀ y ∈ conePart Γ x r, ⟪s y, t y⟫ = h y := by
  obtain ⟨r, hr, ι, _, c, u, hc, hu, hs⟩ := h
  obtain ⟨r', hr', ι', _, c', u', hc', hu', hs'⟩ := h'
  have h1 := ball_subset_ball (x := x) (min_le_left r r')
  have h2 := ball_subset_ball (x := x) (min_le_right r r')
  choose κ hκ using fun i i' => exists_inner_eq ((hu i).mono (conePart_mono h1))
    ((hu' i').mono (conePart_mono h2)) isOpen_conePart isPreconnected_conePart
    (fun x hx => re_radialForm hA hx.2) (fun x hx => re_radialForm hA' hx.2)
  refine ⟨min r r', lt_min hr hr', fun y => ∑ i, ∑ i', c i y * (c' i' y * κ i i'),
    .sum fun i _ => .sum fun i' _ => ((hc i).mono h1).mul (((hc' i').mono h2).mul contDiffOn_const),
    fun y hy => ?_⟩
  rw [hs y (conePart_mono h1 hy), hs' y (conePart_mono h2 hy), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, hκ _ _ y hy]
  rfl

/-- The continuation of a function on the cone to the link and the arc. -/
theorem extendFrom_cone_eqOn {f h : ℍ[ℝ] → ℝ} (hh : ContinuousOn h (ball x r))
    (hf : EqOn f h (conePart Γ x r)) : EqOn (extendFrom (cone Γ) f) h (ball x r) := fun z hz =>
  extendFrom_eq (dense_cone z) (((hh.continuousAt (isOpen_ball.mem_nhds hz)).mono_left
    nhdsWithin_le_nhds).congr' (Filter.eventually_of_mem (mem_nhdsWithin_cone hz) fun _ hy =>
      (hf hy).symm))

variable (Γ) in
/-- Near `x` the norm of `s` has a positive lower bound. -/
def IsNonzero (s : ℍ[ℝ] → ℍ[ℝ]) (x : ℍ[ℝ]) : Prop :=
  ∃ δ > 0, ∀ᶠ y in 𝓝[cone Γ] x, δ ≤ ‖s y‖

theorem isNonzero_of_tendsto {p : ℝ} (hu : ∀ᶠ y in 𝓝[cone Γ] x, ‖u y‖ = 1)
    (h : Filter.Tendsto (fun y => ⟪u y, s y⟫) (𝓝[cone Γ] x) (𝓝 p)) (hp : p ≠ 0) :
    IsNonzero Γ s x := by
  refine ⟨|p| / 2, by positivity, ?_⟩
  filter_upwards [hu, h.abs.eventually_const_le (half_lt_self (abs_pos.2 hp))] with y h1 h2
  have h3 := abs_real_inner_le_norm (u y) (s y)
  rw [h1, one_mul] at h3
  exact h2.trans h3

/-- **A combination with fewer zeros.**  After adding a multiple of `χ e` and one of `χ f` there are
no zeros at the points of the link and the arc where `χ` is not zero, and no new ones. -/
theorem exists_isNonzero (hA : ∀ a, ∀ x ∈ Γ.complement, (A a x).re = 0)
    (hA' : ∀ a, ∀ x ∈ Γ.complement, (A' a x).re = 0)
    (hs : ∀ x ∈ Γ.singularSet, IsCombination Γ A A' s x) {e f : ℍ[ℝ] → ℍ[ℝ]}
    (h : IsIntertwinerPair (radialForm A) (radialForm A') (conePart Γ x r) e f) {χ : ℍ[ℝ] → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχx : tsupport χ ⊆ ball x r) : ∃ t,
      (∀ x ∈ Γ.singularSet, IsCombination Γ A A' t x) ∧
      ∀ x ∈ Γ.singularSet, χ x ≠ 0 ∨ IsNonzero Γ s x → IsNonzero Γ t x := by
  have hmem {z} (hz : χ z ≠ 0) : z ∈ ball x r := hχx (subset_tsupport χ hz)
  -- the coefficients for which there is a zero at `z`
  let φ (z : ℍ[ℝ]) : ℝ × ℝ := (-extendFrom (cone Γ) (fun y => ⟪e y, s y⟫) z / χ z,
    -extendFrom (cone Γ) (fun y => ⟪f y, s y⟫) z / χ z)
  have hinner {u} (hu : IsIntertwiner (radialForm A) (radialForm A') (conePart Γ x r) u) {z}
      (hz : z ∈ Γ.singularSet) (hzx : z ∈ ball x r) :
      ContDiffAt ℝ ∞ (extendFrom (cone Γ) fun y => ⟪u y, s y⟫) z ∧
        Filter.Tendsto (fun y => ⟪u y, s y⟫) (𝓝[cone Γ] z)
          (𝓝 (extendFrom (cone Γ) (fun y => ⟪u y, s y⟫) z)) := by
    obtain ⟨r', hr', h, hh, hus⟩ := IsCombination.exists_inner hA hA'
      (by simpa using isCombination_smul hu hzx (contDiff_const (c := 1))) (hs z hz)
    have h1 := extendFrom_cone_eqOn hh.continuousOn hus
    have h2 := hh.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr'))
    refine ⟨h2.congr_of_eventuallyEq (Filter.eventually_of_mem (ball_mem_nhds z hr') h1), ?_⟩
    rw [h1 (mem_ball_self hr')]
    exact (h2.continuousAt.mono_left nhdsWithin_le_nhds).congr' (Filter.eventually_of_mem
      (mem_nhdsWithin_cone (mem_ball_self hr')) fun _ hy => (hus _ hy).symm)
  obtain ⟨⟨a, b⟩, -, hab⟩ : ∃ p ∈ univ, p ∈ (φ '' (Γ.singularSet ∩ {z | χ z ≠ 0}))ᶜ := by
    refine (dense_compl_of_dimH_lt_finrank ?_).inter_open_nonempty univ isOpen_univ ⟨0, trivial⟩
    refine (dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans_lt
      (((dimH_mono inter_subset_left).trans dimH_singularSet_le).trans_lt ?_)
    · have h1 := (hinner h.left hz.1 (hmem hz.2)).1.neg.div hχ.contDiffAt hz.2
      have h2 := (hinner h.right hz.1 (hmem hz.2)).1.neg.div hχ.contDiffAt hz.2
      obtain ⟨K, t, ht, hK⟩ := ((h1.prodMk h2).of_le (by simp)).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    · simp
  refine ⟨fun y => s y + ((χ y * a) • e y + (χ y * b) • f y), fun z hz => ?_, fun z hz h0 => ?_⟩
  · by_cases hzx : z ∈ ball x r
    · exact (hs z hz).add ((isCombination_smul h.left hzx (hχ.mul contDiff_const)).add
        (isCombination_smul h.right hzx (hχ.mul contDiff_const)))
    · refine (hs z hz).congr (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hzx (hχx h)] with y hy
      simp [hy]
  by_cases hz0 : χ z = 0
  · obtain ⟨δ, hδ, h1⟩ := h0.resolve_left (not_not.2 hz0)
    have h2 : Filter.Tendsto (fun y => |χ y| * (|a| + |b|)) (𝓝[cone Γ] z) (𝓝 0) := by
      have h3 : Filter.Tendsto (fun y => |χ y| * (|a| + |b|)) (𝓝 z) (𝓝 (|χ z| * (|a| + |b|))) :=
        (hχ.continuous.abs.mul continuous_const).continuousAt
      rw [hz0, abs_zero, zero_mul] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    filter_upwards [h1, h2.eventually_le_const (half_pos hδ), self_mem_nhdsWithin] with y h1 h2 hy
    have h3 : ‖(χ y * a) • e y + (χ y * b) • f y‖ ≤ |χ y| * (|a| + |b|) := by
      by_cases hy0 : χ y = 0
      · simp [hy0]
      · have hy1 : y ∈ conePart Γ x r := ⟨hmem hy0, hy⟩
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, h.norm_left hy1, h.norm_right hy1, mul_one, mul_one, norm_mul,
          norm_mul, mul_add]
        rfl
    linarith [norm_sub_le_norm_add (s y) ((χ y * a) • e y + (χ y * b) • f y)]
  · have hzx := hmem hz0
    have hev := mem_nhdsWithin_cone (Γ := Γ) hzx
    have h1 : Filter.Tendsto (fun y => χ y) (𝓝[cone Γ] z) (𝓝 (χ z)) :=
      hχ.continuous.continuousAt.mono_left nhdsWithin_le_nhds
    have h2 := ((hinner h.left hz hzx).2.add (h1.mul_const a)).congr' (Filter.eventually_of_mem hev
      fun y hy => show _ = ⟪e y, s y + ((χ y * a) • e y + (χ y * b) • f y)⟫ by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          h.inner_eq_zero hy, real_inner_self_eq_norm_sq, h.norm_left hy]
        ring)
    have h3 := ((hinner h.right hz hzx).2.add (h1.mul_const b)).congr' (Filter.eventually_of_mem hev
      fun y hy => show _ = ⟪f y, s y + ((χ y * a) • e y + (χ y * b) • f y)⟫ by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_comm (e y), h.inner_eq_zero hy, real_inner_self_eq_norm_sq, h.norm_right hy]
        ring)
    by_cases h4 : extendFrom (cone Γ) (fun y => ⟪e y, s y⟫) z + χ z * a = 0
    · refine isNonzero_of_tendsto (Filter.eventually_of_mem hev fun y hy => h.norm_right hy) h3
        fun h5 => hab ⟨z, ⟨hz, hz0⟩, Prod.ext ?_ ?_⟩
      · exact (div_eq_iff hz0).2 (by linarith)
      · exact (div_eq_iff hz0).2 (by linarith)
    · exact isNonzero_of_tendsto (Filter.eventually_of_mem hev fun y hy => h.norm_left hy) h2 h4

theorem IsCombination.exists_contDiffOn (h : IsCombination Γ A A' s x) :
    ∃ r > 0, ContDiffOn ℝ ∞ s (conePart Γ x r) := by
  obtain ⟨r, hr, ι, _, c, u, hc, hu, hs⟩ := h
  exact ⟨r, hr, (ContDiffOn.sum fun i _ => ((hc i).mono fun _ hy => hy.1).smul
    (hu i).contDiffOn).congr hs⟩

/-- **Combinations without zeros** can be divided by their norm. -/
theorem IsCombination.normalize (hA : ∀ a, ∀ x ∈ Γ.complement, (A a x).re = 0)
    (hA' : ∀ a, ∀ x ∈ Γ.complement, (A' a x).re = 0) (h : IsCombination Γ A A' s x)
    (h0 : IsNonzero Γ s x) : IsCombination Γ A A' (fun y => ‖s y‖⁻¹ • s y) x := by
  obtain ⟨r', hr', h', hh, hs'⟩ := h.exists_inner hA hA' h
  obtain ⟨r, hr, ι, _, c, u, hc, hu, hs⟩ := h
  obtain ⟨δ, hδ, h1⟩ := h0
  have h2 := hh.continuousOn.continuousAt (ball_mem_nhds x hr')
  have hx : 0 < h' x := by
    have : (𝓝[cone Γ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (dense_cone (Γ := Γ) x)
    refine (pow_pos hδ 2).trans_le (ge_of_tendsto
      (h2.mono_left (nhdsWithin_le_nhds (s := cone Γ))) ?_)
    filter_upwards [h1, mem_nhdsWithin_cone (mem_ball_self hr')] with y h3 h4
    rw [← hs' y h4, real_inner_self_eq_norm_sq]
    gcongr
  obtain ⟨r'', hr'', h3⟩ := Metric.mem_nhds_iff.1 (h2.eventually (lt_mem_nhds hx))
  have h4 : ball x (min r (min r' r'')) ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  have h5 : ball x (min r (min r' r'')) ⊆ ball x r' :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have h6 : ball x (min r (min r' r'')) ⊆ ball x r'' :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨_, lt_min hr (lt_min hr' hr''), ι, inferInstance, fun i y => (√(h' y))⁻¹ * c i y, u,
    fun i => ?_, fun i => (hu i).mono (conePart_mono h4), fun y hy => ?_⟩
  · have h7 := (hh.mono h5).sqrt fun y hy => ne_of_gt (h3 (h6 hy))
    exact (h7.inv fun y hy => (Real.sqrt_pos.2 (h3 (h6 hy))).ne').mul ((hc i).mono h4)
  · simp only [← hs' y (conePart_mono h5 hy), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), mul_smul, ← Finset.smul_sum, ← hs y (conePart_mono h4 hy)]

end FurtherProofs.InstantonKnot.Model
