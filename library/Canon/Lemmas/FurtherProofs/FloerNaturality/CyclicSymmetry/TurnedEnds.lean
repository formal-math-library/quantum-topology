/-
The ends of a family over the triangle with moved coordinates.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniformCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.ParameterFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexParameter
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Translates
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedFamily

/-!
# The ends of a family with moved coordinates

When the coordinates of a family over the triangle are moved deeper and deeper in the ends, the
moved coordinates tend to the coordinates of the strip, uniformly.  So the changed families tend to
the family uniformly over the triangle without vertices, and at each vertex to its path.

## Main definitions

* `FurtherProofs.FloerNaturality.endParameter`: the parameter of the moved coordinate.

## Main results

* `FurtherProofs.FloerNaturality.endAbscissa_stripMap`: the moved coordinate in the strip.
* `FurtherProofs.FloerNaturality.exists_abs_endAbscissa_sub_le`: it tends to that of the strip.
* `FurtherProofs.FloerNaturality.comeTogether_moveEnds`: the uniform convergence.
* `FurtherProofs.FloerNaturality.tendstoPath_of_comeTogether`: the path at a vertex.
-/

open Complex Filter Set Metric FloerAnalysis HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold Topology Real ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The parameter by which the abscissa is moved at the height `t`, beyond the depth `T`. -/
def endParameter (T t : ℝ) : ℝ := Real.smoothTransition (-t - T) * Real.exp (π * t)

variable {T : ℝ} {k : Fin 3}

/-- The parameter is small. -/
theorem abs_mul_endParameter_le (k : Fin 3) (T t : ℝ) :
    |vertexMove k * endParameter T t| ≤ Real.exp (-(π * T)) := by
  have h0 : 0 ≤ endParameter T t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg h0]
  refine (mul_le_of_le_one_left h0 (abs_vertexMove_le k)).trans ?_
  rcases le_or_gt (-t - T) 0 with h | h
  · rw [endParameter, Real.smoothTransition.zero_of_nonpos h, zero_mul]
    exact (Real.exp_pos _).le
  · refine (mul_le_of_le_one_left (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans
      (Real.exp_le_exp.2 ?_)
    nlinarith [Real.pi_pos]

/-- The moved coordinate in the strip. -/
theorem endAbscissa_stripMap (k : Fin 3) (T : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    endAbscissa T k ((vertexTurn k)⁻¹ * stripMap (s + t * I)) =
      movedPathAbscissa (vertexMove k * endParameter T t) s := by
  have h0 : vertexTurn k ≠ 0 := norm_pos_iff.1 (by rw [norm_vertexTurn]; exact one_pos)
  rw [endAbscissa, vertexDepth_inv_mul_stripMap k (by simpa using hs), mul_inv_cancel_left₀ h0,
    vertexCoordinate_stripMap _ hs, endParameter, mul_assoc]
  simp

/-- Small parameters move the abscissa little. -/
theorem exists_abs_movedPathAbscissa_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u, |u| ≤ δ → ∀ s ∈ Icc (0 : ℝ) 1, |movedPathAbscissa u s - s| ≤ ε := by
  have hc : ContinuousOn (fun a : ℝ × ℝ => movedPathAbscissa a.1 a.2)
      (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (0 : ℝ) 1) :=
    contDiffOn_movedPathAbscissa.continuousOn.mono (prod_mono
      (Icc_subset_Ioo (by norm_num) (by norm_num)) subset_rfl)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun u hu s hs => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by constructor <;> norm_num
  have hd := h (u, s) ⟨abs_le.1 (hu.trans (min_le_right _ _)), hs⟩ (0, s) ⟨h0, hs⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_0_eq_abs]
    exact (hu.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  rw [movedPathAbscissa_zero hs, Real.dist_eq] at hd
  exact hd.le

/-- **The moved coordinates** tend to the coordinates of the strip, uniformly. -/
theorem exists_abs_endAbscissa_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ k, ∀ z ∈ puncturedTriangle,
      |endAbscissa T k z - stripCoordinate (vertexTurn k * z)| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_abs_movedPathAbscissa_sub_le hε
  have hlim : Tendsto (fun T : ℝ => Real.exp (-(π * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim.eventually_le_const hδ)
  refine ⟨max T₀ 0, fun T hT k z hz => ?_⟩
  rcases le_or_gt (vertexDepth k z) T with hd | hd
  · rw [endAbscissa_eq hd, sub_self, abs_zero]
    exact hε.le
  obtain ⟨hn, h₁⟩ := vertexTurn_mul k hz
  have h₂ : vertexTurn k * z ≠ I := fun h => by
    rw [vertexDepth, h] at hd
    simp [stripTime] at hd
    linarith [le_max_right T₀ 0]
  have h0 : vertexTurn k ≠ 0 := norm_pos_iff.1 (by rw [norm_vertexTurn]; exact one_pos)
  set w := stripInv (vertexTurn k * z)
  have hw : w.re ∈ Icc (0 : ℝ) 1 := StripDisc.re_stripInv_mem (mem_closedBall_zero_iff.2 hn)
  have hz' : z = (vertexTurn k)⁻¹ * stripMap (w.re + w.im * I) := by
    rw [re_add_im, StripDisc.stripMap_stripInv h₂ h₁, inv_mul_cancel_left₀ h0]
  have hs : stripCoordinate (stripMap ((w.re : ℂ) + w.im * I)) = w.re := by
    simpa [discChart] using stripCoordinate_inv_mul_discChart (r := 1) norm_one
      (w := (w.re : ℂ) + w.im * I) (by simpa using hw)
  rw [hz', endAbscissa_stripMap k T hw, mul_inv_cancel_left₀ h0, hs]
  exact h _ ((abs_mul_endParameter_le k T _).trans (hT₀ T ((le_max_left _ _).trans hT))) _ hw

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
/-- The slices of a smooth function at near parameters are close with one derivative. -/
theorem exists_slice_close {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E}
    (hO : IsOpen O) {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ O)) {C : Set E}
    (hC : IsCompact C) (hCO : C ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s - s'| ≤ δ → ∀ y ∈ C,
      ‖g (s, y) - g (s', y)‖ ≤ ε ∧
      ‖fderiv ℝ (fun y => g (s, y)) y - fderiv ℝ (fun y => g (s', y)) y‖ ≤ ε := by
  have hslice : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ O, fderiv ℝ (fun y => g (q.1, y)) q.2 =
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ O) q).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun q hq =>
    ((((hg.differentiableOn (by simp)) _ hq).hasFDerivWithinAt.comp q.2
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt (s := O))
      (show MapsTo (Prod.mk q.1) O (Icc (0 : ℝ) 1 ×ˢ O) from fun _ hv => ⟨hq.1, hv⟩)).hasFDerivAt
        (hO.mem_nhds hq.2)).fderiv
  have hc : ContinuousOn (fun q : ℝ × E => (g q,
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ O) q).comp (ContinuousLinearMap.inr ℝ ℝ E)))
      (Icc (0 : ℝ) 1 ×ˢ C) :=
    (hg.continuousOn.prodMk ((hg.continuousOn_fderivWithin
      ((uniqueDiffOn_Icc zero_lt_one).prod hO.uniqueDiffOn) (by simp)).clm_comp
        continuousOn_const)).mono (prod_mono subset_rfl hCO)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hC).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ / 2, half_pos hδ, fun s hs s' hs' hss y hy => ?_⟩
  have hd := h (s, y) ⟨hs, hy⟩ (s', y) ⟨hs', hy⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    exact hss.trans_lt (half_lt_self hδ))
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, ← hslice (s, y) ⟨hs, hCO hy⟩,
    ← hslice (s', y) ⟨hs', hCO hy⟩] at hd
  exact ⟨hd.1.le, hd.2.le⟩

/-- **Uniform convergence.**  A family over the triangle with coordinates moved deeper and deeper
tends to the family, uniformly over the triangle without vertices. -/
theorem comeTogether_moveEnds {P : Fin 3 → EndomorphismPath 𝓘(ℝ, E) X}
    {K : EndomorphismFamily 𝓘(ℝ, E) X} {R : ℝ} (hR : 1 ≤ R)
    (hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, E) (P k))
    (hK : ∀ k, ∀ z ∈ puncturedTriangle, R < vertexDepth k z →
      K z = P k (stripCoordinate (vertexTurn k * z)))
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ} (hτ : Tendsto τ l atTop) :
    FurtherTheory.FloerNaturality.ComeTogether (l ×ˢ 𝓟 puncturedTriangle)
      (fun q => moveEnds (τ q.1) P K q.2) fun q => K q.2 := by
  intro x₀ C hC hCt ε hε
  choose δ hδ h using fun k => exists_slice_close (isOpen_extChartAt_target x₀)
    ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 (hP k)).2 x₀) hC hCt hε
  choose T₀ hT₀ using fun k => exists_abs_endAbscissa_sub_le (hδ k)
  refine eventually_prod_principal_iff.2 ?_
  filter_upwards [hτ.eventually_ge_atTop R, eventually_all.2 fun k => hτ.eventually_ge_atTop (T₀ k)]
    with i hi hi' z hz y hy
  by_cases hd : ∃ k, R < vertexDepth k z
  · obtain ⟨k, hk⟩ := hd
    have hs : stripCoordinate (vertexTurn k * z) ∈ Icc (0 : ℝ) 1 := by
      rw [← endAbscissa_eq (T := vertexDepth k z) le_rfl]
      exact endAbscissa_mem _ k hz
    have key : ∀ A B : EndomorphismField 𝓘(ℝ, E) X, A = P k (endAbscissa (τ i) k z) →
        B = P k (stripCoordinate (vertexTurn k * z)) →
        ‖coefficients (fun _ => A) x₀ (0, y) - coefficients (fun _ => B) x₀ (0, y)‖ ≤ ε ∧
        ‖fderiv ℝ (fun y => coefficients (fun _ => A) x₀ (0, y)) y -
          fderiv ℝ (fun y => coefficients (fun _ => B) x₀ (0, y)) y‖ ≤ ε := by
      rintro _ _ rfl rfl
      exact h k _ (endAbscissa_mem _ k hz) _ hs (hT₀ k _ (hi' k) k z hz) y hy
    exact key _ _ (moveEnds_eq_path hR hi hK hz hk) (hK k z hz hk)
  · push Not at hd
    have he : moveEnds (τ i) P K z = K z := moveEnds_eq_self fun k => (hd k).trans hi
    simp only [he, sub_self]
    exact ⟨norm_zero.trans_le hε.le, ContinuousLinearMap.opNorm_zero.trans_le hε.le⟩

/-- **A path at a vertex.**  Families over the triangle that converge uniformly to one that at a
vertex is a path tend to this path there. -/
theorem tendstoPath_of_comeTogether {F : ℕ → EndomorphismFamily 𝓘(ℝ, E) X}
    {K : EndomorphismFamily 𝓘(ℝ, E) X} {P : EndomorphismPath 𝓘(ℝ, E) X}
    (hP : IsAlmostComplexPath 𝓘(ℝ, E) P)
    (hF : FurtherTheory.FloerNaturality.ComeTogether (atTop ×ˢ 𝓟 puncturedTriangle)
      (fun q => F q.1 q.2) fun q => K q.2) {r : ℂ} {σ R : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, R < σ * t →
      discChart r (s + t * I) ∈ puncturedTriangle ∧ K (discChart r (s + t * I)) = P s) :
    TendstoPath σ (fun n p => F n (discChart r (p.1 + p.2 * I))) P := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  intro x s hs y hy
  have hy' : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by simpa using hy
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds hy'
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ho
  have hc : ContinuousAt (fun y => coefficients (fun _ => P s) x (0, y)) y :=
    (((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hP).2 x).continuousOn.comp
      (Continuous.prodMk_right s).continuousOn fun _ h => ⟨hs, h⟩).continuousAt ho
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := eventually_prod_principal_iff.1
    (hF x _ (isCompact_closedBall y δ) hsub (ε / 2) (half_pos hε))
  have h2 : ∀ᶠ t in comap (σ * ·) atTop, R < σ * t := tendsto_comap.eventually_gt_atTop R
  have h3 : ∀ᶠ y' in 𝓝 y, y' ∈ closedBall y δ := closedBall_mem_nhds y hδ
  filter_upwards [(h1.prod_mk h2).prod_mk
    (h3.and (Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)))] with p ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨hz, he⟩ := hK s hs p.1.2 h2
  have h5 := (h1 _ hz p.2 h3).1
  rw [he, ← dist_eq_norm] at h5
  rw [chartCoeff_chartAt_parameter (F p.1.1)
    (fun p : ℝ × ℝ => discChart r (p.1 + p.2 * I)) x (s, p.1.2) p.2,
    chartCoeff_chartAt_parameter (fun s => P s) Prod.fst x (s, 0) y]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h5 h4).trans_eq (add_halves ε))

end Fields

end FurtherProofs.FloerNaturality
