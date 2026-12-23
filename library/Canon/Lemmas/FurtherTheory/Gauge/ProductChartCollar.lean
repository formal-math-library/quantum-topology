/-
Product charts at the boundary glue to a collar.
-/
import Canon.Gauge.NahmPole.Chart
import Canon.Lemmas.Gauge.NahmPole.OrientedChange
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Product charts glue to a collar

Near the boundary two product charts have the same normal coordinate, and their change of
coordinates is `(x, y) ↦ (f(x), y)`.  Hence on a compact manifold that is a product near its
boundary the vertical lines of product charts make up one collar `Y × [0, δ)`.

## Main results

* `FurtherTheory.NahmPole.exists_change_eq`: the change of two product charts near the boundary.
* `FurtherTheory.NahmPole.exists_collar`: the collar.
-/

open Set Filter Module Function KapustinWitten
open scoped Manifold ContDiff Bundle Topology Matrix

noncomputable section

namespace FurtherTheory.NahmPole

/-- The points of a vertical segment are as near a boundary point as its top. -/
theorem dist_update_le {z z₀ : Coord} (h₀ : z₀ 3 = 0) {t : ℝ} (ht : t ∈ Icc 0 (z 3)) :
    dist (update z 3 t) z₀ ≤ dist z z₀ := by
  refine (dist_pi_le_iff dist_nonneg).2 fun μ => le_trans ?_ (dist_le_pi_dist z z₀ μ)
  rcases eq_or_ne μ 3 with rfl | h
  · rw [update_self, Real.dist_eq, Real.dist_eq, h₀, sub_zero, sub_zero, abs_of_nonneg ht.1,
      abs_of_nonneg (ht.1.trans ht.2)]
    exact ht.2
  · rw [update_of_ne h]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The derivative of the parametrisation of a chart is injective, at `y = 0` too. -/
theorem injective_mfderivWithin_param (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) :
    Injective (fun v : Coord => (mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z v :
      EuclideanSpace ℝ (Fin 4))) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Coord) (domain φ) z :=
    (uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt
  have h1 := mfderivWithin_comp (I := 𝓘(ℝ, Coord)) (I' := 𝓡∂ 4) (I'' := 𝓘(ℝ, Coord)) z
    ((contMDiffOn_coords hφ _ (param_mem_source hz)).mdifferentiableWithinAt (by simp))
    ((contMDiffOn_param hφ z hz).mdifferentiableWithinAt (by simp))
    (fun w hw => param_mem_source hw) hu
  have h2 : mfderivWithin 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) (coords φ ∘ param φ) (domain φ) z =
      ContinuousLinearMap.id ℝ Coord := by
    rw [mfderivWithin_eq_fderivWithin]
    exact (fderivWithin_congr (f := id) (fun w hw => coords_param hw) (coords_param hz)).trans
      (fderivWithin_id (uniqueDiffOn_domain φ z hz))
  rw [h2] at h1
  intro v w hvw
  have hv := congrArg (fun L : Coord →L[ℝ] Coord => L v) h1
  have hw := congrArg (fun L : Coord →L[ℝ] Coord => L w) h1
  exact hv.trans ((congrArg _ hvw).trans hw.symm)

/-- A tangential combination of coordinate vectors has non-negative square, and vanishes only
with its coefficients. -/
theorem tangential_square (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (c : Fin 3 → ℝ) :
    0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, c a * c b * gram g φ z a.castSucc b.castSucc ∧
      (∑ a : Fin 3, ∑ b : Fin 3, c a * c b * gram g φ z a.castSucc b.castSucc = 0 → c = 0) := by
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := g.inner (param φ z)
  let L : Coord →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z
  set u : Coord := ∑ a : Fin 3, c a • Pi.single a.castSucc (1 : ℝ) with hu
  have hG : ∀ μ ν, gram g φ z μ ν = B (L (Pi.single μ 1)) (L (Pi.single ν 1)) := fun _ _ => rfl
  have hS : B (L u) (L u) =
      ∑ a : Fin 3, ∑ b : Fin 3, c a * c b * gram g φ z a.castSucc b.castSucc := by
    simp only [hu, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hG,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → 0 < B v v := g.pos (param φ z)
  rw [← hS]
  refine ⟨?_, fun h => ?_⟩
  · rcases eq_or_ne (L u) 0 with h | h
    · rw [h, map_zero]
    · exact (hpos _ h).le
  · have hLu : L u = 0 := by_contra fun h' => (hpos _ h').ne' h
    have h0 : u = 0 := injective_mfderivWithin_param hφ hz (hLu.trans (map_zero L).symm)
    funext a
    simpa [hu, Pi.single_apply, Finset.sum_apply] using congrFun h0 a.castSucc

/-- The normal vector of one product chart in the other has unit length. -/
theorem normal_eq_one (hφ : IsProductChart g φ) (hψ : IsProductChart g ψ) {z : Coord}
    (hz : z ∈ domain φ) (hzψ : param φ z ∈ ψ.source) :
    chartJacobian φ ψ z 3 3 ^ 2 + ∑ a : Fin 3, ∑ b : Fin 3,
      chartJacobian φ ψ z 3 a.castSucc * chartJacobian φ ψ z 3 b.castSucc *
        gram g ψ (coords ψ (param φ z)) a.castSucc b.castSucc = 1 := by
  have hz' := coords_mem_domain hzψ
  have h33 := (hψ.2.1 _ hz').1
  have ha3 := (hψ.2.1 _ hz').2
  have h3a : ∀ a : Fin 3, gram g ψ (coords ψ (param φ z)) 3 a.castSucc = 0 := fun a =>
    (g.symm _ _ _).trans (ha3 a)
  have h := (hφ.2.1 z hz).1
  rw [gram_eq_mul g hφ.1 hψ.1 hz hzψ] at h
  have e : Fin.last 3 = (3 : Fin 4) := rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_castSucc (n := 3), e, h33, ha3,
    h3a, mul_zero, mul_one, add_zero, Finset.sum_const_zero, zero_add] at h
  refine Eq.trans ?_ h
  rw [add_comm, sq]
  refine congrArg (· + _) ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Along a vertical segment in an overlap the change of coordinates has the normal vector as
derivative. -/
theorem hasDerivWithinAt_change (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} {b : ℝ}
    (hseg : ∀ t ∈ Icc 0 b, update z 3 t ∈ domain φ ∩ param φ ⁻¹' ψ.source) {t : ℝ}
    (ht : t ∈ Icc 0 b) (μ : Fin 4) :
    HasDerivWithinAt (fun s => coords ψ (param φ (update z 3 s)) μ)
      (chartJacobian φ ψ (update z 3 t) 3 μ) (Icc 0 b) t := by
  have hT := ((contDiffOn_coords_param hφ hψ) _ (hseg t ht)).differentiableWithinAt (by simp)
  exact hasDerivWithinAt_pi.1
    (hT.hasFDerivWithinAt.comp_hasDerivWithinAt t (hasDerivAt_update z 3 t).hasDerivWithinAt
      fun s hs => hseg s hs) μ

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The points with vanishing normal coordinate in a chart have it in every chart. -/
theorem normal_eq_zero [IsManifold (𝓡∂ 4) ∞ W] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ ∩ param φ ⁻¹' ψ.source) (h3 : z 3 = 0) : coords ψ (param φ z) 3 = 0 :=
  le_antisymm (le_of_not_gt fun h => h3.not_gt ((coords_param_pos_iff hφ hψ hz.1 hz.2).1 h))
    (nonneg_of_mem_domain (coords_mem_domain hz.2))

/-- A vertical segment of a product chart bounds the normal coordinate of another. -/
theorem normal_le (hφ : IsProductChart g φ) (hψ : IsProductChart g ψ) {z : Coord}
    (hy : 0 ≤ z 3)
    (hseg : ∀ t ∈ Icc 0 (z 3), update z 3 t ∈ domain φ ∩ param φ ⁻¹' ψ.source) :
    coords ψ (param φ z) 3 ≤ z 3 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 1)
    (fun t ht => hasDerivWithinAt_change hφ.1 hψ.1 hseg ht 3) (fun t ht => ?_) _
    (right_mem_Icc.2 hy)
  · rw [update_eq_self, normal_eq_zero hφ.1 hψ.1 (hseg 0 (left_mem_Icc.2 hy)) (update_self ..),
      sub_zero, sub_zero, one_mul] at h
    exact (le_abs_self _).trans h
  · have hm := hseg t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one, ← sq]
    linarith [normal_eq_one hφ hψ hm.1 hm.2,
      (tangential_square (g := g) hψ.1 (coords_mem_domain hm.2)
        fun a => chartJacobian φ ψ (update z 3 t) 3 a.castSucc).1]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A half-ball about a point of an overlap lies in it. -/
theorem exists_halfBall_subset (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z₀ : Coord}
    (h : z₀ ∈ domain φ ∩ param φ ⁻¹' ψ.source) :
    ∃ ε > 0, Metric.ball z₀ ε ∩ {z | 0 ≤ z 3} ⊆ domain φ ∩ param φ ⁻¹' ψ.source := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hm := overlap_mem_nhdsWithin hφ h.1 h.2
  rw [hUe, inter_comm U, nhdsWithin_inter_of_mem'] at hm
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hm
    exact ⟨ε, hε, by rw [hUe, inter_comm U]; exact hsub⟩
  · exact mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hUe ▸ h.1).1)

/-- **The change of two product charts near the boundary is `(x, y) ↦ (f(x), y)`.** -/
theorem exists_change_eq (hφ : IsProductChart g φ) (hψ : IsProductChart g ψ) {z₀ : Coord}
    (h₀ : z₀ ∈ domain φ ∩ param φ ⁻¹' ψ.source) (h3 : z₀ 3 = 0) :
    ∃ ε > 0, ∀ z : Coord, 0 ≤ z 3 → dist z z₀ < ε →
      z ∈ domain φ ∩ param φ ⁻¹' ψ.source ∧
        coords ψ (param φ z) = update (coords ψ (param φ (update z 3 0))) 3 (z 3) := by
  set w₀ := coords ψ (param φ z₀) with hw₀
  have hw : w₀ ∈ domain ψ ∩ param ψ ⁻¹' φ.source := by
    refine ⟨coords_mem_domain h₀.2, ?_⟩
    rw [mem_preimage, hw₀, param_coords h₀.2]
    exact param_mem_source h₀.1
  have hw3 : w₀ 3 = 0 := normal_eq_zero hφ.1 hψ.1 h₀ h3
  obtain ⟨ε₁, hε₁, hsub₁⟩ := exists_halfBall_subset hφ.1 h₀
  obtain ⟨ε₂, hε₂, hsub₂⟩ := exists_halfBall_subset hψ.1 hw
  have hcont := ((contDiffOn_coords_param hφ.1 hψ.1).continuousOn z₀ h₀)
  obtain ⟨ε₃, hε₃, hclose⟩ := Metric.continuousWithinAt_iff.1 hcont ε₂ hε₂
  refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, ?_⟩
  set Z : Set Coord := Metric.ball z₀ (min ε₁ ε₃) ∩ {z | 0 ≤ z 3} with hZ
  have hZO : Z ⊆ domain φ ∩ param φ ⁻¹' ψ.source := fun z hz =>
    hsub₁ ⟨(Metric.mem_ball.1 hz.1).trans_le (min_le_left _ _), hz.2⟩
  have hsegZ : ∀ z ∈ Z, ∀ t ∈ Icc 0 (z 3), update z 3 t ∈ Z := fun z hz t ht =>
    ⟨(dist_update_le h3 ht).trans_lt hz.1, by simpa using ht.1⟩
  have heq : ∀ z ∈ Z, coords ψ (param φ z) 3 = z 3 := by
    intro z hz
    have hzO := hZO hz
    set w := coords ψ (param φ z) with hwz
    have hwd : dist w w₀ < ε₂ :=
      hclose hzO ((Metric.mem_ball.1 hz.1).trans_le (min_le_right _ _))
    refine le_antisymm (normal_le hφ hψ hz.2 fun t ht => hZO (hsegZ z hz t ht)) ?_
    have h := normal_le hψ hφ (z := w) (nonneg_of_mem_domain (coords_mem_domain hzO.2))
      fun t ht => hsub₂ ⟨(dist_update_le hw3 ht).trans_lt hwd, by simpa using ht.1⟩
    rwa [hwz, param_coords hzO.2, coords_param hzO.1] at h
  intro z hz3 hzd
  have hz : z ∈ Z := ⟨hzd, hz3⟩
  refine ⟨hZO hz, funext fun μ => ?_⟩
  rcases eq_or_ne μ 3 with rfl | hμ
  · rw [update_self, heq z hz]
  rw [update_of_ne hμ]
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hμ
  have hseg : ∀ t ∈ Icc 0 (z 3), update z 3 t ∈ domain φ ∩ param φ ⁻¹' ψ.source :=
    fun t ht => hZO (hsegZ z hz t ht)
  have hflat : ∀ t ∈ Ico 0 (z 3), chartJacobian φ ψ (update z 3 t) 3 a.castSucc = 0 := by
    intro t ht
    have ht' : t ∈ Icc 0 (z 3) := Ico_subset_Icc_self ht
    have h1 := hasDerivWithinAt_change hφ.1 hψ.1 hseg ht' 3
    have h2 : HasDerivWithinAt (fun s => coords ψ (param φ (update z 3 s)) 3) 1
        (Icc 0 (z 3)) t :=
      (hasDerivWithinAt_id t _).congr (fun s hs => by
        rw [heq _ (hsegZ z hz s hs), update_self, id_eq])
        (by rw [heq _ (hsegZ z hz t ht'), update_self, id_eq])
    have hJ := (uniqueDiffOn_Icc (ht.1.trans_lt ht.2) t ht').eq_deriv _ h1 h2
    have hm := hseg t ht'
    have hn := normal_eq_one hφ hψ hm.1 hm.2
    rw [hJ, one_pow, add_eq_left] at hn
    exact congrFun ((tangential_square hψ.1 (coords_mem_domain hm.2) _).2 hn) a
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (fun t ht => hasDerivWithinAt_change hφ.1 hψ.1 hseg ht a.castSucc)
    (fun t ht => by rw [hflat t ht, norm_zero]) _ (right_mem_Icc.2 hz3)
  rwa [update_eq_self, zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-- The coordinates of a boundary point have `y = 0`. -/
theorem coords_normal_eq_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {x : W}
    (hx : x ∈ φ.source) (hb : x ∈ (𝓡∂ 4).boundary W) : coords φ x 3 = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (nonneg_of_mem_domain (coords_mem_domain hx))
  have h' := (param_mem_interior_iff hφ (coords_mem_domain hx)).2 h
  rw [param_coords hx, ← ModelWithCorners.compl_boundary] at h'
  exact h' hb

/-- The point of coordinates with `y = 0` is a boundary point. -/
theorem param_mem_boundary (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (h : z 3 = 0) : param φ z ∈ (𝓡∂ 4).boundary W := by
  rw [← ModelWithCorners.compl_interior]
  exact fun hi => h.not_gt ((param_mem_interior_iff hφ hz).1 hi)

/-- The vertical line of a chart through a point. -/
def line (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (q : W) (t : ℝ) : W :=
  param φ (update (coords φ q) 3 t)

/-- Near a boundary point of both charts the vertical lines of two product charts agree. -/
theorem eventually_line_eq (hφ : IsProductChart g φ) (hψ : IsProductChart g ψ) {a : W}
    (ha : a ∈ (𝓡∂ 4).boundary W) (haφ : a ∈ φ.source) (haψ : a ∈ ψ.source) :
    ∀ᶠ p : ℝ × W in 𝓝 (0, a), p.2 ∈ (𝓡∂ 4).boundary W → 0 ≤ p.1 →
      line φ p.2 p.1 = line ψ p.2 p.1 := by
  have ha3 := coords_normal_eq_zero hφ.1 haφ ha
  obtain ⟨ε, hε, hch⟩ := exists_change_eq hφ hψ
    (show coords φ a ∈ domain φ ∩ param φ ⁻¹' ψ.source from
      ⟨coords_mem_domain haφ, by rw [mem_preimage, param_coords haφ]; exact haψ⟩) ha3
  have hc : ContinuousAt (fun p : ℝ × W => update (coords φ p.2) 3 p.1) (0, a) :=
    ((((contMDiffOn_coords hφ.1).continuousOn).continuousAt
      (φ.open_source.mem_nhds haφ)).comp' continuous_snd.continuousAt).update 3
      continuous_fst.continuousAt
  have h0 : update (coords φ a) 3 (0 : ℝ) = coords φ a := by rw [← ha3, update_eq_self]
  filter_upwards [hc.preimage_mem_nhds (by
      show Metric.ball (coords φ a) ε ∈ 𝓝 (update (coords φ (0, a).2) 3 (0, a).1)
      rw [h0]; exact Metric.ball_mem_nhds _ hε),
    continuous_snd.continuousAt.preimage_mem_nhds
      ((φ.open_source.inter ψ.open_source).mem_nhds ⟨haφ, haψ⟩)] with p hp hps hb ht
  obtain ⟨hz, he⟩ := hch (update (coords φ p.2) 3 p.1) (by rw [update_self]; exact ht) hp
  rw [update_idem, update_self, ← coords_normal_eq_zero hφ.1 hps.1 hb, update_eq_self,
    param_coords hps.1] at he
  rw [line, line, ← he, param_coords hz.2]

/-- **Product charts glue to a collar.**  On a compact manifold that is a product near its
boundary `Y` there are `δ > 0` and a map `c`, injective on `Y × [0, δ)` and open there, which is
the inclusion at `t = 0` and runs along the vertical lines of product charts, in which the metric
is that of `Y` plus `dt²`. -/
theorem exists_collar [CompactSpace W] [T2Space W] (h : IsProductNearBoundary g) :
    ∃ δ > (0 : ℝ), ∃ c : W → ℝ → W, (∀ q ∈ (𝓡∂ 4).boundary W, c q 0 = q) ∧
      InjOn (uncurry c) ((𝓡∂ 4).boundary W ×ˢ Ico 0 δ) ∧
      IsOpen (uncurry c '' ((𝓡∂ 4).boundary W ×ˢ Ico 0 δ)) ∧
      ∀ p ∈ (𝓡∂ 4).boundary W, ∃ φ, IsProductChart g φ ∧ ∃ U, IsOpen U ∧ p ∈ U ∧
        U ⊆ φ.source ∧ ∀ q ∈ (𝓡∂ 4).boundary W ∩ U, ∀ t ∈ Ico 0 δ,
          update (coords φ q) 3 t ∈ domain φ ∧ c q t = param φ (update (coords φ q) 3 t) := by
  classical
  rcases isEmpty_or_nonempty ((𝓡∂ 4).boundary W) with hY | hY
  · refine ⟨1, one_pos, fun q _ => q, fun q _ => rfl, fun p hp => (hY.false ⟨p.1, hp.1⟩).elim,
      ?_, fun p hp => (hY.false ⟨p, hp⟩).elim⟩
    rw [show (𝓡∂ 4).boundary W = ∅ from isEmpty_coe_sort.1 hY, empty_prod, image_empty]
    exact isOpen_empty
  set Y := (𝓡∂ 4).boundary W with hYdef
  have hYc : IsCompact Y := by
    refine IsClosed.isCompact ?_
    rw [hYdef, ← ModelWithCorners.compl_interior]
    exact (ModelWithCorners.isOpen_interior (n := ∞) (by simp)).isClosed_compl
  -- a chart, a radius and a closed neighbourhood at each boundary point
  have hdata : ∀ p : Y, ∃ φ r K, IsProductChart g φ ∧ 0 < r ∧ IsClosed K ∧ K ∈ 𝓝 (p : W) ∧
      K ⊆ φ.source ∧ ∀ q ∈ K ∩ Y, ∀ t ∈ Ico 0 r, update (coords φ q) 3 t ∈ domain φ := by
    intro p
    obtain ⟨φ, hpφ, hφ⟩ := h p p.2
    obtain ⟨r, hr, hsub⟩ := exists_halfBall_subset (ψ := φ) hφ.1 (z₀ := coords φ p)
      ⟨coords_mem_domain hpφ, by rw [mem_preimage, param_coords hpφ]; exact hpφ⟩
    have hN : φ.source ∩ coords φ ⁻¹' Metric.ball (coords φ p) r ∈ 𝓝 (p : W) :=
      inter_mem (φ.open_source.mem_nhds hpφ)
        (((contMDiffOn_coords hφ.1).continuousOn.continuousAt
          (φ.open_source.mem_nhds hpφ)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset hN
    refine ⟨φ, r, K, hφ, hr, hKc, hK, fun q hq => (hKs hq).1, fun q hq t ht => (hsub ⟨?_, ?_⟩).1⟩
    · refine (dist_pi_lt_iff hr).2 fun μ => ?_
      rcases eq_or_ne μ 3 with rfl | hμ
      · rw [update_self, Real.dist_eq, coords_normal_eq_zero hφ.1 hpφ p.2, sub_zero,
          abs_of_nonneg ht.1]
        exact ht.2
      · rw [update_of_ne hμ]
        exact lt_of_le_of_lt (dist_le_pi_dist _ _ μ) (hKs hq.1).2
    · show 0 ≤ update (coords φ q) 3 t 3
      rw [update_self]; exact ht.1
  choose φ r K hφ hr hKc hK hKs hdom using hdata
  obtain ⟨s, hs⟩ := hYc.elim_finite_subcover (fun p : Y => interior (K p))
    (fun _ => isOpen_interior)
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, mem_interior_iff_mem_nhds.2 (hK ⟨q, hq⟩)⟩
  have hcov : ∀ q ∈ Y, ∃ k ∈ s, q ∈ interior (K k) := fun q hq => by simpa using hs hq
  choose! k hks hk using hcov
  -- the lines agree for small parameters
  have hagree : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, ∀ j ∈ s, ∀ q ∈ Y ∩ (K i ∩ K j),
      0 ≤ t → line (φ i) q t = line (φ j) q t := by
    rw [Finset.eventually_all]
    intro i _
    rw [Finset.eventually_all]
    intro j _
    refine ((hYc.inter_right ((hKc i).inter (hKc j))).eventually_forall_of_forall_eventually
      (P := fun t q => q ∈ Y → 0 ≤ t → line (φ i) q t = line (φ j) q t)
      fun a ha => eventually_line_eq (hφ i) (hφ j) ha.1 (hKs i ha.2.1) (hKs j ha.2.2)).mono
      fun t ht q hq h0 => ht q hq hq.1 h0
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, t < r i := by
    rw [Finset.eventually_all]
    exact fun i _ => gt_mem_nhds (hr i)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 (hagree.and hsmall)
  have hgood : ∀ t ∈ Ico 0 δ₁, ∀ i ∈ s, ∀ q ∈ Y ∩ K i,
      update (coords (φ i) q) 3 t ∈ domain (φ i) ∧
        line (φ (k q)) q t = line (φ i) q t := by
    intro t ht i hi q hq
    obtain ⟨h1, h2⟩ := hball (show dist t 0 < δ₁ by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2)
    exact ⟨hdom i q ⟨hq.2, hq.1⟩ t ⟨ht.1, h2 i hi⟩,
      h1 (k q) (hks q hq.1) i hi q ⟨hq.1, interior_subset (hk q hq.1), hq.2⟩ ht.1⟩
  set c : W → ℝ → W := fun q t => line (φ (k q)) q t with hc
  have hzero : ∀ q ∈ Y, c q 0 = q := fun q hq => by
    have hq' := hKs _ (interior_subset (hk q hq))
    rw [hc]
    simp only [line]
    rw [← coords_normal_eq_zero (hφ (k q)).1 hq' hq, update_eq_self, param_coords hq']
  -- no two lines meet for small parameters
  have hinj : ∀ᶠ T : ℝ × ℝ in 𝓝 (0, 0), ∀ P ∈ Y ×ˢ Y, T.1 ∈ Ico 0 δ₁ → T.2 ∈ Ico 0 δ₁ →
      c P.1 T.1 = c P.2 T.2 → P.1 = P.2 ∧ T.1 = T.2 := by
    refine (hYc.prod hYc).eventually_forall_of_forall_eventually
      (P := fun (T : ℝ × ℝ) (P : W × W) => P ∈ Y ×ˢ Y → T.1 ∈ Ico 0 δ₁ → T.2 ∈ Ico 0 δ₁ →
        c P.1 T.1 = c P.2 T.2 → P.1 = P.2 ∧ T.1 = T.2) ?_ |>.mono fun T hT P hP => hT P hP hP
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rcases eq_or_ne a b with rfl | hab
    · have hopen := (isOpen_interior (s := K (k a))).mem_nhds (hk a ha)
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          (x := (((0 : ℝ), (0 : ℝ)), (a, a))) hopen,
        (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (x := (((0 : ℝ), (0 : ℝ)), (a, a))) hopen] with Q h1 h2 hQ ht1 ht2 he
      obtain ⟨d1, e1⟩ := hgood _ ht1 _ (hks a ha) _ ⟨hQ.1, interior_subset h1⟩
      obtain ⟨d2, e2⟩ := hgood _ ht2 _ (hks a ha) _ ⟨hQ.2, interior_subset h2⟩
      have hz := congrArg (coords (φ (k a))) ((e1.symm.trans he).trans e2)
      rw [line, line, coords_param d1, coords_param d2] at hz
      have s1 : Q.2.1 ∈ (φ (k a)).source := hKs _ (interior_subset h1)
      have s2 : Q.2.2 ∈ (φ (k a)).source := hKs _ (interior_subset h2)
      have h0 := congrArg (fun z : Coord => update z 3 (0 : ℝ)) hz
      simp only [update_idem] at h0
      conv_lhs at h0 => rw [← coords_normal_eq_zero (hφ (k a)).1 s1 hQ.1, update_eq_self]
      conv_rhs at h0 => rw [← coords_normal_eq_zero (hφ (k a)).1 s2 hQ.2, update_eq_self]
      exact ⟨by rw [← param_coords s1, h0, param_coords s2], by simpa using congrFun hz 3⟩
    · obtain ⟨O, O', hO, hO', haO, hbO, hOO⟩ := t2_separation hab
      have key : ∀ a ∈ Y, ∀ O, IsOpen O → a ∈ O →
          ∀ᶠ p : ℝ × W in 𝓝 (0, a), p.1 ∈ Ico 0 δ₁ → p.2 ∈ Y → c p.2 p.1 ∈ O := by
        intro a ha O hO haO
        have hak := hKs _ (interior_subset (hk a ha))
        have hd : update (coords (φ (k a)) a) 3 (0 : ℝ) ∈ domain (φ (k a)) := by
          rw [← coords_normal_eq_zero (hφ (k a)).1 hak ha, update_eq_self]
          exact coords_mem_domain hak
        have hv : line (φ (k a)) a 0 = a := by
          rw [line, ← coords_normal_eq_zero (hφ (k a)).1 hak ha, update_eq_self, param_coords hak]
        have hu : ContinuousAt (fun p : ℝ × W => update (coords (φ (k a)) p.2) 3 p.1) (0, a) :=
          ((((contMDiffOn_coords (hφ (k a)).1).continuousOn).continuousAt
            ((φ (k a)).open_source.mem_nhds hak)).comp' continuous_snd.continuousAt).update 3
            continuous_fst.continuousAt
        have hmem : param (φ (k a)) ⁻¹' O ∈ 𝓝[domain (φ (k a))] update (coords (φ (k a)) a) 3 (0 : ℝ) :=
          ((contMDiffOn_param (hφ (k a)).1).continuousOn _ hd).preimage_mem_nhdsWithin
            (hO.mem_nhds (by rw [← line, hv]; exact haO))
        obtain ⟨V, hV, haV, hVs⟩ := mem_nhdsWithin.1 hmem
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
            (x := ((0 : ℝ), a)) ((isOpen_interior (s := K (k a))).mem_nhds (hk a ha)),
          hu.preimage_mem_nhds (hV.mem_nhds haV)] with p h1 h2 ht hp
        obtain ⟨d, e⟩ := hgood _ ht _ (hks a ha) _ ⟨hp, interior_subset h1⟩
        rw [hc]
        simp only [e]
        exact hVs ⟨h2, d⟩
      have t1 : Tendsto (fun Q : (ℝ × ℝ) × W × W => (Q.1.1, Q.2.1))
          (𝓝 ((0, 0), (a, b))) (𝓝 (0, a)) :=
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)).tendsto _
      have t2 : Tendsto (fun Q : (ℝ × ℝ) × W × W => (Q.1.2, Q.2.2))
          (𝓝 ((0, 0), (a, b))) (𝓝 (0, b)) :=
        ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd)).tendsto _
      filter_upwards [t1.eventually (key a ha O hO haO), t2.eventually (key b hb O' hO' hbO)]
        with Q h1 h2 hQ ht1 ht2 he
      exact (disjoint_left.1 hOO (h1 ht1 hQ.1) (he ▸ h2 ht2 hQ.2)).elim
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hinj
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, c, hzero, ?_, ?_, ?_⟩
  · rintro ⟨q, t⟩ ⟨hq, ht⟩ ⟨q', t'⟩ ⟨hq', ht'⟩ he
    have hd : dist (t, t') ((0 : ℝ), (0 : ℝ)) < δ₂ := by
      rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg ht'.1]
      exact ⟨ht.2.trans_le (min_le_right _ _), ht'.2.trans_le (min_le_right _ _)⟩
    obtain ⟨h1, h2⟩ := hball₂ hd (q, q') ⟨hq, hq'⟩ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      ⟨ht'.1, ht'.2.trans_le (min_le_left _ _)⟩ he
    exact Prod.ext h1 h2
  · refine isOpen_iff_forall_mem_open.2 ?_
    rintro w ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    set i := k q
    obtain ⟨O, hO, hOe⟩ := exists_isOpen_domain_eq (φ i)
    obtain ⟨U', hU', hU'e⟩ := (continuousOn_iff'.1 (contMDiffOn_param (hφ i).1).continuousOn)
      (interior (K i)) isOpen_interior
    set V : Set Coord :=
      {z | z 3 < min δ₁ δ₂} ∩ (fun z => update z 3 (0 : ℝ)) ⁻¹' (O ∩ U') with hV
    have hVo : IsOpen V := (isOpen_lt (continuous_apply 3) continuous_const).inter
      ((hO.inter hU').preimage (continuous_id.update 3 continuous_const))
    have hd := hgood t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ i (hks q hq) q
      ⟨hq, interior_subset (hk q hq)⟩
    refine ⟨(φ i).source ∩ coords (φ i) ⁻¹' V, ?_,
      (contMDiffOn_coords (hφ i).1).continuousOn.isOpen_inter_preimage (φ i).open_source hVo,
      param_mem_source hd.1, ?_⟩
    · rintro w ⟨hw, hw3, hwO, hwU⟩
      set z := coords (φ i) w with hz
      have hz0 : update z 3 (0 : ℝ) ∈ domain (φ i) := by
        rw [hOe]; exact ⟨hwO, le_of_eq (update_self 3 (0 : ℝ) z).symm⟩
      have hqK : param (φ i) (update z 3 0) ∈ interior (K i) :=
        ((Set.ext_iff.1 hU'e _).2 ⟨hwU, hz0⟩).1
      have hqY : param (φ i) (update z 3 0) ∈ Y :=
        param_mem_boundary (hφ i).1 hz0 (update_self ..)
      have ht0 : z 3 ∈ Ico 0 (min δ₁ δ₂) :=
        ⟨nonneg_of_mem_domain (coords_mem_domain hw), hw3⟩
      refine ⟨(param (φ i) (update z 3 0), z 3), ⟨hqY, ht0⟩, ?_⟩
      refine (hgood _ ⟨ht0.1, ht0.2.trans_le (min_le_left _ _)⟩ i (hks q hq) _
        ⟨hqY, interior_subset hqK⟩).2.trans ?_
      rw [line, coords_param hz0, update_idem, update_eq_self, hz, param_coords hw]
    · show coords (φ i) (param (φ i) (update (coords (φ i) q) 3 t)) ∈ V
      rw [coords_param hd.1]
      have hq0 : update (update (coords (φ i) q) 3 t) 3 (0 : ℝ) = coords (φ i) q := by
        rw [update_idem, ← coords_normal_eq_zero (hφ i).1 (hKs _ (interior_subset (hk q hq))) hq,
          update_eq_self]
      refine ⟨by show update (coords (φ i) q) 3 t 3 < _; rw [update_self]; exact ht.2, ?_, ?_⟩
      · show update (update (coords (φ i) q) 3 t) 3 (0 : ℝ) ∈ O
        rw [hq0]
        have := coords_mem_domain (hKs _ (interior_subset (hk q hq)))
        rw [hOe] at this
        exact this.1
      · show update (update (coords (φ i) q) 3 t) 3 (0 : ℝ) ∈ U'
        rw [hq0]
        exact ((Set.ext_iff.1 hU'e _).1 ⟨by
          rw [mem_preimage, param_coords (hKs _ (interior_subset (hk q hq)))]; exact hk q hq,
          coords_mem_domain (hKs _ (interior_subset (hk q hq)))⟩).1
  · refine fun p hp => ⟨φ (k p), hφ _, interior (K (k p)), isOpen_interior, hk p hp,
      interior_subset.trans (hKs _), fun q hq t ht => ?_⟩
    exact hgood t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ _ (hks p hp) q
      ⟨hq.1, interior_subset hq.2⟩

end FurtherTheory.NahmPole

end
