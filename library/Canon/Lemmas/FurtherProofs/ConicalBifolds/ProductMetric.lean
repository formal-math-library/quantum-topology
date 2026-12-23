/-
Bifolds of foams which are products at the ends have metrics which are products there.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ExtendedMetric
import Canon.Lemmas.FurtherProofs.ConicalBifolds.PositiveCharts

/-!
# Metrics of bifolds which are products at the ends

## Main result

* `FoamBifolds.exists_productEnd`: a bifold on the line times the three-sphere which is a product at
  the ends has positive charts on convex sets and a metric which are products there.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis.WebProductCylinder

noncomputable section

namespace FoamBifolds

/-- Polar coordinates of four-space. -/
private def polar (p : CylinderSpace) : Coord 4 :=
  Real.exp p.1 • (p.2 : Coord 4)

private theorem norm_polar (p : CylinderSpace) : ‖polar p‖ = Real.exp p.1 := by
  rw [polar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]

private theorem isLocalDiffeomorph_polar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Coord 4) ∞ polar := fun p => by
  have h0 (q : CylinderSpace) : polar q ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_polar]; exact (Real.exp_pos _).ne')
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  refine ⟨{
    toFun := polar
    invFun y := (Real.log ‖y‖, Schoenflies.sphereRetraction 3 y)
    source := univ
    target := {0}ᶜ
    map_source' q _ := h0 q
    map_target' _ _ := mem_univ _
    left_inv' q _ := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show Real.log ‖polar q‖ = q.1
        rw [norm_polar, Real.log_exp]
      · show (Schoenflies.sphereRetraction 3 (polar q) : Coord 4) = q.2
        rw [Schoenflies.coe_sphereRetraction (h0 q), norm_polar, polar, smul_smul,
          inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    right_inv' y hy := by
      show Real.exp (Real.log ‖y‖) • (Schoenflies.sphereRetraction 3 y : Coord 4) = y
      rw [Schoenflies.coe_sphereRetraction hy, Real.exp_log (norm_pos_iff.2 hy), smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
    open_source := isOpen_univ
    open_target := isOpen_compl_singleton
    contMDiffOn_toFun := ((Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul
      (contMDiff_coe_sphere.comp contMDiff_snd)).contMDiffOn
    contMDiffOn_invFun y hy := (((contDiffAt_norm ℝ hy).log
      (norm_ne_zero_iff.2 hy)).contMDiffAt.prodMk
        (Manifold.contMDiffAt_sphereRetraction hy)).contMDiffWithinAt }, mem_univ p, fun _ _ => rfl⟩

variable {S : Set CylinderSpace} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S}
  {S₀ : Set ThreeSphere} {A₀ : BifoldAtlas 3 (𝓡 3) ThreeSphere S₀}

/-- Products of positive charts of the sphere keep the orientation. -/
private theorem det_jacobian_polar (h₀ : IsPositiveAtlas A₀) {i : A₀.Index} {z : Coord 4}
    (hz : spaceProj z ∈ A₀.domain i) (hf : IsFree (A₀.axes i) (spaceProj z)) :
    0 < (jacobian (polar ∘ chartMap A₀ i) z).det := by
  set f : Coord 3 → Coord 4 := fun y => A₀.chart i y with hf'
  have h1 : HasFDerivAt f (fderiv ℝ f (spaceProj z)) (spaceProj z) :=
    (GaugeAnalysis.WebAtlas.differentiableAt_chart hz hf).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Coord 4 => Real.exp (q 0))
      (Real.exp (z 0) • (EuclideanSpace.proj (0 : Fin 4) : Coord 4 →L[ℝ] ℝ)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.exp
  have h3 : HasFDerivAt (polar ∘ chartMap A₀ i) _ z :=
    h2.smul (h1.comp z spaceProj.hasFDerivAt)
  have h4 : jacobian (polar ∘ chartMap A₀ i) z =
      Real.exp (z 0) • (GaugeAnalysis.WebAtlas.frame f (spaceProj z)).transpose := by
    ext ν μ
    rw [jacobian, Matrix.of_apply, h3.fderiv]
    cases μ using Fin.cases with
    | zero =>
      have h5 : spaceProj (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
        FlatModel.coord_ext fun l => by simp [spaceProj_apply]
      simp [h5, GaugeAnalysis.WebAtlas.frame, hf', chartMap]
    | succ m =>
      have h5 : spaceProj (EuclideanSpace.single m.succ (1 : ℝ)) = EuclideanSpace.single m 1 :=
        FlatModel.coord_ext fun l => by simp [spaceProj_apply, Fin.succ_inj]
      simp [h5, GaugeAnalysis.WebAtlas.frame]
  rw [h4, Matrix.det_smul, Matrix.det_transpose]
  exact mul_pos (pow_pos (Real.exp_pos _) _) (h₀ i _ hz hf)

/-- Where a bifold is a product, the products of charts are charts of it. -/
private theorem isPositiveChart_product (h₀ : IsPositiveAtlas A₀) {i : A₀.Index}
    (hi : Convex ℝ (A₀.domain i)) {J : Set ℝ} (hJ : IsOpen J) (hJ' : Convex ℝ J)
    (hA : ∀ p : CylinderSpace, p.1 ∈ J → (atlas A₀).IsIsoAt A id p) :
    IsPositiveChart A polar ((A₀.axes i).map (Fin.succEmb 3))
      {z | z 0 ∈ J ∧ spaceProj z ∈ A₀.domain i} (chartMap A₀ i) where
  toIsChartOf := isChartOf_of_isIsoAt (B := atlas A₀) (none, i)
    ((hJ.preimage (PiLp.continuous_apply 2 _ 0)).inter
      ((A₀.isOpen_domain i).preimage spaceProj.continuous)) (fun z hz => ⟨trivial, hz.2⟩)
    (fun s hs z hz => ⟨by simpa [(mem_signGroup_map.1 hs).1] using hz.1,
      ((atlas A₀).stable_domain (none, i) s hs ⟨trivial, hz.2⟩).2⟩) fun z hz => hA _ hz.1
  convex := (hJ'.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap).inter
    (hi.linear_preimage spaceProj.toLinearMap)
  det_pos hz hf := det_jacobian_polar h₀ hz.2 (isFree_map.1 hf)

section End

variable (h₀ : IsPositiveAtlas A₀) (hc₀ : ∀ i, Convex ℝ (A₀.domain i)) {J : Set ℝ} (hJ : IsOpen J)
  (hJc : Convex ℝ J) (hA : ∀ p : CylinderSpace, p.1 ∈ J → (atlas A₀).IsIsoAt A id p)

/-- The product charts over the times in `J`. -/
private def productChart (i : A₀.Index) : PositiveChart A polar :=
  ⟨(_, _, _), isPositiveChart_product h₀ (hc₀ i) hJ hJc hA⟩

/-- Changes of product charts are changes of charts of the product. -/
private theorem isLift_productChart {i k : A₀.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (positiveAtlas A isLocalDiffeomorph_polar).IsLift (productChart h₀ hc₀ hJ hJc hA i)
      (productChart h₀ hc₀ hJ hJc hA k) U ψ) : (atlas A₀).IsLift (none, i) (none, k) U ψ :=
  ⟨h.1, fun _ hz => ⟨trivial, (h.2.1 hz).2⟩, fun _ hz => ⟨trivial, (h.2.2.1 hz).2⟩, h.2.2.2.1,
    h.2.2.2.2⟩

/-- A metric which is a product in the product charts over `J` has a product end over `J'`. -/
private theorem nonempty_productEnd {J' : Set ℝ} (hJ' : IsOpen J') (hJc' : Convex ℝ J')
    (hJJ' : J' ⊆ J) {g₀ : BifoldMetric A₀}
    {g : BifoldMetric (positiveAtlas A isLocalDiffeomorph_polar)}
    (h : ∀ i, ∀ z : Coord 4, z 0 ∈ J' → spaceProj z ∈ A₀.domain i →
      g.gram (productChart h₀ hc₀ hJ hJc hA i) z = (metric g₀).gram (none, i) z) :
    Nonempty (ProductEnd g g₀ J') := by
  refine ⟨{
    index := productChart h₀ hc₀ hJ' hJc' fun p hp => hA p (hJJ' hp)
    axes_index := fun _ => rfl
    domain_index := fun _ => rfl
    chart_index := fun i t _ x _ => Prod.ext rfl (congrArg (A₀.chart i) (spaceProj_joinTime t x))
    gram_index := fun i t ht x hx => ?_ }⟩
  have hz : joinTime t x 0 ∈ J' ∧ spaceProj (joinTime t x) ∈ A₀.domain i :=
    ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
  have h1 := g.gram_lift (productChart h₀ hc₀ hJ' hJc' (fun p hp => hA p (hJJ' hp)) i)
    (productChart h₀ hc₀ hJ hJc hA i) _ id ⟨(positiveAtlas A isLocalDiffeomorph_polar).isOpen_domain
      _, subset_rfl, fun z hz => ⟨hJJ' hz.1, hz.2⟩, contDiffOn_id, fun _ _ => rfl⟩ _ hz
  rw [GaugeAnalysis.jacobian_id, Matrix.transpose_one, one_mul, mul_one] at h1
  exact h1.symm.trans ((h i _ hz.1 hz.2).trans
    (congrArg (fun y => blockOne (g₀.gram i y)) (spaceProj_joinTime t x)))

end End

/-- **A bifold which is a product at the ends has a metric which is one**, in convex positive
charts. -/
theorem exists_productEnd {S₁ : Set ThreeSphere} {A₁ : BifoldAtlas 3 (𝓡 3) ThreeSphere S₁} {δ : ℝ}
    (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S) (hδ : 0 < δ)
    (hA : ∀ p : CylinderSpace, (p.1 < δ → (atlas A₀).IsIsoAt A id p) ∧
      (1 - δ < p.1 → (atlas A₁).IsIsoAt A id p))
    (g₀ : BifoldMetric A₀) (g₁ : BifoldMetric A₁) (h₀ : IsPositiveAtlas A₀)
    (h₁ : IsPositiveAtlas A₁) (hc₀ : ∀ i, Convex ℝ (A₀.domain i))
    (hc₁ : ∀ i, Convex ℝ (A₁.domain i)) :
    ∃ (A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S) (g : BifoldMetric A'),
      A'.IsOriented ∧ (∀ i, Convex ℝ (A'.domain i)) ∧ Nonempty (ProductEnd g g₀ (Iio 0)) ∧
        Nonempty (ProductEnd g g₁ (Ioi 1)) ∧ ∀ p, A.IsIsoAt A' id p := by
  obtain ⟨ε, hε, hεδ, hε'⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ε ≤ 1 / 2 :=
    ⟨min δ (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have e₀ (p : CylinderSpace) (hp : p.1 ∈ Iio ε) : (atlas A₀).IsIsoAt A id p :=
    (hA p).1 (hp.trans_le hεδ)
  have e₁ (p : CylinderSpace) (hp : p.1 ∈ Ioi (1 - ε)) : (atlas A₁).IsIsoAt A id p :=
    (hA p).2 (lt_of_le_of_lt (by linarith) hp)
  let j : A₀.Index ⊕ A₁.Index → (positiveAtlas A isLocalDiffeomorph_polar).Index :=
    Sum.elim (productChart h₀ hc₀ isOpen_Iio (convex_Iio ε) e₀)
      (productChart h₁ hc₁ isOpen_Ioi (convex_Ioi (1 - ε)) e₁)
  let G : A₀.Index ⊕ A₁.Index → Coord 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    Sum.elim (fun i => (metric g₀).gram (none, i)) fun i => (metric g₁).gram (none, i)
  have hG : IsMetricIn (positiveAtlas A isLocalDiffeomorph_polar) j G := by
    refine ⟨Sum.rec (fun i μ ν => ((metric g₀).contDiffOn_gram (none, i) μ ν).mono
      fun z hz => ⟨trivial, hz.2⟩) fun i μ ν => ((metric g₁).contDiffOn_gram (none, i) μ ν).mono
        fun z hz => ⟨trivial, hz.2⟩, fun {k z} => ?_, fun {k l U ψ z} h hz => ?_⟩
    · rcases k with i | i
      · exact fun hz => (metric g₀).posDef_gram (none, i) z ⟨trivial, hz.2⟩
      · exact fun hz => (metric g₁).posDef_gram (none, i) z ⟨trivial, hz.2⟩
    · have h1 (a b : ℝ) (ha : a < ε) (hb : 1 - ε < b) (e : b = a) : False := by linarith
      rcases k with i | i <;> rcases l with k | k
      · exact (metric g₀).gram_lift _ _ U ψ (isLift_productChart h₀ hc₀ isOpen_Iio
          (convex_Iio ε) e₀ h) z hz
      · exact (h1 _ _ (h.2.1 hz).1 (h.2.2.1 hz).1 (congrArg Prod.fst (h.2.2.2.2 z hz))).elim
      · exact (h1 _ _ (h.2.2.1 hz).1 (h.2.1 hz).1 (congrArg Prod.fst (h.2.2.2.2 z hz)).symm).elim
      · exact (metric g₁).gram_lift _ _ U ψ (isLift_productChart h₁ hc₁ isOpen_Ioi
          (convex_Ioi (1 - ε)) e₁ h) z hz
  have hC : {p : CylinderSpace | p.1 ≤ 0 ∨ 1 ≤ p.1} ⊆
      ⋃ k, (positiveAtlas A isLocalDiffeomorph_polar).chart (j k) ''
        (positiveAtlas A isLocalDiffeomorph_polar).domain (j k) := by
    rintro p (hp | hp)
    · obtain ⟨i, x, hx, e⟩ := A₀.exists_chart p.2
      exact mem_iUnion.2 ⟨.inl i, joinTime p.1 x, ⟨hp.trans_lt hε, (spaceProj_joinTime p.1 x).symm ▸
        hx⟩, Prod.ext rfl ((congrArg (A₀.chart i) (spaceProj_joinTime p.1 x)).trans e)⟩
    · obtain ⟨i, x, hx, e⟩ := A₁.exists_chart p.2
      exact mem_iUnion.2 ⟨.inr i, joinTime p.1 x, ⟨(sub_lt_self 1 hε).trans_le hp,
        (spaceProj_joinTime p.1 x).symm ▸ hx⟩,
        Prod.ext rfl ((congrArg (A₁.chart i) (spaceProj_joinTime p.1 x)).trans e)⟩
  obtain ⟨g, hg⟩ := hG.exists_metric ((isClosed_le continuous_fst continuous_const).union
    (isClosed_le continuous_const continuous_fst)) hC
  exact ⟨_, g, isOriented_positiveAtlas _, fun q => q.2.convex,
    nonempty_productEnd h₀ hc₀ isOpen_Iio (convex_Iio ε) e₀ isOpen_Iio (convex_Iio 0)
      (Iio_subset_Iio hε.le) fun i z hz hz' =>
        hg (.inl i) z ⟨hz.trans hε, hz'⟩ (.inl (mem_Iio.1 hz).le),
    nonempty_productEnd h₁ hc₁ isOpen_Ioi (convex_Ioi (1 - ε)) e₁ isOpen_Ioi (convex_Ioi 1)
      (Ioi_subset_Ioi (by linarith)) fun i z hz hz' =>
        hg (.inr i) z ⟨(sub_lt_self 1 hε).trans hz, hz'⟩ (.inr (mem_Ioi.1 hz).le),
    IsChartOf.isIsoAt _ _⟩

end FoamBifolds
