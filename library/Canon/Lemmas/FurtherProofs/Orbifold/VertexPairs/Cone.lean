/-
Cones round the vertices of a three-orbifold, over which flat connections are rigid.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExistsOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveDescent
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.InvariantMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidParts
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.HalfTurns
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexChart

/-!
# Cones round a vertex

Near a vertex a three-orbifold is the quotient of a ball by the half turns round the three axes.  A
bundle of quaternion algebras is twisted at the other singular points.  Then flat connections are
rigid over the ball, and over the product of an interval and the ball.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsVertexChart.isRigidOver`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsVertexChart.isRigidOver_map`: balls round a vertex.
* `FurtherProofs.Orbifold.QuaternionBundle.IsVertexChart.isRigidOver_image`: products of intervals
  and balls.
-/

open scoped Manifold ContDiff
open Manifold Metric Set

noncomputable section

namespace FurtherProofs

open TightWeb Orbifold Orbifold.OrbifoldSpace WebHomology

/-- **The cone at a vertex** is the quotient of space by the half turns. -/
theorem WebHomology.isFiniteQuotient_vertexMap :
    letI := evenFlipAction
    IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ) vertexMap := by
  let _ := evenFlipAction
  refine ⟨fun g => (evenFlip g).contDiff.contMDiff, isProperMap_vertexMap.continuous,
    isOpenMap_vertexMap, surjective_vertexMap, vertexMap_eq_iff_exists_evenFlip,
    fun {_ _ g} c hg => ?_⟩
  refine MeasureTheory.measure_mono_null (t := (LinearMap.eqLocus
    ((evenFlip g).toLinearEquiv : Space →ₗ[ℝ] Space) LinearMap.id : Submodule ℝ Space))
    (fun z hz => hz.2) (MeasureTheory.Measure.addHaar_submodule _ _ fun h2 => hg ?_)
  have h1 : evenFlip g !₂[1, 1, 1] = !₂[1, 1, 1] :=
    (h2 ▸ Submodule.mem_top : !₂[1, 1, 1] ∈ LinearMap.eqLocus
      ((evenFlip g).toLinearEquiv : Space →ₗ[ℝ] Space) LinearMap.id)
  rw [evenFlip_apply] at h1
  have h3 : ((g.2 : ℤ) : ℝ) * 1 = 1 := congrArg (· 0) h1
  have h4 : ((g.1 : ℤ) : ℝ) * 1 = 1 := congrArg (· 1) h1
  rw [mul_one] at h3 h4
  exact Prod.ext (Units.val_eq_one.1 (by exact_mod_cast h4))
    (Units.val_eq_one.1 (by exact_mod_cast h3))

/-- The ball is diffeomorphic to space, with the same half turns. -/
private theorem univBall_evenFlip {r : ℝ} (hr : 0 < r) (g : ℤˣ × ℤˣ) (x : Space) :
    OpenPartialHomeomorph.univBall (0 : Space) r (evenFlip g x) =
      evenFlip g (OpenPartialHomeomorph.univBall (0 : Space) r x) := by
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.univUnitBall,
    OpenPartialHomeomorph.unitBallBall]

private theorem univBall_mem {r : ℝ} (hr : 0 < r) (x : Space) :
    OpenPartialHomeomorph.univBall (0 : Space) r x ∈ ball (0 : Space) r := by
  rw [← OpenPartialHomeomorph.univBall_target 0 hr]
  exact OpenPartialHomeomorph.map_source _ (by simp)

/-- Half turns keep the orientation. -/
private theorem det_evenFlip_pos (g : ℤˣ × ℤˣ) :
    0 < LinearMap.det ((evenFlip g).toLinearEquiv : Space →ₗ[ℝ] Space) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  obtain ⟨a, b⟩ := g
  obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
    simp [LinearMap.toMatrix_apply, evenFlip_apply]

namespace Orbifold.QuaternionBundle.IsVertexChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {φ : PartialDiffeomorph (𝓡 3) I Space (Cover I X) ∞} {R r : ℝ}

omit [I.Boundaryless] in
/-- The fibres over the ball of radius `r`. -/
private theorem proj_univBall_eq_iff (h : F.IsVertexChart φ R) (hr : 0 < r) (hrR : r ≤ R)
    {u v : Space} : proj (φ (OpenPartialHomeomorph.univBall 0 r u)) =
      (proj (φ (OpenPartialHomeomorph.univBall 0 r v)) : X) ↔ vertexMap u = vertexMap v := by
  rw [h.proj_eq_iff (ball_subset_ball hrR (univBall_mem hr u))
    (ball_subset_ball hrR (univBall_mem hr v)), vertexMap_eq_iff_exists_evenFlip]
  constructor
  · rintro ⟨s, hs, h3⟩
    obtain ⟨g, rfl⟩ := mem_signGroup_iff.1 ⟨fun k hk => absurd (Finset.mem_univ k) hk, hs⟩
    refine ⟨g, (OpenPartialHomeomorph.univBall (0 : Space) r).injOn (by simp) (by simp) ?_⟩
    rw [univBall_evenFlip hr, evenFlip_apply]
    exact PiLp.ext fun k => (h3 k).symm
  · rintro ⟨g, rfl⟩
    refine ⟨_, (mem_signGroup_iff.2 ⟨g, rfl⟩).2, fun k => ?_⟩
    rw [univBall_evenFlip hr, evenFlip_apply]
    rfl

/-- **The balls round a vertex** are quotients of space by the half turns. -/
private theorem exists_isPositive (h : F.IsVertexChart φ R) (hX : IsSharp I X) (hr : 0 < r)
    (hrR : r ≤ R) :
    letI := evenFlipAction
    letI := isFiniteQuotient_vertexMap.orbifoldSpace
    ∃ (S : MetricFrame (𝓡 3) Space 3) (k : OpenPartialHomeomorph Space X), k.source = univ ∧
      k.target = (fun z => proj (φ z)) '' ball 0 r ∧ S.IsPositive T k ∧
        ∀ g ≠ 1, ∀ y ≠ 0, evenFlip g y = y →
          k (vertexMap y) ∈ singularSet I X ∧ k (vertexMap y) ≠ proj (φ 0) := by
  let _ := evenFlipAction
  let _ := isFiniteQuotient_vertexMap.orbifoldSpace
  set σ := OpenPartialHomeomorph.univBall (0 : Space) r with hσ
  have hu (u : Space) : u ∈ σ.source := by simp [hσ]
  have ht : σ.target = ball 0 r := OpenPartialHomeomorph.univBall_target 0 hr
  have hσ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ σ.symm σ.target := by
    rw [ht]
    exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
  let Φ : OpenPartialHomeomorph Space (Cover I X) := σ.trans φ.toOpenPartialHomeomorph
  have hs (u : Space) : u ∈ Φ.source :=
    ⟨hu u, h.source_eq.symm.subset (ball_subset_ball hrR (univBall_mem hr u))⟩
  have hΦ : ContMDiffOn (𝓡 3) I ∞ Φ Φ.source :=
    φ.contMDiffOn_toFun.comp' OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
  have hΦ' : ContMDiffOn I (𝓡 3) ∞ Φ.symm Φ.target := hσ'.comp' φ.contMDiffOn_invFun
  have : Nonempty (Cover I X) := ⟨φ 0⟩
  obtain ⟨o, ho⟩ := T.cover.exists_orientation T.cover.finrank_eq
  obtain ⟨o', ho', hoΦ⟩ : ∃ o' : Orientation (𝓡 3) Space,
      (∀ g : ℤˣ × ℤˣ, o'.Preserves o' (evenFlip g)) ∧ ∀ x, o'.PreservesAt o Φ x := by
    have h1 (g : ℤˣ × ℤˣ) := Orientation.euclidean_preserves_of_det_pos
      (evenFlip g).toContinuousLinearEquiv (det_evenFlip_pos g)
    rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
      isPreconnected_univ fun x _ => isLocalDiffeomorphAt_of_symm_contMDiffOn Φ hΦ hΦ' (hs x)
      with h2 | h2
    · exact ⟨_, h1, fun x => h2 x (mem_univ x)⟩
    · refine ⟨_, fun g => Orientation.preserves_neg_neg_iff.2 (h1 g), fun x => ?_⟩
      rw [← Orientation.preservesAt_neg_neg_iff, Orientation.neg_neg]
      exact h2 x (mem_univ x)
  obtain ⟨S, hS, hS'⟩ :=
    exists_forall_isIsometry isFiniteQuotient_vertexMap o' ho' (by simp) three_pos
  have hp : (IsFiniteQuotient.coverFrame hS').IsPositive T.cover Φ :=
    (IsFiniteQuotient.isOriented_coverFrame hS' hS).isPositive ho hΦ hΦ' fun x _ => hoΦ x
  obtain ⟨k, hk, hkΦ, hkp⟩ := MetricFrame.exists_isPositive_of_cover (T := T)
    (T' := IsFiniteQuotient.metricFrame hS') isFiniteQuotient_vertexMap.isSharp hX (φ := Φ) hp
      fun u _ v _ => h.proj_univBall_eq_iff hr hrR
  have hks : k.source = univ :=
    hk.trans (eq_univ_of_forall fun x => (surjective_vertexMap x).imp fun u hu => ⟨hs u, hu⟩)
  have hkσ : k ∘ vertexMap = (fun z => proj (φ z)) ∘ σ := funext fun u => hkΦ u (hs u)
  refine ⟨_, k, hks, ?_, hkp, fun g hg y hy hgy => ⟨?_, fun h1 => hy ?_⟩⟩
  · rw [← k.image_source_eq_target, hks, image_univ, ← surjective_vertexMap.range_comp, hkσ,
      range_comp, ← image_univ, ← eq_univ_of_forall hu, σ.image_source_eq_target, ht]
  · obtain ⟨e, he, -⟩ := hkp (vertexMap y) (hks ▸ mem_univ _)
    rw [he.mem_singularSet_iff, isFiniteQuotient_vertexMap.singularSet_eq]
    exact ⟨y, ⟨g, hg, hgy⟩, rfl⟩
  · have h2 := congrFun hkσ 0
    rw [Function.comp_apply, Function.comp_apply, hσ, OpenPartialHomeomorph.univBall_apply_zero,
      ← h1] at h2
    have h3 := congrArg norm (k.injOn (hks ▸ mem_univ _) (hks ▸ mem_univ _) h2)
    simpa [norm_vertexMap] using h3.symm

/-- **Flat connections are rigid** over the images of balls round a vertex, if the fibres are
twisted at the other singular points. -/
theorem isRigidOver_map (h : F.IsVertexChart φ R) (hX : IsSharp I X) (hr : 0 < r) (hrR : r ≤ R)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
    [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 3}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} (hj : T.IsPositive T' j)
    (hs : (fun z => proj (φ z)) '' ball 0 r ⊆ j.source)
    (hF : ∀ x ∈ (fun z => proj (φ z)) '' ball 0 r, x ∈ singularSet I X → x ≠ proj (φ 0) →
      F'.IsTwistedAt (j x)) : F'.IsRigidOver (j '' ((fun z => proj (φ z)) '' ball 0 r)) := by
  let _ := evenFlipAction
  let _ := isFiniteQuotient_vertexMap.orbifoldSpace
  have := simplyConnectedSpace_cover isFiniteQuotient_vertexMap
  obtain ⟨S, i, hi, hit, hS, hi'⟩ := h.exists_isPositive hX hr hrR
  rw [← hit] at hs hF ⊢
  have his (y : Space) : y ∈ i.source := hi ▸ mem_univ y
  set k := i.trans j
  have hk : k.source = univ := eq_univ_of_forall fun y => ⟨his y, hs (i.map_source (his y))⟩
  obtain ⟨T₁, F₁, -, h1⟩ := F'.exists_carried (hS.trans hj).symm hk
  obtain ⟨T₂, F₂, h2, h3⟩ := exists_isIdentification_of_agreesAlong h1.symm hk
  convert (isFourfold_of_isFiniteQuotient isFiniteQuotient_vertexMap fun g hg y hy hgy =>
    MetricBundle.IsCovered.isTwistedAt h2.symm (mem_univ _) (h1.symm.isCovered.isTwistedAt
      (hk ▸ mem_univ _) ?_)).isRigidOver h3 hk using 1
  · rw [k.symm_symm, ← k.image_source_eq_target, hk, ← i.image_source_eq_target, hi, image_image]
    rfl
  · obtain ⟨h4, h5⟩ := hi' g hg y hy hgy
    exact hF _ (i.map_source (his _)) h4 h5

/-- **Flat connections are rigid** over the balls round a vertex, if the fibres are twisted at the
other singular points. -/
theorem isRigidOver (h : F.IsVertexChart φ R) (hX : IsSharp I X) (hr : 0 < r) (hrR : r ≤ R)
    (hF : ∀ x ∈ (fun z => proj (φ z)) '' ball 0 r, x ∈ singularSet I X → x ≠ proj (φ 0) →
      F.IsTwistedAt x) : F.IsRigidOver ((fun z => proj (φ z)) '' ball 0 r) := by
  rw [← image_id ((fun z => proj (φ z)) '' ball 0 r)]
  exact h.isRigidOver_map hX hr hrR (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
    (subset_univ _) hF

/-- **Flat connections are rigid** over the products of intervals and balls round a vertex, if the
fibres are twisted at the singular points off the vertex.  The interval is the range of an
increasing function. -/
theorem isRigidOver_image (h : F.IsVertexChart φ R) (hX : IsSharp I X) (hr : 0 < r) (hrR : r ≤ R)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M : Type*}
    [TopologicalSpace M] [OrbifoldSpace I' M] {T' : MetricFrame I' M 4} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph (ℝ × X) M} (hj : T.cylinder.IsPositive T' j) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ t, 0 < deriv κ t)
    (hs : range κ ×ˢ ((fun z => proj (φ z)) '' ball 0 r) ⊆ j.source)
    (hF : ∀ p ∈ j.source, p.2 ∈ singularSet I X → p.2 ≠ proj (φ 0) → F'.IsTwistedAt (j p)) :
    F'.IsRigidOver (j '' (range κ ×ˢ ((fun z => proj (φ z)) '' ball 0 r))) := by
  let _ := evenFlipAction
  let _ := isFiniteQuotient_vertexMap.orbifoldSpace
  have := simplyConnectedSpace_cover_prod isFiniteQuotient_vertexMap
  obtain ⟨S, i, hi, hit, hS, hi'⟩ := h.exists_isPositive hX hr hrR
  obtain ⟨σ, hσ, rfl, hσr, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
  rw [← hit] at hs ⊢
  set k := (σ.prod i).trans j
  have hk : k.source = univ := eq_univ_of_forall fun p =>
    ⟨⟨hσ ▸ mem_univ _, hi ▸ mem_univ _⟩, hs ⟨mem_range_self _, i.map_source (hi ▸ mem_univ _)⟩⟩
  have hp : S.cylinder.IsPositive T' k :=
    (hS.prod hκ.contDiffOn hσ' fun t _ => hκ' t).trans hj
  obtain ⟨T₁, F₁, -, h1⟩ := F'.exists_carried hp.symm hk
  obtain ⟨T₂, F₂, h2, h3⟩ := exists_isIdentification_of_agreesAlong h1.symm hk
  convert (isFourfold_prod_of_isFiniteQuotient isFiniteQuotient_vertexMap fun g hg y hy hgy =>
    MetricBundle.IsCovered.isTwistedAt h2.symm (mem_univ _) (h1.symm.isCovered.isTwistedAt
      (hk ▸ mem_univ _) ?_)).isRigidOver h3 hk using 1
  · rw [k.symm_symm, ← k.image_source_eq_target, hk, ← i.image_source_eq_target, hi, image_univ,
      image_univ, ← range_prodMap]
    exact (range_comp j _).symm
  · obtain ⟨h4, h5⟩ := hi' g hg y hy hgy
    exact hF (σ 0, i (vertexMap y)) (hk ▸ mem_univ (0, vertexMap y) : _ ∈ k.source).2 h4 h5

end Orbifold.QuaternionBundle.IsVertexChart

end FurtherProofs
