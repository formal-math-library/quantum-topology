/-
Unions of balls with flat boundary.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Group.BallLift
import Canon.Lemmas.TopManifold.FlatSide
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Unions of balls with flat boundary

Near a common boundary point of finitely many balls of one radius that does not lie in the convex
hull of the centres, the union of the balls lies above the graph of a function.  For all but
finitely many radii this is the case at every boundary point of the union.

## Main results

* `Manifold3.isFlatSideAt_of_notMem_convexHull`: one point.
* `Manifold3.IsBallLift.exists_isFlatSideAt`: the good radii.
-/

open Set Topology Metric TopManifold Filter
open scoped RealInnerProductSpace

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radius at which the centres of some balls are equidistant from a point of their convex hull is
one of finitely many. -/
theorem finite_setOf_equidistant {ι : Type*} [Finite ι] (v : ι → E) :
    {s : ℝ | ∃ J : Set ι, J.Nonempty ∧ ∃ q ∈ convexHull ℝ (v '' J), ∀ a ∈ J,
      dist q (v a) = s}.Finite := by
  have h (J : Set ι) : {s : ℝ | J.Nonempty ∧ ∃ q ∈ convexHull ℝ (v '' J), ∀ a ∈ J,
      dist q (v a) = s}.Subsingleton := by
    rintro s ⟨⟨b, hb⟩, q, hq, hqs⟩ s' ⟨-, q', hq', hqs'⟩
    have h1 : convexHull ℝ (v '' J) ⊆
        {y | ⟪q - q', y⟫ = (‖q‖ ^ 2 - ‖q'‖ ^ 2 - s ^ 2 + s' ^ 2) / 2} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        have e1 := norm_sub_sq_real q (v a)
        have e2 := norm_sub_sq_real q' (v a)
        rw [← dist_eq_norm, hqs a ha] at e1
        rw [← dist_eq_norm, hqs' a ha] at e2
        show ⟪q - q', v a⟫ = _
        rw [inner_sub_left]
        linarith
      · exact convex_hyperplane (innerSL ℝ (q - q')).toLinearMap.isLinear _
    have h2 : ⟪q - q', q - q'⟫ = 0 := by
      rw [inner_sub_right, h1 hq, h1 hq', sub_self]
    rw [← hqs b hb, ← hqs' b hb, sub_eq_zero.1 (inner_self_eq_zero.1 h2)]
  refine (finite_iUnion fun J => (h J).finite).subset ?_
  rintro s ⟨J, hJ⟩
  exact mem_iUnion.2 ⟨J, hJ⟩

/-- The decomposition of a vector along a unit vector. -/
noncomputable def splitAlong {e : E} (he : ‖e‖ = 1) : E ≃ₜ (ℝ ∙ e)ᗮ × ℝ where
  toFun y := ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto y, ⟪e, y⟫)
  invFun p := p.1 + p.2 • e
  left_inv y := by
    have := (ℝ ∙ e).starProjection_add_starProjection_orthogonal y
    rw [Submodule.starProjection_unit_singleton ℝ he] at this
    exact (add_comm _ _).trans this
  right_inv p := by
    have h1 : ⟪e, (p.1 : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 p.1.2
    ext1
    · simp
    · simp [inner_add_right, h1, inner_smul_right, he]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Near a common boundary point of balls of one radius that is not in the convex hull of the
centres the union of the balls lies above a graph. -/
theorem isFlatSideAt_of_notMem_convexHull {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) (v : ι → E) {s : ℝ} {q : E}
    (hq : ∀ a ∈ J, dist q (v a) = s) (hull : q ∉ convexHull ℝ (v '' J)) :
    IsFlatSideAt n {y | ∃ a ∈ J, dist y (v a) ≤ s} q := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨e, he, hpos⟩ : ∃ e : E, ‖e‖ = 1 ∧ ∀ a ∈ J, ⟪e, q⟫ < ⟪e, v a⟫ := by
    obtain ⟨f, c, hf, hfc⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (v '' J))
      ((J.finite_toSet.image v).isClosed_convexHull ℝ) hull
    have h1 (y : E) : ⟪(InnerProductSpace.toDual ℝ E).symm f, y⟫ = f y :=
      InnerProductSpace.toDual_symm_apply
    have h2 : ∀ a ∈ J, f q < f (v a) := fun a ha =>
      hf.trans (hfc _ (subset_convexHull ℝ _ (mem_image_of_mem v ha)))
    have h3 : (InnerProductSpace.toDual ℝ E).symm f ≠ 0 := fun h => by
      obtain ⟨a, ha⟩ := hJ
      have := h2 a ha
      rw [← h1, ← h1, h] at this
      simp at this
    refine ⟨‖(InnerProductSpace.toDual ℝ E).symm f‖⁻¹ • (InnerProductSpace.toDual ℝ E).symm f,
      norm_smul_inv_norm (𝕜 := ℝ) h3, fun a ha => ?_⟩
    rw [real_inner_smul_left, real_inner_smul_left, h1, h1]
    exact mul_lt_mul_of_pos_left (h2 a ha) (inv_pos.2 (norm_pos_iff.2 h3))
  set S := splitAlong he
  set g : (ℝ ∙ e)ᗮ → ℝ := fun w => J.inf' hJ fun a => (S (v a)).2 - √(s ^ 2 - ‖w - (S (v a)).1‖ ^ 2)
  have hg : Continuous g := Continuous.finset_inf'_apply _ fun a _ => by fun_prop
  have hnorm (y z : E) : dist y z ^ 2 = ‖(S y).1 - (S z).1‖ ^ 2 + ((S z).2 - (S y).2) ^ 2 := by
    set x := y - z with hx
    have h1 : ⟪((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E), e⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (Subtype.coe_prop _)
    have h2 : ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) + ⟪e, x⟫ • e = x := S.left_inv x
    have h3 := norm_add_sq_real ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto x : E) (⟪e, x⟫ • e)
    rw [h2, inner_smul_right, h1, norm_smul, he] at h3
    have h4 : (S y).1 - (S z).1 = (ℝ ∙ e)ᗮ.orthogonalProjectionOnto x := (map_sub _ y z).symm
    have h5 : (S z).2 - (S y).2 = -⟪e, x⟫ := by
      rw [hx, inner_sub_right, neg_sub]
      rfl
    rw [dist_eq_norm, h4, h5, h3]
    simp
  set U : Set E := {y | ∀ a ∈ J, ⟪e, y⟫ < ⟪e, v a⟫}
  have hU : IsOpen U := by
    have : U = ⋂ a ∈ J, {y | ⟪e, y⟫ < ⟪e, v a⟫} := by
      ext y
      simp [U]
    rw [this]
    exact isOpen_biInter_finset fun a _ => isOpen_lt (by fun_prop) continuous_const
  have hs : 0 ≤ s := by
    obtain ⟨a, ha⟩ := hJ
    exact hq a ha ▸ dist_nonneg
  let shear : (ℝ ∙ e)ᗮ × ℝ ≃ₜ (ℝ ∙ e)ᗮ × ℝ :=
    { toFun p := (p.1, p.2 - g p.1)
      invFun p := (p.1, p.2 + g p.1)
      left_inv p := by simp
      right_inv p := by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let b := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (norm_ne_zero_iff.1 (he ▸ one_ne_zero))).repr
  refine ⟨(S.trans (shear.trans (b.toHomeomorph.prodCongr (.refl ℝ)))).toOpenPartialHomeomorph
    |>.restrOpen U hU, ⟨mem_univ _, hpos⟩, ?_, fun y hy => ?_⟩
  · show ⟪e, q⟫ - g (S q).1 = 0
    have h1 : ∀ a ∈ J, (S (v a)).2 - √(s ^ 2 - ‖(S q).1 - (S (v a)).1‖ ^ 2) = ⟪e, q⟫ :=
      fun a ha => by
        have h2 := hnorm q (v a)
        have h3 : 0 ≤ (S (v a)).2 - (S q).2 := sub_nonneg.2 (hpos a ha).le
        rw [hq a ha] at h2
        rw [h2, add_sub_cancel_left, Real.sqrt_sq h3]
        exact sub_sub_cancel _ _
    obtain ⟨a, ha, hga⟩ := J.exists_mem_eq_inf' hJ
      fun a => (S (v a)).2 - √(s ^ 2 - ‖(S q).1 - (S (v a)).1‖ ^ 2)
    exact sub_eq_zero.2 ((h1 a ha).symm.trans hga.symm)
  · show 0 ≤ ⟪e, y⟫ - g (S y).1 ↔ ∃ a ∈ J, dist y (v a) ≤ s
    rw [sub_nonneg, Finset.inf'_le_iff]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    have h1 : 0 < (S (v a)).2 - (S y).2 := sub_pos.2 (hy.2 a ha)
    rw [← sq_le_sq₀ dist_nonneg hs, hnorm, ← le_sub_iff_add_le', ← Real.le_sqrt' h1, sub_le_comm]
    rfl

/-- For all but finitely many radii the union of finitely many lifted balls is a domain with flat
boundary. -/
theorem IsBallLift.exists_isFlatSideAt {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
    {δ : M → EuclideanSpace ℝ (Fin 3)} (hδ : IsLocalHomeomorph δ)
    {v : ι → EuclideanSpace ℝ (Fin 3)} {r₀ r : ℝ} (h : r₀ < r)
    {σ : ι → EuclideanSpace ℝ (Fin 3) → M} (hσ : IsBallLift δ v r σ) :
    ∃ s ∈ Ioo r₀ r, ∀ x ∈ frontier (liftedUnion v s σ), IsFlatSideAt 2 (liftedUnion v s σ) x := by
  classical
  obtain ⟨s, hs, hbad⟩ := (Ioo_infinite h).exists_notMem_finite (finite_setOf_equidistant v)
  refine ⟨s, hs, fun x hx => ?_⟩
  have hcl (a : ι) : IsClosed (σ a '' closedBall (v a) s) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((hσ.mono hs.2.le).continuousOn a)).isClosed
  have hD : IsClosed (liftedUnion v s σ) := isClosed_iUnion_of_finite hcl
  cases nonempty_fintype ι
  set J : Finset ι := Finset.univ.filter fun a => x ∈ σ a '' closedBall (v a) s
  have hJ {a : ι} (ha : a ∈ J) : dist (δ x) (v a) ≤ s ∧ σ a (δ x) = x := by
    obtain ⟨y, hy, hyx⟩ := (Finset.mem_filter.1 ha).2
    have : δ x = y := by rw [← hyx, (hσ.mono hs.2.le).apply_eq a hy]
    exact ⟨this ▸ hy, this ▸ hyx⟩
  obtain ⟨e, hxe, rfl⟩ := hδ x
  -- near `x` the union is that of the balls through `x`
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ liftedUnion v s σ ↔ ∃ a ∈ J, dist (e z) (v a) ≤ s := by
    have h1 : ∀ᶠ z in 𝓝 x, ∀ a, z ∈ σ a '' closedBall (v a) s → a ∈ J :=
      eventually_all.2 fun a => by
        by_cases ha : a ∈ J
        · exact .of_forall fun _ _ => ha
        · filter_upwards [(hcl a).isOpen_compl.mem_nhds fun hxa =>
            ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxa⟩)] with z hz hz'
          exact absurd hz' hz
    have h2 : ∀ᶠ z in 𝓝 x, ∀ a ∈ J, σ a (e z) = z := (Finset.eventually_all J).2 fun a ha => by
      have hb : closedBall (v a) r ∈ 𝓝 (e x) :=
        closedBall_mem_nhds_of_mem ((hJ ha).1.trans_lt hs.2)
      have hec := e.continuousAt hxe
      have hc : ContinuousAt (fun z => σ a (e z)) x :=
        ((hσ.continuousOn a).continuousAt hb).comp hec
      filter_upwards [hc.eventually_mem (by rw [(hJ ha).2]; exact e.open_source.mem_nhds hxe),
        e.open_source.mem_nhds hxe, hec.eventually_mem hb] with z hz hz1 hz2
      exact e.injOn hz hz1 (hσ.apply_eq a hz2)
    filter_upwards [h1, h2] with z hz1 hz2
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := mem_iUnion.1 hz
      obtain ⟨y, hy, rfl⟩ := ha
      refine ⟨a, hz1 a ⟨y, hy, rfl⟩, ?_⟩
      rw [(hσ.mono hs.2.le).apply_eq a hy]
      exact hy
    · rintro ⟨a, ha, hz⟩
      exact hz2 a ha ▸ apply_mem_liftedUnion a hz
  have hq : ∀ a ∈ J, dist (e x) (v a) = s := fun a ha => by
    by_contra hne
    refine (hD.frontier_eq ▸ hx).2 (mem_interior_iff_mem_nhds.2 ?_)
    filter_upwards [hnear, (e.continuousAt hxe).eventually_mem
      (closedBall_mem_nhds_of_mem ((hJ ha).1.lt_of_ne hne))] with z hz hz1
    exact hz.2 ⟨a, ha, hz1⟩
  have hJne : J.Nonempty := by
    obtain ⟨a, ha, -⟩ := hnear.self_of_nhds.1 (hD.frontier_subset hx)
    exact ⟨a, ha⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨φ, hφ, hφ0, hφJ⟩ := isFlatSideAt_of_notMem_convexHull (n := 2) hJne v hq
    fun hull => hbad ⟨J, hJne, e x, hull, hq⟩
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hnear
  exact IsFlatSideAt.of_eq_near (P := {z | ∃ a ∈ J, dist (e z) (v a) ≤ s})
    ⟨e.trans φ, by simp [hxe, hφ], hφ0, fun z hz => hφJ (by simpa using hz.2)⟩ hOo hxO
      fun z hz => (hO z hz).symm

end Manifold3
