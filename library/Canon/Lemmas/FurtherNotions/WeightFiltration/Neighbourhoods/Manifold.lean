/-
Small neighbourhoods with contractible intersections in closed manifolds.
-/
import Canon.Lemmas.Bordism.Higher.BallCover
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Small neighbourhoods with contractible intersections

The points of a closed manifold have neighbourhoods, as small as one likes, such that all
intersections of them are empty or contractible.

The manifold is embedded in a Euclidean space `E`.  The neighbourhoods are its intersections with
small balls about its points.  A ball of `E` about `x` of radius `r ≤ r₀` is the intersection of `E`
with a ball of `E × ℝ` of radius `r₀`, about `(x, s)` with `s ^ 2 = r₀ ^ 2 - r ^ 2`; and balls of one
small radius are convex in the charts of the manifold.

## Main results

* `FurtherNotions.WeightFiltration.exists_contractibleNeighbourhoods_manifold`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace FurtherNotions.WeightFiltration

/-- Near a point of a submanifold `A` of a Euclidean space `E` the intersections of `A` with small
balls of `E × ℝ` of the same radius are empty or contractible. -/
theorem exists_contractible_inter_ball {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ A) {c : ℕ} {F : EuclideanSpace ℝ (Fin m) → Fin c → ℝ}
    (hF : HigherBord.IsLocalEquation A x F) :
    ∃ δ > 0, ∀ C : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)), C.Nonempty →
      C ⊆ ball (WithLp.toLp 2 (x, 0)) δ → ∀ r ≤ δ,
        (((fun y => WithLp.toLp 2 (y, (0 : ℝ))) '' A) ∩ ⋂ c ∈ C, ball c r).Nonempty →
          ContractibleSpace ↥(((fun y => WithLp.toLp 2 (y, (0 : ℝ))) '' A) ∩ ⋂ c ∈ C, ball c r) := by
  obtain ⟨φ, ψ, h0, hφ, hleft, hright⟩ := hF.exists_graphChart hx 0 fun e => ⟨0, by simp⟩
  let j : EuclideanSpace ℝ (Fin m) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ).symm :
      _ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)).comp (ContinuousLinearMap.inl ℝ _ ℝ)
  let p := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) ℝ
  have hp : ∀ y, p (j y) = y := fun y => rfl
  obtain ⟨δ, hδ, h⟩ := HigherBord.exists_forall_contractibleSpace_inter_ball
    (A := j '' A) (L := univ) (x := j x) (j ∘ φ) (ψ.comp p) (congrArg j h0)
    (j.contDiff.contDiffAt.comp 0 hφ)
    (hleft.mono fun u hu => ⟨⟨_, hu.1, rfl⟩, by
      rw [ContinuousLinearMap.comp_apply, map_sub, Function.comp_apply, hp, hp, hu.2.1]⟩)
    (by
      have hc : Tendsto p (𝓝 (j x)) (𝓝 x) := p.continuous.tendsto (j x)
      filter_upwards [hc hright] with y hy
      rintro ⟨y, hy', rfl⟩
      have := hy (by rwa [hp])
      rw [hp] at this
      rw [ContinuousLinearMap.comp_apply, map_sub, Function.comp_apply, hp, hp, this])
    ⟨1, one_pos, fun ρ _ => by simpa using convex_ball _ ρ⟩
  refine ⟨δ, hδ, fun C hC hCx r hr hne => ?_⟩
  have := h C hC hCx r hr
  rw [inter_univ] at this
  exact this.resolve_left fun h' => h'.false ⟨_, hne.some_mem⟩

/-- **Small neighbourhoods in a closed manifold.**  The points of a closed manifold have open
neighbourhoods, as small as one likes, such that all intersections of them that are not empty are
contractible. -/
theorem exists_contractibleNeighbourhoods_manifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [CompactSpace M] (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ N : M → Set M, (∀ x, IsOpen (N x) ∧ x ∈ N x ∧ N x ⊆ U x) ∧
      ∀ C : Set M, C.Nonempty → (⋂ x ∈ C, N x).Nonempty →
        ContractibleSpace ↥(⋂ x ∈ C, N x) := by
  obtain ⟨m, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  have hsub := HigherBord.isSubmanifold_range_of_isClosedEmbedding he hemb hde
  let j : M → WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := fun x => WithLp.toLp 2 (e x, 0)
  have hj : Continuous j :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (hemb.continuous.prodMk continuous_const)
  have hjA : ∀ s : Set M, j '' s = (fun y => WithLp.toLp 2 (y, (0 : ℝ))) '' (e '' s) := fun s =>
    (image_image (fun y => WithLp.toLp 2 (y, (0 : ℝ))) e s).symm
  have key : ∀ x : M, ∃ δ > 0, ∀ C : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)), C.Nonempty →
      C ⊆ ball (j x) δ → ∀ r ≤ δ, (range j ∩ ⋂ c ∈ C, ball c r).Nonempty →
        ContractibleSpace ↥(range j ∩ ⋂ c ∈ C, ball c r) := fun x => by
    obtain ⟨c, F, -, hF⟩ := hsub (e x) ⟨x, rfl⟩
    have := exists_contractible_inter_ball (mem_range_self x) hF
    rwa [← image_univ, ← hjA, image_univ] at this
  choose δ hδ hδC using key
  -- one radius for all points
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range hj)
    (c := fun x => ball (j x) (δ x)) (fun _ => isOpen_ball) (by
      rintro _ ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨x, mem_ball_self (hδ x)⟩)
  -- the neighbourhoods, as intersections with balls of `E × ℝ` of the same radius
  have hr : ∀ x : M, ∃ r > 0, r ≤ ε / 2 ∧ e ⁻¹' ball (e x) r ⊆ U x := fun x => by
    obtain ⟨r, hr, h⟩ := ((hemb.isInducing.basis_nhds nhds_basis_ball).mem_iff).1 (hU x)
    exact ⟨min r (ε / 2), lt_min hr (half_pos hε), min_le_right _ _,
      (preimage_mono (ball_subset_ball (min_le_left _ _))).trans h⟩
  choose r hr0 hrε hrU using hr
  let q : M → WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := fun x =>
    WithLp.toLp 2 (e x, √((ε / 2) ^ 2 - r x ^ 2))
  have hq : ∀ x y : M, j y ∈ ball (q x) (ε / 2) ↔ e y ∈ ball (e x) (r x) := fun x y => by
    have h1 : (0 : ℝ) ≤ (ε / 2) ^ 2 - r x ^ 2 :=
      sub_nonneg.2 (pow_le_pow_left₀ (hr0 x).le (hrε x) 2)
    have h2 : dist (j y) (q x) ^ 2 = dist (e y) (e x) ^ 2 + ((ε / 2) ^ 2 - r x ^ 2) := by
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
        dist_eq_norm]
      show ‖e y - e x‖ ^ 2 + ‖(0 : ℝ) - √((ε / 2) ^ 2 - r x ^ 2)‖ ^ 2 = _
      rw [zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1]
    rw [mem_ball, mem_ball, ← sq_lt_sq₀ dist_nonneg (half_pos hε).le, h2,
      ← sq_lt_sq₀ dist_nonneg (hr0 x).le]
    constructor <;> intro h <;> linarith
  refine ⟨fun x => e ⁻¹' ball (e x) (r x), fun x => ⟨isOpen_ball.preimage hemb.continuous,
    mem_ball_self (hr0 x), hrU x⟩, fun C hC ⟨y, hy⟩ => ?_⟩
  have hyC : ∀ x ∈ C, j y ∈ ball (q x) (ε / 2) := fun x hx => (hq x y).2 (mem_iInter₂.1 hy x hx)
  obtain ⟨p, hp⟩ := hball (j y) (mem_range_self y)
  have hqp : q '' C ⊆ ball (j p) (δ p) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hp (ball_subset_ball (half_le_self hε.le) (mem_ball_comm.1 (hyC x hx)))
  have hεp : ε / 2 ≤ δ p := by
    let v : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) := WithLp.toLp 2 (0, ε / 2)
    have hv : ‖v‖ = ε / 2 := by
      rw [WithLp.norm_toLp_snd, Real.norm_of_nonneg (half_pos hε).le]
    have h1 : dist (j y + v) (j p) < δ p := hp (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
      exact half_lt_self hε)
    have h2 : dist (j y - v) (j p) < δ p := hp (by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]
      exact half_lt_self hε)
    have h3 : dist (j y + v) (j y - v) = 2 * (ε / 2) := by
      rw [dist_eq_norm, add_sub_sub_cancel, ← two_smul ℝ v, norm_smul, hv, Real.norm_two]
    linarith [dist_triangle_right (j y + v) (j y - v) (j p)]
  have hinj : Function.Injective j := fun x x' h =>
    hemb.injective (congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) => z.fst) h)
  have himg : j '' (⋂ x ∈ C, e ⁻¹' ball (e x) (r x)) =
      range j ∩ ⋂ c ∈ q '' C, ball c (ε / 2) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_range_self x, mem_iInter₂.2 ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      exact (hq c x).2 (mem_iInter₂.1 hx c hc)
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, mem_iInter₂.2 fun c hc => (hq c x).1 (mem_iInter₂.1 hx _ ⟨c, hc, rfl⟩), rfl⟩
  have := hδC p (q '' C) (hC.image q) hqp (ε / 2) hεp (himg ▸ ⟨j y, y, hy, rfl⟩)
  exact (((hj.isClosedEmbedding hinj).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr himg)).contractibleSpace

end FurtherNotions.WeightFiltration
