/-
An atlas of the standard cobordism of the excision of two three-tori.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.TorusFields
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# An atlas of the standard cobordism of two three-tori

The first piece of a standard cobordism of the excision of two three-tori into one has coordinates
`(t, c, a, b)`: the time, the angle of the height and the two angles of the tori.  The band
`|Im u²| < 1` of the neck has the coordinates `(x, y, a, b)` with `u = x + iy`.  Where the two meet
they differ by `(x, y) ↦ (x² - y², 2 arctan (2 x y))` and whole turns.

## Main definitions

* `GaugeAnalysis.ProductField.atlas`: the atlas given by these coordinates.
* `GaugeAnalysis.ProductField.overlap`: the passage from the neck to the first piece.
-/

noncomputable section

namespace GaugeAnalysis.ProductField

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.TorusModel FarTopology.Excision.TorusFields

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-! ### Coordinates of the two pieces -/

/-- The coordinates of the slice: the two angles of the tori and the angle of the height. -/
def slicePart : Coord 4 →L[ℝ] Coord 3 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (![2, 3, 1] k))

/-- A coordinate of the slice is one of the coordinates. -/
@[simp]
theorem slicePart_apply (x : Coord 4) (k : Fin 3) : slicePart x k = x (![2, 3, 1] k) := rfl

/-- The point of the plane of the first two coordinates. -/
def planePart : Coord 4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj 0 : Coord 4 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj 1 : Coord 4 →L[ℝ] ℝ).smulRight Complex.I

/-- The real part of the point of the plane is the first coordinate. -/
@[simp]
theorem planePart_re (x : Coord 4) : (planePart x).re = x 0 := by simp [planePart]

/-- The imaginary part of the point of the plane is the second coordinate. -/
@[simp]
theorem planePart_im (x : Coord 4) : (planePart x).im = x 1 := by simp [planePart]

/-- The imaginary part of the square of the point of the plane. -/
theorem im_sq_planePart (x : Coord 4) : (planePart x ^ 2).im = 2 * x 0 * x 1 := by
  simp [sq, Complex.mul_im]; ring

/-- The real part of the square of the point of the plane. -/
theorem re_sq_planePart (x : Coord 4) : (planePart x ^ 2).re = x 0 ^ 2 - x 1 ^ 2 := by
  simp [sq, Complex.mul_re]

/-- The time and the point of a copy of the torus with the coordinates `x`. -/
def bodyParam (k : Fin 2) (x : Coord 4) : ℝ × Pair := (x 0, copy k (cover (slicePart x)))

/-- The point of the torus times the plane with the coordinates `x`. -/
def neckParam (x : Coord 4) : (Circle × Circle) × ℂ :=
  ((Circle.exp (x 2), Circle.exp (x 3)), planePart x)

/-- The coordinates in the first piece of the neck point with the coordinates `x`. -/
def overlap (x : Coord 4) : Coord 4 :=
  WithLp.toLp 2 ![x 0 ^ 2 - x 1 ^ 2, 2 * Real.arctan (2 * x 0 * x 1), x 2, x 3]

/-- The passage from the neck to the first piece is smooth. -/
theorem contDiff_overlap : ContDiff ℝ ∞ overlap := by
  refine contDiff_piLp' 2 fun k => ?_
  have h : ContDiff ℝ ∞ fun x : Coord 4 => 2 * Real.arctan (2 * x 0 * x 1) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))
  fin_cases k <;> simp [overlap] <;> first | exact h | fun_prop

/-- The coordinates of the first piece lie off the tori where the height angle is not a turn. -/
theorem bodyParam_mem_iff (k : Fin 2) (x : Coord 4) :
    bodyParam k x ∈ (univ : Set ℝ) ×ˢ torusExample.toriᶜ ↔ Circle.exp (x 1) ≠ 1 := by
  show _ ∧ ¬ copy k (cover (slicePart x)) ∈ coreTori collar ↔ _
  rw [mem_coreTori_collar_iff, cover_eq, angles_mk]
  simp

/-- Equal points of the first piece have equal copies and coordinates equal up to whole turns. -/
theorem exp_eq_of_bodyParam_eq {k l : Fin 2} {x y : Coord 4}
    (h : bodyParam k x = bodyParam l y) : k = l ∧ ∀ m, Circle.exp (x m) = Circle.exp (y m) := by
  obtain ⟨h0, h⟩ := Prod.ext_iff.1 h
  obtain ⟨hk, hc⟩ := copy_injective_iff.1 h
  have h' := congrArg angles hc
  simp only [cover_eq, angles_mk, slicePart_apply, Prod.mk.injEq] at h'
  simp only [bodyParam] at h0
  refine ⟨hk, fun m => ?_⟩
  fin_cases m
  · exact congrArg Circle.exp h0
  · exact h'.2.2
  · exact h'.1
  · exact h'.2.1

/-- Equal points of the neck have coordinates equal up to whole turns. -/
theorem exp_eq_of_neckParam_eq {x y : Coord 4} (h : neckParam x = neckParam y) :
    ∀ m, Circle.exp (x m) = Circle.exp (y m) := by
  obtain ⟨hθ, hu⟩ := Prod.ext_iff.1 h
  obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hθ
  simp only [neckParam] at hu ha hb
  intro m
  fin_cases m
  · simpa using congrArg (fun u : ℂ => Circle.exp u.re) hu
  · simpa using congrArg (fun u : ℂ => Circle.exp u.im) hu
  · exact ha
  · exact hb

/-- Coordinates equal up to whole turns and closer than two are equal. -/
theorem eq_of_exp_eq {n : ℕ} {x y : Coord n} (h : ∀ m, Circle.exp (x m) = Circle.exp (y m))
    (hd : dist x y < 2) : x = y := by
  refine coord_ext fun m => ?_
  have hm : |x m - y m| < 2 := by
    have := PiLp.norm_apply_le (x - y) m
    rw [Real.norm_eq_abs, ← dist_eq_norm] at this
    exact lt_of_le_of_lt (by simpa using this) hd
  by_contra hne
  refine exp_ne_one (abs_pos.2 (sub_ne_zero.2 hne))
    (hm.trans (by linarith [Real.two_le_pi])) ?_
  rw [Circle.exp_sub, h m, div_self']

/-- A continuous map equal to another up to whole turns differs from it locally by a constant. -/
theorem fderiv_eq_of_exp_eq {n : ℕ} {U : Set (Coord n)} {r : Coord n} {ψ φ : Coord n → Coord n}
    (hU : IsOpen U) (hr : r ∈ U) (hψ : ContinuousOn ψ U) (hφ : ContinuousOn φ U)
    (h : ∀ q ∈ U, ∀ m, Circle.exp (ψ q m) = Circle.exp (φ q m)) :
    fderiv ℝ ψ r = fderiv ℝ φ r := by
  have hn : ∀ᶠ q in 𝓝 r, dist (ψ q) (φ q + (ψ r - φ r)) < 2 :=
    ((hψ.continuousAt (hU.mem_nhds hr)).dist ((hφ.continuousAt (hU.mem_nhds hr)).add
      continuousAt_const)).eventually_lt continuousAt_const (by simp)
  have e : ψ =ᶠ[𝓝 r] fun q => φ q + (ψ r - φ r) := by
    filter_upwards [hU.mem_nhds hr, hn] with q hq hq'
    refine eq_of_exp_eq (fun m => ?_) hq'
    simp [Circle.exp_add, Circle.exp_sub, h q hq m, h r hr m]
  rw [e.fderiv_eq, fderiv_add_const]

/-! ### Differentials of the coordinates -/

/-- A linear map between spaces of dimension four that vanishes only at zero is bijective. -/
theorem bijective_of_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hF : Module.finrank ℝ F = 4) (L : Coord 4 →ₗ[ℝ] F) (h : ∀ v, L v = 0 → v = 0) :
    Function.Bijective L := by
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 h
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [hF])).1 hi⟩

/-- The coordinates of the first piece are smooth. -/
theorem contMDiff_bodyParam (k : Fin 2) :
    ContMDiff (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (bodyParam k) :=
  ((EuclideanSpace.proj 0 : Coord 4 →L[ℝ] ℝ).contDiff.contMDiff).prodMk
    (((contMDiff_copy k).comp contMDiff_cover).comp slicePart.contDiff.contMDiff)

/-- The differential of the coordinates of the first piece. -/
theorem mfderiv_bodyParam (k : Fin 2) (x v : Coord 4) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) (bodyParam k) x v =
      ((v 0 : ℝ), mfderiv (𝓡 3) (𝓡 3) (copy k ∘ cover) (slicePart x) (slicePart v)) := by
  have h := ((EuclideanSpace.proj 0 : Coord 4 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt (x := x)).prodMk
    (((((contMDiff_copy k).comp contMDiff_cover) _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      slicePart.hasFDerivAt.hasMFDerivAt)
  exact DFunLike.congr_fun h.mfderiv v

/-- The differential of the coordinates of the first piece is invertible. -/
theorem bijective_mfderiv_bodyParam (k : Fin 2) (x : Coord 4) :
    Function.Bijective (mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) (bodyParam k) x) := by
  let L : Coord 4 →ₗ[ℝ] ℝ × Coord 3 :=
    (mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) (bodyParam k) x).toLinearMap
  refine bijective_of_eq_zero (by simp [Module.finrank_prod]) L fun v hv => ?_
  obtain ⟨h0, hs⟩ := Prod.ext_iff.1 ((mfderiv_bodyParam k x v).symm.trans hv)
  have hs' : slicePart v = 0 :=
    (bijective_mfderiv_copy_cover k (slicePart x)).injective (hs.trans (map_zero _).symm)
  refine coord_ext fun m => ?_
  fin_cases m
  · exact h0
  · exact congrArg (fun z : Coord 3 => z 2) hs'
  · exact congrArg (fun z : Coord 3 => z 0) hs'
  · exact congrArg (fun z : Coord 3 => z 1) hs'

/-- The coordinates of the neck are smooth. -/
theorem contMDiff_neckParam :
    ContMDiff (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) ∞ neckParam :=
  ((contMDiff_circleExp.comp (EuclideanSpace.proj 2 : Coord 4 →L[ℝ] ℝ).contDiff.contMDiff).prodMk
    (contMDiff_circleExp.comp
      (EuclideanSpace.proj 3 : Coord 4 →L[ℝ] ℝ).contDiff.contMDiff)).prodMk
    planePart.contDiff.contMDiff

/-- The differential of the coordinates of the neck. -/
theorem mfderiv_neckParam (x v : Coord 4) :
    mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) neckParam x v =
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (x 2) (v 2),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (x 3) (v 3)), planePart v) := by
  have he : ∀ m : Fin 4, HasMFDerivAt (𝓡 4) (𝓡 1) (fun y : Coord 4 => Circle.exp (y m)) x
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (x m)).comp (EuclideanSpace.proj m)) := fun m =>
    (((contMDiff_circleExp (m := ∞)) (x m)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (EuclideanSpace.proj m : Coord 4 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
  exact DFunLike.congr_fun
    (((he 2).prodMk (he 3)).prodMk planePart.hasFDerivAt.hasMFDerivAt).mfderiv v

/-- The differential of the coordinates of the neck is invertible. -/
theorem bijective_mfderiv_neckParam (x : Coord 4) :
    Function.Bijective (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) neckParam x) := by
  let L : Coord 4 →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℂ :=
    (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) neckParam x).toLinearMap
  refine bijective_of_eq_zero (by simp [Module.finrank_prod]) L fun v hv => ?_
  obtain ⟨hθ, hu⟩ := Prod.ext_iff.1 ((mfderiv_neckParam x v).symm.trans hv)
  obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hθ
  have hi : ∀ t : ℝ, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun t =>
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).injective
  refine coord_ext fun m => ?_
  fin_cases m
  · simpa using congrArg Complex.re hu
  · simpa using congrArg Complex.im hu
  · exact hi _ (ha.trans (map_zero _).symm)
  · exact hi _ (hb.trans (map_zero _).symm)

/-! ### The charts -/

/-- The charts are indexed by a centre and, for the first piece, a copy of the torus. -/
abbrev ChartIndex : Type := (Fin 2 × Coord 4) ⊕ Coord 4

/-- The domain of a chart: a small ball, off the tori or in the band of the neck. -/
def chartDomain : ChartIndex → Set (Coord 4)
  | .inl (_, c) => Metric.ball c 1 ∩ {x | Circle.exp (x 1) ≠ 1}
  | .inr c => Metric.ball c 1 ∩ {x | |2 * x 0 * x 1| < 1}

variable (S : torusExample.StandardCobordism)

/-- A chart of the standard cobordism. -/
def chartMap : ChartIndex → Coord 4 → S.W
  | .inl (k, _) => S.body ∘ bodyParam k
  | .inr _ => S.neck ∘ neckParam

/-- The domains of the charts are open. -/
theorem isOpen_chartDomain : ∀ i, IsOpen (chartDomain i)
  | .inl (k, c) => Metric.isOpen_ball.inter
      (isClosed_eq (Circle.exp.continuous.comp (by fun_prop)) continuous_const).isOpen_compl
  | .inr c => Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)

/-- The charts are local diffeomorphisms on their domains. -/
theorem isLocalDiffeomorphAt_chartMap :
    ∀ i, ∀ x ∈ chartDomain i, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (chartMap S i) x := by
  intro i x hx
  have smooth : ∀ i, ∀ x ∈ chartDomain i, ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartMap S i) x
    | .inl (k, c), x, hx =>
      ContMDiffAt.comp (g := S.body) x
        (S.isLocalDiffeomorphOn_body ⟨_, (bodyParam_mem_iff k x).2 hx.2⟩).contMDiffAt
        (contMDiff_bodyParam k x)
    | .inr c, x, _ => (S.isLocalDiffeomorph_neck.contMDiff.comp contMDiff_neckParam) x
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_chartDomain i).mem_nhds hx] with y hy using smooth i y hy
  rcases i with ⟨k, c⟩ | c
  · have hb := S.isLocalDiffeomorphOn_body ⟨_, (bodyParam_mem_iff k x).2 hx.2⟩
    show Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (S.body ∘ bodyParam k) x)
    rw [mfderiv_comp x (hb.mdifferentiableAt (by simp))
      ((contMDiff_bodyParam k x).mdifferentiableAt (by simp))]
    exact (hb.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_bodyParam k x)
  · have hn := S.isLocalDiffeomorph_neck (neckParam x)
    show Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (S.neck ∘ neckParam) x)
    rw [mfderiv_comp x (hn.mdifferentiableAt (by simp))
      ((contMDiff_neckParam x).mdifferentiableAt (by simp))]
    exact (hn.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_neckParam x)

/-- A standard cobordism of two three-tori has no singular surface. -/
theorem surface_eq_empty : S.surface = ∅ := by
  rw [TorusExcision.StandardCobordism.surface]
  simp

/-- The atlas of the standard cobordism by the coordinates of the two pieces. -/
def atlas : BifoldAtlas 4 (𝓡 4) S.W S.surface where
  Index := ChartIndex
  axes _ := ∅
  card_axes _ := by simp
  domain := chartDomain
  isOpen_domain := isOpen_chartDomain
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart := chartMap S
  continuousOn_chart i x hx :=
    (isLocalDiffeomorphAt_chartMap S i x hx).contMDiffAt.continuousAt.continuousWithinAt
  isOpen_image i U hU hsub := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hΦ, e⟩ := isLocalDiffeomorphAt_chartMap S i x (hsub hx)
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hU) inter_subset_left).mem_nhds ⟨x, ⟨hΦ, hx⟩, (e hΦ).symm⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, e hz.1⟩
  chart_eq_iff i x hx y hy := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [signAct_one]
      rcases i with ⟨k, c⟩ | c
      · exact (eq_of_exp_eq (exp_eq_of_bodyParam_eq (S.injOn_body
          ((bodyParam_mem_iff k x).2 hx.2) ((bodyParam_mem_iff k y).2 hy.2) h)).2
          (by linarith [dist_triangle_right x y c, Metric.mem_ball.1 hx.1,
            Metric.mem_ball.1 hy.1])).symm
      · exact (eq_of_exp_eq (exp_eq_of_neckParam_eq (S.injective_neck h))
          (by linarith [dist_triangle_right x y c, Metric.mem_ball.1 hx.1,
            Metric.mem_ball.1 hy.1])).symm
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff i x _ := by simp [surface_eq_empty, isFree_empty]
  exists_chart p := by
    by_cases hp : p ∈ S.body '' (univ ×ˢ torusExample.toriᶜ)
    · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hp
      obtain ⟨k, q, rfl⟩ := exists_copy y
      obtain ⟨z, rfl, -⟩ := exists_cover_eq q fun h => hy ((mem_coreTori_collar_iff k q).2 h)
      set x : Coord 4 := WithLp.toLp 2 ![t, z 2, z 0, z 1] with hx
      have e : bodyParam k x = (t, copy k (cover z)) := by
        refine Prod.ext (by simp [bodyParam, hx]) (congrArg (fun w => copy k (cover w)) ?_)
        ext m
        fin_cases m <;> simp [hx]
      exact ⟨.inl (k, x), x, ⟨Metric.mem_ball_self one_pos,
        (bodyParam_mem_iff k x).1 (e ▸ mk_mem_prod trivial hy)⟩, congrArg S.body e⟩
    · have hp' := S.cover.symm.subset (mem_univ p)
      obtain ⟨⟨⟨a, b⟩, u⟩, rfl⟩ := hp'.resolve_left hp
      have hu : (u ^ 2).im = 0 := by
        by_contra h
        exact hp ⟨_, mk_mem_prod trivial
          (torusExample.isCollarPair.notMem_coreTori _ _ h), (S.neck_eq _ u h).symm⟩
      obtain ⟨α, rfl⟩ := Circle.exp_surjective a
      obtain ⟨β, rfl⟩ := Circle.exp_surjective b
      set x : Coord 4 := WithLp.toLp 2 ![u.re, u.im, α, β] with hx
      have e : neckParam x = ((Circle.exp α, Circle.exp β), u) :=
        Prod.ext (by simp [neckParam, hx]) (Complex.ext (by simp [neckParam, hx])
          (by simp [neckParam, hx]))
      refine ⟨.inr x, x, ⟨Metric.mem_ball_self one_pos, ?_⟩, congrArg S.neck e⟩
      show |_| < (1 : ℝ)
      rw [← im_sq_planePart, show planePart x = u from congrArg Prod.snd e, hu]
      simp
  contMDiffAt_chart i x hx _ := (isLocalDiffeomorphAt_chartMap S i x hx).contMDiffAt
  bijective_mfderiv i x hx _ :=
    ((isLocalDiffeomorphAt_chartMap S i x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  exists_lift i j x hx y hy h := by
    obtain ⟨Φ, hΦ, e⟩ := isLocalDiffeomorphAt_chartMap S j y hy
    have hc : ContinuousOn (chartMap S i) (chartDomain i) := fun q hq =>
      (isLocalDiffeomorphAt_chartMap S i q hq).contMDiffAt.continuousAt.continuousWithinAt
    have hU₁ : IsOpen (chartDomain i ∩ chartMap S i ⁻¹' Φ.target) :=
      hc.isOpen_inter_preimage (isOpen_chartDomain i) Φ.open_target
    have hψ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (Φ.symm ∘ chartMap S i)
        (chartDomain i ∩ chartMap S i ⁻¹' Φ.target) :=
      Φ.contMDiffOn_invFun.comp (fun q hq =>
        (isLocalDiffeomorphAt_chartMap S i q hq.1).contMDiffAt.contMDiffWithinAt)
        inter_subset_right
    have hxy : Φ.symm (chartMap S i x) = y := by
      rw [h, e hΦ]
      exact Φ.left_inv' hΦ
    refine ⟨_, Φ.symm ∘ chartMap S i,
      hψ.continuousOn.isOpen_inter_preimage hU₁ (isOpen_chartDomain j), ⟨⟨hx, ?_⟩, ?_⟩,
      fun q hq => hq.1.1, hxy, fun q hq => hq.2,
      (contMDiffOn_iff_contDiffOn.1 hψ).mono inter_subset_left, fun q hq => ?_⟩
    · rw [mem_preimage, h, e hΦ]
      exact Φ.map_source' hΦ
    · rw [mem_preimage, Function.comp_apply, hxy]
      exact hy
    · exact (e (Φ.map_target' hq.1.2)).trans (Φ.right_inv' hq.1.2)

/-- A neck point off the rays with the coordinates `x` is the point of the first piece with the
coordinates `overlap x`, in the copy of the side of the plane. -/
theorem chart_neck_eq {x : Coord 4} (h : 2 * x 0 * x 1 ≠ 0) :
    S.neck (neckParam x) = S.body (bodyParam (if 0 < x 1 then 0 else 1) (overlap x)) := by
  refine (S.neck_eq _ _ (by rwa [im_sq_planePart])).trans (congrArg S.body ?_)
  rw [re_sq_planePart, im_sq_planePart, planePart_im]
  refine Prod.ext (by simp [bodyParam, overlap]) ?_
  show collar _ _ = copy _ (cover _)
  rw [collar_eq, cover_eq]
  simp [overlap, heightAngle]

/-- Where the band of the neck meets the first piece the square is not real. -/
theorem two_mul_ne_zero_of_eq {k : Fin 2} {x z : Coord 4} (hx : Circle.exp (x 1) ≠ 1)
    (h : S.body (bodyParam k x) = S.neck (neckParam z)) : 2 * z 0 * z 1 ≠ 0 := fun h0 =>
  S.neck_notMem _ _ ((im_sq_planePart z).trans h0)
    ⟨_, (bodyParam_mem_iff k x).2 hx, h⟩

/-- The coordinates in the first piece of a common point agree with `overlap` of those in the neck
up to whole turns. -/
theorem exp_eq_of_body_eq_neck {k : Fin 2} {x z : Coord 4} (hx : Circle.exp (x 1) ≠ 1)
    (h : S.body (bodyParam k x) = S.neck (neckParam z)) :
    x 0 = z 0 ^ 2 - z 1 ^ 2 ∧ ∀ m, Circle.exp (x m) = Circle.exp (overlap z m) := by
  have h0 := two_mul_ne_zero_of_eq S hx h
  rw [chart_neck_eq S h0] at h
  have hne : 2 * Real.arctan (2 * z 0 * z 1) ≠ 0 := by simpa [Real.arctan_eq_zero_iff] using h0
  have hlt : |2 * Real.arctan (2 * z 0 * z 1)| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [Real.arctan_lt_pi_div_two (2 * z 0 * z 1),
      Real.neg_pi_div_two_lt_arctan (2 * z 0 * z 1), Real.pi_pos]
  have e := S.injOn_body ((bodyParam_mem_iff k x).2 hx) ((bodyParam_mem_iff _ (overlap z)).2
    (by simpa [overlap] using exp_ne_one (abs_pos.2 hne) hlt)) h
  exact ⟨by simpa [bodyParam, overlap] using congrArg Prod.fst e, (exp_eq_of_bodyParam_eq e).2⟩

end GaugeAnalysis.ProductField

end
