import Canon.Lemmas.SharedLemmasB.Proofs.OutwardSubsets
import Canon.Other.Proofs.Manifold.BoundaryOrientation
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Outward vectors, in a coordinate space and intrinsically

For a manifold with boundary `W`, `Canon.IsOutwardVector J x ν` says that the vector `ν` at the
boundary point `x`, read in the chart at `x`, points out of the model.  For a subset `M` of a
coordinate space `ℝ^A`, `CoordinateSpace.IsOutwardVector M n x v` says that `v` is not tangent to
the boundary of `M` and is the velocity of a path in `M` that ends at `x`.  We prove that the
differential of an embedding of `W` onto `M` carries the outward vectors of the first kind to those
of the second.

## Main results

* `Published.Links.OutwardVector.isOutwardVector_mfderiv_iff`: the agreement for an embedded
  manifold with boundary.
* `Published.Links.OutwardVector.setOf_isOutwardVector_eq_image`: all outward vectors of the image
  arise in this way.
* `Published.Links.OutwardVector.isOutwardVector_derivMap_iff`: the agreement in a parametrization
  of an arbitrary smooth manifold with boundary in a coordinate space.
-/

open Set Topology CoordinateSpace SharedLemmasB.OutwardVectors
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.OutwardVector

variable {n : ℕ} [NeZero n]

/-- A vector at a point of a manifold modelled on the half-space is outward exactly when the point
lies on the boundary and the first coordinate of the vector is negative. -/
theorem isOutwardVector_iff_neg {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] (x : W) (ν : EuclideanSpace ℝ (Fin n)) :
    Canon.IsOutwardVector (𝓡∂ n) x ν ↔ (𝓡∂ n).IsBoundaryPoint x ∧ ν 0 < 0 := by
  refine and_congr_right fun hx => ?_
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at hx
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  have h (t : ℝ) : (extChartAt (𝓡∂ n) x x - t • ν) 0 = - (t * ν 0) := by
    rw [PiLp.sub_apply, PiLp.smul_apply, ← hx, zero_sub, smul_eq_mul]
  constructor
  · rintro ⟨t, ht, h'⟩
    have h' : 0 < (extChartAt (𝓡∂ n) x x - t • ν) 0 := h'
    rw [h] at h'
    exact (pos_iff_neg_of_mul_neg (neg_pos.1 h')).1 ht
  · intro hν
    refine ⟨1, one_pos, ?_⟩
    change 0 < (extChartAt (𝓡∂ n) x x - (1 : ℝ) • ν) 0
    rw [h]
    linarith

section Parametrization

variable {A : Type*} [Finite A] {M : Set (A → ℝ)}

/-- In a parametrization of a smooth manifold with boundary `M` by the half-space, the images of the
outward vectors at points of the bounding hyperplane are outward, and no other image is. -/
theorem isOutwardVector_derivMap_iff_neg (hM : IsSmoothManifoldWithBoundary M n)
    (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ} (hu : u ∈ φ.source) (w : Fin n → ℝ) :
    CoordinateSpace.IsOutwardVector M n (φ.toFun u : M) (derivMap φ u w) ↔ u 0 = 0 ∧ w 0 < 0 := by
  constructor
  · intro h
    have h0 := (mem_manifoldBoundary_iff hM φ hu).1 h.1
    exact ⟨h0, (isOutwardVector_iff hM φ hu h0 w).1 h⟩
  · rintro ⟨h0, hw⟩
    exact (isOutwardVector_iff hM φ hu h0 w).2 hw

omit [NeZero n] in
/-- An outward vector of a subset of a coordinate space is tangent to it: it lies in the image of
the derivative of every parametrization. -/
theorem exists_derivMap_eq (φ : HalfSpaceParametrization M n) {u : Fin n → ℝ} (hu : u ∈ φ.source)
    {v : A → ℝ} (hv : CoordinateSpace.IsOutwardVector M n (φ.toFun u : M) v) :
    ∃ w, derivMap φ u w = v := by
  cases nonempty_fintype A
  obtain ⟨p, hp⟩ := hv.2.2
  have hs : Ico 0 p.ε ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE p.ε_pos
  obtain ⟨-, w, -, -, hw, -⟩ := exists_lift φ hu (s := Ico 0 p.ε)
    (uniqueDiffOn_Ico 0 p.ε 0 ⟨le_rfl, p.ε_pos⟩) ⟨le_rfl, p.ε_pos⟩ p.mapsTo p.map_zero
    (v := p.velocity) fun a => by
      have := (p.smoothOn a).differentiableOn (by simp) 0 ⟨le_rfl, p.ε_pos⟩
      exact (this.mono_of_mem_nhdsWithin hs).hasDerivWithinAt.mono fun t ht => ht.1
  obtain ⟨D, -, hD, -, -⟩ := exists_leftInverse φ hu
  refine ⟨-w, ?_⟩
  rw [← hD, map_neg, hD, hw, hp, neg_neg]

/-- **Outward vectors in a parametrization.**  Let `φ` be a parametrization by the half-space of a
smooth manifold with boundary `M` in a coordinate space.  A vector points out of `M` in the sense of
`CoordinateSpace.IsOutwardVector` exactly when it is the image of a vector that points out of the
half-space in the sense of `Canon.IsOutwardVector`. -/
theorem isOutwardVector_derivMap_iff (hM : IsSmoothManifoldWithBoundary M n)
    (φ : HalfSpaceParametrization M n) (x : EuclideanHalfSpace n) (hx : x.1.ofLp ∈ φ.source)
    (v : A → ℝ) :
    CoordinateSpace.IsOutwardVector M n (φ.toFun x.1.ofLp : M) v ↔
      ∃ w, Canon.IsOutwardVector (𝓡∂ n) x w ∧ derivMap φ x.1.ofLp w.ofLp = v := by
  have key (w : EuclideanSpace ℝ (Fin n)) : Canon.IsOutwardVector (𝓡∂ n) x w ↔
      CoordinateSpace.IsOutwardVector M n (φ.toFun x.1.ofLp : M) (derivMap φ x.1.ofLp w.ofLp) := by
    rw [isOutwardVector_derivMap_iff_neg hM φ hx, isOutwardVector_iff_neg,
      ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    exact and_congr_left fun _ => eq_comm
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := exists_derivMap_eq φ hx h
    exact ⟨WithLp.toLp 2 w, (key _).2 h, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (key w).1 hw

end Parametrization

section Embedding

variable {A : Type*} [Fintype A] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] {ι : W → A → ℝ}

/-- The derivative at the point `u`, in coordinates, of an embedding read in the chart at `x`. -/
def coordDeriv (ι : W → A → ℝ) (x : W) (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] A → ℝ :=
  ((mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 u))).comp
    (mfderivWithin (𝓡 n) (𝓡∂ n) (extChartAt (𝓡∂ n) x).symm (range (𝓡∂ n)) (WithLp.toLp 2 u))).comp
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The map `coordDeriv` is the derivative of the embedding in coordinates. -/
theorem hasFDerivWithinAt_coordDeriv (hι : ContMDiff (𝓡∂ n) 𝓘(ℝ, A → ℝ) ∞ ι) (x : W)
    {u : Fin n → ℝ} (hu : WithLp.toLp 2 u ∈ (extChartAt (𝓡∂ n) x).target) :
    HasFDerivWithinAt (fun w : Fin n → ℝ => ι ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 w)))
      (coordDeriv ι x u) {w | WithLp.toLp 2 w ∈ (extChartAt (𝓡∂ n) x).target} u := by
  have h : HasFDerivWithinAt (ι ∘ (extChartAt (𝓡∂ n) x).symm)
      ((mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 u))).comp
        (mfderivWithin (𝓡 n) (𝓡∂ n) (extChartAt (𝓡∂ n) x).symm (range (𝓡∂ n)) (WithLp.toLp 2 u)))
      (range (𝓡∂ n)) (WithLp.toLp 2 u) :=
    ((hι.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt _
      (mdifferentiableWithinAt_extChartAt_symm hu).hasMFDerivWithinAt).hasFDerivWithinAt
  exact HasFDerivWithinAt.comp u h
    (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.hasFDerivWithinAt
    fun _ hw => extChartAt_target_subset_range x hw

/-- The coordinates of the derivative of the embedding are the derivatives of its coordinates. -/
theorem fderivWithin_apply_eq_coordDeriv (hι : ContMDiff (𝓡∂ n) 𝓘(ℝ, A → ℝ) ∞ ι) (x : W)
    {u : Fin n → ℝ} (hu : WithLp.toLp 2 u ∈ (extChartAt (𝓡∂ n) x).target) (v : Fin n → ℝ)
    (a : A) :
    fderivWithin ℝ (fun w : Fin n → ℝ => ι ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 w)) a)
      {w | WithLp.toLp 2 w ∈ (extChartAt (𝓡∂ n) x).target} u v = coordDeriv ι x u v a := by
  have hs : UniqueDiffWithinAt ℝ
      {w : Fin n → ℝ | WithLp.toLp 2 w ∈ (extChartAt (𝓡∂ n) x).target} u :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.uniqueDiffOn_preimage_iff.2
      (uniqueDiffOn_extChartAt_target x) u hu
  rw [(hasFDerivWithinAt_pi'.1 (hasFDerivWithinAt_coordDeriv hι x hu) a).fderivWithin hs]
  rfl

/-- For an immersion the derivative in coordinates is injective. -/
theorem coordDeriv_injective
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x)) (x : W)
    {u : Fin n → ℝ} (hu : WithLp.toLp 2 u ∈ (extChartAt (𝓡∂ n) x).target) :
    Function.Injective (coordDeriv ι x u) :=
  (hd _).comp ((isInvertible_mfderivWithin_extChartAt_symm hu).injective.comp
    (EuclideanSpace.equiv (Fin n) ℝ).symm.injective)

/-- At the point `x` the derivative in coordinates is the differential of the embedding. -/
theorem coordDeriv_self (x : W) (v : EuclideanSpace ℝ (Fin n)) :
    coordDeriv ι x (extChartAt (𝓡∂ n) x x).ofLp v.ofLp = mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x v := by
  have h (y : W) (hy : y = x) (w : EuclideanSpace ℝ (Fin n)) (hw : w = v) :
      mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι y w = mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x v := by
    subst hy hw
    rfl
  exact h _ (extChartAt_to_inv x) _
    (DFunLike.congr_fun (mfderivWithin_range_extChartAt_symm (I := 𝓡∂ n) (x := x)) v)

/-- The chart at `x` of an embedded manifold with boundary, as a parametrization of the image by the
half-space. -/
def chartParametrization (hι : ContMDiff (𝓡∂ n) 𝓘(ℝ, A → ℝ) ∞ ι) (he : IsEmbedding ι)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x)) (x : W) :
    HalfSpaceParametrization (range ι) n where
  toFun u := ⟨ι ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 u)), mem_range_self _⟩
  invFun y := (extChartAt (𝓡∂ n) x (he.toHomeomorph.symm y)).ofLp
  source := {u | WithLp.toLp 2 u ∈ (extChartAt (𝓡∂ n) x).target}
  target := {y | he.toHomeomorph.symm y ∈ (extChartAt (𝓡∂ n) x).source}
  map_source' u hu := by
    have : he.toHomeomorph.symm (he.toHomeomorph ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 u))) ∈
        (extChartAt (𝓡∂ n) x).source := by
      rw [Homeomorph.symm_apply_apply]
      exact (extChartAt (𝓡∂ n) x).map_target hu
    exact this
  map_target' y hy := (extChartAt (𝓡∂ n) x).map_source hy
  left_inv' u hu := by
    have : (extChartAt (𝓡∂ n) x (he.toHomeomorph.symm (he.toHomeomorph
        ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 u))))).ofLp = u := by
      rw [Homeomorph.symm_apply_apply, (extChartAt (𝓡∂ n) x).right_inv hu]
    exact this
  right_inv' y hy := by
    have : he.toHomeomorph ((extChartAt (𝓡∂ n) x).symm
        (extChartAt (𝓡∂ n) x (he.toHomeomorph.symm y))) = y := by
      rw [(extChartAt (𝓡∂ n) x).left_inv hy, Homeomorph.apply_symm_apply]
    exact this
  isRelOpen_source := by
    refine ⟨(fun u : Fin n → ℝ => (𝓡∂ n).symm (WithLp.toLp 2 u)) ⁻¹' (chartAt _ x).target,
      (chartAt _ x).open_target.preimage ((𝓡∂ n).continuous_symm.comp (PiLp.continuous_toLp 2 _)),
      ?_⟩
    ext u
    rw [extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
    refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h => h 0 rfl⟩
    obtain rfl : i = 0 := Fin.ext hi
    exact h
  isOpen_target := (isOpen_extChartAt_source x).preimage he.toHomeomorph.symm.continuous
  continuousOn_toFun := he.toHomeomorph.continuous.comp_continuousOn
    ((continuousOn_extChartAt_symm x).comp (PiLp.continuous_toLp 2 _).continuousOn fun _ h => h)
  continuousOn_invFun := (PiLp.continuous_ofLp 2 _).comp_continuousOn
    ((continuousOn_extChartAt x).comp he.toHomeomorph.symm.continuous.continuousOn fun _ h => h)
  smoothOn := contDiffOn_pi.1 <|
    (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.comp
      (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffOn fun _ h => h
  linearIndependent u hu := by
    have hinj : Function.Injective (coordDeriv ι x u : (Fin n → ℝ) →ₗ[ℝ] A → ℝ) :=
      coordDeriv_injective hd x hu
    have h := (Pi.basisFun ℝ (Fin n)).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hinj)
    have e : (fun i => partialDerivWithin (fun w : Fin n → ℝ =>
        ι ((extChartAt (𝓡∂ n) x).symm (WithLp.toLp 2 w)))
        {w | WithLp.toLp 2 w ∈ (extChartAt (𝓡∂ n) x).target} i u) =
        (coordDeriv ι x u : (Fin n → ℝ) →ₗ[ℝ] A → ℝ) ∘ Pi.basisFun ℝ (Fin n) := by
      funext i a
      rw [Function.comp_apply, Pi.basisFun_apply]
      exact fderivWithin_apply_eq_coordDeriv hι x hu _ a
    exact e ▸ h

/-- The image of an embedded manifold with boundary is a smooth manifold with boundary. -/
theorem isSmoothManifoldWithBoundary_range (hι : ContMDiff (𝓡∂ n) 𝓘(ℝ, A → ℝ) ∞ ι)
    (he : IsEmbedding ι) (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x)) :
    IsSmoothManifoldWithBoundary (range ι) n := by
  rintro _ ⟨x, rfl⟩
  refine ⟨chartParametrization hι he hd x, ?_⟩
  have : he.toHomeomorph.symm (he.toHomeomorph x) ∈ (extChartAt (𝓡∂ n) x).source := by
    rw [Homeomorph.symm_apply_apply]
    exact mem_extChartAt_source x
  exact this

/-- **All outward vectors of an embedded manifold.**  Let `ι` be a smooth embedding of a manifold
with boundary `W` into a coordinate space.  The vectors that point out of the image at `ι x`, in the
sense of `CoordinateSpace.IsOutwardVector`, are the images under the differential of `ι` of the
vectors that point out of `W` at `x`, in the sense of `Canon.IsOutwardVector`. -/
theorem setOf_isOutwardVector_eq_image (hι : ContMDiff (𝓡∂ n) 𝓘(ℝ, A → ℝ) ∞ ι)
    (he : IsEmbedding ι) (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x)) (x : W) :
    {v | CoordinateSpace.IsOutwardVector (range ι) n (ι x) v} =
      mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x '' {ν | Canon.IsOutwardVector (𝓡∂ n) x ν} := by
  have hM := isSmoothManifoldWithBoundary_range hι he hd
  set φ := chartParametrization hι he hd x
  have hu : (extChartAt (𝓡∂ n) x x).ofLp ∈ φ.source := mem_extChartAt_target x
  have hx : (φ.toFun (extChartAt (𝓡∂ n) x x).ofLp : A → ℝ) = ι x :=
    congrArg ι (extChartAt_to_inv x)
  have hv (w : EuclideanSpace ℝ (Fin n)) : derivMap φ (extChartAt (𝓡∂ n) x x).ofLp w.ofLp =
      mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x w :=
    (funext fun a => fderivWithin_apply_eq_coordDeriv hι x hu w.ofLp a).trans (coordDeriv_self x w)
  have key (w : EuclideanSpace ℝ (Fin n)) : Canon.IsOutwardVector (𝓡∂ n) x w ↔
      CoordinateSpace.IsOutwardVector (range ι) n (φ.toFun (extChartAt (𝓡∂ n) x x).ofLp)
        (derivMap φ (extChartAt (𝓡∂ n) x x).ofLp w.ofLp) := by
    rw [isOutwardVector_derivMap_iff_neg hM φ hu, isOutwardVector_iff_neg,
      ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    exact and_congr_left fun _ => eq_comm
  ext v
  constructor
  · intro h
    have h : CoordinateSpace.IsOutwardVector (range ι) n (ι x) v := h
    rw [← hx] at h
    obtain ⟨w, rfl⟩ := exists_derivMap_eq φ hu h
    exact ⟨WithLp.toLp 2 w, (key _).2 h, (hv _).symm⟩
  · rintro ⟨w, hw, rfl⟩
    have h := (key w).1 hw
    rw [hx] at h
    exact (congrArg (CoordinateSpace.IsOutwardVector (range ι) n (ι x)) (hv w)).mp h

/-- **Outward vectors.**  Let `ι` be a smooth embedding of a manifold with boundary `W` into a
coordinate space.  A vector points out of `W` at `x`, in the sense of `Canon.IsOutwardVector`,
exactly when its image under the differential of `ι` points out of the image of `W` at `ι x`, in the
sense of `CoordinateSpace.IsOutwardVector`. -/
theorem isOutwardVector_mfderiv_iff (hι : ContMDiff (𝓡∂ n) 𝓘(ℝ, A → ℝ) ∞ ι)
    (he : IsEmbedding ι) (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x)) (x : W)
    (ν : EuclideanSpace ℝ (Fin n)) :
    CoordinateSpace.IsOutwardVector (range ι) n (ι x) (mfderiv (𝓡∂ n) 𝓘(ℝ, A → ℝ) ι x ν) ↔
      Canon.IsOutwardVector (𝓡∂ n) x ν :=
  (Set.ext_iff.1 (setOf_isOutwardVector_eq_image hι he hd x) _).trans (hd x).mem_set_image

end Embedding

end Published.Links.OutwardVector
