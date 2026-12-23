/-
The deck group of a hyperbolic manifold of finite volume is a lattice.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelTransitive
import Canon.Lemmas.Hyperbolic.Rigidity.DeckIsometries
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.RiemannianCover
import Canon.Lemmas.Riemannian.VolumePullback
import Mathlib.Analysis.Matrix.PosDef

/-!
# The volume of a hyperbolic manifold and its deck group

In hyperboloid coordinates the volume element of hyperbolic space defines a measure that every
isometry preserves.  If `Φ` is a developing cover of a manifold, a measurable set on which `Φ` is
injective has at most the volume of the manifold.  So finite volume bounds the number of disjoint
balls of one radius that `Φ` maps injectively, which is the thick-part condition of a torsion-free
lattice.

* `Hyperbolic.HyperboloidCoord.volumeMeasure`: the hyperbolic volume in hyperboloid coordinates.
* `Hyperbolic.HyperboloidCoord.IsModel.volumeMeasure_image_isometryEquiv`: it is invariant.
* `Hyperbolic.IsDevelopingCover.volumeMeasure_le_volume`: it is bounded by the volume of the
  manifold on sets that the developing cover maps injectively.
* `Hyperbolic.IsDevelopingCover.volumeMeasure_image_le_volume`: the covolume bound for sets
  disjoint from their translates by the deck group.
* `Hyperbolic.HalfSpaceModel.isTorsionFreeLattice_of_volume_lt_top`: the deck group of a
  manifold of finite volume is a torsion-free lattice.
-/

open MeasureTheory Metric Set Filter Manifold Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

namespace HyperboloidCoord

/-- The volume of hyperbolic space as a measure on the hyperboloid coordinates: the Lebesgue
measure with the square root of the Gram determinant of the metric as density. -/
def volumeMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun v => Riemannian.gramDensity (metric v)

/-- The metric of the hyperboloid is positive definite. -/
theorem metric_self_pos (v a : EuclideanSpace ℝ (Fin n)) (ha : a ≠ 0) : 0 < metric v a a := by
  rw [metric_apply, real_inner_self_eq_norm_sq]
  have h1 : ⟪v, a⟫ * ⟪v, a⟫ ≤ ‖v‖ ^ 2 * ‖a‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le v a
  have h2 : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 ha) 2
  rw [sub_pos, inv_mul_lt_iff₀ (by positivity)]
  nlinarith

/-- The volume element of hyperbolic space is positive. -/
theorem gramDensity_metric_pos (v : EuclideanSpace ℝ (Fin n)) :
    0 < Riemannian.gramDensity (metric v) := by
  refine ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (Matrix.PosDef.det_pos ?_))
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_)
    fun x hx => ?_
  · simp only [Matrix.of_apply, star_trivial, metric_apply]
    rw [real_inner_comm (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))]
    ring
  · have hsum : (star x ⬝ᵥ (Matrix.of fun i j : Fin n =>
        metric v (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).mulVec x) =
        metric v (∑ i, x i • EuclideanSpace.single i (1 : ℝ))
          (∑ i, x i • EuclideanSpace.single i (1 : ℝ)) := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    refine metric_self_pos v _ fun h => hx (funext fun i => ?_)
    have h' := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) h
    simpa [Finset.sum_apply, Pi.single_apply] using h'

/-- A nonempty open set has positive volume. -/
theorem volumeMeasure_pos_of_isOpen {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < volumeMeasure n U := by
  refine pos_iff_ne_zero.2 fun h => (hU.measure_pos volume hne).ne' ?_
  have hc : Measurable fun v : EuclideanSpace ℝ (Fin n) => Riemannian.gramDensity (metric v) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ?_)
    refine Continuous.measurable (Continuous.matrix_det (continuous_matrix fun i j => ?_))
    simp only [metric_apply]
    fun_prop (disch := intros; positivity)
  rw [volumeMeasure, withDensity_apply_eq_zero hc,
    show {x | Riemannian.gramDensity (metric x) ≠ 0} = univ from
      eq_univ_of_forall fun x => (gramDensity_metric_pos x).ne', univ_inter] at h
  exact h

variable {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)}

/-- The isometries of a model preserve the hyperbolic volume. -/
theorem IsModel.volumeMeasure_image_isometryEquiv [NeZero n] (hm : IsModel c) (γ : X ≃ᵢ X)
    {A : Set X} (hA : MeasurableSet (c '' A)) :
    MeasurableSet (c '' (γ '' A)) ∧
      volumeMeasure n (c '' (γ '' A)) = volumeMeasure n (c '' A) := by
  obtain ⟨o, -⟩ := hm.surjective 0
  obtain ⟨T, hT, hTc⟩ := hm.exists_linearEquiv_lift_eqOn isOpen_univ ⟨o, mem_univ _⟩
    (φ := γ) fun a _ b _ => γ.dist_eq a b
  have hlin : ∀ a, linearMotion T (c a) = c (γ a) := fun a =>
    congrArg Prod.snd (hTc a (mem_univ a))
  have hall : ∀ w, T (lift w) = lift (linearMotion T w) := fun w => by
    obtain ⟨a, rfl⟩ := hm.surjective w
    rw [hlin, hTc a (mem_univ a)]
  have hinj : Function.Injective (linearMotion T) := fun v w h => by
    have h2 : T (lift v) = T (lift w) := by rw [hall, hall, h]
    exact congrArg Prod.snd (T.injective h2)
  have himg : c '' (γ '' A) = linearMotion T '' (c '' A) := by
    rw [image_image, image_image]
    exact (image_congr fun a _ => (hlin a).symm)
  have hd : ∀ v ∈ c '' A, HasFDerivWithinAt (linearMotion T) (fderiv ℝ (linearMotion T) v)
      (c '' A) v := fun v _ =>
    ((contDiff_linearMotion T).differentiable (by simp) v).hasFDerivAt.hasFDerivWithinAt
  have hmeas : MeasurableSet (linearMotion T '' (c '' A)) :=
    hA.image_of_continuousOn_injOn (contDiff_linearMotion T).continuous.continuousOn hinj.injOn
  rw [himg]
  refine ⟨hmeas, ?_⟩
  rw [volumeMeasure, withDensity_apply _ hmeas, withDensity_apply _ hA,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hd hinj.injOn]
  refine setLIntegral_congr_fun hA fun v _ => ?_
  rw [← Riemannian.gramDensity_bilinearComp]
  congr 1
  ext a b
  exact metric_fderiv_linearMotion T hT (Eventually.of_forall hall) a b

/-- All balls of one radius have the same volume, if the isometries act transitively. -/
theorem IsModel.volumeMeasure_ball_eq [NeZero n] (hm : IsModel c) (htr : ∀ x y : X, ∃ γ : X ≃ᵢ X, γ x = y)
    (x y : X) (r : ℝ) : volumeMeasure n (c '' ball x r) = volumeMeasure n (c '' ball y r) := by
  obtain ⟨γ, hγ⟩ := htr x y
  rw [← show γ '' ball x r = ball y r by rw [γ.image_ball]; exact congrArg (ball · r) hγ]
  exact ((hm.volumeMeasure_image_isometryEquiv γ
    (hm.toHomeomorph.isOpenMap _ isOpen_ball).measurableSet).2).symm

/-- A ball of positive radius has positive volume. -/
theorem IsModel.volumeMeasure_ball_pos (hm : IsModel c) (x : X) {r : ℝ} (hr : 0 < r) :
    0 < volumeMeasure n (c '' ball x r) :=
  volumeMeasure_pos_of_isOpen (hm.toHomeomorph.isOpenMap _ isOpen_ball)
    ((nonempty_ball.2 hr).image c)

end HyperboloidCoord

open HyperboloidCoord (IsModel volumeMeasure)

variable {X : Type*} [MetricSpace X] {c : X → EuclideanSpace ℝ (Fin n)} {hm : IsModel c}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {Φ : EuclideanSpace ℝ (Fin n) → M}

/-- A measurable set that a developing cover maps injectively has at most the volume of the
manifold. -/
theorem IsDevelopingCover.volumeMeasure_le_volume (hΦ : IsDevelopingCover hm g Φ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) (hinj : InjOn Φ B) :
    volumeMeasure n B ≤ Riemannian.volume g := by
  rw [volumeMeasure, withDensity_apply _ hB]
  exact Riemannian.lintegral_gramDensity_le_volume isOpen_univ hΦ.contMDiff.contMDiffOn
    (fun v _ => hΦ.metric_eq v) hB (subset_univ _) hinj

/-- A set that is disjoint from its translates by a group transitive on the fibres has at most the
volume of the manifold. -/
theorem IsDevelopingCover.volumeMeasure_image_le_volume (hΦ : IsDevelopingCover hm g Φ)
    (Γ : Subgroup (X ≃ᵢ X)) (htrans : ∀ p q, Φ (c p) = Φ (c q) → ∃ γ ∈ Γ, γ p = q)
    {B : Set X} (hB : MeasurableSet (c '' B))
    (hdisj : ∀ γ ∈ Γ, γ ≠ 1 → Disjoint (γ '' B) B) :
    volumeMeasure n (c '' B) ≤ Riemannian.volume g := by
  refine hΦ.volumeMeasure_le_volume hB ?_
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  obtain ⟨γ, hγ, rfl⟩ := htrans p q h
  by_cases h1 : γ = 1
  · rw [h1]; rfl
  · exact absurd hq (disjoint_left.1 (hdisj γ hγ h1) ⟨p, hp, rfl⟩)

/-- The points whose orbits under a group transitive on the fibres are apart and far from
themselves are bounded in number by the volume. -/
theorem IsDevelopingCover.exists_card_le [NeZero n]
    (hΦ : IsDevelopingCover hm g Φ) (hv : Riemannian.volume g < ⊤)
    (htr : ∀ x y : X, ∃ γ : X ≃ᵢ X, γ x = y) (Γ : Subgroup (X ≃ᵢ X))
    (htrans : ∀ p q, Φ (c p) = Φ (c q) → ∃ γ ∈ Γ, γ p = q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ s : Finset X,
      (∀ x ∈ s, ∀ γ ∈ Γ, γ ≠ 1 → δ ≤ dist (γ x) x) →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ γ ∈ Γ, δ ≤ dist (γ x) y) → s.card ≤ N := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨o⟩⟩
  · exact ⟨0, fun s _ _ => by simp [Finset.eq_empty_of_isEmpty s]⟩
  set v := volumeMeasure n (c '' ball o (δ / 2)) with hv'
  have hv0 : v ≠ 0 := (hm.volumeMeasure_ball_pos o (half_pos hδ)).ne'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Riemannian.volume g < (N : ℝ≥0∞) * v :=
    ENNReal.exists_nat_mul_gt hv0 hv.ne
  refine ⟨N, fun s hthick hsep => ?_⟩
  by_contra! hs
  let B : X → Set (EuclideanSpace ℝ (Fin n)) := fun x => c '' ball x (δ / 2)
  have hBm : ∀ x, MeasurableSet (B x) := fun x =>
    (hm.toHomeomorph.isOpenMap _ isOpen_ball).measurableSet
  -- two points of the balls with one image are equal, and lie in one ball
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ p ∈ ball x (δ / 2), ∀ q ∈ ball y (δ / 2),
      Φ (c p) = Φ (c q) → x = y ∧ p = q := fun x hx y hy p hp q hq h => by
    obtain ⟨γ, hγ, rfl⟩ := htrans p q h
    rw [mem_ball] at hp hq
    have hd : dist (γ x) y < δ := by
      have := dist_triangle (γ x) (γ p) y
      rw [γ.dist_eq, dist_comm x p] at this
      linarith
    have hxy : x = y := by_contra fun hne => hd.not_ge (hsep x hx y hy hne γ hγ)
    subst hxy
    have h1 : γ = 1 := by_contra fun hne => hd.not_ge (hthick x hx γ hγ hne)
    exact ⟨rfl, by rw [h1]; rfl⟩
  have hinj : InjOn Φ (⋃ x ∈ s, B x) := by
    intro a ha b hb h
    obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 ha
    obtain ⟨y, hy, q, hq, rfl⟩ := mem_iUnion₂.1 hb
    rw [(key x hx y hy p hp q hq h).2]
  have hdisj : (s : Set X).PairwiseDisjoint B := fun x hx y hy hne => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact hne (key x hx y hy p hp q hq (congrArg Φ hqp.symm)).1
  have hle := hΦ.volumeMeasure_le_volume (s.measurableSet_biUnion fun x _ => hBm x) hinj
  rw [measure_biUnion_finset hdisj fun x _ => hBm x,
    Finset.sum_congr rfl fun x _ => hm.volumeMeasure_ball_eq htr x o (δ / 2), Finset.sum_const,
    nsmul_eq_mul, ← hv'] at hle
  refine (hN.trans_le ?_).not_ge hle
  gcongr

namespace HalfSpaceModel

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T1Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
    (fun x : M => TangentSpace (𝓡 (m + 1)) x)}
  {Φ : EuclideanSpace ℝ (Fin (m + 1)) → M}
  {hm : HyperboloidCoord.IsModel (coord (n := m))}

/-- **The deck group of a hyperbolic manifold of finite volume is a torsion-free lattice.** -/
theorem isTorsionFreeLattice_of_volume_lt_top (hΦ : IsDevelopingCover hm g Φ)
    (hv : Riemannian.volume g < ⊤)
    (Γ : Subgroup (HalfSpaceModel m ≃ᵢ HalfSpaceModel m))
    (hdeck : ∀ γ ∈ Γ, ∀ x, Φ (coord (γ x)) = Φ (coord x))
    (htrans : ∀ p q, Φ (coord p) = Φ (coord q) → ∃ γ ∈ Γ, γ p = q) :
    IsTorsionFreeLattice Γ := by
  have hcov : IsCoveringMap fun x => Φ (coord x) :=
    hΦ.isCoveringMap.comp_homeomorph hm.toHomeomorph
  have : PreconnectedSpace (HalfSpaceModel m) :=
    hm.toHomeomorph.symm.surjective.denseRange.preconnectedSpace hm.toHomeomorph.symm.continuous
  have : ProperSpace (HalfSpaceModel m) := hm.properSpace
  have hfree : ∀ γ ∈ Γ, ∀ x, γ x = x → γ = 1 := fun γ hγ x hx => IsometryEquiv.ext fun z =>
    congrFun (hcov.eq_of_comp_eq γ.continuous continuous_id
      (funext fun w => hdeck γ hγ w) x hx) z
  refine ⟨hfree, fun x R => ?_, fun δ hδ => hΦ.exists_card_le hv
    (MulAction.exists_smul_eq (HalfSpaceModel m ≃ᵢ HalfSpaceModel m)) Γ htrans hδ⟩
  refine Set.Finite.of_finite_image
    ((hcov.finite_fiber_inter_closedBall (Φ (coord x)) x R).subset ?_) (f := fun γ => γ x) ?_
  · rintro _ ⟨γ, ⟨hγ, hd⟩, rfl⟩
    exact ⟨hdeck γ hγ x, hd⟩
  · intro γ hγ γ' hγ' h
    have h1 : (γ'⁻¹ * γ) x = x := by
      rw [IsometryEquiv.mul_apply, show γ x = γ' x from h, IsometryEquiv.inv_apply_self]
    exact (inv_mul_eq_one.1 (hfree _ (Γ.mul_mem (Γ.inv_mem hγ'.1) hγ.1) x h1)).symm

end HalfSpaceModel

end Hyperbolic

end
