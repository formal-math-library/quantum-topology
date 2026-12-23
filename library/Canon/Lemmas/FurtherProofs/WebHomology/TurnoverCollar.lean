/-
Spheres round a vertex of a web.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.InvariantMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Over
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trivial
import Canon.Lemmas.FurtherProofs.WebHomology.ConeLift
import Canon.Lemmas.FurtherProofs.WebHomology.CoverOrientation
import Canon.Lemmas.FurtherProofs.WebHomology.Turnover

/-!
# Spheres round a vertex

The spheres round a vertex of a web in a cone chart are two-spheres with three cone points.  There
is a twisted bundle over them.

## Main results

* `FurtherProofs.WebHomology.Turnover.exists_isTwistedAt`
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Manifold Manifold3
open GaugeAnalysis.WebAtlas (isFree_iff exists_axis_of_not_isFree)
open InstantonWeb (IsFree)

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace TightWeb

/-- Polar coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_smul {p : ℝ × sphere (0 : Space) 1} (hp : 0 < p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      (fun p : ℝ × sphere (0 : Space) 1 => p.1 • (p.2 : Space)) p := by
  have := fact_finrank_euclideanSpace_succ 2
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      (fun p : ℝ × sphere (0 : Space) 1 => p.1 • (p.2 : Space)) :=
    contMDiff_fst.smul (contMDiff_coe_sphere.comp contMDiff_snd)
  have h2 : ContMDiffOn (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun x : Space => (‖x‖, SphereCone.radial p.2 x)) {x | x ≠ 0} :=
    ContMDiffOn.prodMk (fun x hx => (contDiffAt_norm ℝ hx).contMDiffAt.contMDiffWithinAt)
      (SphereCone.contMDiffOn_radial p.2)
  exact isLocalDiffeomorphAt_of_symm_contMDiffOn
    { toFun := fun p : ℝ × sphere (0 : Space) 1 => p.1 • (p.2 : Space)
      invFun := fun x => (‖x‖, SphereCone.radial p.2 x)
      source := Ioi 0 ×ˢ univ
      target := {x | x ≠ 0}
      map_source' := fun q hq => smul_ne_zero hq.1.ne' (ne_zero_of_mem_unit_sphere q.2)
      map_target' := fun x hx => ⟨norm_pos_iff.2 hx, mem_univ _⟩
      left_inv' := fun q hq => Prod.ext (by
        show ‖q.1 • (q.2 : Space)‖ = q.1
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hq.1.le])
          (SphereCone.radial_smul p.2 hq.1 q.2)
      right_inv' := fun x hx => SphereCone.norm_smul_radial p.2 hx
      open_source := isOpen_Ioi.prod isOpen_univ
      open_target := isOpen_ne
      continuousOn_toFun := h1.continuous.continuousOn
      continuousOn_invFun := h2.continuousOn } h1.contMDiffOn h2 ⟨hp, mem_univ _⟩

/-- The regular points of the unit sphere are the free ones. -/
private theorem mem_regular_iff {y : sphere (0 : Space) 1} :
    (y : Cover (𝓡 2) Turnover) ∈ (regular : Set (Cover (𝓡 2) Turnover)) ↔
      IsFree (Finset.univ : Finset (Fin 3)) (y : Space) := by
  refine ⟨fun (h : ∀ g : ℤˣ × ℤˣ, sphereEquiv (evenFlip g) y = y → g = 1) s hs hx => ?_,
    fun h (g : ℤˣ × ℤˣ) (hg : sphereEquiv (evenFlip g) y = y) => ?_⟩
  · obtain ⟨g, rfl⟩ := mem_signGroup_iff.1 hs
    rw [h g (Subtype.ext ((evenFlip_apply g y).trans hx))]
    exact funext fun k => by fin_cases k <;> simp
  · have h1 := h _ (mem_signGroup_iff.2 ⟨g, rfl⟩)
      ((evenFlip_apply g y).symm.trans (congrArg Subtype.val hg))
    exact Prod.ext (congrFun h1 1) (congrFun h1 0)

private theorem isFree_smul_iff {t : ℝ} (ht : 0 < t) {x : Space} :
    IsFree (Finset.univ : Finset (Fin 3)) (t • x) ↔ IsFree (Finset.univ : Finset (Fin 3)) x := by
  simp [isFree_iff, ht.ne']

/-- The orientation of the unit sphere which polar coordinates and the corner map keep. -/
private theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡 2) (sphere (0 : Space) 1),
    (∀ g, o.Preserves o (sphereEquiv (evenFlip g))) ∧
      ∀ p : ℝ × sphere (0 : Space) 1, 0 < p.1 →
        IsFree (Finset.univ : Finset (Fin 3)) (p.2 : Space) → (realLine.prod o).PreservesAt
          (Orientation.euclidean 3) (fun q => vertexMap (q.1 • (q.2 : Space))) p := by
  have hdet (g : ℤˣ × ℤˣ) : 0 < LinearMap.det ((evenFlip g).toLinearEquiv : Space →ₗ[ℝ] Space) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    obtain ⟨a, b⟩ := g
    obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
      simp [LinearMap.toMatrix_apply, evenFlip_apply]
  let v : sphere (0 : Space) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : IsPreconnected {x : Space | IsFree (Finset.univ : Finset (Fin 3)) x} := by
    have h1 := isPreconnected_sdiff_axes convex_univ isOpen_univ
      (G := {x | ¬ IsFree (Finset.univ : Finset (Fin 3)) x}) fun x => exists_axis_of_not_isFree
    rw [← compl_eq_univ_sdiff] at h1
    simpa [compl_ofPred] using h1
  have h2 : IsPreconnected {p : ℝ × sphere (0 : Space) 1 | 0 < p.1 ∧
      IsFree (Finset.univ : Finset (Fin 3)) (p.2 : Space)} := by
    have h0 {x : Space} (hx : IsFree (Finset.univ : Finset (Fin 3)) x) : x ≠ 0 := fun h => by
      simpa [h] using isFree_iff.1 hx 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    convert h1.image (fun x : Space => (‖x‖, SphereCone.radial v x))
      (continuous_norm.continuousOn.prodMk ((SphereCone.continuousOn_radial v).mono fun x => h0))
      using 1
    ext p
    constructor
    · rintro ⟨hp, hy⟩
      exact ⟨p.1 • (p.2 : Space), (isFree_smul_iff hp).2 hy, Prod.ext (by
        simp [norm_smul, abs_of_pos hp]) (SphereCone.radial_smul v hp p.2)⟩
    · rintro ⟨x, hx, rfl⟩
      have h2 := norm_pos_iff.2 (h0 hx)
      exact ⟨h2, (isFree_smul_iff h2).1 (by rwa [SphereCone.norm_smul_radial v (h0 hx)])⟩
  have h3 (p) (hp : p ∈ {p : ℝ × sphere (0 : Space) 1 | 0 < p.1 ∧
      IsFree (Finset.univ : Finset (Fin 3)) (p.2 : Space)}) :=
    (isLocalDiffeomorphAt_smul hp.1).comp
      (hg := isLocalDiffeomorphAt_vertexMap ((isFree_smul_iff hp.1).2 hp.2))
  rcases Orientation.forall_preservesAt_or_forall_neg (realLine.prod (sphereOrientation 2))
    (Orientation.euclidean 3) (by simp) h2 h3 with h | h
  · exact ⟨sphereOrientation 2, fun g => (preserves_sphereEquiv_iff 2 _).2 (hdet g),
      fun p hp hp' => h p ⟨hp, hp'⟩⟩
  · refine ⟨-sphereOrientation 2, fun g => Orientation.preserves_neg_neg_iff.2
      ((preserves_sphereEquiv_iff 2 _).2 (hdet g)), fun p hp hp' => ?_⟩
    have h4 := Orientation.preservesAt_neg_neg_iff.2 (h p ⟨hp, hp'⟩)
    rwa [Orientation.neg_neg, ← Manifold.Orientation.prod_neg] at h4

/-- Roots of increasing functions increase. -/
private theorem exists_hasDerivAt_sqrt {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {t : ℝ}
    (h : 0 < ρ t ∧ 0 < deriv ρ t) : ∃ u, 0 < u ∧ HasDerivAt (fun t => √(ρ t)) u t :=
  ⟨_, div_pos h.2 (mul_pos two_pos (Real.sqrt_pos.2 h.1)),
    (hρ.differentiable (by simp) t).hasDerivAt.sqrt h.1.ne'⟩

/-- The double cover of the sphere of radius `r`. -/
private theorem vertexMap_sqrt_smul {r : ℝ} (hr : 0 ≤ r) (y : sphere (0 : Space) 1) :
    vertexMap (√r • (y : Space)) = r • (map y).point := by
  rw [vertexMap_smul (Real.sqrt_nonneg r), Real.sq_sqrt hr]
  rfl

/-- **The spheres round a vertex** are a collar, which lifts to the orbifold. -/
private theorem exists_collar {N : Type} [TopologicalSpace N] [ChartedSpace Space N]
    [OrbifoldSpace (𝓡 3) N] {K V : Set N} (hN : IsBifold K V) {b : Space → N}
    (hb : IsConeChart K V b) {f : Space → Cover (𝓡 3) N} (hf : IsConeLift b f) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ t, 0 < ρ t ∧ 0 < deriv ρ t) :
    ∃ w : OpenPartialHomeomorph (ℝ × Turnover) N, w.source = univ ∧
      (∀ t s, w (t, s) = b (ρ t • s.point)) ∧
        ∀ x, ∃ e, IsLift (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ).prod (𝓡 2)) w x e := by
  have := fact_finrank_euclideanSpace_succ 2
  let r (t : ℝ) : ℝ := √(ρ t)
  have hr (t : ℝ) : 0 < r t := Real.sqrt_pos.2 (hρ' t).1
  have hr' : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ r := fun t => by
    obtain ⟨u, hu, h⟩ := exists_hasDerivAt_sqrt hρ (hρ' t)
    exact isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun t => (hρ.contDiffAt.sqrt (hρ' t).1.ne')) h.hasFDerivAt
        ⟨fun a b h => by simpa [hu.ne'] using h, fun a => ⟨a / u, by simp [hu.ne']⟩⟩
  let φ (p : ℝ × sphere (0 : Space) 1) : Cover (𝓡 3) N := f (r p.1 • (p.2 : Space))
  have hφ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ φ := fun p =>
    ((hr' p.1).prodMap ((Diffeomorph.refl (𝓡 2) (sphere (0 : Space) 1) ∞).isLocalDiffeomorph
      p.2)).comp (hg := (isLocalDiffeomorphAt_smul (p := (r p.1, p.2)) (hr p.1)).comp
        (hg := hf.isLocalDiffeomorph _))
  let w (p : ℝ × Turnover) : N := b (ρ p.1 • p.2.point)
  have hw (p : ℝ × sphere (0 : Space) 1) : proj (φ p) = w (p.1, map p.2) :=
    (hf.proj_apply _).trans (congrArg b (vertexMap_sqrt_smul (hρ' p.1).1.le p.2))
  have h1 : Continuous w := hb.isOpenEmbedding.continuous.comp
    ((hρ.continuous.comp continuous_fst).smul (continuous_point.comp continuous_snd))
  have h2 : Function.Injective w := fun p q h => by
    have h3 := hb.isOpenEmbedding.injective h
    have h4 := congrArg norm h3
    rw [norm_smul, norm_smul, norm_point, norm_point, mul_one, mul_one,
      Real.norm_of_nonneg (hρ' _).1.le, Real.norm_of_nonneg (hρ' _).1.le] at h4
    rw [h4] at h3
    exact Prod.ext ((strictMono_of_deriv_pos fun t => (hρ' t).2).injective h4)
      (injective_point (smul_right_injective _ (hρ' _).1.ne' h3))
  have h3 : IsOpenMap w := by
    let _ := action
    refine .of_comp (continuous_id.prodMap isFiniteQuotient_map.continuous)
      (Function.surjective_id.prodMap isFiniteQuotient_map.surjective) ?_
    rw [show w ∘ Prod.map id map = proj ∘ φ from funext fun p => (hw p).symm]
    exact isOpenMap_proj.comp hφ.isOpenMap
  have : Nonempty (ℝ × Turnover) := ⟨(0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  let j := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h1 h2
    h3).toOpenPartialHomeomorph w
  refine ⟨j, rfl, fun _ _ => rfl, fun x => exists_isLift (j := j) (mem_univ x) (hφ _)
    (.of_forall fun p => ⟨hw p, (hN.mem_regular_iff (φ p)).trans ?_⟩)⟩
  rw [hf.proj_apply, ← mem_preimage (f := b), hb.preimage_web, vertexMap_mem_tripod_iff, not_not,
    isFree_smul_iff (hr _), ← mem_regular_iff]
  exact (and_iff_right (mem_univ _)).symm

/-- The collar keeps the orientation. -/
private theorem preservesAt_collar {N : Type} [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {K V : Set N} {b : Space → N}
    (hb : IsConeChart K V b) (hbo : ∀ x ≠ 0, (Orientation.euclidean 3).PreservesAt o b x)
    {o₂ : Manifold.Orientation (𝓡 2) (sphere (0 : Space) 1)} (ho : ∀ p : ℝ × sphere (0 : Space) 1,
      0 < p.1 → IsFree (Finset.univ : Finset (Fin 3)) (p.2 : Space) → (realLine.prod o₂).PreservesAt
        (Orientation.euclidean 3) (fun q => vertexMap (q.1 • (q.2 : Space))) p) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ t, 0 < ρ t ∧ 0 < deriv ρ t) {p : ℝ × sphere (0 : Space) 1}
    (hp : IsFree (Finset.univ : Finset (Fin 3)) (p.2 : Space)) :
    (realLine.prod o₂).PreservesAt o (fun q => b (ρ q.1 • (map q.2).point)) p := by
  obtain ⟨u, hu, h1⟩ := exists_hasDerivAt_sqrt hρ (hρ' p.1)
  have hr : 0 < √(ρ p.1) := Real.sqrt_pos.2 (hρ' p.1).1
  let v (q : ℝ × sphere (0 : Space) 1) : Space := vertexMap (q.1 • (q.2 : Space))
  have hv : v (√(ρ p.1), p.2) ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_vertexMap]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere _))))
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => √(ρ t)) p.1 :=
    h1.differentiableAt.mdifferentiableAt
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) v (√(ρ p.1), p.2) :=
    ((isLocalDiffeomorphAt_smul hr).comp (hg := isLocalDiffeomorphAt_vertexMap
      ((isFree_smul_iff hr).2 hp))).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡 3) (𝓡 3) b (v (√(ρ p.1), p.2)) :=
    (hb.isLocalDiffeomorphOn ⟨_, hv⟩).mdifferentiableAt (by simp)
  have h5 : (realLine.prod o₂).PreservesAt o (b ∘ v) (√(ρ p.1), p.2) :=
    Orientation.PreservesAt.comp (hbo _ hv) (ho (√(ρ p.1), p.2) hr hp) h4 h3
  rw [show (fun q => b (ρ q.1 • (map q.2).point)) = (b ∘ v) ∘ Prod.map (fun t => √(ρ t)) id from
    funext fun q => congrArg b (vertexMap_sqrt_smul (hρ' q.1).1.le q.2).symm]
  exact h5.comp (x := p) (f := Prod.map _ id)
    ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos h1 hu _).prodMap
      (Orientation.preservesAt_id _ _) h2 mdifferentiableAt_id) (h4.comp _ h3)
        (h2.prodMap mdifferentiableAt_id)

/-- Vectors as imaginary quaternions. -/
private def toQuaternion : Space →ₗ[ℝ] ℍ[ℝ] where
  toFun y := ⟨0, y 0, y 1, y 2⟩
  map_add' _ _ := QuaternionAlgebra.ext (add_zero 0).symm rfl rfl rfl
  map_smul' c _ := QuaternionAlgebra.ext (mul_zero c).symm rfl rfl rfl

private theorem norm_toQuaternion (y : Space) : ‖toQuaternion y‖ = ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  show 0 ^ 2 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = _
  simp

private theorem toQuaternion_evenFlip (g : ℤˣ × ℤˣ) (y : Space) :
    toQuaternion (evenFlip g y) = signTurn g.1 g.2 (toQuaternion y) := by
  refine (congrArg toQuaternion (evenFlip_apply g y)).trans (QuaternionAlgebra.ext rfl rfl rfl ?_)
  show (((g.1 * g.2 : ℤˣ) : ℤ) : ℝ) * y 2 = (g.1 : ℤ) * (g.2 : ℤ) * y 2
  push_cast
  rfl

/-- **A metric and a twisted bundle** on the two-sphere with three cone points.  The spheres round a
vertex keep the orientation. -/
theorem exists_isTwistedAt : ∃ (S : MetricFrame (𝓡 2) Turnover 2) (G : QuaternionBundle S),
    (∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
      G.cylinder.IsTwistedAt z) ∧
    (∃ ξ : Turnover → ℍ[ℝ], G.IsSmooth ξ ∧ ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) ∧
    ∀ {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
      [OrbifoldSpace (𝓡 3) N] {o : Manifold.Orientation (𝓡 3) N} {K V : Set N},
      IsBifold K V → ∀ {T : MetricFrame (𝓡 3) N 3}, T.IsOver o → ∀ {b : Space → N},
      IsConeChart K V b → (∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o b x) →
      ∀ {f : Space → Cover (𝓡 3) N}, IsConeLift b f → ∀ {ρ : ℝ → ℝ}, ContDiff ℝ ∞ ρ →
      (∀ t, 0 < ρ t ∧ 0 < deriv ρ t) → ∃ w : OpenPartialHomeomorph (ℝ × Turnover) N,
        w.source = univ ∧ (∀ t s, w (t, s) = b (ρ t • s.point)) ∧ S.cylinder.IsPositive T w := by
  have := fact_finrank_euclideanSpace_succ 2
  let _ := action
  obtain ⟨o₂, ho, ho'⟩ := exists_orientation
  obtain ⟨T₂, hT', hT⟩ := exists_forall_isIsometry isFiniteQuotient_map o₂ ho
    finrank_euclideanSpace_fin two_pos
  have hU := IsFiniteQuotient.isAction_trivial hT (U := fun g : ℤˣ × ℤˣ => signTurn g.1 g.2)
    fun _ _ v => (signTurn_signTurn _ _ _ _ v).symm
  refine ⟨IsFiniteQuotient.metricFrame hT,
    IsFiniteQuotient.quaternionBundle (F := InstantonKnot.QuaternionBundle.trivial T₂) hU
      fun g _ => signTurn_map_mul g.1 g.2, fun z hz => ?_,
    ⟨fun s => toQuaternion (isFiniteQuotient_map.lift s), hU.isSmooth_metricBundle.2 ?_,
      fun s => ⟨(norm_toQuaternion _).trans (norm_eq_of_mem_sphere _), rfl⟩⟩, ?_⟩
  · set y := isFiniteQuotient_map.lift z.2
    obtain ⟨g, hg⟩ := not_forall.1 (show ¬ ∀ g : ℤˣ × ℤˣ, g • y = y → g = 1 from hz)
    obtain ⟨hg, hg1⟩ := Classical.not_imp.1 hg
    obtain ⟨v, hv⟩ : ∃ v, signTurn g.1 g.2 v ≠ v := by
      by_contra! h
      have h1 : ((g.1 : ℤ) : ℝ) * 1 = 1 := congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩)
      have h2 : ((g.2 : ℤ) : ℝ) * 1 = 1 := congrArg QuaternionAlgebra.imI (h ⟨0, 1, 0, 0⟩)
      rw [mul_one] at h1 h2
      exact hg1 (Prod.ext (Units.val_eq_one.1 (by exact_mod_cast h1))
        (Units.val_eq_one.1 (by exact_mod_cast h2)))
    refine MetricBundle.isTwistedAt_of_turn_ne _ (m := g) (k := (T₂.index y, 1)) (v := v)
      ⟨mem_univ _, mem_univ _⟩ (Prod.ext rfl hg) ?_ ?_
    · show (1 : ℤˣ × ℤˣ)⁻¹ • y ∈ T₂.source _
      rw [inv_one, one_smul]
      exact T₂.mem_source_index y
    · have h1 (k : ℤˣ × ℤˣ) : hU.coverBundle.turn (T₂.index y, k) y v = signTurn k.1 k.2 v := by
        have h2 : k⁻¹ * isFiniteQuotient_map.base y = k := by
          rw [isFiniteQuotient_map.base_lift, mul_one]
          exact Prod.ext (Int.units_inv_eq_self _) (Int.units_inv_eq_self _)
        exact congrArg (fun k : ℤˣ × ℤˣ => signTurn k.1 k.2 v) h2
      show hU.coverBundle.turn (T₂.index y, g * 1) y v ≠ hU.coverBundle.turn (T₂.index y, 1) y v
      rw [h1, h1, mul_one, Prod.fst_one, Prod.snd_one, signTurn_one]
      exact hv
  · have h1 (y : sphere (0 : Space) 1) : signTurn (isFiniteQuotient_map.base y).1
        (isFiniteQuotient_map.base y).2 (toQuaternion (isFiniteQuotient_map.lift (map y))) =
          toQuaternion y := by
      rw [← toQuaternion_evenFlip]
      exact congrArg (fun y : sphere (0 : Space) 1 => toQuaternion y)
        (isFiniteQuotient_map.base_smul_lift y)
    simp only [h1]
    exact InstantonKnot.MetricBundle.isSmooth_trivial.2
      (toQuaternion.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere)
  · intro N _ _ _ _ o K V hN T hTo b hb hbo f hf ρ hρ hρ'
    obtain ⟨w, h1, h2, h3⟩ := exists_collar hN hb hf hρ hρ'
    refine ⟨w, h1, h2, hTo.isPositive_of_preservesAt (fun y hy => (hN.isLocalDiffeomorphAt
      ((hN.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp)) (fun x _ => h3 x)
        (IsFiniteQuotient.isOriented_coverFrame hT hT').cylinder fun p hp _ => ?_⟩
    have h4 := preservesAt_collar hb hbo ho' hρ hρ' (p := p) (mem_regular_iff.1 hp.2)
    simp only [← h2] at h4
    exact h4

end FurtherProofs.WebHomology.Turnover
