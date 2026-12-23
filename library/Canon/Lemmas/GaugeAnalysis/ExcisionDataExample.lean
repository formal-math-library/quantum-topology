/-
An excision along tori with auxiliary data on both sides.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircleMarking
import Canon.Lemmas.TopologicalTheories.Excision.TorusAway
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.SumAtlas
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.TorusPieces

/-!
# Auxiliary data for an excision

Add to the excision of two three-tori into one a component `S¹ × S²`, carried by the identity,
with a circle that meets each sphere once.  No flat connection is marked by such a circle, so on
neither manifold is a marked connection critical without a perturbation, and the product metrics,
no perturbation and any unit field are auxiliary data for both.  The vertical fields with the
speeds of the collars give data that are adapted on both sides and carried into each other.

## Main definitions

* `GaugeAnalysis.ExcisionDataExample.sphereExample`: the excision.
* `GaugeAnalysis.ExcisionDataExample.upData`, `upData'`: adapted data on the two sides.
* `GaugeAnalysis.ExcisionDataExample.downData`: data turned over on one three-torus.
* `GaugeAnalysis.ExcisionDataExample.backData'`: data turned over on the circle times the sphere.

## Main results

* `GaugeAnalysis.ExcisionDataExample.isAdapted_upData`, `isAdapted_upData'`,
  `not_isAdapted_downData`.
* `GaugeAnalysis.ExcisionDataExample.isTransported_upData`, `not_isTransported_backData'`.
* `GaugeAnalysis.ExcisionDataExample.isEmpty_criticalPoint`, `subsingleton_chain`.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionDataExample

open scoped Manifold ContDiff Topology
open Set Filter Topology
open InstantonWeb FarTopology.Excision
open FarTopology.Excision.TorusModel FarTopology.Excision.TorusFields

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- A manifold next to the circle times the sphere. -/
abbrev WithSphere (M : Type) : Type := M ⊕ SphereCircle.Y

/-- Two three-tori and the circle times the sphere form a once differentiable manifold. -/
theorem isManifold_pair_sphere_one : IsManifold (𝓡 3) 1 (WithSphere Pair) :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) 1 Pair _ _ SphereCircle.Y _ _ inferInstance
    inferInstance

/-- Two three-tori and the circle times the sphere form a smooth manifold. -/
theorem isManifold_pair_sphere : IsManifold (𝓡 3) ∞ (WithSphere Pair) :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) ∞ Pair _ _ SphereCircle.Y _ _ inferInstance
    inferInstance

/-- A three-torus and the circle times the sphere form a once differentiable manifold. -/
theorem isManifold_torus_sphere_one : IsManifold (𝓡 3) 1 (WithSphere Torus) :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) 1 Torus _ _ SphereCircle.Y _ _ inferInstance
    inferInstance

/-- A three-torus and the circle times the sphere form a smooth manifold. -/
theorem isManifold_torus_sphere : IsManifold (𝓡 3) ∞ (WithSphere Torus) :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) ∞ Torus _ _ SphereCircle.Y _ _ inferInstance
    inferInstance

attribute [local instance] isManifold_pair_sphere_one isManifold_pair_sphere
  isManifold_torus_sphere_one isManifold_torus_sphere

/-- Two three-tori and the circle times the sphere, each with its circle. -/
abbrev pairSphereLink : TwistedLink where
  Y := WithSphere Pair
  orientation := pairOrientation.sum SphereCircle.orientation
  link := ∅
  curve := Sum.inl '' pairAxis ∪ Sum.inr '' SphereCircle.curve
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_sum isLinkLocus_pairAxis SphereCircle.isLinkLocus_curve

/-- One three-torus and the circle times the sphere, each with its circle. -/
abbrev torusSphereLink : TwistedLink where
  Y := WithSphere Torus
  orientation := orientation.sum SphereCircle.orientation
  link := ∅
  curve := Sum.inl '' axis ∪ Sum.inr '' SphereCircle.curve
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_sum isLinkLocus_axis SphereCircle.isLinkLocus_curve

/-- A point is off the tori of collars in the first part exactly when it is in the second part or
off the tori there. -/
theorem notMem_coreTori_inl {M M' : Type} {c : Fin 2 → TorusLine → M} (y : M ⊕ M') :
    y ∉ coreTori (fun k p => (Sum.inl (c k p) : M ⊕ M')) ↔
      Sum.elim (fun a => a ∉ coreTori c) (fun _ => True) y := by
  rcases y with a | b <;> simp [coreTori]

/-- **The excision of two three-tori and the circle times the sphere**, the identity on the
latter. -/
def sphereExample : TorusExcision pairSphereLink torusSphereLink where
  feet := {(1, 1)}
  collar k p := Sum.inl (collar k p)
  collar' k p := Sum.inl (collar' k p)
  cut := Sum.map cut id
  uncut := Sum.map uncut id
  odd_feet := by simp
  isCollarPair := isCollarPair_inl (X' := pairSphereLink) isCollarPair_collar Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (notMem_empty _) (notMem_empty _)) fun y => by simp
  isCollarPair' := isCollarPair_inl (X' := torusSphereLink) isCollarPair_collar' Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (notMem_empty _) (notMem_empty _)) fun y => by simp
  contMDiffOn_cut := by
    rintro (y | y) hy
    · have hy' : y ∈ (coreTori collar)ᶜ := (notMem_coreTori_inl (Sum.inl y)).1 hy
      obtain ⟨k, p, rfl⟩ := exists_copy y
      rw [mem_compl_iff, mem_coreTori_collar_iff] at hy'
      have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x => (Sum.inl (cut x) : WithSphere Torus))
          (copy k p) :=
        ContMDiffAt.comp _ (ContMDiff.inl (M' := SphereCircle.Y) _) (contMDiffAt_cut k hy')
      exact (Manifold.contMDiffAt_sum_inl_iff.2 h).contMDiffWithinAt
    · exact (Manifold.contMDiffAt_sum_inr_iff.2 (ContMDiff.inr _)).contMDiffWithinAt
  contMDiffOn_uncut := by
    rintro (y | y) hy
    · have hy' : y ∉ coreTori collar' := (notMem_coreTori_inl (Sum.inl y)).1 hy
      have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x => (Sum.inl (uncut x) : WithSphere Pair)) y :=
        ContMDiffAt.comp _ (ContMDiff.inl (M' := SphereCircle.Y) _)
          (contMDiffAt_uncut (im_ne_zero_of_notMem hy'))
      exact (Manifold.contMDiffAt_sum_inl_iff.2 h).contMDiffWithinAt
    · exact (Manifold.contMDiffAt_sum_inr_iff.2 (ContMDiff.inr _)).contMDiffWithinAt
  mapsTo_cut := by
    rintro (y | y) hy
    · exact (notMem_coreTori_inl _).2
        (torusExample.mapsTo_cut ((notMem_coreTori_inl (Sum.inl y)).1 hy))
    · exact (notMem_coreTori_inl _).2 trivial
  mapsTo_uncut := by
    rintro (y | y) hy
    · exact (notMem_coreTori_inl _).2
        (torusExample.mapsTo_uncut ((notMem_coreTori_inl (Sum.inl y)).1 hy))
    · exact (notMem_coreTori_inl _).2 trivial
  uncut_cut := by
    rintro (y | y) hy
    · exact congrArg Sum.inl (torusExample.uncut_cut y ((notMem_coreTori_inl (Sum.inl y)).1 hy))
    · rfl
  cut_uncut := by
    rintro (y | y) hy
    · exact congrArg Sum.inl (torusExample.cut_uncut y ((notMem_coreTori_inl (Sum.inl y)).1 hy))
    · rfl
  preserves_cut := by
    rintro (y | y) hy
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ y).2
        (torusExample.preserves_cut y ((notMem_coreTori_inl (Sum.inl y)).1 hy))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ y).2
        (Manifold.Orientation.preservesAt_id _ y)
  preserves_uncut := by
    rintro (y | y) hy
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ y).2
        (torusExample.preserves_uncut y ((notMem_coreTori_inl (Sum.inl y)).1 hy))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ y).2
        (Manifold.Orientation.preservesAt_id _ y)
  cut_neg i p s hs := congrArg Sum.inl (torusExample.cut_neg i p s hs)
  cut_pos i p s hs := congrArg Sum.inl (torusExample.cut_pos i p s hs)
  image_link := image_empty _
  cut_mem_curve_iff := by
    rintro (y | y) hy
    · have h : cut y ∈ axis ↔ y ∈ pairAxis :=
        torusExample.cut_mem_curve_iff y ((notMem_coreTori_inl (Sum.inl y)).1 hy)
      simpa using h
    · simp

/-! ### Normal and carried fields on disjoint unions -/

section Parts

variable {M M' N N' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {A' : BifoldAtlas 3 (𝓡 3) M' (∅ : Set M')}
  {B : BifoldAtlas 3 (𝓡 3) N (∅ : Set N)} {B' : BifoldAtlas 3 (𝓡 3) N' (∅ : Set N')}
  {g : BifoldMetric A} {g' : BifoldMetric A'} {h : BifoldMetric B} {h' : BifoldMetric B'}

/-- For collars in the first part, a field on a union is the positive normal of the tori exactly
when its first part is. -/
theorem isPositiveNormal_sum (c : Fin 2 → TorusLine → M) (ξ : OrbifoldField g)
    (η : OrbifoldField g') :
    TorusExcision.IsAdapted.IsPositiveNormal (fun k p => (Sum.inl (c k p) : M ⊕ M'))
        (sumField ξ η) ↔
      TorusExcision.IsAdapted.IsPositiveNormal c ξ := by
  have hc : ∀ k p, mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun q => (Sum.inl (c k q) : M ⊕ M')) p =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) p :=
    fun k p => Manifold.mfderiv_inl_comp (c k) p
  constructor
  · intro hs i x hx k θ e
    have h2 := hs (Sum.inl i) x hx k θ (congrArg Sum.inl e)
    simp only [Sum.elim_inl, hc, Manifold.mfderiv_inl_comp] at h2
    exact h2
  · rintro hs (i | j) x hx k θ e
    · simp only [Sum.elim_inl, hc, Manifold.mfderiv_inl_comp]
      exact hs i x hx k θ (Sum.inl_injective e)
    · exact absurd e Sum.inr_ne_inl

/-- A map of unions carries a field, off a set in the first part, exactly when its parts carry the
parts. -/
theorem isCarriedField_sum (f : M → N) (f' : M' → N') (T : Set (M ⊕ M')) (T₀ : Set M)
    (hT : ∀ m, Sum.inl m ∈ T ↔ m ∈ T₀) (hT' : ∀ m, Sum.inr m ∉ T) (ξ : OrbifoldField g)
    (ξ' : OrbifoldField g') (η : OrbifoldField h) (η' : OrbifoldField h') :
    TorusExcision.IsTransported.IsCarriedField (Sum.map f f') T (sumField ξ ξ') (sumField η η') ↔
      TorusExcision.IsTransported.IsCarriedField f T₀ ξ η ∧
        TorusExcision.IsTransported.IsCarriedField f' ∅ ξ' η' := by
  have hl : ∀ (m : M) v, mfderiv (𝓡 3) (𝓡 3) (Sum.map f f') (Sum.inl m) v =
      mfderiv (𝓡 3) (𝓡 3) f m v := fun m v => by
    rw [← Manifold.mfderiv_comp_inl, show Sum.map f f' ∘ Sum.inl = Sum.inl ∘ f from rfl,
      Manifold.mfderiv_inl_comp]
    rfl
  have hr : ∀ (m : M') v, mfderiv (𝓡 3) (𝓡 3) (Sum.map f f') (Sum.inr m) v =
      mfderiv (𝓡 3) (𝓡 3) f' m v := fun m v => by
    rw [← Manifold.mfderiv_comp_inr, show Sum.map f f' ∘ Sum.inr = Sum.inr ∘ f' from rfl,
      Manifold.mfderiv_inr_comp]
    rfl
  constructor
  · refine fun H => ⟨fun i x hx j y hy h1 _ e => ?_, fun i x hx j y hy _ _ e => ?_⟩
    · obtain ⟨r, h0, h2⟩ := H (Sum.inl i) x hx (Sum.inl j) y hy (fun h => h1 ((hT _).1 h))
        (notMem_empty _) (congrArg Sum.inl e)
      simp only [Sum.elim_inl, Function.comp_apply, Manifold.mfderiv_inl_comp] at h2
      exact ⟨r, h0, (hl _ _).symm.trans h2⟩
    · obtain ⟨r, h0, h2⟩ := H (Sum.inr i) x hx (Sum.inr j) y hy (hT' _) (notMem_empty _)
        (congrArg Sum.inr e)
      simp only [Sum.elim_inr, Function.comp_apply, Manifold.mfderiv_inr_comp] at h2
      exact ⟨r, h0, (hr _ _).symm.trans h2⟩
  · rintro ⟨H, H'⟩ (i | i) x hx (j | j) y hy h1 - e
    · simp only [Sum.elim_inl, Function.comp_apply, Manifold.mfderiv_inl_comp]
      obtain ⟨r, h0, h2⟩ :=
        H i x hx j y hy (fun h => h1 ((hT _).2 h)) (notMem_empty _) (Sum.inl_injective e)
      exact ⟨r, h0, (hl _ _).trans h2⟩
    · exact absurd e Sum.inr_ne_inl
    · exact absurd e Sum.inl_ne_inr
    · simp only [Sum.elim_inr, Function.comp_apply, Manifold.mfderiv_inr_comp]
      obtain ⟨r, h0, h2⟩ :=
        H' i x hx j y hy (notMem_empty _) (notMem_empty _) (Sum.inr_injective e)
      exact ⟨r, h0, (hr _ _).trans h2⟩

end Parts

/-! ### The part carried by the identity -/

section Identity

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A}

/-- The identity carries a field to itself. -/
theorem isCarriedField_id (ξ : OrbifoldField g) :
    TorusExcision.IsTransported.IsCarriedField (id : M → M) ∅ ξ ξ := by
  intro i x hx j y hy _ _ e
  obtain ⟨U, ψ, hU, hxU, hsub, hxy, hm, hd, hc⟩ := A.exists_lift i j x hx y hy e.symm
  have he : A.chart i =ᶠ[𝓝 x] A.chart j ∘ ψ := by
    filter_upwards [hU.mem_nhds hxU] with z hz
    exact (hc z hz).symm
  have hψ : DifferentiableAt ℝ ψ x :=
    (hd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hj : MDifferentiableAt (𝓡 3) (𝓡 3) (A.chart j) (ψ x) := by
    rw [hxy]
    exact (A.contMDiffAt_chart j y hy
      (not_not.1 fun h => notMem_empty _ ((A.chart_mem_iff j y hy).2 h))).mdifferentiableAt
        (by simp)
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, mfderiv_id, he.mfderiv_eq, mfderiv_comp x hj hψ.mdifferentiableAt,
    mfderiv_eq_fderiv]
  show mfderiv (𝓡 3) (𝓡 3) (A.chart j) (ψ x) (fderiv ℝ ψ x (ξ.toFun i x)) = _
  rw [ξ.fderiv_lift i j U ψ ⟨hU, hsub, hm, hd, hc⟩ x hxU, hxy]

/-- The identity does not carry a field to its opposite. -/
theorem not_isCarriedField_negField (ξ : OrbifoldField g) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    ¬ TorusExcision.IsTransported.IsCarriedField (id : M → M) ∅ ξ (negField ξ) := by
  intro H
  obtain ⟨r, hr, h⟩ := H i x hx i x hx (notMem_empty _) (notMem_empty _) rfl
  rw [mfderiv_id] at h
  have h1 : ξ.toFun i x = r • -ξ.toFun i x := (A.bijective_mfderiv i x hx
    (not_not.1 fun h' => notMem_empty _ ((A.chart_mem_iff i x hx).2 h'))).1
      (h.trans (map_smul (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x) r _).symm)
  have h2 : (1 + r) • ξ.toFun i x = 0 := by
    rw [add_smul, one_smul, add_eq_zero_iff_eq_neg, ← smul_neg]
    exact h1
  have h3 := (smul_eq_zero.1 h2).resolve_left (by positivity)
  simpa [h3] using ξ.unit i x hx

end Identity

/-- The field of the circle factor of the circle times the sphere. -/
def circleField : OrbifoldField SphereCircle.sphereMetric where
  toFun := SphereCircle.fieldDir
  contDiffOn_toFun c := (SphereCircle.contDiff_fieldDir c).contDiffOn
  unit c x _ := SphereCircle.unit_fieldDir c x
  fderiv_lift _ _ _ _ hl _ hr := SphereCircle.fderiv_lift_fieldDir hl hr

/-! ### The data -/

/-- A change of charts with the identity derivative keeps orientation. -/
theorem isOriented_of_hasTurnLifts {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
    (hA : HasTurnLifts A) : A.IsOriented := fun i j V ψ hl r hr => by
  have hj : jacobian ψ r = 1 := by
    ext a b
    simp [jacobian, (hA i j V ψ hl r hr).1, Matrix.one_apply]
  simp [hj]

/-- The orbifold structure of two three-tori and the circle times the sphere. -/
def pairSphereBifold : PositiveAtlas pairSphereLink.orientation pairSphereLink.link where
  atlas := sumAtlas pairAtlas SphereCircle.sphereAtlas
  isPositive := isPositiveAtlas_sumAtlas
    (fun i x _ => frameSign_of_preservesAt (preservesAt_copy_cover i.1 x))
    fun c x _ => SphereCircle.frameSign_chartAt c x
  isOriented := isOriented_sumAtlas (isOriented_of_hasTurnLifts hasTurnLifts_pairAtlas)
    SphereCircle.isOriented_sphereAtlas

/-- The orbifold structure of one three-torus and the circle times the sphere. -/
def torusSphereBifold : PositiveAtlas torusSphereLink.orientation torusSphereLink.link where
  atlas := sumAtlas torusAtlas SphereCircle.sphereAtlas
  isPositive := isPositiveAtlas_sumAtlas
    (fun _ x _ => frameSign_of_preservesAt (preservesAt_cover x))
    fun c x _ => SphereCircle.frameSign_chartAt c x
  isOriented := isOriented_sumAtlas (isOriented_of_hasTurnLifts hasTurnLifts_torusAtlas)
    SphereCircle.isOriented_sphereAtlas

/-- On two three-tori and the circle times the sphere nothing is critical without a
perturbation. -/
theorem not_mem_criticalSet_pair {g : BifoldMetric pairAtlas}
    (c : MarkedConnection pairSphereBifold.atlas univ pairSphereLink.curve) :
    c.form ∉ criticalForms (sumMetric g SphereCircle.sphereMetric)
      ([] : Perturbation pairSphereBifold.atlas univ pairSphereLink.curve) c.spin :=
  not_mem_criticalSet_sum SphereCircle.not_mem_criticalSet c

/-- On one three-torus and the circle times the sphere nothing is critical without a
perturbation. -/
theorem not_mem_criticalSet_torus {g : BifoldMetric torusAtlas}
    (c : MarkedConnection torusSphereBifold.atlas univ torusSphereLink.curve) :
    c.form ∉ criticalForms (sumMetric g SphereCircle.sphereMetric)
      ([] : Perturbation torusSphereBifold.atlas univ torusSphereLink.curve) c.spin :=
  not_mem_criticalSet_sum SphereCircle.not_mem_criticalSet c

/-- Data on two three-tori and the circle times the sphere with the product metrics, no
perturbation and any field. -/
def pairSphereData {g : BifoldMetric pairAtlas} (ξ : OrbifoldField g)
    (η : OrbifoldField SphereCircle.sphereMetric) :
    TwistedFloerData pairSphereLink (dualClasses sphereExample.tori) where
  bifold := pairSphereBifold
  isConvex := Sum.rec (fun _ => convex_ball _ _) fun _ => convex_univ
  metric := sumMetric g SphereCircle.sphereMetric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := (Supplements.isGoodUpTo_iff_isGoodOver pairSphereBifold.isOriented
    (Sum.rec (fun _ => convex_ball _ _) fun _ => convex_univ)).2 fun c h =>
      absurd h (not_mem_criticalSet_pair c)
  actsFreely c _ h := absurd h (not_mem_criticalSet_pair c)
  field := sumField ξ η

/-- Data on one three-torus and the circle times the sphere with the product metrics, no
perturbation and any field. -/
def torusSphereData {g : BifoldMetric torusAtlas} (ξ : OrbifoldField g)
    (η : OrbifoldField SphereCircle.sphereMetric) :
    TwistedFloerData torusSphereLink (dualClasses sphereExample.symm.tori) where
  bifold := torusSphereBifold
  isConvex := Sum.rec (fun _ => convex_ball _ _) fun _ => convex_univ
  metric := sumMetric g SphereCircle.sphereMetric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := (Supplements.isGoodUpTo_iff_isGoodOver torusSphereBifold.isOriented
    (Sum.rec (fun _ => convex_ball _ _) fun _ => convex_univ)).2 fun c h =>
      absurd h (not_mem_criticalSet_torus c)
  actsFreely c _ h := absurd h (not_mem_criticalSet_torus c)
  field := sumField ξ η

/-- The data with the vertical field and the field of the circle. -/
def upData : TwistedFloerData pairSphereLink (dualClasses sphereExample.tori) :=
  pairSphereData pairUp circleField

/-- The data after the excision with the vertical field and the field of the circle. -/
def upData' : TwistedFloerData torusSphereLink (dualClasses sphereExample.symm.tori) :=
  torusSphereData torusUp circleField

/-- The data with the vertical field turned over on the three-torus `k`. -/
def downData (k : Fin 2) : TwistedFloerData pairSphereLink (dualClasses sphereExample.tori) :=
  pairSphereData (pairDownOn k) circleField

/-- The data after the excision with the field of the circle turned over. -/
def backData' : TwistedFloerData torusSphereLink (dualClasses sphereExample.symm.tori) :=
  torusSphereData torusUp (negField circleField)

/-- The upward data are adapted to the tori. -/
theorem isAdapted_upData : sphereExample.IsAdapted upData :=
  (isPositiveNormal_sum collar pairUp circleField).2 isPositiveNormal_pairUp

/-- So are the upward data after the excision. -/
theorem isAdapted_upData' : sphereExample.symm.IsAdapted upData' :=
  (isPositiveNormal_sum collar' torusUp circleField).2 isPositiveNormal_torusUp

/-- Turned over at either torus the data are not adapted. -/
theorem not_isAdapted_downData (k : Fin 2) : ¬ sphereExample.IsAdapted (downData k) := fun h =>
  not_isPositiveNormal_pairDownOn k
    ((isPositiveNormal_sum collar (pairDownOn k) circleField).1 h)

/-- The tori lie in the three-tori. -/
theorem tori_sphereExample :
    (∀ m, Sum.inl m ∈ sphereExample.tori ↔ m ∈ torusExample.tori) ∧
      ∀ s, Sum.inr s ∉ sphereExample.tori := by
  refine ⟨fun m => ?_, fun s => ?_⟩
  · exact not_iff_not.1 (notMem_coreTori_inl (c := collar) (M' := SphereCircle.Y) (Sum.inl m))
  · exact (notMem_coreTori_inl (c := collar) (Sum.inr s)).2 trivial

/-- Cutting and regluing carries the upward data to the upward data. -/
theorem isTransported_upData : sphereExample.IsTransported upData upData' :=
  (isCarriedField_sum cut id _ _ tori_sphereExample.1 tori_sphereExample.2 pairUp circleField
    torusUp circleField).2 ⟨isCarriedField_pairUp, isCarriedField_id circleField⟩

/-- The field away from the tori is asked as well: turned over on the circle times the sphere the
data are not carried. -/
theorem not_isTransported_backData' : ¬ sphereExample.IsTransported upData backData' := fun h =>
  not_isCarriedField_negField circleField (mem_univ (0 : Coord 3))
    (i := SphereCircle.upper) ((isCarriedField_sum cut id _ _ tori_sphereExample.1
      tori_sphereExample.2 pairUp circleField torusUp (negField circleField)).1 h).2

/-- The data have no critical points. -/
theorem isEmpty_criticalPoint : IsEmpty upData.CriticalPoint ∧ IsEmpty upData'.CriticalPoint :=
  ⟨⟨fun c => not_mem_criticalSet_pair c.1 c.2⟩, ⟨fun c => not_mem_criticalSet_torus c.1 c.2⟩⟩

/-- So their chain groups vanish. -/
theorem subsingleton_chain : Subsingleton upData.Chain ∧ Subsingleton upData'.Chain :=
  haveI : IsEmpty upData.OrientedPoint := ⟨fun p => isEmpty_criticalPoint.1.false p.point⟩
  haveI : IsEmpty upData'.OrientedPoint := ⟨fun p => isEmpty_criticalPoint.2.false p.point⟩
  ⟨(QuotientAddGroup.mk_surjective (s := signedRelations
      (TwistedFloerData.SamePoint (a := upData)))).subsingleton,
    (QuotientAddGroup.mk_surjective (s := signedRelations
      (TwistedFloerData.SamePoint (a := upData')))).subsingleton⟩

end GaugeAnalysis.ExcisionDataExample

end
