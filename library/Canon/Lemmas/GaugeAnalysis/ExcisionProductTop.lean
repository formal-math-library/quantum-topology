/-
A product structure on a standard cobordism with auxiliary data.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum.TimedAtlas
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample
import Canon.Lemmas.GaugeAnalysis.ExcisionProductTop.SumField
import Canon.Lemmas.GaugeAnalysis.ProductField

/-!
# A product structure with auxiliary data

The excision of two three-tori next to the circle times the sphere has a standard cobordism: the
one of the three-tori next to the line times the circle times the sphere.  The structure of the
three-tori and the invariant structure of the field of the circle form a product structure for the
upward data.  A structure continues one field along the lines up to positive factors, so it is none
for the data turned over on a three-torus or on the circle times the sphere.

## Main results

* `GaugeAnalysis.ExcisionProductTop.isCarriedAlong_timedField`: the structure of a field on the line
  times a bifold continues it.
* `GaugeAnalysis.ExcisionProductTop.exists_field_eq_smul_of_isCarriedAlong`: a structure continues one
  field up to positive factors.
* `GaugeAnalysis.ExcisionProductTop.sphereCobordism`: the standard cobordism.
* `GaugeAnalysis.ExcisionProductTop.exists_isProductField`: the product structure, and the data for
  which it is none.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionProductTop

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision FarTopology.Excision.TorusModel FarTopology.Excision.TorusFields
open FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField
open GaugeAnalysis.ExcisionCylinderDatum (timedAtlas timedMetric timedField jacobian_mulVec structureOf
  structureOf_time)
open GaugeAnalysis.ExcisionDataExample (sphereExample upData downData pairSphereData pairUp pairDownOn
  circleField negField tori_sphereExample)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair
  ExcisionDataExample.isManifold_pair_sphere_one ExcisionDataExample.isManifold_pair_sphere

/-! ### Changes of charts -/

section Charts

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S} {i j : A.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
  {z : Coord 4}

/-- At a point off the singular set a change of charts carries one differential to the other. -/
theorem mfderiv_chart_eq (hl : A.IsLift i j U ψ) (hz : z ∈ U) (hS : A.chart j (ψ z) ∉ S)
    (v : Coord 4) :
    mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart j) (ψ z) (fderiv ℝ ψ z v) := by
  obtain ⟨hU, -, hmaps, hψ, hc⟩ := hl
  have e : A.chart j ∘ ψ =ᶠ[𝓝 z] A.chart i := by
    filter_upwards [hU.mem_nhds hz] with q hq using hc q hq
  have hf : IsFree (A.axes j) (ψ z) := not_not.1 fun h => hS ((A.chart_mem_iff j _ (hmaps hz)).2 h)
  have hd := (hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have h := ((A.contMDiffAt_chart j _ (hmaps hz) hf).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp z hd.hasFDerivAt.hasMFDerivAt
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq e.symm).mfderiv v

/-- A change of charts carries an almost complex structure along. -/
theorem fderiv_structure {g : BifoldMetric A} (J : ComplexField g) (hl : A.IsLift i j U ψ)
    (hz : z ∈ U) (v : Coord 4) :
    fderiv ℝ ψ z (WithLp.toLp 2 (J.toFun i z *ᵥ fun μ => v μ)) =
      WithLp.toLp 2 (J.toFun j (ψ z) *ᵥ fun μ => fderiv ℝ ψ z v μ) := by
  refine coord_ext fun k => ?_
  rw [← jacobian_mulVec ψ z v, Matrix.mulVec_mulVec, ← J.comm_lift i j U ψ hl z hz,
    ← Matrix.mulVec_mulVec]
  exact (congrFun (jacobian_mulVec ψ z (WithLp.toLp 2 (J.toFun i z *ᵥ fun μ => v μ))) k).symm

end Charts

/-! ### The line times a bifold -/

section Line

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M K} {g₃ : BifoldMetric A₃}

/-- A free point of a chart of space. -/
theorem isFree_of_notMem {j : A₃.Index} {x : Coord 3} (hx : x ∈ A₃.domain j)
    (hK : A₃.chart j x ∉ K) : IsFree (A₃.axes j) x :=
  not_not.1 fun h => hK ((A₃.chart_mem_iff j x hx).2 h)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  (e : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W)

/-- The differential of a chart of the moved product. -/
theorem mfderiv_timedChart {j : A₃.Index} {z : Coord 4} (hx : spaceProj z ∈ A₃.domain j)
    (hK : A₃.chart j (spaceProj z) ∉ K) (v : Coord 4) :
    mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) ((timedAtlas A₃ e).chart (none, j)) z v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) e (z 0, A₃.chart j (spaceProj z))
        ((v 0 : ℝ), mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) (spaceProj z) (spaceProj v)) := by
  have h := (e.contMDiff (z 0, A₃.chart j (spaceProj z))).mdifferentiableAt (by simp)
    |>.hasMFDerivAt.comp z (((EuclideanSpace.proj (0 : Fin 4) :
      Coord 4 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt (x := z)).prodMk
      (((A₃.contMDiffAt_chart j _ hx (isFree_of_notMem hx hK)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp z spaceProj.hasFDerivAt.hasMFDerivAt))
  exact DFunLike.congr_fun h.mfderiv v

/-- **The invariant structure of a field continues it along the lines.** -/
theorem isCarriedAlong_timedField (hA : A₃.IsOriented) (ξ : OrbifoldField g₃) :
    IsCarriedAlong e ∅ (timedField hA ξ e) ξ := by
  intro i z hz j x hx t _ hK he v hv
  set y : Coord 4 := joinTime t x with hy
  have hxy : spaceProj y = x := WebProductCylinder.spaceProj_joinTime t x
  have hy' : y ∈ (timedAtlas A₃ e).domain (none, j) :=
    ⟨trivial, show spaceProj y ∈ A₃.domain j by rwa [hxy]⟩
  have hc : (timedAtlas A₃ e).chart (none, j) y = e (t, A₃.chart j x) := by
    show e (y 0, A₃.chart j (spaceProj y)) = _
    rw [hxy, hy, WebProductCylinder.joinTime_time]
  obtain ⟨U, ψ, hU, hzU, hsub, hψz, hmaps, hψ, hc'⟩ :=
    (timedAtlas A₃ e).exists_lift i (none, j) z hz y hy' (he.trans hc.symm)
  have hl : (timedAtlas A₃ e).IsLift i (none, j) U ψ := ⟨hU, hsub, hmaps, hψ, hc'⟩
  have hS : (timedAtlas A₃ e).chart (none, j) y ∉ e '' (univ ×ˢ K) := by
    rw [hc]
    refine fun h => ?_
    obtain ⟨q, hq, hqe⟩ := h
    obtain rfl := e.injective hqe
    exact hK hq.2
  have hd : ∀ w : Coord 4, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) ((timedAtlas A₃ e).chart i) z w =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) e (t, A₃.chart j x)
        ((fderiv ℝ ψ z w 0 : ℝ),
          mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x (spaceProj (fderiv ℝ ψ z w))) := fun w => by
    refine (mfderiv_chart_eq hl hzU (hψz.symm ▸ hS) w).trans ?_
    rw [hψz]
    refine (mfderiv_timedChart e hy'.2 (by rwa [hxy]) _).trans ?_
    rw [hxy, hy, WebProductCylinder.joinTime_time]
  obtain ⟨h0, hs⟩ := Prod.ext_iff.1 (((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1
    ((hd v).symm.trans hv))
  have hs' : spaceProj (fderiv ℝ ψ z v) = 0 :=
    (A₃.bijective_mfderiv j x hx (isFree_of_notMem hx hK)).1 (hs.trans (map_zero _).symm)
  have ht : fderiv ℝ ψ z v = EuclideanSpace.single 0 1 := coord_ext fun k => by
    cases k using Fin.cases with
    | zero => simpa using h0
    | succ l => simpa [spaceProj_apply] using congrArg (fun w : Coord 3 => w l) hs'
  refine ⟨1, one_pos, (hd _).trans ?_⟩
  rw [fderiv_structure _ hl hzU, ht, hψz, one_smul]
  obtain ⟨c0, cs⟩ := ExcisionCylinderDatum.timedField_time (e := e) hA ξ none j t x
  refine congrArg _ (Prod.ext ?_
    (congrArg (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x) (coord_ext fun k => ?_)))
  · simp [Matrix.mulVec, dotProduct, hy]
    exact c0
  · simp [Matrix.mulVec, dotProduct, spaceProj_apply, hy]
    exact cs k

/-- **A structure continues one field along the lines up to positive factors.** -/
theorem exists_field_eq_smul_of_isCarriedAlong {S : Set W} {A : BifoldAtlas 4 (𝓡 4) W S} {g : BifoldMetric A}
    {body : ℝ × M → W} {T : Set M} {J : ComplexField g} {g₃' : BifoldMetric A₃}
    {ξ : OrbifoldField g₃} {ξ' : OrbifoldField g₃'} (h : IsCarriedAlong body T J ξ)
    (h' : IsCarriedAlong body T J ξ') {j : A₃.Index} {x : Coord 3} (hx : x ∈ A₃.domain j)
    (hT : A₃.chart j x ∉ T) (hK : A₃.chart j x ∉ K) (t : ℝ) (hS : body (t, A₃.chart j x) ∉ S)
    (hb : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ body (t, A₃.chart j x)) :
    ∃ c > (0 : ℝ), ξ.toFun j x = c • ξ'.toFun j x := by
  obtain ⟨i, z, hz, hiz⟩ := A.exists_chart (body (t, A₃.chart j x))
  obtain ⟨v, hv⟩ := (A.bijective_mfderiv i z hz
    (not_not.1 fun hf => hS (hiz ▸ (A.chart_mem_iff i z hz).2 hf))).2
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) body (t, A₃.chart j x) ((1 : ℝ), 0))
  obtain ⟨c, hc, e⟩ := h i z hz j x hx t hT hK hiz v hv
  obtain ⟨c', hc', e'⟩ := h' i z hz j x hx t hT hK hiz v hv
  have h₁ := (hb.bijective_mfderiv (by simp)).1
    ((map_smul _ c _).trans ((e.symm.trans e').trans (map_smul _ c' _).symm))
  have h₂ := (A₃.bijective_mfderiv j x hx (isFree_of_notMem hx hK)).1
    ((map_smul _ c _).trans ((Prod.ext_iff.1 h₁).2.trans (map_smul _ c' _).symm))
  exact ⟨c⁻¹ * c', by positivity, ((eq_inv_smul_iff₀ hc.ne').2 h₂).trans (mul_smul _ _ _).symm⟩

end Line

/-! ### The cobordism and its structure -/

/-- A unit vector is no positive multiple of its opposite. -/
theorem ne_smul_neg_toFun {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A} (ξ : OrbifoldField g)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) {c : ℝ} (hc : 0 < c) :
    ξ.toFun i x ≠ c • -ξ.toFun i x := by
  intro h
  have h2 : (1 + c) • ξ.toFun i x = 0 := by
    rw [add_smul, one_smul, add_eq_zero_iff_eq_neg, ← smul_neg]
    exact h
  simp only [smul_eq_zero, (add_pos one_pos hc).ne', false_or] at h2
  simpa [h2] using ξ.unit i x hx

section Union

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [T2Space P]
  [IsManifold (𝓡 4) ∞ P] (S₁ : torusExample.StandardCobordism)
  (e : (ℝ × SphereCircle.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ P)

/-- The first piece of the cobordism of the three-tori is a local diffeomorphism off the tori. -/
theorem isLocalDiffeomorphAt_body : ∀ t, ∀ a ∉ torusExample.tori,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S₁.body (t, a) :=
  fun t a ha => S₁.isLocalDiffeomorphOn_body ⟨(t, a), trivial, ha⟩

/-- The standard cobordism of two three-tori next to the line times the circle times the
sphere. -/
abbrev sphereCobordism : sphereExample.StandardCobordism where
  W := S₁.W ⊕ P
  body := Manifold.sumCollar S₁.body e
  neck := Sum.inl ∘ S₁.neck
  injOn_body := by
    obtain ⟨hl, -⟩ := tori_sphereExample
    rintro ⟨t, a | a⟩ ⟨-, ha⟩ ⟨s, b | b⟩ ⟨-, hb'⟩ h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (S₁.injOn_body ⟨trivial, fun hm => ha ((hl _).2 hm)⟩
        ⟨trivial, fun hm => hb' ((hl _).2 hm)⟩ (Sum.inl_injective h))
      rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (e.injective (Sum.inr_injective h))
      rfl
  isLocalDiffeomorphOn_body := by
    rintro ⟨⟨t, a | a⟩, -, ha⟩
    · exact Manifold.isLocalDiffeomorphAt_sumCollar_inl
        (isLocalDiffeomorphAt_body S₁ t a fun hm => ha ((tori_sphereExample.1 _).2 hm))
    · exact Manifold.isLocalDiffeomorphAt_sumCollar_inr (e.isLocalDiffeomorph _)
  injective_neck := Sum.inl_injective.comp S₁.injective_neck
  isLocalDiffeomorph_neck q :=
    isLocalDiffeomorphAt_inl_comp_iff.2 (S₁.isLocalDiffeomorph_neck q)
  cover := by
    obtain ⟨hl, hr⟩ := tori_sphereExample
    refine eq_univ_of_forall ?_
    rintro (p | p)
    · rcases S₁.cover.symm.subset (mem_univ p) with ⟨⟨t, a⟩, ⟨-, ha⟩, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨(t, Sum.inl a), ⟨trivial, fun hm => ha ((hl _).1 hm)⟩, rfl⟩
      · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl ⟨((e.symm p).1, Sum.inr (e.symm p).2), ⟨trivial, hr _⟩,
        congrArg Sum.inr (e.apply_symm_apply p)⟩
  neck_eq θ z hz := congrArg Sum.inl (S₁.neck_eq θ z hz)
  neck_notMem := by
    rintro θ z hz ⟨⟨t, a | a⟩, ⟨-, ha⟩, h⟩
    · exact S₁.neck_notMem θ z hz
        ⟨(t, a), ⟨trivial, fun hm => ha ((tori_sphereExample.1 _).2 hm)⟩, Sum.inl_injective h⟩
    · exact absurd h Sum.inr_ne_inl

/-- It has no singular surface. -/
theorem surface_sphereCobordism : (sphereCobordism S₁ e).surface = ∅ := by
  simp [TorusExcision.StandardCobordism.surface]

/-- Its singular surface in the part of the three-tori. -/
theorem inl_mem_surface_iff (p : S₁.W) :
    Sum.inl p ∈ (sphereCobordism S₁ e).surface ↔ p ∈ S₁.surface := by
  simp [surface_sphereCobordism, ProductField.surface_eq_empty]

/-- Its singular surface in the part of the circle times the sphere. -/
theorem inr_mem_surface_iff (p : P) : Sum.inr p ∈ (sphereCobordism S₁ e).surface ↔
    p ∈ e '' (univ ×ˢ (∅ : Set SphereCircle.Y)) := by
  simp [surface_sphereCobordism]

/-- A structure on the three-tori next to the invariant one of the circle continues the upward
field exactly when the first does. -/
theorem isCarriedAlong_sphere_iff {A : BifoldAtlas 4 (𝓡 4) S₁.W S₁.surface} {g : BifoldMetric A}
    (J : ComplexField g) {g₃ : BifoldMetric pairAtlas} (ξ : OrbifoldField g₃)
    (η : OrbifoldField SphereCircle.sphereMetric) :
    IsCarriedAlong (sphereCobordism S₁ e).body sphereExample.tori
        (unionComplexField (inl_mem_surface_iff S₁ e) (inr_mem_surface_iff S₁ e) J
          (timedField SphereCircle.isOriented_sphereAtlas circleField e))
        (ExcisionDataExample.sumField ξ η) ↔
      IsCarriedAlong S₁.body torusExample.tori J ξ ∧
        IsCarriedAlong e ∅ (timedField SphereCircle.isOriented_sphereAtlas circleField e) η :=
  isCarriedAlong_union tori_sphereExample.1 tori_sphereExample.2 (isLocalDiffeomorphAt_body S₁)
    e.isLocalDiffeomorph _ _ _ _

end Union

/-- **An actual standard cobordism has a product structure for actual auxiliary data**; it is none
for the data turned over on either three-torus, nor for the data turned over on the circle times
the sphere. -/
theorem exists_isProductField :
    ∃ (S : sphereExample.StandardCobordism) (A : BifoldAtlas 4 (𝓡 4) S.W S.surface)
      (g : BifoldMetric A) (J : ComplexField g), S.IsProductField J upData ∧
        (∀ k, ¬ S.IsProductField J (downData k)) ∧
        ¬ S.IsProductField J (pairSphereData pairUp (negField circleField)) := by
  obtain ⟨W, _, _, _, _, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_standardPieces torusExample
  let S₁ : torusExample.StandardCobordism := ⟨W, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨P, _, _, _, _, ⟨e⟩⟩ := exists_diffeomorph_euclidean
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (m := 4) (by simp) (ℝ × SphereCircle.Y)
  have hup : IsCarriedAlong S₁.body torusExample.tori (ProductField.complexField S₁) pairUp :=
    ProductField.isCarriedAlong_complexField S₁
  have hcirc := isCarriedAlong_timedField e SphereCircle.isOriented_sphereAtlas circleField
  refine ⟨sphereCobordism S₁ e, _, _, _, ⟨(isCarriedAlong_sphere_iff S₁ e
      (ProductField.complexField S₁) _ _).2 ⟨hup, hcirc⟩,
    (isNearCore_union _ _ _).2 (ProductField.isNearCore_complexField S₁)⟩, fun k h => ?_,
    fun h => ?_⟩
  · set x : Coord 3 := WithLp.toLp 2 ![0, 0, Real.pi] with hx
    have hT : copy k (cover x) ∉ torusExample.tori := by
      show copy k (cover x) ∉ coreTori collar
      rw [mem_coreTori_collar_iff, cover_eq, angles_mk]
      simp only [hx, Fin.isValue, Matrix.cons_val]
      intro h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      have h2 : (2 * m - 1 : ℝ) = 0 := by
        have := Real.pi_pos
        nlinarith
      have h3 : 2 * m - 1 = 0 := by exact_mod_cast h2
      omega
    have hd : x ∈ pairAtlas.domain (k, x) := Metric.mem_ball_self one_pos
    obtain ⟨c, hc, he⟩ := exists_field_eq_smul_of_isCarriedAlong hup
      ((isCarriedAlong_sphere_iff S₁ e (ProductField.complexField S₁) _ _).1 h.1).1 hd hT
      (notMem_empty _) 0 (by simp [ProductField.surface_eq_empty])
      (isLocalDiffeomorphAt_body S₁ 0 _ hT)
    refine ne_smul_neg_toFun pairUp hd hc (he.trans ?_)
    simp [pairDownOn]
  · obtain ⟨c, hc, he⟩ := exists_field_eq_smul_of_isCarriedAlong hcirc
      ((isCarriedAlong_sphere_iff S₁ e (ProductField.complexField S₁) _ _).1 h.1).2
      (mem_univ (0 : Coord 3)) (j := SphereCircle.upper) (notMem_empty _) (notMem_empty _) 0
      (by simp) (e.isLocalDiffeomorph _)
    exact ne_smul_neg_toFun circleField (mem_univ (0 : Coord 3)) hc he

end GaugeAnalysis.ExcisionProductTop

end
