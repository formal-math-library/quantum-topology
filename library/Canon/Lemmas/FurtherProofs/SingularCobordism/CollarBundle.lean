/-
Collars of a cobordism as cylinders over the bundles of links.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.FlatIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseRegauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.Collars
import Canon.Lemmas.FurtherProofs.SingularCobordism.Cylinder
import Canon.Lemmas.FurtherProofs.SingularCobordism.Identification
import Canon.Lemmas.FurtherProofs.SingularForms.Isomorphism

/-!
# The bundle over a collar

Over an interval let a metric on `ℝ × S³` with cone angle `π` along a surface, a connection form and
a frame be products with those of a link in the three-sphere.  There the bundle over `ℝ × S³` is the
cylinder over a given bundle of the link, after a change of the frames and of the fibres over the
singular set.

## Main definition

* `FurtherProofs.Orbifold.IsCollar`: products over an interval.

## Main results

* `FurtherProofs.Orbifold.IsStructureOf.exists_collarMap`: the map of the orbifolds.
* `FurtherProofs.Orbifold.IsCollar.exists_regauge_isIdentification`: the bundles.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {S : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {A₀ : PairPath} {ζ : SimpleFunction} {g : ConeMetric ζ}
  {M : Form} {R' : Gram} {s : Set ℝ} {W : ℝ → Set ℍ[ℝ]} {a : ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- At the times in `s` the surface `S`, the metric and, over the complement `{(t, x) | x ∈ W t}` of
the singular set, the connection form and the frame are products with data of the three-sphere. -/
structure IsCollar (s : Set ℝ) (S : Set (ℝ × ℍ[ℝ])) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ : PairPath)
    (R : Gram4) {ζ : SimpleFunction} (g : ConeMetric ζ) (V : Set ℍ[ℝ]) (M : Form) (R' : Gram) : Prop
    extends IsProductOver s S G g where
  slice_eq {t : ℝ} : t ∈ s → W t = V
  component_eq {t : ℝ} {x : ℍ[ℝ]} (μ : Fin 4) : t ∈ s → x ∈ V →
    InstantonKnot.component A₀ μ t x = InstantonKnot.component (fun _ => (0, M)) μ t x
  frame_eq {t : ℝ} {x : ℍ[ℝ]} : t ∈ s → x ∈ V → R t x = productGram (R' x)

/-- **A collar of the orbifold** is the cylinder over the three-sphere with cone angle `π` along the
link, translated by `a`. -/
theorem IsStructureOf.exists_collarMap (hD : IsStructureOf D S G) (hs : IsOpen s)
    (h : IsProductOver s S G g) (a : ℝ) :
    ∃ j : OpenPartialHomeomorph (ℝ × ConeSphere ζ) (ConeManifold D),
      j.source = {p | a + p.1 ∈ s} ∧ j.target = {q : ℝ × _ | q.1 ∈ s} ∧
      (∀ p, j p = (a + p.1, (toConeSphere ζ).symm p.2)) ∧ ∀ p ∈ j.source, ∃ e,
        OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
          (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) j p e := by
  have : Nonempty (ConeSphere ζ) := ⟨⟨1, by simp⟩⟩
  let f (p : ℝ × ConeSphere ζ) : ConeManifold D := (a + p.1, (toConeSphere ζ).symm p.2)
  obtain ⟨j, h1, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_injOn (f := f)
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (J := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
    (hs.preimage (continuous_const.add continuous_fst))
    (fun p _ q _ hpq => Prod.ext (add_left_cancel (congrArg Prod.fst hpq))
      ((toConeSphere ζ).symm.injective (congrArg Prod.snd hpq)))
    fun p hp => hD.isLocalDiffeomorphAt hs h hp
  refine ⟨j, h1, h2.trans ?_, fun p => congrFun h3 p, h4⟩
  ext q
  refine ⟨?_, fun hq => ⟨(q.1 - a, toConeSphere ζ q.2), ?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · show a + (q.1 - a) ∈ s
    rwa [add_sub_cancel]
  · exact Prod.ext (add_sub_cancel a q.1) ((toConeSphere ζ).symm_apply_apply q.2)

/-- The cylinder over a flat part is flat. -/
private theorem curvatureMap_cylinder_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
    {T : InstantonKnot.MetricFrame I N n} {F : InstantonKnot.QuaternionBundle T} {p : ℝ × N}
    (h : ∀ i k, F.curvatureMap i k p.2 = 0) (i k : Fin (n + 1)) :
    F.cylinder.curvatureMap i k p = 0 := by
  have h1 (i k : Fin (n + 1)) :
      F.cylinder.curvatureMap i k p = -F.cylinder.curvatureMap k i p := by
    ext1 v
    rw [neg_apply, F.cylinder.curvatureMap_apply, F.cylinder.curvatureMap_apply,
      F.cylinder.curvature_swap, Ring.lie_def, Ring.lie_def, neg_mul, mul_neg, neg_sub_neg, neg_sub]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
  · have h2 := h1 0 0
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · exact F.curvatureMap_cylinder_zero k
  · exact (h1 i.succ 0).trans (neg_eq_zero.2 (F.curvatureMap_cylinder_zero i))
  · exact (F.curvatureMap_cylinder_succ i k).trans (h i k)

private theorem toQuaternion_symm (x : ConeSphere ζ) :
    toQuaternion ((toConeSphere ζ).symm x) = x.1 :=
  congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply x)

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {N : Type*}
  [TopologicalSpace N] {r : N ≃ₜ ConeSphere ζ}

/-- The part of the cylinder over the complement of the link and the arc. -/
private def cylinderPart (r : N ≃ₜ ConeSphere ζ)
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Set (ℝ × N) :=
  {p | (r p.2).1 ∈ Γ.complement}

private theorem isOpen_cylinderPart : IsOpen (cylinderPart r Γ) := by
  have h : cylinderPart r Γ = {p | (r p.2).1 ∉ Γ.singularSet} :=
    Set.ext fun p => and_iff_right (mem_sphere_zero_iff_norm.1 (r p.2).2)
  rw [h]
  exact (Γ.isClosed_singularSet.preimage
    (continuous_subtype_val.comp (r.continuous.comp continuous_snd))).isOpen_compl

variable [OrbifoldSpace (𝓡 3) N]

section Lifts

variable (hζ : IsDefiningFunction Γ ζ.toFun)
  (hr : ∀ y, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) r.toOpenPartialHomeomorph y e)
include hζ hr

/-- The part over the complement is locally connected. -/
private theorem exists_isPreconnected_cylinder {x : ℝ × N}
    {U : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N))} (hU : U ∈ 𝓝 (lift x)) :
    ∃ O, IsOpen O ∧ lift x ∈ O ∧ O ⊆ U ∧ IsPreconnected (O ∩ proj ⁻¹' cylinderPart r Γ) := by
  obtain ⟨u, hu, v, hv, huv⟩ :=
    (mem_nhds_prod_iff (x := x.1) (y := (lift x.2 : Cover (𝓡 3) N))).1 hU
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨e, he⟩ := hr x.2
  obtain ⟨O, hO, hxO, hOv, hOc⟩ := exists_isPreconnected_of_isLift hζ he hv
  refine ⟨Metric.ball x.1 ε ×ˢ O, Metric.isOpen_ball.prod hO, ⟨Metric.mem_ball_self hε, hxO⟩,
    (prod_mono hεu hOv).trans huv, ?_⟩
  refine (congrArg IsPreconnected (Set.ext fun z => ?_)).mp
    ((convex_ball x.1 ε).isPreconnected.prod hOc)
  exact and_assoc.symm

/-- The part over the complement is regular. -/
private theorem cylinderPart_subset_regular : (proj ⁻¹' cylinderPart r Γ :
    Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N))) ⊆ regular := fun x hx => by
  obtain ⟨e, he⟩ := hr (proj x.2)
  refine ⟨mem_univ _, lift_mem_regular_iff.1 ((he.mem_regular_iff he.lift_mem_source).1 ?_)⟩
  rw [he.apply_lift]
  exact mem_regular_coneSphere hζ (by rwa [proj_lift])

end Lifts

variable {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F : QuaternionBundle T} {T' : MetricFrame (𝓡 3) N 3} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph (ℝ × N) (ConeManifold D)}

/-- Over the complement of the singular set the lift of a collar identifies the bundles. -/
private theorem IsCollar.isIdentification (hc : IsCollar s S W G A₀ R g Γ.complement M R')
    (hF : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (h : IsSphere Γ.complement g.gram M R' F' fun x => (r x).1)
    (hjs : j.source = {p | a + p.1 ∈ s})
    (hja : ∀ p, j p = (a + p.1, (toConeSphere ζ).symm (r p.2))) {x : ℝ × N}
    {e : OpenPartialHomeomorph (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N))
      (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D))}
    (he : OrbifoldSpace.IsLift j x e) : F'.cylinder.cover.IsIdentification F.cover
      (e.restrOpen (proj ⁻¹' cylinderPart r Γ) (isOpen_cylinderPart.preimage continuous_proj)) := by
  have h1 (z) (hz : z ∈ e.source) : (proj (e z)).1 = a + (proj z).1 ∧
      toQuaternion (proj (e z)).2 = (r (proj z).2).1 ∧ a + (proj z).1 ∈ s := by
    rw [he.proj_apply hz, hja]
    exact ⟨rfl, toQuaternion_symm _, (hjs ▸ he.proj_mem_source hz :)⟩
  refine hF.isReading.isIdentification h.isCobordismReading_cylinder (a := a)
    (he.contMDiffOn.mono inter_subset_left) (he.contMDiffOn_symm.mono inter_subset_left)
    (fun z hz => Prod.ext (h1 z hz.1).1 (h1 z hz.1).2.1) (fun z hz => ?_) (fun z hz => hz.2)
    (fun z hz => ?_) fun z hz μ => ?_
  · show toQuaternion (proj (e z)).2 ∈ W (proj (e z)).1
    rw [(h1 z hz.1).1, (h1 z hz.1).2.1, hc.slice_eq (h1 z hz.1).2.2]
    exact hz.2
  · show R (proj (e z)).1 (toQuaternion (proj (e z)).2) = _
    rw [(h1 z hz.1).1, (h1 z hz.1).2.1, hc.frame_eq (h1 z hz.1).2.2 hz.2]
    rfl
  · show InstantonKnot.component A₀ μ (proj (e z)).1 (toQuaternion (proj (e z)).2) = _
    rw [(h1 z hz.1).1, (h1 z hz.1).2.1, hc.component_eq μ (h1 z hz.1).2.2 hz.2]
    exact Fin.cases rfl (fun _ => rfl) μ

/-- **The bundle over a collar** is the cylinder over that of the link, after a change of the frames
and of the fibres over the singular set.  The bundle of the link may lie over another orbifold. -/
theorem IsCollar.exists_regauge_isIdentification
    (hc : IsCollar s S W G A₀ R g Γ.complement M R')
    (hF : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hζ : IsDefiningFunction Γ ζ.toFun) (hM : IsSingularModel Γ M)
    (hr : ∀ y, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) r.toOpenPartialHomeomorph y e)
    (h : IsSphere Γ.complement g.gram M R' F' fun x => (r x).1)
    (hjs : j.source = {p | a + p.1 ∈ s})
    (hja : ∀ p, j p = (a + p.1, (toConeSphere ζ).symm (r p.2)))
    (hj : ∀ p ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
      (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) j p e) :
    ∃ (S : ConeManifold D → Matrix (Fin 4) (Fin 4) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (hm : ∀ i l, Measurable[borel (ConeManifold D)] fun y => S y i l)
      (U : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hU : ∀ k p, @Measurable (Cover _ (ConeManifold D)) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
        F.cover.turn k y ((U (proj y)).symm p)) (hmul : ∀ y p q, U y (p * q) = U y p * U y q),
      F'.toMetricBundle.cylinder.IsIdentification (F.regauge hS hm U hU hmul).toMetricBundle j ∧
        ∀ y : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (y.1 ∈ s → toQuaternion y.2 ∈ W y.1) → S y = 1 ∧ U y = .refl ℝ ℍ[ℝ] := by
  have hV := isOpen_cylinderPart (r := r) (Γ := Γ)
  have hd : Dense (proj ⁻¹' cylinderPart r Γ :
      Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N))) := fun x => by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨u, hu, v, hv, huv⟩ := (mem_nhds_prod_iff (x := x.1) (y := x.2)).1 hU
    obtain ⟨y, hyv, hy⟩ := mem_closure_iff_nhds.1 (h.dense x.2) v hv
    exact ⟨(x.1, y), huv ⟨mem_of_mem_nhds hu, hyv⟩, hy⟩
  obtain ⟨S, hS, hm, U, hU, hmul, h1, h2⟩ := QuaternionBundle.exists_regauge_isIdentification
    (F := F) (F' := F'.cylinder) (j := j) hV hd (cylinderPart_subset_regular hζ hr) fun x hx => by
      obtain ⟨e, he⟩ := hj x hx
      have h3 := hc.isIdentification hF h hjs hja he
      by_cases hxV : x ∈ cylinderPart r Γ
      · exact ⟨_, he.restr (hV.preimage continuous_proj) (by rwa [mem_preimage, proj_lift]),
          h3.on _⟩
      · have h4 : ∀ᶠ y in 𝓝 (lift x.2), ∀ i k, F'.cover.curvatureMap i k y = 0 :=
          h.eventually_curvatureMap_eq_zero hM fun h5 => hxV (by rwa [proj_lift] at h5)
        have h5 : Tendsto Prod.snd (𝓝 (x.1, (lift x.2 : Cover (𝓡 3) N))) (𝓝 (lift x.2)) :=
          continuous_snd.tendsto _
        obtain ⟨O, hO, hxO, h6⟩ := h3.exists_isIdentificationOn hd he.contMDiffOn
          he.contMDiffOn_symm he.lift_mem_source ((h5.eventually h4).mono fun z hz i k =>
            curvatureMap_cylinder_eq_zero (F := F'.onCover) hz i k) fun U hU =>
              exists_isPreconnected_cylinder hζ hr hU
        exact ⟨_, he.restr hO hxO, h6⟩
  refine ⟨S, hS, hm, U, hU, hmul, h1, fun y hy => h2 y ?_⟩
  rintro p hp hpy
  have h3 : a + p.1 ∈ s := (Set.ext_iff.1 hjs p).1 hp
  rw [hja] at hpy
  have h4 : toQuaternion ((toConeSphere ζ).symm (r p.2)) ∈ W (a + p.1) := by
    subst hpy
    exact hy h3
  rwa [toQuaternion_symm, hc.slice_eq h3] at h4

end FurtherProofs.Orbifold
