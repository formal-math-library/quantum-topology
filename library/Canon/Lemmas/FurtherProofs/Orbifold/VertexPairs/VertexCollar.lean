/-
Collars round the vertices of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExistsOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveCover
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexChart
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverCollar

/-!
# Collars round a vertex

The small spheres round a vertex of a three-orbifold are two-spheres with three cone points.  They
form a collar, which keeps the orientation for each orientation of the two-sphere and for both
directions of the time.  In one direction of the time the spheres shrink to the vertex.

## Main definition

* `FurtherProofs.Orbifold.IsCapped w c x`: the point `x` closes the collar `w`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsVertexChart.exists_collar`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold Manifold3

noncomputable section

namespace FurtherProofs.Orbifold

/-- The point `x` closes the collar `w` at the times for which `c * t` is large. -/
structure IsCapped {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (w : OpenPartialHomeomorph (ℝ × S) X) (c : ℝ) (x : X) : Prop where
  source_eq : w.source = univ
  notMem : x ∉ w.target
  isOpen (a : ℝ) : IsOpen (insert x (w '' {p | a < c * p.1}))
  isCompact (a : ℝ) : IsCompact (insert x (w '' {p | a ≤ c * p.1}))

end FurtherProofs.Orbifold

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace TightWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The map `f` gives coordinates of the manifold over an orbifold on a ball.  The points over one
point differ by even sign changes. -/
private structure IsCone (f : Space → Cover I X) (R : ℝ) : Prop where
  isLocalDiffeomorphAt {v : Space} : ‖v‖ < R → IsLocalDiffeomorphAt (𝓡 3) I ∞ f v
  proj_eq_iff {v w : Space} : ‖v‖ < R → ‖w‖ < R →
    (proj (f v) = (proj (f w) : X) ↔ ∃ g, evenFlip g v = w)

private theorem exists_evenFlip_eq_iff {v w : Space} : (∃ g, evenFlip g v = w) ↔
    ∃ σ : Fin 3 → ℤˣ, ∏ k, σ k = 1 ∧ ∀ k, w k = ((σ k : ℤ) : ℝ) * v k := by
  refine ⟨fun ⟨g, h⟩ => ⟨![g.2, g.1, g.1 * g.2], (mem_signGroup_iff.2 ⟨g, rfl⟩).2, fun k => ?_⟩,
    fun ⟨σ, h, h'⟩ => ?_⟩
  · rw [← h, evenFlip_apply]
    rfl
  · obtain ⟨g, rfl⟩ := mem_signGroup_iff.1 ⟨fun k hk => absurd (Finset.mem_univ k) hk, h⟩
    exact ⟨g, (evenFlip_apply g v).trans (PiLp.ext fun k => (h' k).symm)⟩

namespace IsCone

variable {f : Space → Cover I X} {R : ℝ} (h : IsCone f R)
include h

private theorem neg : IsCone (fun v => f (-v)) R where
  isLocalDiffeomorphAt {v} hv :=
    ((ContinuousLinearEquiv.neg ℝ (M := Space)).toDiffeomorph.isLocalDiffeomorph v).comp
      (hg := h.isLocalDiffeomorphAt (by rwa [← norm_neg] at hv))
  proj_eq_iff {v w} hv hw := by
    rw [h.proj_eq_iff (by rwa [norm_neg]) (by rwa [norm_neg])]
    simp only [map_neg, neg_inj]

/-- The regular points are those which no sign change fixes. -/
private theorem mem_regular_iff (hX : IsSharp I X) {v : Space} (hv : ‖v‖ < R) :
    f v ∈ regular ↔ ∀ g, evenFlip g v = v → g = 1 := by
  obtain ⟨Φ, hvΦ, hΦ⟩ := h.isLocalDiffeomorphAt hv
  have hR : ∀ᶠ u in 𝓝 v, ‖u‖ < R := continuous_norm.continuousAt.eventually_lt_const hv
  constructor
  · intro hr g hg
    obtain ⟨W, hW, hvW, -, hi⟩ := exists_injOn_proj hr
    have h1 : ∀ᶠ u in 𝓝 v, (‖u‖ < R ∧ u ∈ Φ.source) ∧ f u ∈ W :=
      (hR.and (Φ.open_source.mem_nhds hvΦ)).and
        ((h.isLocalDiffeomorphAt hv).contMDiffAt.continuousAt.eventually_mem (hW.mem_nhds hvW))
    have h2 : Tendsto (evenFlip g) (𝓝 v) (𝓝 v) := by
      have h2 := (evenFlip g).continuous.tendsto v
      rwa [hg] at h2
    have h3 : ∀ᶠ u in 𝓝 v, evenFlip g u = u := by
      filter_upwards [h1, h2.eventually h1] with u hu hu'
      refine Φ.injOn hu'.1.2 hu.1.2 ?_
      rw [← hΦ hu'.1.2, ← hΦ hu.1.2]
      exact (hi hu.2 hu'.2 ((h.proj_eq_iff hu.1.1 hu'.1.1).2 ⟨g, rfl⟩)).symm
    have h4 (u : Space) : evenFlip g u = u := by
      have h4 : Tendsto (fun t : ℝ => v + t • u) (𝓝 0) (𝓝 v) := by
        have h4 : Continuous fun t : ℝ => v + t • u := by fun_prop
        simpa using h4.tendsto 0
      obtain ⟨t, ht, ht'⟩ := ((h4.eventually h3).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
      rw [map_add, hg, map_smul] at ht
      exact smul_right_injective _ ht' (add_left_cancel ht)
    refine vertexMap_notMem_tripod_iff (x := !₂[1, 1, 1]) |>.1 (fun hx => ?_) g (h4 _)
    obtain ⟨k, hk⟩ := GaugeAnalysis.WebAtlas.exists_axis_of_not_isFree
      ((vertexMap_mem_tripod_iff _).1 hx)
    have h5 (l : Fin 3) (hl : l ≠ k) : (!₂[1, 1, 1] : Space) l = 0 := by
      rw [hk]
      simp [hl]
    fin_cases k
    · simpa using h5 1 (by decide)
    · simpa using h5 0 (by decide)
    · simpa using h5 0 (by decide)
  · intro hg
    have h1 : ∀ᶠ p : Space × Space in 𝓝 v ×ˢ 𝓝 v, ∀ g, evenFlip g p.1 = p.2 → g = 1 := by
      refine eventually_all.2 fun g => ?_
      by_cases hg1 : g = 1
      · exact .of_forall fun _ _ => hg1
      · have h2 : Tendsto (fun p : Space × Space => (evenFlip g p.1, p.2)) (𝓝 v ×ˢ 𝓝 v)
            (𝓝 (evenFlip g v, v)) := by
          rw [nhds_prod_eq]
          exact (((evenFlip g).continuous.tendsto v).comp tendsto_fst).prodMk tendsto_snd
        filter_upwards [h2.eventually (isClosed_diagonal.isOpen_compl.mem_nhds
          fun h3 => hg1 (hg g h3))] with p hp hp' using absurd hp' hp
    obtain ⟨N, hN, h2⟩ := (eventually_prod_self_iff
      (r := fun u w : Space => ∀ g, evenFlip g u = w → g = 1)).1 h1
    refine hX _ ⟨f '' (N ∩ {u | ‖u‖ < R}), ?_, ?_⟩
    · have h3 : N ∩ {u | ‖u‖ < R} ∩ Φ.source ∈ 𝓝 v :=
        inter_mem (inter_mem hN hR) (Φ.open_source.mem_nhds hvΦ)
      have h4 := Φ.toOpenPartialHomeomorph.map_nhds_eq hvΦ
      rw [show Φ.toOpenPartialHomeomorph v = f v from (hΦ hvΦ).symm] at h4
      rw [← h4]
      refine mem_of_superset (image_mem_map h3) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu.1, hΦ hu.2⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ huw
      obtain ⟨g, hg'⟩ := (h.proj_eq_iff hu.2 hw.2).1 huw
      rw [← hg', h2 u hu.1 w hw.1 g hg', evenFlip_one]

variable {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ t, 0 < ρ t ∧ ρ t < R)
  (h1 : ∀ t, deriv ρ t ≠ 0)
include hρ h0 h1

private theorem isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) I ∞
    fun p : ℝ × sphere (0 : Space) 1 => f (ρ p.1 • (p.2 : Space)) := fun p => by
  have := fact_finrank_euclideanSpace_succ 2
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ρ p.1 :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun t => hρ.contDiffAt)
      (hρ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt
        ⟨fun a b h => by simpa [h1 p.1] using h, fun a => ⟨a / deriv ρ p.1, by simp [h1 p.1]⟩⟩
  refine (h2.prodMap ((Diffeomorph.refl (𝓡 2) (sphere (0 : Space) 1) ∞).isLocalDiffeomorph
    p.2)).comp (hg := (isLocalDiffeomorphAt_smul (p := (ρ p.1, p.2)) (h0 p.1).1).comp
      (hg := h.isLocalDiffeomorphAt ?_))
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0 p.1).1.le]
  exact (h0 p.1).2

/-- The spheres in the chart form a collar. -/
private theorem exists_collar (hi : Function.Injective ρ) :
    ∃ w : OpenPartialHomeomorph (ℝ × Turnover) X, w.source = univ ∧
      ∀ t (y : sphere (0 : Space) 1), w (t, map y) = proj (f (ρ t • (y : Space))) := by
  let _ := action
  have hn (t : ℝ) (y : sphere (0 : Space) 1) : ‖ρ t • (y : Space)‖ = ρ t := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0 t).1.le]
  have hR (t : ℝ) (y : sphere (0 : Space) 1) : ‖ρ t • (y : Space)‖ < R := (hn t y).trans_lt (h0 t).2
  have h2 := h.isLocalDiffeomorph hρ h0 h1
  let w (p : ℝ × Turnover) : X :=
    proj (f (ρ p.1 • ((isFiniteQuotient_map.surjective p.2).choose : Space)))
  have hw (t : ℝ) (y : sphere (0 : Space) 1) : w (t, map y) = proj (f (ρ t • (y : Space))) := by
    obtain ⟨g, hg⟩ := isFiniteQuotient_map.eq_iff.1
      (isFiniteQuotient_map.surjective (map y)).choose_spec
    refine (h.proj_eq_iff (hR t _) (hR t y)).2 ⟨g, ?_⟩
    rw [map_smul]
    exact congrArg (fun y : sphere (0 : Space) 1 => ρ t • (y : Space)) hg
  have h3 : w ∘ Prod.map id map = fun p => proj (f (ρ p.1 • (p.2 : Space))) :=
    funext fun p => hw p.1 p.2
  have hq : IsOpenQuotientMap (Prod.map id map : ℝ × sphere (0 : Space) 1 → ℝ × Turnover) :=
    ⟨Function.surjective_id.prodMap isFiniteQuotient_map.surjective,
      continuous_id.prodMap isFiniteQuotient_map.continuous,
        IsOpenMap.id.prodMap isFiniteQuotient_map.isOpenMap⟩
  have h4 : Continuous w := hq.isQuotientMap.continuous_iff.2 (by
    rw [h3]
    exact continuous_proj.comp h2.contMDiff.continuous)
  have h5 : IsOpenMap w := by
    refine .of_comp hq.continuous hq.surjective ?_
    rw [h3]
    exact isOpenMap_proj.comp h2.isOpenMap
  have h6 : Function.Injective w := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h6
    obtain ⟨y, rfl⟩ := isFiniteQuotient_map.surjective s
    obtain ⟨y', rfl⟩ := isFiniteQuotient_map.surjective s'
    rw [hw, hw] at h6
    obtain ⟨g, hg⟩ := (h.proj_eq_iff (hR t y) (hR t' y')).1 h6
    have h7 := congrArg norm hg
    rw [LinearIsometryEquiv.norm_map, hn, hn] at h7
    obtain rfl := hi h7
    rw [map_smul] at hg
    exact Prod.ext rfl (isFiniteQuotient_map.eq_iff.2
      ⟨g, Subtype.ext (smul_right_injective _ (h0 t).1.ne' hg)⟩)
  have : Nonempty (ℝ × Turnover) := ⟨(0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  exact ⟨(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h4 h6
    h5).toOpenPartialHomeomorph w, rfl, hw⟩

/-- The collar keeps the orientation if the map of the manifolds does so. -/
private theorem isPositive (hX : IsSharp I X) {T : MetricFrame I X 3}
    {S : MetricFrame (𝓡 2) Turnover 2} {o : Manifold.Orientation I (Cover I X)}
    (ho : T.cover.IsOriented o)
    {o₂ : Manifold.Orientation (𝓡 2) (Cover (𝓡 2) Turnover)} (ho₂ : S.cover.IsOriented o₂)
    (hpos : ∀ p : ℝ × Cover (𝓡 2) Turnover, (realLine.prod o₂).PreservesAt o
      (fun p : ℝ × sphere (0 : Space) 1 => f (ρ p.1 • (p.2 : Space))) p)
    {w : OpenPartialHomeomorph (ℝ × Turnover) X}
    (hw : ∀ t (y : sphere (0 : Space) 1), w (t, map y) = proj (f (ρ t • (y : Space)))) :
    S.cylinder.IsPositive T w := by
  refine MetricFrame.isPositive_of_forall_det_pos
    (φ := fun p : ℝ × sphere (0 : Space) 1 => f (ρ p.1 • (p.2 : Space))) fun p _ =>
      ⟨h.isLocalDiffeomorph hρ h0 h1 p, (hw p.1 p.2).symm, ?_,
        ho₂.cylinder.det_derivMatrix_pos ho (hpos p)⟩
  obtain ⟨t, y⟩ := p
  let y : sphere (0 : Space) 1 := y
  have h2 : ‖ρ t • (y : Space)‖ < R := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h0 t).1.le]
    exact (h0 t).2
  refine (h.mem_regular_iff hX h2).trans (Iff.trans ?_ (and_iff_right (mem_univ t)).symm)
  have h3 (g : ℤˣ × ℤˣ) : evenFlip g (ρ t • (y : Space)) = ρ t • (y : Space) ↔
      sphereEquiv (evenFlip g) y = y := by
    rw [map_smul, (smul_right_injective Space (h0 t).1.ne').eq_iff]
    exact (Subtype.ext_iff (a1 := sphereEquiv (evenFlip g) y) (a2 := y)).symm
  exact forall_congr' fun g => imp_congr_left (h3 g)

/-- **Collars of each orientation.** -/
private theorem exists_isPositive (hi : Function.Injective ρ) (hX : IsSharp I X)
    (T : MetricFrame I X 3) (S : MetricFrame (𝓡 2) Turnover 2) :
    ∃ w : OpenPartialHomeomorph (ℝ × Turnover) X, w.source = univ ∧ S.cylinder.IsPositive T w ∧
      ∀ t, w '' {p | p.1 = t} = (fun z => proj (f z)) '' sphere 0 (ρ t) := by
  have := fact_finrank_euclideanSpace_succ 2
  have : Nonempty X := ⟨proj (f 0)⟩
  have : Nonempty Turnover := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨o, ho⟩ := T.cover.exists_orientation T.finrank_eq
  obtain ⟨o₂, ho₂⟩ := S.cover.exists_orientation S.finrank_eq
  have hs : PreconnectedSpace (sphere (0 : Space) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 1)
  let _ := action
  let o₁ : Manifold.Orientation (𝓡 2) (sphere (0 : Space) 1) := o₂
  have key {f : Space → Cover I X} (h : IsCone f R) (hpos : ∀ p, (realLine.prod o₁).PreservesAt o
        (fun p : ℝ × sphere (0 : Space) 1 => f (ρ p.1 • (p.2 : Space))) p) :
      ∃ w : OpenPartialHomeomorph (ℝ × Turnover) X, w.source = univ ∧ S.cylinder.IsPositive T w ∧
        ∀ t, w '' {p | p.1 = t} = (fun z => proj (f z)) '' sphere 0 (ρ t) := by
    obtain ⟨w, hws, hw⟩ := h.exists_collar hρ h0 h1 hi
    refine ⟨w, hws, h.isPositive hρ h0 h1 hX ho ho₂ hpos hw, fun t => subset_antisymm ?_ ?_⟩
    · rintro _ ⟨⟨t', s⟩, ht, rfl⟩
      obtain rfl : t' = t := ht
      obtain ⟨y, rfl⟩ := isFiniteQuotient_map.surjective s
      refine ⟨ρ t' • (y : Space), ?_, (hw t' y).symm⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (h0 t').1.le]
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      have h2 : ‖(ρ t)⁻¹ • z‖ = 1 := by
        rw [norm_smul, hz, norm_inv, Real.norm_of_nonneg (h0 t).1.le, inv_mul_cancel₀ (h0 t).1.ne']
      refine ⟨(t, map ⟨(ρ t)⁻¹ • z, mem_sphere_zero_iff_norm.2 h2⟩), rfl, (hw t _).trans ?_⟩
      show proj (f (ρ t • (ρ t)⁻¹ • z)) = _
      rw [smul_inv_smul₀ (h0 t).1.ne']
  have h3 := h.isLocalDiffeomorph hρ h0 h1
  rcases Orientation.forall_preservesAt_or_forall_neg (realLine.prod o₁) o (by simp)
    isPreconnected_univ (fun p _ => h3 p) with h2 | h2
  · exact key h fun p => h2 p (mem_univ p)
  · let e : Space ≃ₗᵢ[ℝ] Space := .neg ℝ
    have he : LinearMap.det (e.toLinearEquiv : Space →ₗ[ℝ] Space) < 0 := by
      rw [show (e.toLinearEquiv : Space →ₗ[ℝ] Space) = (-1 : ℝ) • LinearMap.id from
        LinearMap.ext fun v => (neg_one_smul ℝ v).symm, LinearMap.det_smul]
      norm_num
    have h6 : o₁.Preserves (-o₁) (sphereEquiv e) := by
      rcases o₁.eq_or_eq_neg (sphereOrientation 2) with h6 | h6
      · rw [h6]
        exact (reverses_sphereEquiv_iff 2 e).2 he
      · rw [h6]
        exact Orientation.preserves_neg_neg_iff.2 ((reverses_sphereEquiv_iff 2 e).2 he)
    obtain ⟨w, h3, h4, h5⟩ := key h.neg fun p => by
      have hd : MDifferentiable (𝓡 2) (𝓡 2) (sphereEquiv e) :=
        (contMDiff_sphereEquiv e).mdifferentiable (by simp)
      have h7 := Orientation.PreservesAt.prodMap (Orientation.preservesAt_id realLine p.1)
        (h6 p.2) mdifferentiableAt_id (hd _)
      rw [Orientation.prod_neg] at h7
      have h8 := Orientation.preservesAt_neg_neg_iff.2 (h2 (Prod.map id (sphereEquiv e) p) trivial)
      rw [Orientation.neg_neg] at h8
      have h9 := h8.comp h7 ((h3 _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap (hd _))
      convert h9 using 1
      exact funext fun q => congrArg f (smul_neg _ _).symm
    refine ⟨w, h3, h4, fun t => (h5 t).trans (subset_antisymm ?_ ?_)⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨-z, by simpa using hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨-z, by simpa using hz, by simp⟩

end IsCone

end FurtherProofs.WebHomology.Turnover

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open WebHomology (Turnover)
open WebHomology.Turnover (IsCone exists_evenFlip_eq_iff)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞}
  {R : ℝ}

/-- **Collars round a vertex.**  The sphere at the time `t` has the radius `R / (1 + exp (c * t))`
in the chart. -/
theorem QuaternionBundle.IsVertexChart.exists_collar (h : F.IsVertexChart φ R) (hX : IsSharp I X)
    (S : MetricFrame (𝓡 2) Turnover 2) {c : ℝ} (hc : c * c = 1) :
    ∃ w : OpenPartialHomeomorph (ℝ × Turnover) X, S.cylinder.IsPositive T w ∧
      IsCapped w c (proj (φ 0)) ∧ ∀ t, w '' {p | p.1 = t} =
        (fun z => proj (φ z)) '' sphere 0 (R / (1 + Real.exp (c * t))) := by
  have hR := h.pos
  have hs {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ < R) : v ∈ φ.source := by
    rw [h.source_eq]
    exact mem_ball_zero_iff.2 hv
  have h1 : IsCone φ R := ⟨fun hv => ⟨φ, hs hv, fun _ _ => rfl⟩, fun hv hw =>
    (h.proj_eq_iff (mem_ball_zero_iff.2 hv) (mem_ball_zero_iff.2 hw)).trans
      exists_evenFlip_eq_iff.symm⟩
  have h0 (t : ℝ) : 0 < 1 + Real.exp t := by positivity
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have h2 (t : ℝ) : 0 < R / (1 + Real.exp t) ∧ R / (1 + Real.exp t) < R :=
    ⟨div_pos hR (h0 t), div_lt_self hR (lt_add_of_pos_right 1 (Real.exp_pos t))⟩
  have h3 (a b : ℝ) : R / (1 + Real.exp b) < R / (1 + Real.exp a) ↔ a < b := by
    rw [div_lt_div_iff_of_pos_left hR (h0 b) (h0 a), add_lt_add_iff_left, Real.exp_lt_exp]
  have h4 : ContDiff ℝ ∞ fun t => R / (1 + Real.exp (c * t)) :=
    contDiff_const.div (by fun_prop) fun t => (h0 _).ne'
  have h5 (t : ℝ) : deriv (fun t => R / (1 + Real.exp (c * t))) t ≠ 0 := by
    have h5 : HasDerivAt (fun t => R / (1 + Real.exp (c * t)))
        (-(R * (Real.exp (c * t) * c)) / (1 + Real.exp (c * t)) ^ 2) t := by
      have h6 : HasDerivAt (fun t => 1 + Real.exp (c * t)) (Real.exp (c * t) * c) t := by
        simpa using (((hasDerivAt_id t).const_mul c).exp).const_add 1
      exact ((hasDerivAt_const t R).fun_div h6 (h0 _).ne').congr_deriv (by
        rw [zero_mul, zero_sub])
    rw [h5.deriv]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hR.ne' (mul_ne_zero (Real.exp_ne_zero _) hc0)))
      (pow_ne_zero 2 (h0 _).ne')
  have hi : Function.Injective fun t => R / (1 + Real.exp (c * t)) := fun t t' ht => by
    have h6 := mul_right_injective₀ hR.ne' ((div_eq_mul_inv _ _).symm.trans
      (ht.trans (div_eq_mul_inv _ _)))
    exact mul_left_cancel₀ hc0 (Real.exp_injective (add_left_cancel (inv_injective h6)))
  obtain ⟨w, hw, hwT, hwt⟩ := h1.exists_isPositive h4 (fun t => h2 _) h5 hi hX T S
  -- the ball is the vertex with the spheres
  have h6 (P Q : ℝ → Prop) (hPQ : ∀ t, P t ↔ Q (R / (1 + Real.exp t))) (hQ : Q 0)
      (hQR : ∀ r, Q r → r < R) : insert (proj (φ 0) : X) (w '' {p | P (c * p.1)}) =
        (fun z => proj (φ z)) '' {z | Q ‖z‖} := by
    refine subset_antisymm (insert_subset ⟨0, by simpa using hQ, rfl⟩ ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨z, hz, hz'⟩ := (hwt p.1).subset ⟨p, rfl, rfl⟩
      refine ⟨z, ?_, hz'⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_ofPred_eq, hz]
      exact (hPQ _).1 hp
    · rintro _ ⟨z, hz, rfl⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · exact mem_insert _ _
      have h7 := norm_pos_iff.2 hz0
      have h8 : 1 < R / ‖z‖ := (one_lt_div h7).2 (hQR _ hz)
      have h9 : R / (1 + Real.exp (c * (c * Real.log (R / ‖z‖ - 1)))) = ‖z‖ := by
        rw [← mul_assoc, hc, one_mul, Real.exp_log (sub_pos.2 h8), add_sub_cancel,
          div_div_cancel₀ hR.ne']
      obtain ⟨p, hp, hp'⟩ := (hwt (c * Real.log (R / ‖z‖ - 1))).superset
        ⟨z, mem_sphere_zero_iff_norm.2 h9.symm, rfl⟩
      refine .inr ⟨p, (hPQ _).2 ?_, hp'⟩
      rw [show p.1 = _ from hp, h9]
      exact hz
  refine ⟨w, hwT, ⟨hw, ?_, fun a => ?_, fun a => ?_⟩, hwt⟩
  · intro h7
    obtain ⟨p, -, hp⟩ := w.image_source_eq_target.superset h7
    obtain ⟨z, hz, hz'⟩ := (hwt p.1).subset ⟨p, rfl, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨g, hg⟩ := (h1.proj_eq_iff (hz.trans_lt (h2 _).2) (norm_zero.trans_lt hR)).1
      (hz'.trans hp)
    rw [← map_zero (WebHomology.evenFlip g), (WebHomology.evenFlip g).injective.eq_iff] at hg
    rw [hg, norm_zero] at hz
    exact (h2 _).1.ne hz
  · rw [h6 (a < ·) (· < R / (1 + Real.exp a)) (fun t => (h3 a t).symm) (h2 a).1
      fun r hr => hr.trans (h2 a).2]
    have h7 : IsOpen {z : EuclideanSpace ℝ (Fin 3) | ‖z‖ < R / (1 + Real.exp a)} :=
      isOpen_lt continuous_norm continuous_const
    rw [← image_image proj φ]
    exact isOpenMap_proj _ (φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source h7
      fun z hz => hs (hz.trans (h2 a).2))
  · rw [h6 (a ≤ ·) (· ≤ R / (1 + Real.exp a)) (fun t => not_lt.symm.trans ((h3 t a).not.symm.trans
      not_lt)) (h2 a).1.le fun r hr => hr.trans_lt (h2 a).2]
    have h7 : {z : EuclideanSpace ℝ (Fin 3) | ‖z‖ ≤ R / (1 + Real.exp a)} =
        closedBall 0 (R / (1 + Real.exp a)) := by
      ext z
      exact mem_closedBall_zero_iff.symm
    rw [h7]
    exact (isCompact_closedBall _ _).image_of_continuousOn (continuous_proj.comp_continuousOn
      (φ.contMDiffOn_toFun.continuousOn.mono fun z hz =>
        hs ((mem_closedBall_zero_iff.1 hz).trans_lt (h2 a).2)))

end FurtherProofs.Orbifold
