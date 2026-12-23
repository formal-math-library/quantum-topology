/-
A connected piecewise-linear surface is orientable exactly when it has two orientations.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Orient
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.PL.AffineGerm
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The two orientations of a surface

An orientation of a piecewise-linear surface is an atlas of positive charts, and it is used only
through its discs.  Two orientations differ near every point by a sign, which is locally constant.
So a connected surface has two orientations up to their discs if it is orientable, and none if it is
not.

## Main results

* `BordismPresentation.StringNet.isOrientable_iff_two_orientations`: orientable means two
  orientations.
-/

open Set Filter Topology BordismPresentation.StringNets
open scoped Manifold

universe s

namespace BordismPresentation.StringNet

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The sign of a coordinate change between two positive charts is positive. -/
theorem SurfaceOrientation.transitionSign_eq_one (σ : SurfaceOrientation S)
    {e e' : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) (he' : e' ∈ σ.charts) {x : S}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) : PL.transitionSign 𝓘(ℝ, ℂ) e e' x = 1 :=
  PL.transitionSign_eq_of 𝓘(ℝ, ℂ) (σ.compatible e he e' he' x ⟨hx, hx'⟩)

/-- **Two orientations differ by signs**: near every point the positive charts of one of them are
all positive or all negative for the other. -/
theorem exists_relativeSign (σ τ : SurfaceOrientation S) : ∃ r : S → ℤˣ, IsLocallyConstant r ∧
    ∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source, x ∈ e'.source →
      PL.transitionSign 𝓘(ℝ, ℂ) e e' x = r x := by
  choose c hc hxc using σ.exists_chart
  choose d hd hxd using τ.exists_chart
  have key : ∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source, x ∈ e'.source →
      PL.transitionSign 𝓘(ℝ, ℂ) e e' x = PL.transitionSign 𝓘(ℝ, ℂ) (c x) (d x) x := by
    intro e he e' he' x hx hx'
    rw [← PL.transitionSign_mul (σ.subset_maximalAtlas he) (σ.subset_maximalAtlas (hc x))
        (τ.subset_maximalAtlas he') hx (hxc x) hx', σ.transitionSign_eq_one he (hc x) hx (hxc x),
      one_mul, ← PL.transitionSign_mul (σ.subset_maximalAtlas (hc x))
        (τ.subset_maximalAtlas (hd x)) (τ.subset_maximalAtlas he') (hxc x) (hxd x) hx',
      τ.transitionSign_eq_one (hd x) he' (hxd x) hx', mul_one]
  refine ⟨_, (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, key⟩
  filter_upwards [PL.eventually_transitionSign_eq (σ.subset_maximalAtlas (hc x))
    (τ.subset_maximalAtlas (hd x)) ⟨hxc x, hxd x⟩, (c x).open_source.mem_nhds (hxc x),
    (d x).open_source.mem_nhds (hxd x)] with y hy hyc hyd
  rw [← key _ (hc x) _ (hd x) y hyc hyd, hy]

/-- A map has for the second orientation the sign for the first one times their relative sign. -/
theorem hasSignAt_of_relativeSign {σ τ : SurfaceOrientation S} {δ ε : ℤˣ} {g : ℂ → S} {z : ℂ}
    (hr : ∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source, x ∈ e'.source →
      PL.transitionSign 𝓘(ℝ, ℂ) e e' x = ε) (hg : ContinuousAt g z) (h : HasSignAt σ δ g z) :
    HasSignAt τ (δ * ε) g z := by
  obtain ⟨e, he, hze⟩ := σ.exists_chart (g z)
  obtain ⟨e', he', hze'⟩ := τ.exists_chart (g z)
  have h1 := PL.transitionSign_spec (σ.subset_maximalAtlas he) (τ.subset_maximalAtlas he')
    ⟨hze, hze'⟩
  rw [hr e he e' he' _ hze hze'] at h1
  refine hasSignAt_of_chart hg he' hze' (PL.signedSelection_congr 𝓘(ℝ, ℂ)
    (PL.signedSelection_comp 𝓘(ℝ, ℂ) (φ := e ∘ g) h1 (h e he hze)
      ((e.continuousAt hze).comp hg)) ?_)
  filter_upwards [hg (e.open_source.mem_nhds hze)] with y hy
  simp [e.left_inv hy]

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- Orientations with the relative sign `1` have the same discs. -/
theorem isEmbeddedDisc_eq_of_relativeSign {σ τ : SurfaceOrientation S}
    (hr : ∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source, x ∈ e'.source →
      PL.transitionSign 𝓘(ℝ, ℂ) e e' x = 1) : IsEmbeddedDisc σ = IsEmbeddedDisc τ := by
  have key : ∀ {σ τ : SurfaceOrientation S}, (∀ e ∈ σ.charts, ∀ e' ∈ τ.charts, ∀ x ∈ e.source,
      x ∈ e'.source → PL.transitionSign 𝓘(ℝ, ℂ) e e' x = 1) → ∀ {U h}, IsEmbeddedDisc σ U h →
      IsEmbeddedDisc τ U h := fun hr U h hd =>
    ⟨hd.isPLMap, hd.injOn, hd.mapsTo, fun z hz => by
      have h := hasSignAt_of_relativeSign hr ((continuousOn_iff_continuous_domRestrict.2
        hd.isPLMap.1).continuousAt (mem_of_superset (isOpen_openUnitSquare.mem_nhds hz)
          openUnitSquare_subset)) (hd.positive z hz)
      rwa [one_mul] at h⟩
  refine funext₂ fun U h => propext ⟨key hr, key fun e he e' he' x hx hx' => ?_⟩
  rw [← hr e' he' e he x hx' hx, PL.transitionSign_symm (σ.subset_maximalAtlas he')
    (τ.subset_maximalAtlas he) hx' hx]

/-- Coherent signs for the charts give an orientation by the charts of one sign. -/
theorem exists_orientation_of_signs [T2Space S] {s : OpenPartialHomeomorph S ℂ → S → ℤˣ}
    (h1 : ∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, s e y = s e x)
    (h2 : ∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S,
      ∀ e' ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ x ∈ e.source ∩ e'.source,
        PL.transitionSign 𝓘(ℝ, ℂ) e e' x = s e x * s e' x) (δ : ℤˣ) :
    ∃ σ : SurfaceOrientation S, ∀ e ∈ σ.charts, ∀ x ∈ e.source, s e x = δ := by
  refine ⟨⟨{e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S | ∀ x ∈ e.source, s e x = δ},
    fun e he => he.1, fun x => ?_, fun e he e' he' x hx => ?_, inferInstance⟩, fun e he => he.2⟩
  · set c := chartAt ℂ x
    have hc : c ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S :=
      (PL.plGroupoid 𝓘(ℝ, ℂ)).chart_mem_maximalAtlas x
    have hx : x ∈ c.source := mem_chart_source ℂ x
    obtain ⟨T, hT⟩ : ∃ T : ℂ ≃L[ℝ] ℂ,
        0 < (((s c x * δ : ℤˣ) : ℤ) : ℝ) * LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) := by
      rcases Int.units_eq_one_or (s c x * δ) with h | h
      · exact ⟨.refl ℝ ℂ, by simp [h, show ((.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = .id from rfl]⟩
      · exact ⟨Complex.conjCLE, by simp [h]⟩
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (h1 c hc x hx)
    have hf : T.toHomeomorph.toOpenPartialHomeomorph ∈ PL.plGroupoid 𝓘(ℝ, ℂ) := PL.mem_plGroupoid.2
      ⟨fun _ _ => PL.isAffineSelectionAt_of_eventually_eq_affine (T : ℂ →ₗ[ℝ] ℂ).toAffineMap
          (Eventually.of_forall fun _ => rfl),
        fun _ _ => PL.isAffineSelectionAt_of_eventually_eq_affine (T.symm : ℂ →ₗ[ℝ] ℂ).toAffineMap
          (Eventually.of_forall fun _ => rfl)⟩
    have he := restr_mem_maximalAtlas _
      (StructureGroupoid.trans_mem_maximalAtlas hc hf) hVo
    refine ⟨_, ⟨he, fun y hy => ?_⟩, by simpa [hVo.interior_eq] using ⟨hx, hxV⟩⟩
    have hy' : y ∈ c.source ∧ y ∈ V := by simpa [hVo.interior_eq] using hy
    have h := PL.transitionSign_eq_of 𝓘(ℝ, ℂ) (c := c) (x := y)
      (e := (c ≫ₕ T.toHomeomorph.toOpenPartialHomeomorph).restr V)
      ⟨c.target, c.open_target.mem_nhds (c.map_source hy'.1), {(T : ℂ →ₗ[ℝ] ℂ).toAffineMap},
        fun a ha => by rw [Finset.mem_singleton.1 ha]; exact hT,
        fun z hz => ⟨_, Finset.mem_singleton_self _, congrArg T (c.right_inv hz)⟩⟩
    rw [h2 c hc _ he y ⟨hy'.1, hy⟩, show s c y = s c x from hV hy'.2] at h
    exact mul_left_cancel h
  · have h := PL.transitionSign_spec he.1 he'.1 hx
    rwa [h2 e he.1 e' he'.1 x hx, he.2 x hx.1, he'.2 x hx.2, Int.units_mul_self] at h

/-- **The two orientations of a surface**: a connected Hausdorff piecewise-linear surface is
orientable exactly if it has two orientations, where orientations with the same discs count as
one. -/
theorem isOrientable_iff_two_orientations [T2Space S] [ConnectedSpace S] :
    PL.IsOrientableB 𝓘(ℝ, ℂ) S ↔ ∃ σ τ : SurfaceOrientation S,
      IsEmbeddedDisc σ ≠ IsEmbeddedDisc τ ∧ ∀ ρ : SurfaceOrientation S,
        IsEmbeddedDisc ρ = IsEmbeddedDisc σ ∨ IsEmbeddedDisc ρ = IsEmbeddedDisc τ := by
  constructor
  · rintro ⟨s, h1, h2⟩
    replace h2 : ∀ e ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S,
        ∀ e' ∈ (PL.plGroupoid 𝓘(ℝ, ℂ)).maximalAtlas S, ∀ x ∈ e.source ∩ e'.source,
          PL.transitionSign 𝓘(ℝ, ℂ) e e' x = s e x * s e' x := fun e he e' he' x hx =>
      PL.transitionSign_eq_of 𝓘(ℝ, ℂ) (h2 e he e' he' x hx)
    obtain ⟨σ, hσ⟩ := exists_orientation_of_signs h1 h2 1
    obtain ⟨τ, hτ⟩ := exists_orientation_of_signs h1 h2 (-1)
    refine ⟨σ, τ, fun h => ?_, fun ρ => ?_⟩
    · obtain ⟨g, -, -, -, hg⟩ := exists_chartDisc (σ := σ)
        (univ_mem (f := 𝓝 (Classical.arbitrary S))) (isCompact_Icc.reProdIm isCompact_Icc) 0
      have hd := hg (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _)
      have hz : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openUnitSquare :=
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hn := hasSignAt_of_relativeSign (τ := τ) (ε := -1) (fun e he e' he' x hx hx' => by
        rw [h2 e (σ.subset_maximalAtlas he) e' (τ.subset_maximalAtlas he') x ⟨hx, hx'⟩,
          hσ e he x hx, hτ e' he' x hx', one_mul]) ((continuousOn_iff_continuous_domRestrict.2
        hd.isPLMap.1).continuousAt (mem_of_superset (isOpen_openUnitSquare.mem_nhds hz)
          openUnitSquare_subset)) (hd.positive _ hz)
      rw [h] at hd
      exact absurd (hn.unique (hd.positive _ hz)) (by decide)
    · obtain ⟨r, hr, hr'⟩ := exists_relativeSign σ ρ
      have hc : ∀ x, r x = r (Classical.arbitrary S) := fun x =>
        hr.apply_eq_of_preconnectedSpace _ _
      rcases Int.units_eq_one_or (r (Classical.arbitrary S)) with h | h
      · exact .inl (isEmbeddedDisc_eq_of_relativeSign fun e he e' he' x hx hx' => by
          rw [hr' e he e' he' x hx hx', hc, h]).symm
      · refine .inr (isEmbeddedDisc_eq_of_relativeSign fun e he e' he' x hx hx' => ?_).symm
        obtain ⟨c, hcσ, hxc⟩ := σ.exists_chart x
        have h3 := h2 c (σ.subset_maximalAtlas hcσ) e' (ρ.subset_maximalAtlas he') x ⟨hxc, hx'⟩
        rw [hr' c hcσ e' he' x hxc hx', hc, h, hσ c hcσ x hxc, one_mul] at h3
        rw [h2 e (τ.subset_maximalAtlas he) e' (ρ.subset_maximalAtlas he') x ⟨hx, hx'⟩,
          hτ e he x hx, ← h3, Int.units_mul_self]
  · rintro ⟨σ, -⟩
    choose c hc hxc using σ.exists_chart
    refine ⟨fun e x => PL.transitionSign 𝓘(ℝ, ℂ) (c x) e x, fun e he x hx => ?_,
      fun e he e' he' x hx => ?_⟩
    · filter_upwards [PL.eventually_transitionSign_eq (σ.subset_maximalAtlas (hc x)) he
        ⟨hxc x, hx⟩, (c x).open_source.mem_nhds (hxc x), e.open_source.mem_nhds hx] with y h hy hy'
      rw [← h, ← PL.transitionSign_mul (σ.subset_maximalAtlas (hc y)) (σ.subset_maximalAtlas (hc x))
        he (hxc y) hy hy', σ.transitionSign_eq_one (hc y) (hc x) (hxc y) hy, one_mul]
    · have h := PL.transitionSign_spec he he' hx
      rwa [← PL.transitionSign_mul he (σ.subset_maximalAtlas (hc x)) he' hx.1 (hxc x) hx.2,
        PL.transitionSign_symm (σ.subset_maximalAtlas (hc x)) he (hxc x) hx.1] at h

end BordismPresentation.StringNet
