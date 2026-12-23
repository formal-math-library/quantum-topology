/-
The flat models of the proofs are the transverse pairs of measured foliations.
-/
import Canon.Lemmas.Links2.HalfTranslation.Ends
import Canon.Lemmas.Links2.HalfTranslation.PolarChart
import Canon.Lemmas.Surface.FlatCover.ModelExists
import Canon.Lemmas.Surface.FlatCover.ModelStar
import Canon.Published2.HalfTranslation.QuarterTurn

/-!
# Flat models and transverse pairs of measured foliations

The proofs describe a transverse pair of measured foliations of a punctured surface by its natural
charts and by polar coordinates around its special points. These exist for every pair of foliations,
and conversely natural charts with such polar coordinates belong to a pair of foliations.

## Main results

* `Published2.Links.FlatModel.exists_flatModel_iff`: flat models and pairs of foliations.
* `Published2.Links.FlatModel.toFlatStructure`: the half-translation structure of a flat model.
* `Published2.Links.FlatModel.toFlatStructure_rotate`: exchanging the two foliations.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation
open scoped Real

namespace Published2.Links.FlatModel

open HalfTranslation

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] (M : Surface.FlatModel S)

/-- The singular points of a flat model: its special points that are no punctures. -/
def singular : Set S := {x | ∃ q, M.point q = some x}

/-- The point of the star of `q` at distance `exp (re ζ)` and angle `im ζ`. -/
noncomputable def polar (q : M.Special) (ζ : ℂ) : S := M.star q (Real.exp ζ.re) ζ.im

variable {M} {q q' : M.Special}

/-- The distance is less than the radius of the stars. -/
theorem exp_mem_Ioo {ζ : ℂ} (hζ : ζ.re < Real.log M.radius) : Real.exp ζ.re ∈ Ioo 0 M.radius :=
  ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt M.radius_pos).1 hζ⟩

/-- These are polar coordinates for the natural charts. -/
theorem isPolar (q : M.Special) : IsPolar M.charts (Real.log M.radius) (polar M q) := fun ζ hζ => by
  obtain ⟨e, he, hx⟩ := Surface.FlatModel.exists_chart_star (q := q) (exp_mem_Ioo hζ) ζ.im
  obtain ⟨σ, b, h⟩ := Surface.FlatModel.exists_reading_star (exp_mem_Ioo hζ) ζ.im he hx
  refine ⟨e, he, σ, b, ?_⟩
  have hc : Continuous fun ζ : ℂ => (Real.exp ζ.re, ζ.im) := by fun_prop
  filter_upwards [(hc.tendsto ζ).eventually h] with ζ' hζ'
  rwa [Surface.polarPoint, ofReal_exp, ← exp_add, re_add_im] at hζ'

/-- Polar coordinates determine the special point, the distance, and the angle up to full turns. -/
theorem polar_eq_iff {ζ ζ' : ℂ} (hζ : ζ.re < Real.log M.radius) (hζ' : ζ'.re < Real.log M.radius) :
    polar M q ζ = polar M q' ζ' ↔ q = q' ∧ ∃ m : ℤ, ζ' = ζ + m * (M.prongs q * π * I) := by
  rw [polar, polar, M.star_eq_iff q q' _ (exp_mem_Ioo hζ) _ (exp_mem_Ioo hζ')]
  refine and_congr_right fun _ => ?_
  rw [Real.exp_eq_exp, ← exists_and_left]
  refine exists_congr fun m => ?_
  rw [Complex.ext_iff]
  simp [eq_comm]

/-- A point of a star has polar coordinates. -/
theorem star_eq_polar (q : M.Special) {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    M.star q s θ = polar M q (Real.log s + θ * I) := by
  simp [polar, Real.exp_log hs]

/-- At the end of the left half plane the distance tends to zero. -/
theorem tendsto_exp_re : Tendsto (fun ζ : ℂ => (Real.exp ζ.re, ζ.im)) (comap re atBot)
    (𝓝[>] 0 ×ˢ ⊤) :=
  (tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp tendsto_comap,
    Eventually.of_forall fun _ => mem_Ioi.2 (Real.exp_pos _)⟩).prodMk tendsto_top

/-- The star of a singular point fills out a punctured neighbourhood. -/
theorem map_polar {x : S} (hx : M.point q = some x) :
    map (polar M q) (comap re atBot) = 𝓝[≠] x := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2
    ⟨(M.tendsto_point q x hx).comp tendsto_exp_re, ?_⟩) fun T hT => ?_
  · filter_upwards [preimage_mem_comap (Iio_mem_atBot (Real.log M.radius))] with ζ hζ h
    obtain ⟨e, he, hxe⟩ := Surface.FlatModel.exists_chart_star (q := q) (exp_mem_Ioo hζ) ζ.im
    exact M.notMem_source q x hx e he ((h : polar M q ζ = x) ▸ hxe)
  · obtain ⟨t, ht, hsub⟩ := mem_map.1 hT
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 ht
    have hr := M.radius_pos
    refine insert_mem_nhds_iff.1 (mem_of_superset (M.mem_nhds_point q x hx
      (min (Real.exp b) (M.radius / 2)) ⟨lt_min (Real.exp_pos b) (half_pos hr),
        (min_le_right _ _).trans_lt (half_lt_self hr)⟩) (insert_subset_insert ?_))
    rintro _ ⟨⟨s, θ⟩, ⟨⟨hs, hsb⟩, -⟩, rfl⟩
    rw [Function.uncurry_apply_pair, star_eq_polar q hs]
    refine hsub (hb _ ?_)
    simpa using (Real.log_le_iff_le_exp hs).2 (hsb.le.trans (min_le_left _ _))

/-- The star of a puncture leaves every compact set. -/
theorem eventually_polar_notMem (hq : M.point q = none) {K : Set S} (hK : IsCompact K) :
    ∀ᶠ ζ in comap re atBot, polar M q ζ ∉ K := by
  obtain ⟨s, hs, h⟩ := M.eventually_notMem_compact q hq K hK
  filter_upwards [preimage_mem_comap (Iio_mem_atBot (Real.log s))] with ζ hζ
  exact h _ ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt hs).1 hζ⟩ _

/-- The natural charts have as many prongs at a special point as the flat model says, in a surface
`Y` with or without the punctures. -/
theorem hasProngs {j : S → Y} (hj : IsOpenEmbedding j) {y : Y}
    (hl : map (j ∘ polar M q) (comap re atBot) = 𝓝[≠] y)
    (hy : ∀ e ∈ M.charts, ∀ x ∈ e.source, j x ≠ y) : HasProngs M.charts j y (M.prongs q) :=
  hasProngs_of_isPolar M.compatible hj.isOpenMap hj.continuous hy (isPolar q) (M.prongs_pos q) hl
    (fun ζ ζ' hζ hζ' => by rw [hj.injective.eq_iff, polar_eq_iff hζ hζ', eq_self, true_and])
    fun ζ x _ h => ⟨_, isPolar q, hj.injective h, fun _ _ => rfl⟩

/-- There are finitely many singular points. -/
theorem finite_singular : (singular M).Finite := by
  have := M.finite_special
  rw [show singular M = some ⁻¹' range M.point from rfl]
  exact (finite_range M.point).preimage (Option.some_injective S).injOn

variable (M) in
/-- The half-translation structure of a flat model. -/
def toFlatStructure [T2Space S] : FlatStructure S where
  t2Space := ‹_›
  singular := singular M
  charts := M.charts
  eventually_notMem_singular x := by
    have h : IsClosed (singular M \ {x}) := (finite_singular.subset sdiff_subset).isClosed
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h.isOpen_compl.mem_nhds (by simp)] with y hy hne hs using hy ⟨hs, hne⟩
  exists_chart x hx := M.exists_chart x fun q hq => hx ⟨q, hq⟩
  compatible := M.compatible
  prongs := by
    rintro x ⟨q, hq⟩
    exact ⟨M.prongs q, M.three_le_prongs q x hq, hasProngs .id (by simpa using map_polar hq)
      fun e he y hy h => M.notMem_source q x hq e he (h ▸ hy)⟩

/-- Exchanging the two foliations of a flat model is the quarter turn of its half-translation
structure. -/
theorem toFlatStructure_rotate [T2Space S] :
    toFlatStructure M.rotate = (toFlatStructure M).rotate :=
  rfl

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- Every puncture is the apex of the star of a special point without a point of the surface. -/
theorem exists_map_polar_eq (M : Surface.FlatModel S) (hS : Surface.IsPuncturedSurface ι g n)
    {y : Sbar} (hy : y ∉ range ι) :
    ∃ q, M.point q = none ∧ map (ι ∘ polar M q) (comap re atBot) = 𝓝[≠] y := by
  have hr := M.radius_pos
  have hlog : Real.log (M.radius / 2) < Real.log M.radius :=
    Real.log_lt_log (half_pos hr) (half_lt_self hr)
  suffices ∃ q : {q // M.point q = none}, map (ι ∘ polar M q) (comap re atBot) = 𝓝[≠] y from
    let ⟨q, hq⟩ := this; ⟨q, q.2, hq⟩
  refine exists_map_eq_nhdsNE hS (P := fun q : {q // M.point q = none} => polar M q)
    (fun q ζ hζ => (isPolar q.1).map_nhds hζ) (fun q K hK => eventually_polar_notMem q.2 hK)
    (fun q => ⟨M.prongs q.1 * π, ?_, fun ζ hζ => ?_⟩) hlog (fun q q' ζ ζ' hζ hζ' h => ?_) ?_ hy
  · have := M.prongs_pos q.1
    positivity
  · refine ((polar_eq_iff hζ (by simpa using hζ)).2 ⟨rfl, 1, ?_⟩).symm
    push_cast
    ring
  · rw [((polar_eq_iff (lt_trans hζ hlog) (lt_trans hζ' hlog)).1 h).1]
  · obtain ⟨K, hK, h⟩ := M.exists_compact (M.radius / 2) (half_pos hr)
    refine ⟨K, hK, fun x hx => ?_⟩
    obtain ⟨q, hq, t, ht, θ, -, rfl⟩ := (h x).resolve_left hx
    refine ⟨⟨q, hq⟩, Real.log t + θ * I, ?_, (star_eq_polar q ht.1 θ).symm⟩
    simpa using Real.log_lt_log ht.1 ht.2

/-- **A flat model is a transverse pair of measured foliations.** Let `M` be a flat model of the
punctured surface `S`. Its natural charts and its singular points belong to a transverse pair of
measured foliations. -/
theorem exists_foliations (M : Surface.FlatModel S) (hS : Surface.IsPuncturedSurface ι g n) :
    ∃ F : Surface.TransverseMeasuredFoliations ι,
      F.charts = M.charts ∧ F.singular = singular M := by
  obtain ⟨hT, hι, hfin, -⟩ := id hS
  refine ⟨{
    t2Space := hT.t2Space
    isOpenEmbedding := hι
    finite_punctures := hfin
    singular := singular M
    charts := M.charts
    finite_singular := finite_singular
    disjoint_singular := fun e he =>
      disjoint_left.2 fun x hx ⟨q, hq⟩ => M.notMem_source q x hq e he hx
    exists_chart := fun x hx => M.exists_chart x fun q hq => hx ⟨q, hq⟩
    compatible := M.compatible
    prongs := ?_ }, rfl, rfl⟩
  rintro y (⟨x, ⟨q, hq⟩, rfl⟩ | hy)
  · obtain ⟨h, h1, h2, h3⟩ := hasProngs (q := q) hι (y := ι x)
      (by rw [← map_map, map_polar hq, ← hι.map_nhdsWithin_preimage_eq, preimage_compl,
        ← image_singleton, hι.injective.preimage_image])
      fun e he z hz h => M.notMem_source q x hq e he (hι.injective h ▸ hz)
    exact ⟨M.prongs q, h, M.prongs_pos q, fun _ => M.three_le_prongs q x hq, h1, h2, h3⟩
  · obtain ⟨q, -, hq⟩ := exists_map_polar_eq M hS hy
    obtain ⟨h, h1, h2, h3⟩ := hasProngs hι hq fun _ _ z _ h => hy ⟨z, h⟩
    exact ⟨M.prongs q, h, M.prongs_pos q, fun ⟨z, _, h⟩ => absurd ⟨z, h⟩ hy, h1, h2, h3⟩

/-- **Flat models are transverse pairs of measured foliations**: on a punctured surface a set `C` of
charts and a set `s` of points are the natural charts and the singular points of a flat model
exactly when they are those of a transverse pair of measured foliations. -/
theorem exists_flatModel_iff {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (hS : Surface.IsPuncturedSurface ι g n) {C : Set (OpenPartialHomeomorph S ℂ)}
    {s : Set S} : (∃ M : Surface.FlatModel S, M.charts = C ∧ singular M = s) ↔
      ∃ F : Surface.TransverseMeasuredFoliations ι, F.charts = C ∧ F.singular = s := by
  constructor
  · rintro ⟨M, rfl, rfl⟩
    exact exists_foliations M hS
  · rintro ⟨F, rfl, rfl⟩
    obtain ⟨M, h1, h2, -⟩ := Surface.exists_flatModel hS F
    exact ⟨M, h1, Set.ext h2⟩

end Published2.Links.FlatModel
