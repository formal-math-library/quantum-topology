/-
The expansion of rational functions in the coordinate of a uniformiser.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.ClassTorsion
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Rational
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Propagation.Functions

/-!
# Rational functions and their expansions

On the surface of a complex curve field `K` a uniformiser `π` at a place is a holomorphic
coordinate.  The expansion of an element of `K` in powers of `π`, a homomorphism from `K` to the
Laurent series, is the Laurent expansion of its values in this coordinate.  So for distinct places
with uniformisers the functions holomorphic off the places and meromorphic at them have for
expansions those of the elements of `K` regular off the places.

## Main definitions

* `StackVerlinde.Bridge.coordinate`: the coordinate of a uniformiser.
* `StackVerlinde.Bridge.IsExpansion x π ε`: `ε` expands the elements of `K` in powers of `π`.
* `StackVerlinde.Bridge.insertionData`: distinct places with uniformisers as marked points.

## Main results

* `StackVerlinde.Bridge.IsExpansion.isExpansionAtZero`: the two expansions agree.
* `StackVerlinde.Bridge.mem_expansions_iff`: the expansions of global functions.
-/

open Filter Set AlgebraicSet CurveField CurveField.Complex StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

noncomputable section

namespace StackVerlinde.Bridge

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- The coordinate about a place given by a uniformiser. -/
def coordinate (x : Surface K) {π : K} (hπ : ord x.place π = 1) :
    OpenPartialHomeomorph (Surface K) ℂ :=
  (exists_chart x hπ).choose

section

variable {x : Surface K} {π : K} (hπ : ord x.place π = 1)

/-- The properties of the coordinate. -/
theorem coordinate_spec : x ∈ (coordinate x hπ).source ∧ coordinate x hπ x = 0 ∧
    (∀ y ∈ (coordinate x hπ).source, π ∈ y.place.ring ∧ coordinate x hπ y = value y π) ∧
      ∀ y ∈ (coordinate x hπ).source, ∀ g : K, g ∈ y.place.ring →
        AnalyticAt ℂ (fun c => value ((coordinate x hπ).symm c) g) (coordinate x hπ y) :=
  (exists_chart x hπ).choose_spec

omit hπ in
/-- A regular element is analytic. -/
theorem contMDiffAt_value {y : Surface K} {f : K} (hf : f ∈ y.place.ring) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : Surface K => value z f) y := by
  refine contMDiffAt_iff.2 ⟨(mdifferentiableAt_value hf).continuousAt, ?_⟩
  simpa [Function.comp_def, chartAt_self_eq] using
    (analyticAt_value (mem_chart_source ℂ y) hf).contDiffAt.contDiffWithinAt

/-- The coordinate is holomorphic. -/
theorem coordinate_mem_maximalAtlas :
    coordinate x hπ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Surface K) := by
  obtain ⟨-, -, hval, han⟩ := coordinate_spec hπ
  set e := coordinate x hπ
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun y hy => ?_) fun c hc => ?_
  · exact ((contMDiffAt_value (hval y hy).1).congr_of_eventuallyEq (eventually_of_mem
      (e.open_source.mem_nhds hy) fun z hz => (hval z hz).2)).contMDiffWithinAt
  · set y := e.symm c
    refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_iff_target.2 ⟨e.continuousAt_symm hc, ?_⟩)
    refine ContDiffAt.contMDiffAt (AnalyticAt.contDiffAt ?_)
    have h := han y (e.map_target hc) (uniformiser y)
      (mem_ring_of_ord_nonneg _ (by rw [ord_uniformiser]; exact zero_le_one))
    rw [e.right_inv hc] at h
    refine h.congr ?_
    filter_upwards [(e.continuousAt_symm hc).preimage_mem_nhds
      ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))] with d hd
    exact ((surfaceChart_spec y).2.2.1 _ hd).2.symm

/-- The place has coordinate zero. -/
theorem coordinate_symm_zero : (coordinate x hπ).symm 0 = x := by
  obtain ⟨hx, h0, -⟩ := coordinate_spec hπ
  rw [← h0, (coordinate x hπ).left_inv hx]

/-- Small coordinates are those of places near the given one. -/
theorem tendsto_coordinate_symm :
    Tendsto (coordinate x hπ).symm (𝓝[≠] 0) (𝓝[≠] x) := by
  obtain ⟨hx, h0, -⟩ := coordinate_spec hπ
  set e := coordinate x hπ
  have ht : (0 : ℂ) ∈ e.target := h0 ▸ e.map_source hx
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (e.continuousAt_symm ht).tendsto
    rw [coordinate_symm_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds ht)]
      with s hs hst hsx
    exact hs (by rw [mem_singleton_iff, ← e.right_inv hst, hsx, h0])

/-- Next to the place the uniformiser has the coordinate for its value. -/
theorem eventually_value_uniformiser : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    π ∈ ((coordinate x hπ).symm s).place.ring ∧ value ((coordinate x hπ).symm s) π = s := by
  obtain ⟨hx, h0, hval, -⟩ := coordinate_spec hπ
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((coordinate x hπ).open_target.mem_nhds
    (h0 ▸ (coordinate x hπ).map_source hx))] with s hs
  have h := hval _ ((coordinate x hπ).map_target hs)
  exact ⟨h.1, h.2.symm.trans ((coordinate x hπ).right_inv hs)⟩

end

/-- `ε` is the expansion of the elements of `K` in powers of `π`: constants are constant, elements
regular at `x` have no negative powers and `π` is the variable. -/
structure IsExpansion (x : Surface K) (π : K) (ε : K →+* LaurentSeries ℂ) : Prop where
  /-- Constants are constant. -/
  map_const : ∀ c : ℂ, ε (algebraMap ℂ K c) = HahnSeries.single 0 c
  /-- Regular elements have no negative powers. -/
  coeff_eq_zero : ∀ f ∈ x.place.ring, ∀ n < 0, (ε f).coeff n = 0
  /-- The uniformiser is the variable. -/
  map_self : ε π = HahnSeries.single 1 1

/-- A regular element is its value plus a multiple of the uniformiser. -/
theorem exists_eq_value_add_mul {x : Surface K} {π : K} (hπ : ord x.place π = 1) {f : K}
    (hf : f ∈ x.place.ring) : ∃ q ∈ x.place.ring, f = algebraMap ℂ K (value x f) + π * q := by
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  refine ⟨(f - algebraMap ℂ K (value x f)) * π⁻¹, ?_, by
    rw [mul_comm, inv_mul_cancel_right₀ hπ0, add_sub_cancel]⟩
  have hm := sub_mem hf (x.place.algebraMap_mem (value x f))
  have h0 : value x (f - algebraMap ℂ K (value x f)) = 0 := by
    rw [value_sub hf (x.place.algebraMap_mem _), value_algebraMap, sub_self]
  rcases (value_eq_zero_iff hm).1 h0 with h | h
  · rw [h, zero_mul]
    exact zero_mem _
  · have hne : f - algebraMap ℂ K (value x f) ≠ 0 := fun h' => by simp [h'] at h
    refine mem_ring_of_ord_nonneg _ ?_
    rw [ord_mul _ hne (inv_ne_zero hπ0), ord_inv, hπ]
    omega

/-- **The two expansions agree.** -/
theorem IsExpansion.isExpansionAtZero {x : Surface K} {π : K} {ε : K →+* LaurentSeries ℂ}
    (h : IsExpansion x π ε) (hπ : ord x.place π = 1) (f : K) :
    (ε f).IsExpansionAtZero fun s => value ((coordinate x hπ).symm s) f := by
  obtain ⟨hx, h0, hval, han⟩ := coordinate_spec hπ
  have hlim := tendsto_coordinate_symm hπ
  have hπs := eventually_value_uniformiser hπ
  set e := coordinate x hπ
  have hex : ∀ g : x.place.ring, ∃ c : LaurentSeries ℂ,
      c.IsExpansionAtZero (fun s => value (e.symm s) g) ∧ ∀ n < 0, c.coeff n = 0 := fun g =>
    LaurentSeries.exists_isExpansionAtZero_of_analyticAt (by simpa only [h0] using han x hx g g.2)
  choose c hc hneg using hex
  -- both expansions satisfy the same recursion
  have hrec : ∀ g : x.place.ring, ∃ q : x.place.ring, ∀ n : ℤ,
      (ε g).coeff (n + 1) = (HahnSeries.single 0 (value x g)).coeff (n + 1) + (ε q).coeff n ∧
      (c g).coeff (n + 1) = (HahnSeries.single 0 (value x g)).coeff (n + 1) + (c q).coeff n :=
      fun g => by
    obtain ⟨q, hq, hgq⟩ := exists_eq_value_add_mul hπ g.2
    have h1 : ε g = HahnSeries.single 0 (value x g) + HahnSeries.single 1 1 * ε q := by
      conv_lhs => rw [hgq, map_add, map_mul, h.map_const, h.map_self]
    have h2 : c g = HahnSeries.single 0 (value x g) + HahnSeries.single 1 1 * c ⟨q, hq⟩ := by
      refine (hc g).eq_series (LaurentSeries.IsExpansionAtZero.of_eventuallyEq
        ((LaurentSeries.isExpansionAtZero_monomial 0 _).add_series
          ((LaurentSeries.isExpansionAtZero_monomial 1 1).mul_series (hc ⟨q, hq⟩))) ?_)
      filter_upwards [hπs, hlim.eventually (eventually_mem_ring q x)] with s hs hsq
      conv_rhs => rw [hgq, value_add (Place.algebraMap_mem _ _) (mul_mem hs.1 hsq),
        value_algebraMap, value_mul hs.1 hsq, hs.2]
      simp
    refine ⟨⟨q, hq⟩, fun n => ⟨?_, ?_⟩⟩
    · rw [h1, HahnSeries.coeff_add, HahnSeries.coeff_single_mul_add, one_mul]
    · rw [h2, HahnSeries.coeff_add, HahnSeries.coeff_single_mul_add, one_mul]
  have key : ∀ (n : ℕ) (g : x.place.ring), (ε g).coeff n = (c g).coeff n := fun n => by
    induction n with
    | zero =>
      intro g
      obtain ⟨q, hq⟩ := hrec g
      have h1 := hq (-1)
      rw [h.coeff_eq_zero _ q.2 _ (by norm_num), hneg q _ (by norm_num)] at h1
      exact h1.1.trans h1.2.symm
    | succ n ih =>
      intro g
      obtain ⟨q, hq⟩ := hrec g
      have h1 := hq n
      rw [ih q] at h1
      exact_mod_cast h1.1.trans h1.2.symm
  have hreg : ∀ g ∈ x.place.ring, (ε g).IsExpansionAtZero fun s => value (e.symm s) g := by
    intro g hg
    suffices ε g = c ⟨g, hg⟩ from this ▸ hc ⟨g, hg⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h.coeff_eq_zero _ hg n hn, hneg ⟨g, hg⟩ n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact key m ⟨g, hg⟩
  -- a general element is a power of the uniformiser times a regular one
  have hπ0 : π ≠ 0 := fun h' => by simp [h'] at hπ
  rcases eq_or_ne f 0 with rfl | hf
  · exact hreg 0 (zero_mem _)
  set m := ord x.place f
  have hu : f * π ^ (-m) ∈ x.place.ring := mem_ring_of_ord_nonneg _ (by
    rw [ord_mul _ hf (zpow_ne_zero _ hπ0), ord_zpow, hπ]; omega)
  have hπexp : (ε π).IsExpansionAtZero fun s => value (e.symm s) π :=
    hreg π (mem_ring_of_ord_nonneg _ (by omega))
  have hfu : f = π ^ m * (f * π ^ (-m)) := by
    rw [mul_left_comm, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, mul_one]
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), value (e.symm s) π ≠ 0 := by
    filter_upwards [hπs, self_mem_nhdsWithin] with s hs hs0
    rw [hs.2]; exact hs0
  conv_lhs => rw [hfu, map_mul, map_zpow₀]
  refine ((hπexp.zpow_series hne m).mul_series (hreg _ hu)).of_eventuallyEq ?_
  filter_upwards [hlim.eventually (eventually_ord_eq_zero π x),
    hlim.eventually (eventually_mem_ring (f * π ^ (-m)) x)] with s hs hsu
  conv_rhs => rw [hfu, value_mul (mem_ring_of_ord_nonneg _ (by rw [ord_zpow, hs, mul_zero])) hsu,
    value_zpow hπ0 hs]
  rfl

end StackVerlinde.Bridge
