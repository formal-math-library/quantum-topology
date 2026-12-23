/-
The level sets of a Hopf map lie in the strata of its orbifold.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lift
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Strata of the orbifold of a Hopf map

The points where a Hopf map has a given value are of the same kind.  So a set which is open and
closed in the strata contains each connected set of such points which it meets.

## Main results

* `FurtherProofs.Orbifold.IsHopfSpace.exists_injOn`: the square roots and the projection are
  coordinates over the orbifold.
* `FurtherProofs.Orbifold.IsHopfSpace.subset_of_isPreconnected`: connected parts of level sets.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}

/-- Points over the orbifold are determined by their images and the square roots at them. -/
theorem IsHopfSpace.exists_injOn (h : IsHopfSpace I ψ) (y : Cover I M) :
    ∃ W r, y ∈ W ∧ IsRoot I ψ W r ∧ InjOn (fun z => (proj z, r z)) W := by
  obtain ⟨W, r, hy, hr, -⟩ := h.exists_isRoot y
  have hc := hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hy)
  have hm := mem_extChartAt_source (I := I) (proj y : M)
  have hg : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I (proj y : M)) (proj y) := contMDiffAt_extChartAt
  have hi := h.injective_mfderiv hr hy (hg.mdifferentiableAt (by simp))
    (isInvertible_mfderiv_extChartAt hm).injective
  have hf : ContMDiffAt I 𝓘(ℝ, E × ℂ × ℂ) ∞
      (fun z => (extChartAt I (proj y : M) (proj z), r z)) y :=
    (hg.comp y (h.contMDiff_proj y)).prodMk_space hc
  have h1 := (contMDiffAt_iff.1 hf).2
  rw [I.range_eq_univ, contDiffWithinAt_univ] at h1
  have h2 := hasFDerivAt_comp_extChartAt_symm (hf.mdifferentiableAt (by simp)) rfl
  obtain ⟨U, hU, hUi⟩ := (h2.fderiv ▸ h1.hasStrictFDerivAt (by simp)).exists_nhds_injOn hi
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 ((eventually_mem_set.2
    (extChartAt_source_mem_nhds (I := I) y)).and ((continuousAt_extChartAt y).eventually hU))
  refine ⟨W ∩ O, r, ⟨hy, hyO⟩, ⟨hr.isOpen.inter hOo, hr.contMDiffOn.mono inter_subset_left,
    fun hz => hr.sq_eq hz.1⟩, ?_⟩
  rintro z ⟨-, hz⟩ z' ⟨-, hz'⟩ hzz
  obtain ⟨hz, hzU⟩ := hO z hz
  obtain ⟨hz', hzU'⟩ := hO z' hz'
  refine (extChartAt I y).injOn hz hz' (hUi hzU hzU' ?_)
  simp only [comp_apply, (extChartAt I y).left_inv hz, (extChartAt I y).left_inv hz']
  exact congrArg (fun p : M × ℂ × ℂ => (extChartAt I (proj y : M) p.1, p.2)) hzz

/-- Near a point, a set which is open and closed in the stratum contains all points of the same
level or none. -/
theorem IsHopfSpace.eventually_mem_iff (h : IsHopfSpace I ψ) {V : Set M} {x : M}
    (hV : IsClopenOnStratumAt I V x) : ∀ᶠ y in 𝓝 x, ψ y = ψ x → (y ∈ V ↔ x ∈ V) := by
  obtain ⟨W, s, hx, hW, hs, hWV⟩ := hV
  obtain ⟨O, r, hO, hr, hi⟩ := h.exists_injOn (lift x : Cover I M)
  have hc := (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hO)).continuousAt
  -- the square roots near the point are those at the point
  have h1 {a c : ℂ} (h : a ^ 2 = c ^ 2) (hac : c ≠ 0 → a ≠ -c) : a = c := by
    by_cases hc : c = 0
    · rw [hc, zero_pow two_ne_zero] at h
      rw [hc, eq_zero_of_pow_eq_zero h]
    · exact (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right (hac hc)
  have h2 {f : Cover I M → ℂ} (hf : ContinuousAt f (lift x)) :
      ∀ᶠ u in 𝓝 (lift x), f (lift x) ≠ 0 → f u ≠ -f (lift x) :=
    eventually_imp_distrib_left.2 fun h0 => hf.eventually_ne (by simpa [eq_neg_iff_add_eq_zero])
  have h3 : ∀ᶠ u in 𝓝 (lift x : Cover I M), u ∈ O ∧ (ψ (proj u) = ψ x → r u = r (lift x)) := by
    filter_upwards [hr.isOpen.mem_nhds hO, h2 hc.fst, h2 hc.snd] with u hu hu1 hu2
    refine ⟨hu, fun hψ => ?_⟩
    have h4 := (hr.sq_eq hu).trans (hψ.trans ((congrArg ψ (proj_lift x)).symm.trans
      (hr.sq_eq hO).symm))
    exact Prod.ext (h1 (congrArg Prod.fst h4) hu1) (h1 (congrArg Prod.snd h4) hu2)
  have h4 : ∀ᶠ u in 𝓝 (lift x : Cover I M), ∀ m ∈ s, move m u ∈ O ∧
      (ψ (proj (move m u)) = ψ x → r (move m u) = r (lift x)) :=
    (eventually_all_finset s).2 fun m hm => ((move m).continuousAt
      (hW.subset_source hm hx)).eventually (by rwa [hs m hm])
  rw [← proj_lift (I := I) x, ← map_proj_nhds, eventually_map, proj_lift]
  filter_upwards [h3, h4, hW.isOpen.mem_nhds hx] with u hu hu' huW hψ
  refine hWV u huW fun m hm => hi (hu' m hm).1 hu.1 ?_
  have h5 := proj_move m (hW.subset_source hm huW)
  exact Prod.ext h5 (((hu' m hm).2 ((congrArg ψ h5).trans hψ)).trans (hu.2 hψ).symm)

/-- **Connected parts of a level set** are in a set which is open and closed in each stratum, or
they do not meet it. -/
theorem IsHopfSpace.subset_of_isPreconnected (h : IsHopfSpace I ψ) {V C : Set M}
    (hV : IsClopenOnStrata I V) (hC : IsPreconnected C) {x : M} (hx : x ∈ C) (hxV : x ∈ V)
    (hψ : ∀ y ∈ C, ψ y = ψ x) : C ⊆ V := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC
  intro y hy
  have h1 : IsLocallyConstant fun z : C => z.1 ∈ V := (IsLocallyConstant.iff_eventually_eq _).2
    fun z => (continuous_subtype_val.continuousAt.eventually
      (h.eventually_mem_iff (hV z.1))).mono fun w hw =>
        propext (hw ((hψ w w.2).trans (hψ z z.2).symm))
  exact (h1.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩).mpr hxV

end FurtherProofs.Orbifold
