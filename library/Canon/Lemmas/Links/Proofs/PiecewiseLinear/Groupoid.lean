import Canon.PL.Groupoid
import Canon.Other.Proofs.Manifold.PL.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Two definitions of the piecewise-linear groupoid

`PL.plGroupoid` selects among finitely many affine maps, `Canon.plGroupoid` among finitely many
continuous affine maps. In a normed space of infinite dimension an affine map may be discontinuous,
but a discontinuous one is never needed to describe a continuous map, so the two groupoids are
equal over every model with corners.

## Main results

* `Published.Links.PiecewiseLinear.plGroupoid_eq`: the two groupoids are equal.
* `Published.Links.PiecewiseLinear.isPLManifold_iff`: a manifold in the sense of
  `Canon.IsPLManifold` is one in the sense of `PL.IsPLManifold` that is Hausdorff and second
  countable.
-/

open Set Filter Topology
open scoped Manifold

namespace Published.Links.PiecewiseLinear

section Selection

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A discontinuous linear map takes large values on small vectors. -/
theorem exists_small_of_not_continuous {L : V →ₗ[ℝ] W} (hL : ¬ Continuous L) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ) : ∃ v : V, ‖v‖ < ε ∧ R < ‖L v‖ := by
  by_contra! h
  obtain ⟨C, hC⟩ := LinearMap.bound_of_ball_bound hε R L fun z hz ↦ h z (by simpa using hz)
  exact hL (AddMonoidHomClass.continuous_of_bound L C hC)

/-- Finitely many discontinuous linear maps take large values on one small vector. -/
theorem exists_small_of_forall_not_continuous (D : Finset (V →ₗ[ℝ] W))
    (hD : ∀ L ∈ D, ¬ Continuous L) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ v : V, ‖v‖ < ε ∧ ∀ L ∈ D, R < ‖L v‖ := by
  classical
  induction D using Finset.induction_on generalizing ε R with
  | empty => exact ⟨0, by simpa using hε, by simp⟩
  | insert a D _ ih =>
    obtain ⟨v, hv, hav⟩ := exists_small_of_not_continuous (hD a (Finset.mem_insert_self a D))
      (half_pos hε) (2 * R)
    obtain ⟨w, hw, hDw⟩ := ih (fun L hL ↦ hD L (Finset.mem_insert_of_mem hL)) (half_pos hε)
      (R + ∑ L ∈ D, ‖L v‖)
    have hle : ∀ L ∈ D, ‖L v‖ ≤ ∑ L ∈ D, ‖L v‖ := fun L hL ↦
      Finset.single_le_sum (f := fun L : V →ₗ[ℝ] W ↦ ‖L v‖) (fun _ _ ↦ norm_nonneg _) hL
    by_cases haw : R < ‖a w‖
    · refine ⟨w, by linarith, fun L hL ↦ ?_⟩
      rcases Finset.mem_insert.1 hL with rfl | hL
      · exact haw
      · linarith [hDw L hL, hle L hL, norm_nonneg (L v)]
    · refine ⟨w + v, (norm_add_le w v).trans_lt (by linarith), fun L hL ↦ ?_⟩
      have hadd : ‖L v‖ ≤ ‖L (w + v)‖ + ‖L w‖ := by
        simpa using norm_sub_le (L (w + v)) (L w)
      have hadd' : ‖L w‖ ≤ ‖L (w + v)‖ + ‖L v‖ := by
        simpa using norm_sub_le (L (w + v)) (L v)
      rcases Finset.mem_insert.1 hL with rfl | hL
      · linarith
      · linarith [hDw L hL, hle L hL]

/-- On a ball, finitely many discontinuous affine maps are not bounded by one constant at each
point by at least one of them. -/
theorem exists_mem_ball_forall_lt_norm (D : Finset (V →ᵃ[ℝ] W)) (hD : ∀ a ∈ D, ¬ Continuous a)
    (z : V) {r : ℝ} (hr : 0 < r) (R : ℝ) : ∃ y ∈ Metric.ball z r, ∀ a ∈ D, R < ‖a y‖ := by
  classical
  obtain ⟨v, hv, hDv⟩ := exists_small_of_forall_not_continuous (D.image AffineMap.linear)
    (fun L hL ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hL
      exact fun h ↦ hD a ha (AffineMap.continuous_linear_iff.1 h)) hr (R + ∑ a ∈ D, ‖a z‖)
  refine ⟨v + z, by simpa using hv, fun a ha ↦ ?_⟩
  have hle : ‖a z‖ ≤ ∑ a ∈ D, ‖a z‖ :=
    Finset.single_le_sum (f := fun a : V →ᵃ[ℝ] W ↦ ‖a z‖) (fun _ _ ↦ norm_nonneg _) ha
  have hav : a (v + z) = a.linear v + a z := a.map_vadd z v
  have hsub : ‖a.linear v‖ ≤ ‖a (v + z)‖ + ‖a z‖ := by
    simpa [hav] using norm_sub_le (a (v + z)) (a z)
  linarith [hDv _ (Finset.mem_image_of_mem _ ha)]

/-- Near a point of a set `S` that lies in the closure of its interior, a continuous map that
agrees, point by point, with one of finitely many affine maps agrees, point by point, with a
continuous one among them. -/
theorem exists_continuous_of_selection {S : Set V} (hS : S ⊆ closure (interior S)) {f : V → W}
    {O : Set V} (hO : IsOpen O) (hf : ContinuousOn f (O ∩ S)) (A : Finset (V →ᵃ[ℝ] W))
    (hA : ∀ y ∈ O ∩ S, ∃ a ∈ A, f y = a y) {y : V} (hy : y ∈ O ∩ S) :
    ∃ a ∈ A, Continuous a ∧ f y = a y := by
  classical
  by_contra! h
  -- near `y` the map differs from the continuous affine maps, and it is bounded
  have hne : ∀ᶠ z in 𝓝[O ∩ S] y, (∀ a ∈ A, Continuous a → f z ≠ a z) ∧ ‖f z‖ < ‖f y‖ + 1 := by
    refine Eventually.and ((A.eventually_all).2 fun a ha ↦ ?_)
      ((hf y hy).norm.eventually_lt_const (lt_add_one _))
    by_cases hac : Continuous a
    · filter_upwards [((hf y hy).sub hac.continuousWithinAt).eventually_ne
        (sub_ne_zero.2 (h a ha hac))] with z hz _ using sub_ne_zero.1 hz
    · exact Eventually.of_forall fun z hz ↦ absurd hz hac
  obtain ⟨N, hN, hyN, hNsub⟩ := mem_nhdsWithin.1 hne
  obtain ⟨z, ⟨hzN, hzO⟩, hzS⟩ := mem_closure_iff.1 (hS hy.2) (N ∩ O) (hN.inter hO) ⟨hyN, hy.1⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((hN.inter hO).inter isOpen_interior) z
    ⟨⟨hzN, hzO⟩, hzS⟩
  obtain ⟨w, hw, hwA⟩ := exists_mem_ball_forall_lt_norm (A.filter fun a ↦ ¬ Continuous a)
    (fun a ha ↦ (Finset.mem_filter.1 ha).2) z hr (‖f y‖ + 1)
  have hwN := hball hw
  have hwS : w ∈ O ∩ S := ⟨hwN.1.2, interior_subset hwN.2⟩
  obtain ⟨hwne, hwlt⟩ := hNsub ⟨hwN.1.1, hwS⟩
  obtain ⟨a, ha, hwa⟩ := hA w hwS
  refine lt_asymm hwlt (hwa ▸ hwA a (Finset.mem_filter.2 ⟨ha, fun hac ↦ hwne a ha hac hwa⟩))

end Selection

section Groupoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- A local homeomorphism of a model space is a selection among finitely many affine maps near each
point of its source exactly when it is piecewise linear, in the sense of
`Canon.IsPiecewiseAffineOn`, when read in the vector space of the model. -/
theorem isPiecewiseAffineOn_iff (e : OpenPartialHomeomorph H H) :
    Canon.IsPiecewiseAffineOn (I ∘ e ∘ I.symm) (I.symm ⁻¹' e.source ∩ range I) ↔
      ∀ x ∈ e.source, PL.IsAffineSelectionAt I (I ∘ e) x := by
  classical
  have hcont : ContinuousOn (I ∘ e ∘ I.symm) (I.symm ⁻¹' e.source ∩ range I) :=
    (I.continuous.comp_continuousOn e.continuousOn).comp I.continuous_symm.continuousOn
      fun z hz ↦ hz.1
  have hopen : IsOpen (I.symm ⁻¹' e.source) := e.open_source.preimage I.continuous_symm
  constructor
  · rintro ⟨-, h⟩ x hx
    obtain ⟨U, hU, A, hA, hUA⟩ := h (I x) ⟨by simpa using hx, mem_range_self x⟩
    refine ⟨I ⁻¹' U, ?_, hA.toFinset.image ContinuousAffineMap.toAffineMap, fun y hy ↦ ?_⟩
    · rw [inter_comm, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        (hopen.mem_nhds (by simpa using hx))), ← I.map_nhds_eq] at hU
      exact hU
    · obtain ⟨g, hg, hyg⟩ := hUA (I y) hy
      exact ⟨g.toAffineMap, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 hg), by simpa using hyg⟩
  · refine fun h ↦ ⟨hcont, ?_⟩
    rintro _ ⟨hx, x, rfl⟩
    obtain ⟨u, hu, A, hA⟩ := h x (by simpa using hx)
    obtain ⟨O, hO, hxO, hOu⟩ := mem_nhdsWithin.1 (I.image_mem_nhdsWithin hu)
    refine ⟨O ∩ (I.symm ⁻¹' e.source ∩ range I), ?_, {g | g.toAffineMap ∈ A},
      A.finite_toSet.preimage fun g _ g' _ ↦ ContinuousAffineMap.toAffineMap_injective,
      fun y hy ↦ ?_⟩
    · exact mem_nhdsWithin.2 ⟨O, hO, hxO, Subset.rfl⟩
    · obtain ⟨a, ha, hac, hya⟩ := exists_continuous_of_selection
        (I.range_eq_closure_interior ▸ Subset.rfl) (hO.inter hopen)
        (hcont.mono fun z hz ↦ ⟨hz.1.2, hz.2⟩) A (fun z hz ↦ by
          obtain ⟨w, hw, rfl⟩ := hOu ⟨hz.1.1, hz.2⟩
          simpa using hA w hw) ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
      exact ⟨⟨a, hac⟩, ha, hya⟩

/-- The two piecewise-linear groupoids `Canon.plGroupoid` and `PL.plGroupoid` are equal, over every
model with corners. -/
theorem plGroupoid_eq (I : ModelWithCorners ℝ E H) : Canon.plGroupoid I = PL.plGroupoid I :=
  SetLike.ext fun e ↦ mem_groupoid_of_pregroupoid.trans
    (and_congr (isPiecewiseAffineOn_iff e) (isPiecewiseAffineOn_iff e.symm))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A piecewise-linear manifold in the sense of `Canon.IsPLManifold` is a piecewise-linear manifold
in the sense of `PL.IsPLManifold` whose space is Hausdorff and second countable. -/
theorem isPLManifold_iff : Canon.IsPLManifold I M ↔
    T2Space M ∧ SecondCountableTopology M ∧ PL.IsPLManifold I M := by
  constructor
  · intro h
    have : HasGroupoid M (PL.plGroupoid I) := plGroupoid_eq I ▸ h.toHasGroupoid
    exact ⟨h.toT2Space, h.toSecondCountableTopology, {}⟩
  · rintro ⟨_, _, h⟩
    have : HasGroupoid M (Canon.plGroupoid I) := (plGroupoid_eq I).symm ▸ h.toHasGroupoid
    exact {}

/-- The two notions of a piecewise-linear manifold differ on spaces that are not second countable:
the set of subsets of `ℕ`, with the discrete topology, is a `0`-manifold in the sense of
`PL.IsPLManifold` but not in the sense of `Canon.IsPLManifold`. -/
theorem exists_isPLManifold_not_isPLManifold :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace PUnit M),
      PL.IsPLManifold 𝓘(ℝ, PUnit) M ∧ ¬ Canon.IsPLManifold 𝓘(ℝ, PUnit) M := by
  let _ : TopologicalSpace (Set ℕ) := ⊥
  have _ : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  let _ : ChartedSpace PUnit (Set ℕ) := ChartedSpace.ofDiscreteTopology
  have hall (e : OpenPartialHomeomorph PUnit PUnit) : e ∈ PL.plGroupoid 𝓘(ℝ, PUnit) :=
    ⟨fun _ _ ↦ PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ PUnit)
      (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _),
    fun _ _ ↦ PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ PUnit)
      (Eventually.of_forall fun _ ↦ Subsingleton.elim _ _)⟩
  have _ : HasGroupoid (Set ℕ) (PL.plGroupoid 𝓘(ℝ, PUnit)) := ⟨fun _ _ ↦ hall _⟩
  refine ⟨Set ℕ, inferInstance, inferInstance, {}, fun h ↦ ?_⟩
  have _ := h.toSecondCountableTopology
  have : Countable (Set ℕ) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end Groupoid

end Published.Links.PiecewiseLinear
