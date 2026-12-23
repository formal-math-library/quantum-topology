/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole
import Canon.Lemmas.BareCurves.ParametricTransversality
import Canon.Lemmas.StableMappingClass.Recon.Structures.CompactRetraction
import Canon.Lemmas.Walker.Perturbation.Motion
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Basic

/-!
# Closed surfaces in general position to closed curves

A map of a closed surface to a 3-manifold `N` is homotopic to a smooth one that is transverse to
given curves.  The curves may lie in two other 3-manifolds, to which `N` is mapped with surjective
differentials.  For a constant map no closed surface is transverse to a curve through its value.

## Main results

* `InstantonFloer.Admissible.exists_contMDiff_homotopic`: maps of compact manifolds are homotopic to
  smooth ones.
* `InstantonFloer.Admissible.exists_homotopic_transverse`: maps of closed surfaces are homotopic to
  smooth ones which are transverse to curves.
* `InstantonFloer.Admissible.meetSurfacesWithSameParity_const`: a constant map.
-/

open ComparisonTheorems.Walker Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace InstantonFloer.Admissible

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [CompactSpace F]
  [T2Space F] {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N]

/-- **Smooth approximation.**  A map of a compact manifold to a manifold without boundary, compact
or not, is homotopic to a smooth map. -/
theorem exists_contMDiff_homotopic (g : C(F, N)) :
    ∃ f : C(F, N), ContMDiff I (𝓡 n) ∞ f ∧ g.Homotopic f := by
  rcases isEmpty_or_nonempty F with hF | hF
  · exact ⟨g, fun x => (hF.elim x), .refl g⟩
  obtain ⟨M', hKM, m, ι, U, r', hι, hU, hr', hmem, hinv⟩ :=
    StableMappingClass.Recon.exists_smooth_retraction_near_compact (n := n)
      (isCompact_range g.continuous) (range_nonempty _)
  let g' : F → M' := fun x => ⟨g x, hKM (mem_range_self x)⟩
  have hg' : Continuous g' := g.continuous.subtype_mk _
  have hr : ContMDiffOn (𝓡 m) (𝓡 n) ∞ (fun x => (r' x : N)) U :=
    contMDiff_subtype_val.comp_contMDiffOn hr'
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range (hι.continuous.comp hg')).exists_thickening_subset_open
    hU (range_subset_iff.2 fun x => hmem _)
  obtain ⟨h, hh, -⟩ := (hι.continuous.comp hg').exists_contMDiff_approx I (⊤ : ℕ∞)
    continuous_const (fun _ => hε)
  have hseg : ∀ (s : unitInterval) (x : F),
      (1 - (s : ℝ)) • ι (g' x) + (s : ℝ) • h x ∈ U := fun s x =>
    hεU (Metric.mem_thickening_iff.2 ⟨ι (g' x), mem_range_self x, by
      rw [dist_eq_norm, show (1 - (s : ℝ)) • ι (g' x) + (s : ℝ) • h x - ι (g' x) =
        (s : ℝ) • (h x - ι (g' x)) by module, norm_smul, Real.norm_of_nonneg s.2.1, ← dist_eq_norm]
      exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg s.2.2) (hh x)⟩)
  have hδ : ContMDiff I (𝓡 n) ∞ fun x => (r' (h x) : N) :=
    hr.comp_contMDiff h.contMDiff fun x => by simpa using hseg 1 x
  refine ⟨⟨_, hδ.continuous⟩, hδ, ⟨{
    toFun := fun x => (r' ((1 - (x.1 : ℝ)) • ι (g' x.2) + (x.1 : ℝ) • h x.2) : N)
    continuous_toFun := hr.continuousOn.comp_continuous
      (by have := hι.continuous; have := h.contMDiff.continuous; fun_prop) fun x => hseg x.1 x.2
    map_zero_left := fun x => by simp [hinv, g']
    map_one_left := fun x => by simp }⟩⟩

end Smooth

section Surface

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y']

/-- A family of diffeomorphisms that moves the points of a closed surface in every direction makes
it transverse to a curve, for almost all parameters. -/
theorem ae_transverse_of_isMotion [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {Θ : P → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hΘ : IsMotion Θ) {f : F → N}
    (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {U : Set P} (hU : IsOpen U)
    (hm : ∀ z ∈ U, ∀ a, Surjective (mfderiv 𝓘(ℝ, P) (𝓡 3) (fun z => Θ z (f a)) z)) {j : N → Y}
    (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hjs : ∀ x, Surjective (mfderiv (𝓡 3) (𝓡 3) j x)) {c : ℝ → Y}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
    ∀ᵐ z ∂μ, z ∈ U → Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (fun a => j (Θ z (f a))) c := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  have hw : ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 3) ∞ fun p : P × F => j (Θ p.1 (f p.2)) :=
    hj.comp (hΘ.contMDiff.comp (contMDiff_fst.prodMk (hf.comp contMDiff_snd)))
  have h0 := BareCurves.ae_surjective_sumDeriv μ (y := id) hU contDiffOn_id le_rfl hw.contMDiffOn hc
    fun z hz a _ b _ _ v => ?_
  · filter_upwards [h0] with z h hz a b hab
    refine h z hz rfl a ?_ b ?_ hab <;> simp [ModelWithCorners.interior_eq_univ]
  · obtain ⟨u, rfl⟩ := hjs (Θ z (f a)) v
    obtain ⟨ζ, rfl⟩ := hm z hz a u
    have h1 := (hj.mdifferentiableAt (x := Θ z (f a)) (by simp)).hasMFDerivAt.comp z
      ((hΘ.contMDiff_orbit (f a)).mdifferentiableAt (x := z) (by simp)).hasMFDerivAt
    have h2 := (hw.mdifferentiableAt (x := (z, a)) (by simp)).hasMFDerivAt.comp z
      ((hasMFDerivAt_id z).prodMk (hasMFDerivAt_const a z))
    exact ⟨((ζ, 0), 0), (add_eq_left.2 (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c b))).trans
      (DFunLike.congr_fun (h2.mfderiv.symm.trans h1.mfderiv) ζ)⟩

/-- **Closed surfaces in general position to curves.**  Let the 3-manifold `N` be mapped to `Y` and
to `Y'` with surjective differentials.  Every map of a closed surface to `N` is homotopic to a
smooth map that is transverse to given curves in `Y` and in `Y'`. -/
theorem exists_homotopic_transverse [T2Space F] [IsManifold (𝓡 3) ∞ N] [T2Space N] (g : C(F, N))
    {j : N → Y} (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j)
    (hjs : ∀ x, Surjective (mfderiv (𝓡 3) (𝓡 3) j x)) {j' : N → Y'}
    (hj' : ContMDiff (𝓡 3) (𝓡 3) ∞ j') (hjs' : ∀ x, Surjective (mfderiv (𝓡 3) (𝓡 3) j' x))
    {κ κ' : Type*} [Countable κ] [Countable κ'] {c : κ → ℝ → Y} {c' : κ' → ℝ → Y'}
    (hc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c k)) (hc' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c' k)) :
    ∃ f : C^∞⟮𝓡 2, F; 𝓡 3, N⟯, g.Homotopic ⟨f, f.contMDiff.continuous⟩ ∧
      (∀ k, Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ f) (c k)) ∧
        ∀ k, Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (j' ∘ f) (c' k) := by
  obtain ⟨f, hf, hg⟩ := exists_contMDiff_homotopic (I := 𝓡 2) (n := 3) g
  obtain ⟨P, _, _, _, Θ, hΘ, hm⟩ := exists_isMotion (I := 𝓡 3) (isCompact_range f.continuous)
    (by simp [ModelWithCorners.interior_eq_univ])
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  -- small parameters move the whole surface in every direction
  have h0 : ∀ᶠ z in 𝓝 (0 : P), ∀ a, Surjective (mfderiv 𝓘(ℝ, P) (𝓡 3) (fun z => Θ z (f a)) z) := by
    have h1 : Continuous fun p : P × F => (p.1, f p.2) := by fun_prop
    simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : P))
      (P := fun z a => Surjective (mfderiv 𝓘(ℝ, P) (𝓡 3) (fun z => Θ z (f a)) z)) fun a _ =>
        (h1.tendsto (0, a)).eventually (hm _ (mem_range_self a))
  obtain ⟨U, hUm, hU, hU0⟩ := eventually_nhds_iff.1 h0
  obtain ⟨z, hz, hzc, hzc'⟩ : ∃ z ∈ U, (∀ k, Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3)
      (fun a => j (Θ z (f a))) (c k)) ∧ ∀ k, Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3)
        (fun a => j' (Θ z (f a))) (c' k) := by
    have h1 := (ae_all_iff.2 fun k => ae_transverse_of_isMotion (Measure.addHaar (G := P)) hΘ hf hU
      hUm hj hjs (hc k)).and (ae_all_iff.2 fun k => ae_transverse_of_isMotion
        (Measure.addHaar (G := P)) hΘ hf hU hUm hj' hjs' (hc' k))
    by_contra! h2
    refine (hU.measure_pos Measure.addHaar ⟨0, hU0⟩).ne' (measure_mono_null (fun z hz => ?_) h1)
    exact fun h3 => h2 z hz (fun k => h3.1 k hz) |>.elim fun k hk => hk (h3.2 k hz)
  have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ fun a => Θ z (f a) := (Θ z).contMDiff.comp hf
  exact ⟨⟨_, hs⟩, hg.trans ⟨{
    toFun := fun x => Θ ((x.1 : ℝ) • z) (f x.2)
    continuous_toFun := hΘ.contMDiff.continuous.comp (by fun_prop :
      Continuous fun x : unitInterval × F => ((x.1 : ℝ) • z, f x.2))
    map_zero_left := fun x => by simp [hΘ.zero]
    map_one_left := fun x => by simp }⟩, hzc, hzc'⟩

end Surface

section Constant

variable {HM : Type*} [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [TopologicalSpace H] {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {H' : Type*} [TopologicalSpace H'] {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM}
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  [IsManifold J ∞ M] [IsManifold I ∞ Y] [IsManifold I' ∞ Y'] {j' : M → Y'} {n n' : ℕ}

/-- **A constant map.**  No closed surface is transverse to a closed curve through the value of a
constant map.  So such a curve meets the surfaces of `M` with the parity of any other one. -/
theorem meetSurfacesWithSameParity_const (L : Knot.Link I Y n) {y : Y} (hy : y ∈ L.carrier)
    (hj' : ContMDiffOn J I' ∞ j' (J.interior M)) (L' : Knot.Link I' Y' n') :
    MeetSurfacesWithSameParity J I I' (fun _ => y) L.carrier j' L'.carrier := by
  refine ⟨contMDiffOn_const, hj', n, n', L, L', rfl, rfl, fun F _ _ _ _ _ f _ h _ => ?_⟩
  obtain ⟨k, t, ht⟩ := mem_iUnion.1 hy
  have : IsEmpty F := ⟨fun x => by
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) I (L k) t
    have h1 : (mfderiv (𝓡 2) I ((fun _ : M => y) ∘ f) x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 := mfderiv_const
    have h2 : Surjective D := fun v => by
      obtain ⟨u, hu⟩ := h k x t ht.symm v
      refine ⟨u.2, (zero_add (D u.2)).symm.trans (Eq.trans ?_ hu)⟩
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
        A u.1 + D u.2) h1.symm
    have h3 := LinearMap.finrank_le_finrank_of_surjective (f := D.toLinearMap) h2
    simp at h3⟩
  simp [Set.eq_empty_of_isEmpty]

end Constant

end InstantonFloer.Admissible
