/-
Bounds of the curvature of metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock

/-!
# Bounds of the curvature

The curvature of a metric bundle is bounded on compact sets, so it is bounded on closed manifolds
and on manifolds with cylindrical ends on which the bundle comes from the slices.  The bound is the
only thing that the elliptic estimate needs from the geometry.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_curvatureMap_le`: compact sets.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isCurvatureBound`: manifolds with ends.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

namespace MetricBundle

variable {T : MetricFrame I M n} {F : MetricBundle T V} {N : ℝ}

/-- **The curvature is bounded on compact sets.** -/
theorem exists_norm_curvatureMap_le (F : MetricBundle T V) {K : Set M} (hK : IsCompact K) :
    ∃ R, ∀ x ∈ K, ∀ i j, ‖F.curvatureMap i j x‖ ≤ R := by
  refine hK.induction_on (p := fun s => ∃ R, ∀ x ∈ s, ∀ i j, ‖F.curvatureMap i j x‖ ≤ R)
    ⟨0, by simp⟩ (fun s s' hs ⟨R, hR⟩ => ⟨R, fun x hx => hR x (hs hx)⟩)
    (fun s s' ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', fun x hx i j => hx.elim
      (fun hx => (hR x hx i j).trans (le_max_left _ _))
      fun hx => (hR' x hx i j).trans (le_max_right _ _)⟩) fun x₀ _ => ?_
  set k := T.index x₀
  have hk := T.mem_source_index x₀
  set b := stdOrthonormalBasis ℝ V
  set u := fun (l : Fin (Module.finrank ℝ V)) (y : M) => (F.turn k y).symm (b l)
  have hu (l : Fin (Module.finrank ℝ V)) {x : M} (hx : x ∈ T.source k) : F.IsSmoothAt (u l) x :=
    (isSmoothAt_iff hx).2 ((contMDiffAt_const (c := b l)).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn k y).apply_symm_apply _))
  set a := fun l => F.forms.gradient (F.gradient (u l))
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ l, ‖a l x‖ < ‖a l x₀‖ + 1 := Filter.eventually_all.2 fun l =>
    (hu l hk).gradient.gradient.continuousAt_norm.eventually_lt continuousAt_const
      (lt_add_one _)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.and ((T.isOpen_source k).mem_nhds hk)),
    ∑ l, 2 * (‖a l x₀‖ + 1), fun x ⟨hx, hxk⟩ i j => ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun l _ => by positivity) fun p => ?_⟩
  have h2 (l : Fin (Module.finrank ℝ V)) : ‖F.curvatureMap i j x (u l x)‖ ≤
      2 * (‖a l x₀‖ + 1) := by
    rw [← extDeriv_gradient (hu l hxk)]
    have h3 (i j : Fin n) : ‖F.forms.deriv i (F.gradient (u l)) x j‖ ≤ ‖a l x₀‖ + 1 :=
      ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le (a l x) i)).trans (hx l).le
    exact (norm_sub_le _ _).trans ((add_le_add (h3 i j) (h3 j i)).trans_eq (two_mul _).symm)
  have h3 : p = ∑ l, ⟪b l, F.turn k x p⟫ • u l x := by
    apply (F.turn k x).injective
    simp only [map_sum, map_smul, u, LinearIsometryEquiv.apply_symm_apply]
    simpa only [b.repr_apply_apply] using (b.sum_repr (F.turn k x p)).symm
  conv_lhs => rw [h3]
  simp only [map_sum, map_smul]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul (h2 l) ((norm_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _) (by positivity)
  rw [b.norm_eq_one, one_mul, LinearIsometryEquiv.norm_map]

/-- A bound of the curvature as a field of endomorphisms. -/
theorem isCurvatureBound_of_curvatureMap (h0 : 0 ≤ N) (h : ∀ x i j, ‖F.curvatureMap i j x‖ ≤ N) :
    F.IsCurvatureBound N where
  nonneg := h0
  norm_extDeriv_le u hu i j x := by
    rw [F.extDeriv_gradient (hu.isSmoothAt x)]
    exact (F.curvatureMap i j x).le_of_opNorm_le (h x i j) _

/-- **The curvature is bounded on closed manifolds.** -/
theorem exists_isCurvatureBound [CompactSpace M] (F : MetricBundle T V) :
    ∃ N, F.IsCurvatureBound N := by
  obtain ⟨N, hN⟩ := F.exists_norm_curvatureMap_le isCompact_univ
  exact ⟨|N|, isCurvatureBound_of_curvatureMap (abs_nonneg N) fun x i j =>
    (hN x (mem_univ x) i j).trans (le_abs_self N)⟩

end MetricBundle

/-- **The curvature is bounded on manifolds with cylindrical ends** if the bundle is that of the
slices on the ends. -/
theorem IsEndSystem.exists_isCurvatureBound {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [J.Boundaryless] {T : MetricFrame I M (n + 1)} {F : MetricBundle T V} {κ : Type*} [Finite κ]
    {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] {F₁ : ∀ k, MetricBundle (Φ k).frame S}
    {ρ : V ≃ₗᵢ[ℝ] S} (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) : ∃ N, F.IsCurvatureBound N := by
  obtain ⟨N, hN⟩ := F.exists_norm_curvatureMap_le (h.isCompact_le 0)
  choose G hG hρ using hF
  choose C hC using fun k => (F₁ k).cylinder.exists_norm_curvatureMap_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ univ))
  have := Fintype.ofFinite κ
  have hs : 0 ≤ ∑ k, |C k| := Finset.sum_nonneg fun k _ => abs_nonneg (C k)
  refine ⟨|N| + ∑ k, |C k|, MetricBundle.isCurvatureBound_of_curvatureMap
    (add_nonneg (abs_nonneg N) hs) fun x i j => ?_⟩
  obtain hx | hx := le_or_gt (τ x) 0
  · exact (hN x hx i j).trans ((le_abs_self N).trans (le_add_of_nonneg_right hs))
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
    have h1 : translate (Φ k).Slice (-p.1) p ∈ ({0} : Set ℝ) ×ˢ univ :=
      ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩
    have h2 := hC k _ h1 i j
    rw [← ((F₁ k).isIdentification_translate (-p.1)).curvatureMap_eq (mem_univ p)] at h2
    rw [← (hG k).curvatureMap_eq hp]
    refine (ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h2) fun v => ?_).trans
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |C l|)
        (fun l _ => abs_nonneg (C l)) (Finset.mem_univ k)).trans
          (le_add_of_nonneg_left (abs_nonneg N))))
    have h3 := (hρ k).curvatureMap i j p v
    exact (ρ.norm_map _).symm.trans_le ((congrArg norm h3).symm.trans_le
      ((((F₁ k).cylinder.curvatureMap i j p).le_of_opNorm_le h2 _).trans_eq
        (congrArg _ (ρ.norm_map v))))

end FurtherProofs.InstantonKnot
