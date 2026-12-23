/-
Smooth sections with compact support over a cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.AdmissiblePerturbedLinear
import Canon.Lemmas.GaugeAnalysis.CritFinite.GradientCovariance
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Forms

/-!
# Smooth sections with compact support

The smooth sections with compact support over the cylinder on a closed 3-manifold are sections of
the orientation operators.  They stay smooth with compact support if they are moved in time, carried
by an isomorphism of bundles or multiplied by a unit vector field.

## Main results

* `FurtherProofs.InstantonKnot.Official.testSections_subset_cylinderSections`: decaying sections.
* `FurtherProofs.InstantonKnot.Official.testSections_subset`: sections of the orientation
  operators.
* `FurtherProofs.InstantonKnot.Official.shift_mem_testSections`,
  `FurtherProofs.InstantonKnot.Official.conjugate_mem_testSections`,
  `FurtherProofs.InstantonKnot.Official.pairI_mem_testSections`: maps of sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A smooth function of the time and a point that vanishes for large times has derivatives which
are bounded by any positive function of the time. -/
private theorem exists_norm_iteratedFDeriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U C : Set (Coord 3)} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) {f : ℝ × Coord 3 → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {R : ℝ} (hR : ∀ p, R < |p.1| → f p = 0) (k : ℕ)
    {e : ℝ → ℝ} (he : Continuous e) (h0 : ∀ t, 0 < e t) :
    ∃ c ≥ 0, ∀ t, ∀ x ∈ C, ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * e t := by
  have h1 : ContinuousOn (fun p : ℝ × Coord 3 => ‖iteratedFDeriv ℝ k f p‖ / e p.1)
      (Icc (-R) R ×ˢ C) := fun p hp => by
    have h := hf.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hCU hp.2⟩)
    have h' := (h.iteratedFDeriv_right (m := 0) (i := k) (by
      rw [zero_add]
      exact_mod_cast le_top)).continuousAt
    exact (h'.norm.div (by fun_prop) (h0 p.1).ne').continuousWithinAt
  obtain ⟨c, hc⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn h1
  refine ⟨|c|, abs_nonneg c, fun t x hx => ?_⟩
  rcases le_or_gt |t| R with ht | ht
  · rw [← div_le_iff₀ (h0 t)]
    exact (le_abs_self _).trans ((hc (t, x) ⟨abs_le.1 ht, hx⟩).trans (le_abs_self c))
  · have h : f =ᶠ[𝓝 (t, x)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
        (show (t, x) ∈ {p : ℝ × Coord 3 | R < |p.1|} from ht)] with p hp using hR p hp
    rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    simpa using mul_nonneg (abs_nonneg c) (h0 t).le

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P Q : BifoldBundle A}

section Bounds

variable {u : ℝ → FramePair A}

private theorem contDiffOn_components (hu : u ∈ testSections P) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i) :=
  ⟨contDiff_fst.comp_contDiffOn (hu.2.1 i),
    contDiffOn_pi.1 (contDiff_snd.comp_contDiffOn (hu.2.1 i))⟩

/-- The derivatives of a smooth section with compact support are bounded by each positive function
of the time. -/
private theorem exists_derivs_le (hu : u ∈ testSections P) {e : ℝ → ℝ} (he : Continuous e)
    (h0 : ∀ t, 0 < e t) (i : A.Index) {C : Set (Coord 3)} (hC : IsCompact C)
    (hCU : C ⊆ A.domain i) (k : ℕ) : ∃ c, ∀ t, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * e t ∧
        ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
          c * e t := by
  obtain ⟨R, hR⟩ := hu.2.2
  obtain ⟨c, hc0, hc⟩ := exists_norm_iteratedFDeriv_le (A.isOpen_domain i) hC hCU
    (contDiffOn_components hu i).1 (R := R) (fun p hp => by simp [hR p.1 hp]) k he h0
  choose d hd0 hd using fun μ => exists_norm_iteratedFDeriv_le (A.isOpen_domain i) hC hCU
    ((contDiffOn_components hu i).2 μ) (R := R) (fun p hp => by simp [hR p.1 hp]) k he h0
  refine ⟨c + ∑ μ, d μ, fun t x hx => ⟨(hc t x hx).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ => hd0 μ)) (h0 t).le), fun μ =>
      (hd μ t x hx).trans (mul_le_mul_of_nonneg_right ?_ (h0 t).le)⟩⟩
  exact (Finset.single_le_sum (fun μ _ => hd0 μ) (Finset.mem_univ μ)).trans
    (le_add_of_nonneg_left hc0)

/-- Smooth sections with compact support decay at both ends. -/
theorem testSections_subset_cylinderSections : testSections P ⊆ cylinderSections P :=
  fun _ hu => ⟨hu.1, contDiffOn_components hu, 1, one_pos, fun i C hC hCU k =>
    (exists_derivs_le hu (e := fun t => Real.exp (-1 * |t|)) (by fun_prop)
      (fun t => Real.exp_pos _) i hC hCU k).imp fun _ hc t _ => hc t⟩

end Bounds

variable {g : BifoldMetric A} {u : FramePairPath A} {τ : FrameZeroForm A}

/-- Smooth sections with compact support are sections of the orientation operators. -/
theorem testSections_subset : (testSections P : Set (FramePairPath A)) ⊆ weightedSections P :=
  fun _ hu => ⟨hu.1, contDiffOn_components hu, ⟨1, one_pos, fun i C hC hCU k =>
    (exists_derivs_le hu (e := fun t => Real.exp (-1 * |t|)) (by fun_prop)
      (fun t => Real.exp_pos _) i hC hCU k).imp fun _ hc t _ => hc t⟩, fun η _ i C hC hCU k =>
    (exists_derivs_le hu (e := fun t => Real.exp (η * |t|)) (by fun_prop)
      (fun t => Real.exp_pos _) i hC hCU k).imp fun _ hc t _ => hc t⟩

theorem shift_mem_testSections (hu : u ∈ testSections P) (r : ℝ) : shift r u ∈ testSections P := by
  obtain ⟨h1, h2, R, hR⟩ := hu
  refine ⟨fun t => h1 (t - r), fun i => ?_, R + |r|, fun t ht => hR _ ?_⟩
  · exact (h2 i).comp (f := fun p : ℝ × Coord 3 => (p.1 - r, p.2)) (by fun_prop) fun p hp =>
      ⟨mem_univ _, hp.2⟩
  · linarith [abs_sub_abs_le_abs_sub t r]

theorem conjugate_mem_testSections (hτ : P.IsBundleIso Q τ) (hu : u ∈ testSections P) :
    InstantonFloer.Admissible.conjugate τ u ∈ testSections Q := by
  obtain ⟨h1, h2, R, hR⟩ := hu
  have h := actsOnValues_conjugate hτ.1
  exact ⟨fun t => ⟨isZeroForm_conjSection hτ (h1 t).1, isOneForm_conjForm hτ (h1 t).2⟩,
    fun i => h.contDiffOn (h2 i), R, fun t ht => h.apply_eq_zero (hR t ht)⟩

theorem pairI_mem_testSections (ho : A.IsOriented) (ξ : UnitField g) (hu : u ∈ testSections P) :
    (fun t => ξ.pairI (u t)) ∈ testSections P := by
  obtain ⟨h1, h2, R, hR⟩ := hu
  have h := actsOnValues_pairI (g := g) ξ
  exact ⟨fun t => pairI_mem_pairForms ho ξ (h1 t), fun i => h.contDiffOn (h2 i), R, fun t ht =>
    h.apply_eq_zero (hR t ht)⟩

end FurtherProofs.InstantonKnot.Official
