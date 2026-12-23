/-
The commutant of a triple in a compact group is finite exactly when the triple is quasiregular.
-/
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Canon.FurtherTheorems.NahmPole.QuasiregularTriple

/-!
# Finite commutants

The commutant of a triple is a compact group whose Lie algebra consists of the elements that commute
with the triple.  A compact group is finite exactly when its Lie algebra is zero.

## Main results

* `FurtherTheorems.NahmPole.finite_iff_lieAlgebra`: finite compact groups.
* `FurtherTheorems.NahmPole.isQuasiregularTriple_iff_finite_commutant`: finite commutants.
-/

open Filter Topology NormedSpace

namespace FurtherTheorems.NahmPole

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}

/-- A compact group in a normed algebra is finite exactly when its Lie algebra is zero. -/
theorem finite_iff_lieAlgebra (hc : IsCompact (G : Set 𝔸)) (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) :
    (G : Set 𝔸).Finite ↔ ∀ X ∈ Gauge.lieAlgebra G, X = 0 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  constructor
  · intro hfin X hX
    have hcont : Continuous fun s : ℝ => exp (s • X) :=
      exp_continuous.comp (continuous_id.smul continuous_const)
    have hcst : ∀ s : ℝ, exp (s • X) = 1 := fun s => by
      simpa using hfin.countable.isTotallyDisconnected _
        (Set.image_subset_iff.2 fun s _ => hX s) (isPreconnected_univ.image _ hcont.continuousOn)
        (Set.mem_image_of_mem _ (Set.mem_univ s)) (Set.mem_image_of_mem _ (Set.mem_univ (0 : ℝ)))
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simp only [hcst, one_mul] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))
  · intro h0
    obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hc.isClosed
    obtain ⟨log, hlog, -, -, hexp, -⟩ := Gauge.exists_log hc.isClosed hinv 𝔤 h𝔤
    have hone : ∀ᶠ g in 𝓝 (1 : 𝔸), g ∈ G → g = 1 := by
      filter_upwards [hexp] with g hg hgG
      rw [← hg hgG, h0 _ ((h𝔤 _).1 (hlog g)), exp_zero]
    refine hc.finite (isDiscrete_iff_nhdsWithin.2 fun x hx =>
      (pure_le_nhdsWithin hx).antisymm' (le_pure_iff.2 ?_))
    obtain ⟨y, hy, hxy⟩ := hinv x hx
    have hyx : y * x = 1 := by
      obtain ⟨z, -, hyz⟩ := hinv y hy
      rwa [left_inv_eq_right_inv hxy hyz]
    have hlim : Tendsto (fun g => y * g) (𝓝 x) (𝓝 1) :=
      (continuous_const.mul continuous_id).tendsto' x 1 hyx
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [hlim.eventually hone] with g hg hgG
    have h := congrArg (x * ·) (hg (mul_mem hy hgG))
    exact (by simpa [← mul_assoc, hxy] using h : g = x)

/-- The elements of a one-parameter group commute with `a` exactly when its generator does. -/
theorem forall_exp_smul_mul_eq_iff {X a : 𝔸} :
    (∀ s : ℝ, a * exp (s • X) = exp (s • X) * a) ↔ a * X = X * a := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine ⟨fun h => ?_, fun h s => (show Commute a (s • X) from ?_).exp_right⟩
  · have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have h2 := (h1.const_mul a).unique ((h1.mul_const a).congr_of_eventuallyEq
      (Eventually.of_forall h))
    simpa using h2
  · exact (show Commute a X from h).smul_right s

end Algebra

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- **A triple is quasiregular exactly when its commutant is finite.** -/
theorem isQuasiregularTriple_iff_finite_commutant (hG : IsCompactUnitaryGroup G)
    (ht : ∀ a, t a ∈ Gauge.lieAlgebra G)
    (hrel : t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧
      t 2 * t 0 - t 0 * t 2 = t 1) :
    IsQuasiregularTriple G t ↔ (commutant G t : Set (Matrix n n ℂ)).Finite := by
  have hcl : IsClosed (commutant G t : Set (Matrix n n ℂ)) :=
    hG.isClosed.inter (Set.isClosed_centralizer _)
  have hu : ∀ g ∈ commutant G t, g ∈ Matrix.unitaryGroup n ℂ := fun g hg =>
    hG.mem_unitaryGroup g hg.1
  have hc : IsCompact (commutant G t : Set (Matrix n n ℂ)) :=
    Gauge.isCompact_unitaryGroup.of_isClosed_subset hcl hu
  rw [finite_iff_lieAlgebra hc fun g hg => (Gauge.exists_inv_mem_of_isCompact (fun g hg =>
    IsUnit.of_mul_eq_one _ (Matrix.mem_unitaryGroup_iff.1 (hu g hg))) hc hg).imp
      fun _ h => ⟨h.1, h.2.2⟩]
  refine ⟨fun h X hX => h.2.2 X (fun s => (hX s).1) fun a => ?_, fun h => ⟨ht, hrel, fun X hX hc =>
    h X fun s => ⟨hX s, ?_⟩⟩⟩
  · exact forall_exp_smul_mul_eq_iff.1 fun s => (hX s).2 _ ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact forall_exp_smul_mul_eq_iff.2 (hc a) s

end FurtherTheorems.NahmPole
