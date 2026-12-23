/-
The exponential chart of a closed group in a finite-dimensional normed algebra.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.JonesRep.LieClosure
import Canon.Lemmas.Lie.MatrixGroup.ExpDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The closed subgroup theorem

A closed group `G` in a finite-dimensional real normed algebra is, near `1`, the image of its Lie
algebra under the exponential: there is a logarithm, differentiable near `1`, with values in the
Lie algebra.

## Main results

* `Gauge.exists_submodule_lieAlgebra`: the Lie algebra of a closed monoid is a real subspace.
* `Gauge.exists_log`: the chart.
* `Gauge.image_mul_exp_mem_nhds`: the translates of the chart are neighbourhoods.
-/

open Filter Topology NormedSpace
open scoped ContDiff

namespace Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}

/-- The Lie algebra of a closed monoid is a real subspace. -/
theorem exists_submodule_lieAlgebra (hcl : IsClosed (G : Set 𝔸)) :
    ∃ 𝔤 : Submodule ℝ 𝔸, ∀ X, X ∈ 𝔤 ↔ X ∈ lieAlgebra G := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  exact ⟨{ carrier := lieAlgebra G
           add_mem' := fun hX hY => JonesRep.lieSet_add_mem hcl (fun _ ha _ hb => mul_mem ha hb)
             hX hY
           zero_mem' := fun t => by simp
           smul_mem' := fun c _ hX => JonesRep.lieSet_smul_mem c hX }, fun _ => Iff.rfl⟩

/-- In a closed group every element near `0` of a complement of the Lie algebra whose exponential
lies in the group is `0`. -/
theorem eventually_eq_zero_of_exp_mem (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) (W : Submodule ℝ 𝔸)
    (hW : ∀ X ∈ W, X ∈ lieAlgebra G → X = 0) :
    ∀ᶠ u in 𝓝 (0 : 𝔸), u ∈ W → exp u ∈ G → u = 0 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  by_contra hne
  obtain ⟨u, hu, hup⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
  simp only [Classical.not_imp] at hup
  have hpos : ∀ k, 0 < ‖u k‖ := fun k => norm_pos_iff.2 (hup k).2.2
  have hprop : ProperSpace 𝔸 := FiniteDimensional.proper ℝ 𝔸
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : 𝔸) 1).tendsto_subseq
    (x := fun k => ‖u k‖⁻¹ • u k) fun k => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
  have hvW : v ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun k => W.smul_mem _ (hup (φ k)).1)
  have hzpow : ∀ k (z : ℤ), exp ((z : ℝ) • u k) ∈ G := fun k z => by
    have hnat : ∀ j : ℕ, exp ((j : ℝ) • u k) ∈ G := fun j => by
      rw [Nat.cast_smul_eq_nsmul, exp_nsmul]
      exact pow_mem (hup k).2.1 j
    obtain ⟨j, rfl | rfl⟩ := z.eq_nat_or_neg
    · simpa using hnat j
    · obtain ⟨h, hh, h1⟩ := hinv _ (hnat j)
      push_cast
      rw [neg_smul]
      rwa [← left_inv_eq_right_inv (exp_neg_mul_exp ((j : ℝ) • u k)) h1] at hh
  have hvG : v ∈ lieAlgebra G := fun t => by
    have hr : Tendsto (fun k => (⌊t / ‖u (φ k)‖⌋ : ℝ) * ‖u (φ k)‖) atTop (𝓝 t) := by
      have h0 : Tendsto (fun k => ‖u (φ k)‖) atTop (𝓝 0) := by
        simpa using (hu.comp hφ.tendsto_atTop).norm
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) (fun k => ?_) h0)
      rw [Real.dist_eq, abs_sub_comm]
      have hp := hpos (φ k)
      have h2 := mul_div_cancel₀ t hp.ne'
      have h3 := mul_le_mul_of_nonneg_left (Int.floor_le (t / ‖u (φ k)‖)) hp.le
      have h4 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / ‖u (φ k)‖)) hp
      rw [abs_le]
      constructor <;> nlinarith
    have h := (exp_continuous.tendsto _).comp (hr.smul hlim)
    refine hcl.mem_of_tendsto h (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos (φ k)).ne', mul_one]
    exact hzpow _ _
  simp [hW v hvW hvG] at hv

/-- **The exponential chart of a closed group.** -/
theorem exists_log (hcl : IsClosed (G : Set 𝔸)) (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1)
    (𝔤 : Submodule ℝ 𝔸) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ lieAlgebra G) :
    ∃ log : 𝔸 → 𝔸, (∀ a, log a ∈ 𝔤) ∧ log 1 = 0 ∧
      (∀ᶠ X in 𝓝 (0 : 𝔸), X ∈ 𝔤 → log (exp X) = X) ∧
      (∀ᶠ g in 𝓝 (1 : 𝔸), g ∈ G → exp (log g) = g) ∧
      ∀ᶠ a in 𝓝 (1 : 𝔸), DifferentiableAt ℝ log a := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨W, hWc⟩ := 𝔤.exists_isCompl
  set P : 𝔸 →L[ℝ] 𝔸 :=
    LinearMap.toContinuousLinearMap (𝔤.subtype ∘ₗ 𝔤.projectionOnto W hWc) with hP
  have hPmem : ∀ a, P a ∈ 𝔤 := fun a => (𝔤.projectionOnto W hWc a).2
  have hPid : ∀ a ∈ 𝔤, P a = a := fun a ha => by
    simp [hP, Submodule.projectionOnto_apply_left hWc ⟨a, ha⟩]
  set Φ : 𝔸 → 𝔸 := fun a => exp (P a) * exp (a - P a) with hΦ
  have hexp : ∀ x : 𝔸, ContDiffAt ℝ 1 (exp : 𝔸 → 𝔸) x := fun x =>
    (exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hΦc : ContDiffAt ℝ 1 Φ 0 :=
    ((hexp _).comp (0 : 𝔸) P.contDiff.contDiffAt).mul
      ((hexp _).comp (0 : 𝔸) (contDiffAt_id.sub P.contDiff.contDiffAt))
  have hΦd : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
    have he : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (0 : 𝔸) :=
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
    have h1 : HasFDerivAt (fun a => exp (P a)) P 0 := by
      have h := (show HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (P 0) by
        rwa [map_zero]).comp (0 : 𝔸) P.hasFDerivAt
      exact h.congr_fderiv (one_mul P)
    have h2 : HasFDerivAt (fun a => exp (a - P a)) (1 - P) 0 := by
      have h := (show HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) ((0 : 𝔸) - P 0) by
        rwa [map_zero, sub_zero]).comp (0 : 𝔸) ((hasFDerivAt_id (0 : 𝔸)).sub P.hasFDerivAt)
      exact h.congr_fderiv (one_mul _)
    refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [map_zero]
  set e := hΦc.toOpenPartialHomeomorph Φ hΦd one_ne_zero with he
  have h1 : Φ 0 = 1 := by simp [hΦ]
  have hsrc : (0 : 𝔸) ∈ e.source := hΦc.mem_toOpenPartialHomeomorph_source hΦd one_ne_zero
  have htgt : (1 : 𝔸) ∈ e.target :=
    h1 ▸ hΦc.image_mem_toOpenPartialHomeomorph_target hΦd one_ne_zero
  have hsymm1 : e.symm 1 = 0 := by
    have h := e.left_inv hsrc
    rwa [show e 0 = Φ 0 from rfl, h1] at h
  have hsymmc : Tendsto e.symm (𝓝 1) (𝓝 0) := by
    have h := e.continuousAt_symm htgt
    rwa [ContinuousAt, hsymm1] at h
  refine ⟨fun a => P (e.symm a), fun a => hPmem _, by simp [hsymm1], ?_, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hsrc] with X hX hXg
    have h := e.left_inv hX
    have h' : e X = exp X := by
      show Φ X = exp X
      simp [hΦ, hPid X hXg]
    rw [h'] at h
    rw [h, hPid X hXg]
  · have hW : ∀ X ∈ W, X ∈ lieAlgebra G → X = 0 := fun X hX hXg =>
      (Submodule.disjoint_def.1 hWc.disjoint) X ((h𝔤 X).2 hXg) hX
    have hu : Tendsto (fun a => e.symm a - P (e.symm a)) (𝓝 1) (𝓝 0) := by
      simpa using hsymmc.sub ((P.continuous.tendsto 0).comp hsymmc)
    filter_upwards [e.open_target.mem_nhds htgt,
      hu.eventually (eventually_eq_zero_of_exp_mem hcl hinv W hW)] with g hg h0 hgG
    set a := e.symm g with ha
    have hga : exp (P a) * exp (a - P a) = g := e.right_inv hg
    have hmem : a - P a ∈ W := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hWc]
      refine Subtype.ext ?_
      show ((𝔤.projectionOnto W hWc (a - P a) : 𝔤) : 𝔸) = 0
      exact (map_sub P a (P a)).trans (sub_eq_zero.2 (hPid _ (hPmem a)).symm)
    have hexpG : exp (a - P a) ∈ G := by
      have hh := mul_mem (JonesRep.exp_mem_of_mem_lieSet
        (JonesRep.lieSet_neg_mem ((h𝔤 _).1 (hPmem a)) (H := (G : Set 𝔸)))) hgG
      rwa [← hga, ← mul_assoc, exp_neg_mul_exp, one_mul] at hh
    simpa [h0 hmem hexpG] using hga
  · have hl := (hΦc.to_localInverse hΦd one_ne_zero).eventually (by simp)
    rw [h1] at hl
    filter_upwards [hl] with a ha
    exact P.differentiableAt.comp a (ha.differentiableAt one_ne_zero)

/-- A translate of the image of a neighbourhood of `0` in the Lie algebra under the exponential
is a neighbourhood of its centre in the group. -/
theorem image_mul_exp_mem_nhds (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) {𝔤 : Submodule ℝ 𝔸}
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ lieAlgebra G) (y : G) {U : Set 𝔤} (hU : U ∈ 𝓝 (0 : 𝔤)) :
    (fun X : 𝔤 => y * ⟨exp (X : 𝔸),
      JonesRep.exp_mem_of_mem_lieSet ((h𝔤 _).1 X.2) (H := (G : Set 𝔸))⟩) '' U ∈ 𝓝 y := by
  obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := exists_log hcl hinv 𝔤 h𝔤
  obtain ⟨i, hi, hyi⟩ := hinv y y.2
  have hiy : i * (y : 𝔸) = 1 := by
    obtain ⟨j, -, hij⟩ := hinv i hi
    rwa [left_inv_eq_right_inv hyi hij]
  have hleft : Tendsto (fun z : G => i * (z : 𝔸)) (𝓝 y) (𝓝 1) :=
    (continuous_const.mul continuous_subtype_val).tendsto' y 1 hiy
  have hl : Tendsto log (𝓝 1) (𝓝 0) := hlog1 ▸ hdiff.self_of_nhds.continuousAt
  have hl' : Tendsto (fun z : G => (⟨log (i * (z : 𝔸)), hmem _⟩ : 𝔤)) (𝓝 y) (𝓝 0) :=
    tendsto_subtype_rng.2 (hl.comp hleft)
  filter_upwards [hleft.eventually hexp, hl' hU] with z hz hzU
  refine ⟨⟨log (i * z), hmem _⟩, hzU, Subtype.ext ?_⟩
  show (y : 𝔸) * exp (log (i * (z : 𝔸))) = z
  rw [hz (mul_mem hi z.2), ← mul_assoc, hyi, one_mul]

end Gauge
