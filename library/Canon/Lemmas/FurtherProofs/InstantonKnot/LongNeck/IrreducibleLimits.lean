/-
Solutions with irreducible limits are irreducible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Green
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GaugeLimits

/-!
# Irreducible limits

A connection over a connected four-manifold with cylindrical ends is irreducible if it has an
irreducible limit at one end: a gauge transformation which keeps it tends to one which keeps the
limit, that is, to `1` or `-1`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.isIrreducible`: connections which no
  imaginary gauge transformation keeps.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.isIrreducible`: connections with
  an irreducible limit.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isIrreducible`: solutions.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- A connection over a connected manifold is irreducible if no imaginary gauge transformation keeps
it: a parallel imaginary section is a multiple of one. -/
theorem IsConnection.isIrreducible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
    (h : ∀ u ∈ F.gaugeGroup, F.gaugeTransform u A = A → ∃ x, (u x).re ≠ 0) :
    F.IsIrreducible A := by
  intro f hf hf0 hAf
  by_contra hne
  set G := (F.recentre hA.1).toMetricBundle
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  have h1 (x : M) : ‖f x‖ = ‖f y‖ :=
    G.norm_eq_of_deriv_eq_zero isOpen_univ isPreconnected_univ (fun z _ => hf.isDiffAt z)
      (fun z _ i => (deriv_recentre hA.1 i f z).trans (congrArg
        (fun a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ] => a z i) hAf)) (mem_univ x) (mem_univ y)
  have h2 (x : M) : ‖‖f y‖⁻¹ • f x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, h1 x, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have h3 : F.covForm A (fun x => ‖f y‖⁻¹ • f x) = 0 :=
    (covForm_smul A hf _).trans (by rw [hAf, smul_zero])
  obtain ⟨x, hx⟩ := h (fun x => ‖f y‖⁻¹ • f x) ⟨hf.const_smul _, h2⟩ <|
    funext fun x => sub_eq_zero.1 <| norm_eq_zero.1 <| by
      rw [norm_gaugeTransform_sub (f := fun x => ‖f y‖⁻¹ • f x) (h2 x), norm_eq_zero]
      exact (PiLp.ext fun i => by
        rw [defect_apply, covForm_apply, Ring.lie_def, add_sub_assoc]).trans (congrFun h3 x)
  simp [hf0] at hx

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace}

namespace Ends

/-- A gauge transformation which keeps a connection with an irreducible limit is not imaginary. -/
private theorem IsAsymptotic.exists_re_ne_zero
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {k : κ} [ConnectedSpace (N k).Slice]
    (h : W.IsAsymptotic A B) (hA : F.IsConnection A) {C : ℝ≥0} (hC : (N k).bundle.HasGap (B k) C)
    {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (huA : F.gaugeTransform u A = A) :
    ∃ x, (u x).re ≠ 0 := by
  by_contra! hu0
  obtain ⟨v, hv, hvB, hlim⟩ := h.exists_gaugeLimit (k := k) hA hu (huA.symm ▸ h) hC
  obtain ⟨c, hc⟩ := hlim (1 / 2) one_half_pos
  obtain ⟨z⟩ : Nonempty (N k).Slice := inferInstance
  have h2 := hc (ε k * (c + 1)) z (by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact lt_add_one c)
  have h3 := abs_real_inner_le_norm 1 (u ((W.endAt k).map (ε k * (c + 1), z)) - v z)
  rw [norm_one, one_mul, Quaternion.inner_def, one_mul, Quaternion.re_star, Quaternion.re_sub,
    hu0] at h3
  replace h3 := h3.trans h2
  rcases hC.eq_or_eq_neg (h.isConnection hA k) hv (one_mem _)
    (hvB.trans (gaugeTransform_one _).symm) with rfl | rfl <;> norm_num at h3

variable [PreconnectedSpace M]

/-- **Connections with an irreducible limit** are irreducible. -/
theorem IsAsymptotic.isIrreducible {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {k : κ} [ConnectedSpace (N k).Slice] (h : W.IsAsymptotic A B) (hA : F.IsConnection A) {C : ℝ≥0}
    (hC : (N k).bundle.HasGap (B k) C) : F.IsIrreducible A :=
  hA.isIrreducible fun _ => h.exists_re_ne_zero hA hC

/-- **Solutions with irreducible limits** are irreducible. -/
theorem isIrreducible [Finite κ] [∀ k, ConnectedSpace (N k).Slice] [Nonempty κ] (W : F.Ends N ε)
    (hN : ∀ k, (N k).term.IsRegular) (hA : F.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) :
    F.IsIrreducible A := by
  refine hA.isIrreducible fun u hu huA => ?_
  obtain ⟨g, hg, B, -, hgA⟩ := W.exists_isAsymptotic hN hA hx h
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨C, hC⟩ := (hN k).exists_hasGap (B k).2
  have hg' := inv_mem_gaugeGroup hg
  have h0 := ne_zero_of_mem_gaugeGroup hg
  obtain ⟨x, hx⟩ := hgA.exists_re_ne_zero (hA.gaugeTransform hg) hC
    (mul_mem hg' (mul_mem hu hg)) (by
      rw [← gaugeTransform_mul hg (mul_mem hg' (mul_mem hu hg)), ← mul_assoc,
        show (g * fun x => (g x)⁻¹) = 1 from funext fun x => mul_inv_cancel₀ (h0 x), one_mul,
        gaugeTransform_mul hu hg, huA])
  refine ⟨x, fun h1 => hx ?_⟩
  change ((g x)⁻¹ * (u x * g x)).re = 0
  rw [PropertyP.re_mul_comm, mul_assoc, mul_inv_cancel₀ (h0 x), mul_one, h1]

end Ends

end FurtherProofs.InstantonKnot.QuaternionBundle
