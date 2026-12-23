/-
Sums of two-forms which see windows.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FormBound

/-!
# Sums of two-forms which see windows

Let each of finitely many two-forms be bounded by the norms in `L²` on a window.  Then their sum is
bounded by the norm in `L²`, whatever their number, if only few of the windows have a common point.

## Main definition

* `FurtherProofs.InstantonKnot.windowNorm μ U Z a`: the norm in `L²` of sections `a l` on the
  windows `U l`.

## Main results

* `FurtherProofs.InstantonKnot.windowNorm_const_le`: the norm of one section.
* `FurtherProofs.InstantonKnot.Perturbation.isBoundedAt_sum`: the sum of the forms.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Norm

variable {M V : Type*} [MeasurableSpace M] [NormedAddCommGroup V] {μ : Measure M} {U : ℕ → Set M}
  {Z : Finset ℕ}

/-- The norm in `L²` of the sections `a l` on the windows `U l` for `l` in `Z`. -/
def windowNorm (μ : Measure M) (U : ℕ → Set M) (Z : Finset ℕ) (a : ℕ → M → V) : ℝ≥0∞ :=
  (∑ l ∈ Z, eLpNorm (a l) 2 (μ.restrict (U l)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Fewer windows and smaller sections. -/
theorem windowNorm_mono {Z' : Finset ℕ} {a b : ℕ → M → V} (hZ : Z ⊆ Z')
    (hU : ∀ l ∈ Z, MeasurableSet (U l)) (h : ∀ l ∈ Z, ∀ x ∈ U l, ‖a l x‖ ≤ ‖b l x‖) :
    windowNorm μ U Z a ≤ windowNorm μ U Z' b := by
  refine ENNReal.rpow_le_rpow ((Finset.sum_le_sum fun l hl => ENNReal.rpow_le_rpow
    (eLpNorm_mono_ae (ae_restrict_of_forall_mem (hU l hl) (h l hl))) zero_le_two).trans
      (Finset.sum_le_sum_of_subset hZ)) (by norm_num)

/-- The triangle inequality. -/
theorem windowNorm_add_le {a b : ℕ → M → V} (ha : ∀ l, AEStronglyMeasurable (a l) μ)
    (hb : ∀ l, AEStronglyMeasurable (b l) μ) :
    windowNorm μ U Z (a + b) ≤ windowNorm μ U Z a + windowNorm μ U Z b := by
  refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun l _ => ENNReal.rpow_le_rpow
    (eLpNorm_add_le (ha l).restrict (hb l).restrict one_le_two) zero_le_two) (by norm_num)).trans
      (ENNReal.Lp_add_le Z _ _ one_le_two)

/-- **The norm of one section** if at most `n` windows have a common point. -/
theorem windowNorm_const_le {n : ℕ} (hU : ∀ l ∈ Z, MeasurableSet (U l))
    (hn : ∀ x, {l | l ∈ Z ∧ x ∈ U l}.encard ≤ n) (a : M → V) {W : Set M} (hW : ∀ l ∈ Z, U l ⊆ W) :
    windowNorm μ U Z (fun _ => a) ≤ n * eLpNorm a 2 (μ.restrict W) := by
  classical
  have h1 (ν : Measure M) : eLpNorm a 2 ν ^ (2 : ℝ) = ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  let s (l : ℕ) : Set M := if l ∈ Z then U l else ∅
  have h2 : Measure.sum (fun l => μ.restrict (s l)) ≤ n • μ.restrict W := by
    refine (Measure.sum_restrict_le (fun l => ?_) fun x => (encard_mono fun l hl => ?_).trans
      (hn x)).trans (smul_le_smul_of_nonneg_left (Measure.restrict_mono (iUnion_subset fun l => ?_)
        le_rfl) n.zero_le)
    all_goals by_cases h : l ∈ Z
    all_goals simp_all [s]
  have h3 : ∑ l ∈ Z, eLpNorm a 2 (μ.restrict (U l)) ^ (2 : ℝ) ≤
      n * eLpNorm a 2 (μ.restrict W) ^ (2 : ℝ) := by
    calc ∑ l ∈ Z, eLpNorm a 2 (μ.restrict (U l)) ^ (2 : ℝ)
      _ = ∑ l ∈ Z, ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂μ.restrict (s l) :=
        Finset.sum_congr rfl fun l hl => by rw [h1, show s l = U l from if_pos hl]
      _ ≤ ∑' l, ∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂μ.restrict (s l) := ENNReal.sum_le_tsum Z
      _ ≤ _ := by
        rw [← lintegral_sum_measure, h1]
        refine (lintegral_mono' h2 le_rfl).trans_eq ?_
        simp
  refine (ENNReal.rpow_le_rpow h3 (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  refine mul_le_mul_left ?_ _
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp
  · exact (ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0) (by norm_num)).trans_eq
      (ENNReal.rpow_one _)

end Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}

/-- **Sums of two-forms which see windows.**  On each window multiples `φ a l` of a section `q` may
be added to the tangent vectors `a`. -/
theorem Perturbation.isBoundedAt_sum {A : M → FormSpace} {U : ℕ → Set M} {Z : Finset ℕ}
    {Ω : ℕ → SectionForm M FormSpace 2} {q : M → FormSpace} {D : ℝ≥0}
    (φ : (M → FormSpace) → ℕ → ℝ)
    (h : ∀ l ∈ Z, ∀ b : Fin 2 → Unit × F.imaginaryForms.smoothSections,
      (∀ i, b i ∈ P.problem.tangentSpace ((), A)) → ∀ g : Fin 2 → ℝ,
        ‖Ω l A fun i x => toForm ((b i).2.1 x)‖ₑ ≤ D * ∏ i, eLpNorm
          (fun x => toForm ((b i).2.1 x) + g i • q x) 2 (T.volume.restrict (U l))) :
    P.IsBoundedAt A (fun a => windowNorm T.volume U Z fun l x => a x + φ a l • q x) D
      (∑ l ∈ Z, Ω l) := fun b hb => by
  let v (i : Fin 2) (x : M) : FormSpace := toForm ((b i).2.1 x)
  let a (i : Fin 2) (l : ℕ) : ℝ≥0∞ := eLpNorm (fun x => v i x + φ (v i) l • q x) 2
    (T.volume.restrict (U l))
  have h1 : (∑ l ∈ Z, Ω l) A v = ∑ l ∈ Z, Ω l A v :=
    map_sum (⟨⟨fun Ω => Ω A v, rfl⟩, fun _ _ => rfl⟩ : SectionForm M FormSpace 2 →+ ℝ) Ω Z
  show ‖(∑ l ∈ Z, Ω l) A v‖ₑ ≤ _
  rw [h1]
  calc ‖∑ l ∈ Z, Ω l A v‖ₑ
    _ ≤ ∑ l ∈ Z, ‖Ω l A v‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ l ∈ Z, D * (a 0 l * a 1 l) := Finset.sum_le_sum fun l hl =>
      (h l hl b hb fun i => φ (v i) l).trans_eq (congrArg _ (Fin.prod_univ_two _))
    _ = D * ∑ l ∈ Z, a 0 l * a 1 l := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [Fin.prod_univ_two]
      exact mul_le_mul_right (ENNReal.inner_le_Lp_mul_Lq Z _ _ .two_two) _

end FurtherProofs.InstantonKnot
