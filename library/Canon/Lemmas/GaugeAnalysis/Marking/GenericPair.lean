/-
Pairs of vector functions that are linearly dependent along a submanifold of codimension two.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Generic pairs of vector functions

Two functions with values in a vector space are linearly dependent at few points if they are
generic.  By the Morse–Sard theorem they become so after the subtraction of suitable constants.

## Main definitions

* `GaugeAnalysis.Marking.IsGenericPair`: the condition on the values and the derivatives at a point.

## Main results

* `GaugeAnalysis.Marking.exists_isGenericPair`: the constants.
-/

open scoped ContDiff Topology
open Set Filter Module MeasureTheory

noncomputable section

namespace GaugeAnalysis.Marking

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {p : V × V} {L : F →L[ℝ] V × V}

/-- A pair of functions with the values `p` and the derivative `L` is generic: the values are not
both zero, and if a combination of them is zero, then the derivative of this combination is onto
modulo the other value. -/
structure IsGenericPair (p : V × V) (L : F →L[ℝ] V × V) : Prop where
  /-- The values are not both zero. -/
  ne_zero : p ≠ 0
  /-- The second function has no zero at which its derivative is not onto. -/
  exists_snd : p.2 = 0 → ∀ v, ∃ h, (L h).2 = v
  /-- The same for the other combinations, modulo the second value. -/
  exists_fst : ∀ t : ℝ, p.1 + t • p.2 = 0 → ∀ v, ∃ h, ∃ c : ℝ, (L h).1 + t • (L h).2 + c • p.2 = v

/-- A factor without zeros does not matter. -/
theorem IsGenericPair.smul (h : IsGenericPair p L) {b : ℝ} (hb : b ≠ 0) (ℓ : F →L[ℝ] ℝ) :
    IsGenericPair (b • p) (b • L + ℓ.smulRight p) where
  ne_zero := smul_ne_zero hb h.ne_zero
  exists_snd h0 v := by
    have h0' : p.2 = 0 := (smul_eq_zero.1 (show b • p.2 = 0 from h0)).resolve_left hb
    obtain ⟨x, hx⟩ := h.exists_snd h0' (b⁻¹ • v)
    exact ⟨x, by simp [h0', hx, hb]⟩
  exists_fst t h0 v := by
    have h0' : p.1 + t • p.2 = 0 := by
      refine (smul_eq_zero.1 (?_ : b • (p.1 + t • p.2) = 0)).resolve_left hb
      rw [smul_add, smul_comm b t]
      exact h0
    obtain ⟨x, c, hx⟩ := h.exists_fst t h0' (b⁻¹ • v)
    refine ⟨x, c, ?_⟩
    have e : b • ((L x).1 + t • (L x).2 + c • p.2) + ℓ x • (p.1 + t • p.2) = v := by
      rw [hx, h0', smul_zero, add_zero, smul_inv_smul₀ hb]
    rw [← e]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    module

/-- **Generic constants.**  If the dimension is less than twice that of the values, a pair of
functions is generic after the subtraction of suitable constants. -/
theorem exists_isGenericPair [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    (hd : finrank ℝ F < 2 * finrank ℝ V) {Ω : Set F} (hΩ : IsOpen Ω) {f : F → V × V}
    (hf : ContDiffOn ℝ ∞ f Ω) : ∃ y : V × V, ∀ x ∈ Ω, IsGenericPair (f x - y) (fderiv ℝ f x) := by
  borelize V
  have := FiniteDimensional.proper ℝ V
  let μ : Measure V := Measure.addHaar
  have hr : ∀ r : ℕ, ((r : ℕ∞) : WithTop ℕ∞) ≤ ∞ := fun r => by exact_mod_cast le_top
  have h1 : ContDiffOn ℝ ∞ (fun x => (f x).1) Ω := hf.fst
  have h2 : ContDiffOn ℝ ∞ (fun x => (f x).2) Ω := hf.snd
  -- the pair takes few values, so that few first values go with most second ones
  have hZ : (μ.prod μ) ((fun x => ((f x).2, (f x).1)) '' Ω) = 0 := by
    have h := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero (μ.prod μ)
      (r := finrank ℝ F + 1) (by omega) (by omega) hΩ ((h2.prodMk h1).of_le (hr _))
    refine measure_mono_null ?_ h
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx, fun hs => ?_⟩, rfl⟩
    have := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ _ x).toLinearMap) hs
    rw [finrank_prod] at this
    omega
  have hcrit := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ
    (r := finrank ℝ F + 1) (by omega) (by omega) hΩ (h2.of_le (hr _))
  obtain ⟨y₂, hy₂, hy₂'⟩ := ((measure_eq_zero_iff_ae_notMem.1 hcrit).and
    (Measure.measure_ae_null_of_prod_null hZ)).exists
  -- the combinations of the functions, with one more variable
  let g : F × ℝ → V := fun q => (f q.1).1 + q.2 • ((f q.1).2 - y₂)
  have hg : ContDiffOn ℝ ∞ g (Ω ×ˢ univ) := by
    have hfst : MapsTo Prod.fst (Ω ×ˢ (univ : Set ℝ)) Ω := fun q hq => hq.1
    exact (h1.comp contDiffOn_fst hfst).add
      (contDiffOn_snd.smul ((h2.comp contDiffOn_fst hfst).sub contDiffOn_const))
  have hcrit' := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ
    (r := finrank ℝ (F × ℝ) + 1) (by omega) (by omega) (hΩ.prod isOpen_univ) (hg.of_le (hr _))
  obtain ⟨y₁, hy₁, hy₁'⟩ := ((measure_eq_zero_iff_ae_notMem.1 hcrit').and
    (measure_eq_zero_iff_ae_notMem.1 hy₂')).exists
  have hd : ∀ x ∈ Ω, DifferentiableAt ℝ f x := fun x hx =>
    (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨(y₁, y₂), fun x hx => ⟨fun h0 => ?_, fun h0 v => ?_, fun t h0 v => ?_⟩⟩
  · exact hy₁' ⟨x, hx, Prod.ext (congrArg Prod.snd (sub_eq_zero.1 h0))
      (congrArg Prod.fst (sub_eq_zero.1 h0))⟩
  · obtain ⟨h, hh⟩ := not_not.1 (fun hn => hy₂ ⟨x, ⟨hx, hn⟩, sub_eq_zero.1 h0⟩) v
    exact ⟨h, by rwa [(hd x hx).hasFDerivAt.snd.fderiv] at hh⟩
  · have hfd : HasFDerivAt (fun q : F × ℝ => f q.1) _ (x, t) :=
      HasFDerivAt.comp (g := f) (x, t) (hd x hx).hasFDerivAt hasFDerivAt_fst
    have hgd := hfd.fst.add (hasFDerivAt_snd.smul (hfd.snd.sub_const y₂))
    obtain ⟨⟨h, c⟩, hh⟩ := not_not.1 (fun hn => hy₁ ⟨(x, t), ⟨⟨hx, trivial⟩, hn⟩, by
      rw [← sub_eq_zero, ← h0]
      simp only [g, Prod.fst_sub, Prod.snd_sub]
      abel⟩) v
    refine ⟨h, c, ?_⟩
    rw [← hh, HasFDerivAt.fderiv (f := g) hgd]
    simp [add_assoc]

end GaugeAnalysis.Marking
