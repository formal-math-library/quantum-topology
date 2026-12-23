/-
Tori over which the bundle of a line is that of a line over the flat torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Line

/-!
# Odd tori and lines over the flat torus

A field of lines over the flat torus which is dual to one point makes up an odd bundle.  So a bundle
is odd over each torus along which its line is such a line.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.comp_swap`: the two periods exchanged.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.isOddTorus_of_isLineOf`: these tori.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {φ : ℝ × ℝ → M}

/-- The periods of an odd torus may be exchanged. -/
theorem IsOddTorus.comp_swap (h : F.IsOddTorus φ) : F.IsOddTorus fun z => φ z.swap := by
  obtain ⟨V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩, hpq⟩ := h.exists_frame
  have hs : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hs' := hs.differentiable (by simp)
  exact ⟨h.contMDiff.comp hs.contMDiff, fun z => h.apply_add_right z.swap,
    fun z => h.apply_add_left z.swap, _, fun z => q z.swap, fun z => p z.swap, hV.comp hs,
    ⟨hq.comp hs', fun z => hq' z.swap⟩, ⟨hp.comp hs', fun z => hp' z.swap⟩, fun z =>
      (neg_eq_iff_eq_neg.2 (hpq z.swap)).symm⟩

variable {m : ℕ} {P : M → Matrix (Fin m) (Fin m) ℂ} {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ}
  {x : FlatTorus 2}

/-- **Tori along which the line is dual to a point.** -/
theorem IsOfLine.isOddTorus_of_isLineOf (h : F.IsOfLine P) (hg : IsLineOf (𝓡 2) {x} g)
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ) (hl : ∀ z, φ (z + (1, 0)) = φ z)
    (hr : ∀ z, φ (z + (0, 1)) = φ z) {a b : Fin m} {u : ℝ × ℝ → ℂ} (hu : Differentiable ℝ u)
    (hu0 : ∀ z, u z ≠ 0) {c : EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ z, P (φ z) a a = u z * g (FlatTorus.proj (!₂[z.1, z.2] + c)) 0 0)
    (hb : ∀ z, P (φ z) a b = u z * g (FlatTorus.proj (!₂[z.1, z.2] + c)) 0 1) :
    F.IsOddTorus φ := by
  -- move the point into the middle of the square
  let e := FlatTorus.lift x - c
  let z₀ : ℝ × ℝ := (e 0 - 1 / 2, e 1 - 1 / 2)
  let r (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[(z + z₀).1, (z + z₀).2] + c
  have hz (z : ℝ × ℝ) : FlatTorus.proj (r z) = x ↔
      (∃ n : ℤ, 1 / 2 - z.1 = n) ∧ ∃ n : ℤ, 1 / 2 - z.2 = n := by
    conv_lhs => rw [← FlatTorus.proj_lift x, FlatTorus.proj_eq_proj_iff, Fin.forall_fin_two]
    refine and_congr (exists_congr fun n => ?_) (exists_congr fun n => ?_) <;>
      refine Eq.congr ?_ rfl <;> simp [r, z₀, e] <;> ring
  have hw : {z | FlatTorus.proj (r z) = x} ∩ Icc 0 1 = {(1 / 2, 1 / 2)} := by
    have h1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (∃ n : ℤ, 1 / 2 - t = n) → t = 1 / 2 := by
      rintro ⟨n, hn⟩
      have h2 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      rw [h3, Int.cast_zero] at hn
      linarith
    ext z
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact Prod.ext (h1 h3.1 h4.1 ((hz z).1 h2).1) (h1 h3.2 h4.2 ((hz z).1 h2).2)
    · rintro rfl
      exact ⟨(hz _).2 ⟨⟨0, by simp⟩, 0, by simp⟩, by constructor <;> constructor <;> norm_num⟩
  have key : F.IsOddTorus fun z => φ (z + z₀) := by
    refine h.isOddTorus (hφ.comp (contDiff_id.add contDiff_const).contMDiff)
      (fun z => by rw [add_right_comm, hl]) (fun z => by rw [add_right_comm, hr]) (a := a)
      (w := {z | FlatTorus.proj (r z) = x}) (fun z => ?_) (fun z hz => ⟨b, ?_⟩) ?_ ?_
    · rw [ha, mul_eq_zero_iff_left (hu0 _), hg.eq_zero_iff]
      rfl
    · have hz' : FlatTorus.proj (r z) = x := hz
      obtain ⟨s, hs⟩ := hg.exists_projectsOnto x
      have h0 : g x 0 1 = 0 := by
        have h1 := (hg.eq_zero_iff x).2 rfl
        rw [hs.apply_eq, Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h1
        rw [hs.apply_eq, h1, zero_mul]
      let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap
        { toFun := fun z => !₂[z.1, z.2]
          map_add' := fun z z' => by ext i; fin_cases i <;> simp
          map_smul' := fun k z => by ext i; fin_cases i <;> simp }
      have hr : HasFDerivAt r L z := (L.hasFDerivAt.comp z
        ((hasFDerivAt_id z).add_const z₀)).add_const c
      have hG : ContDiff ℝ ∞ ((fun y => g y 0 1) ∘ FlatTorus.proj) :=
        (FlatTorus.contMDiff_iff_contDiff_comp_proj _).1 (hg.contMDiff 0 1)
      have h1 := ((hu (z + z₀)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const z₀)).mul
        ((hG.differentiable (by simp) (r z)).hasFDerivAt.comp z hr)
      have h2 : Function.Surjective (fderiv ℝ ((fun y => g y 0 1) ∘ FlatTorus.proj) (r z)) := by
        rw [← FlatTorus.mfderiv_proj_eq_fderiv]
        exact hg.surjective_mfderiv _ hz'
      have h3 : fderiv ℝ (fun y => P (φ (y + z₀)) a b) z = _ :=
        (h1.congr_of_eventuallyEq (.of_forall fun y => hb (y + z₀))).fderiv
      rw [h3]
      intro k
      obtain ⟨v, hv⟩ := h2 ((u (z + z₀))⁻¹ * k)
      refine ⟨(v 0, v 1), ?_⟩
      have h4 : L (v 0, v 1) = v := by ext i; fin_cases i <;> rfl
      show u (z + z₀) * fderiv ℝ _ (r z) (L (v 0, v 1)) + g (FlatTorus.proj (r z)) 0 1 * _ = k
      rw [hz', h0, zero_mul, add_zero, h4, hv, mul_inv_cancel_left₀ (hu0 _)]
    · rw [hw, singleton_subset_iff, ← Prod.mk_zero_zero, ← Prod.mk_one_one, ← Icc_prod_Icc,
        interior_prod_eq, interior_Icc]
      constructor <;> constructor <;> norm_num
    · rw [hw, ncard_singleton]
      exact odd_one
  simpa using key.comp_add_const (-z₀)

end FurtherProofs.InstantonKnot.QuaternionBundle
