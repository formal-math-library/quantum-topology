import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary
import Canon.Lemmas.Gauge.CheegerChernSimons.UnitColumn
import Canon.Lemmas.Links2.Proofs.Gauge.CartanForm
import Canon.Lemmas.Ptolemy.RelativeClass
import Canon.Published2.CartanForm.Cubic

/-!
# The Cheeger–Chern–Simons cocycle on singular chains

`Gauge.chainCocycle n` is a cocycle on all singular three-chains of `SL(n, ℂ)` with values in
`ℂ / 4π²ℤ`. On the image of a smooth chain `c` of a manifold under a smooth map `g` to `SL(n, ℂ)` it
is the class of `-(1/6) ∫_c Tr (g⁻¹ dg)³`, which is `-4π²` times the official period
`Published2.CartanForm.cubicPeriod I g c`, up to a left invariant function of the boundary. This
function vanishes when the simplices of the boundary lie in cosets of the unipotent group, and there
the two values are equal.
-/

open SingularSubdivision Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

open _root_.Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth map to `SL(n, ℂ)` as a continuous map. -/
def toSpecialLinear (g : GaugeTransformation I M (specialLinearMker n)) :
    C(M, SpecialLinearGroup (Fin n) ℂ) :=
  ⟨fun x => ⟨g x, g.det_eq_one x⟩, Continuous.subtype_mk g.smooth'.continuous _⟩

/-- The factors of the two integrals agree. -/
theorem neg_sixth_mul (P : ℂ) : -(1 / 6) * (24 * (π : ℂ) ^ 2 * P) = -(4 * π ^ 2) * P := by
  ring

/-- The image of a smooth chain in `SL(n, ℂ)` comes from a smooth chain of matrices with the same
integral of `trace (g⁻¹ dg)³`. -/
theorem exists_smooth_push (g : GaugeTransformation I M (specialLinearMker n))
    (c : Manifold.SmoothSimplex I M 3 →₀ ℤ) :
    ∃ d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ,
      Manifold.toSChain 3 d =
        push (slInclusion n) 3 (push (toSpecialLinear g) 3 (Manifold.toSChain 3 c)) ∧
      cubicPeriod (unitDet n) d = 24 * π ^ 2 * CartanForm.cubicPeriod I g c := by
  have hv : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      fun x => slInclusion n (toSpecialLinear g x) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 g.smooth'
  refine ⟨Manifold.pushChain hv 3 c, ?_, ?_⟩
  · rw [Manifold.toSChain_pushChain, push_push]
    rfl
  · rw [← cubicPeriod_comap, ← cubicPeriod_eq]
    exact cubicPeriod_congr_fun (fun x => unitDet_apply_of_det_eq_one n (g.det_eq_one x)) c

variable (n) in
/-- **The cocycle on smooth chains** is the integral of the invariant three-form and a left
invariant function of the boundary, zero on the simplices in cosets of the unipotent group. -/
theorem exists_chainCocycle_eq_cubicPeriod :
    ∃ D : SChain (SpecialLinearGroup (Fin n) ℂ) 2 →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
      (∀ (a : SpecialLinearGroup (Fin n) ℂ) z,
        D (push ⟨fun b => a * b, continuous_const_mul a⟩ 2 z) = D z) ∧
      (∀ (τ : C(Splx 2, SpecialLinearGroup (Fin n) ℂ)) (a : SpecialLinearGroup (Fin n) ℂ),
        (∀ t, a⁻¹ * τ t ∈ Ptolemy.unipotentSubgroup n) → D (.single τ 1) = 0) ∧
      ∀ (g : GaugeTransformation I M (specialLinearMker n))
        (c : Manifold.SmoothSimplex I M 3 →₀ ℤ),
        chainCocycle n (push (toSpecialLinear g) 3 (Manifold.toSChain 3 c)) =
          QuotientAddGroup.mk (-(4 * π ^ 2) * CartanForm.cubicPeriod I g c) +
            D (sbdry _ 2 (push (toSpecialLinear g) 3 (Manifold.toSChain 3 c))) := by
  obtain ⟨D, hD, hD0, h⟩ := exists_chainCocycleBoundary n
  refine ⟨D, hD, hD0, fun g c => ?_⟩
  obtain ⟨d, hd, hp⟩ := exists_smooth_push g c
  rw [h _ d hd, hp, neg_sixth_mul]

/-- The two values agree on a smooth chain whose boundary lies in cosets of the unipotent
group. -/
theorem chainCocycle_eq_cubicPeriod (g : GaugeTransformation I M (specialLinearMker n))
    {c : Manifold.SmoothSimplex I M 3 →₀ ℤ}
    (hb : ∀ τ ∈ (sbdry _ 2 (push (toSpecialLinear g) 3 (Manifold.toSChain 3 c))).support,
      ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ t, a⁻¹ * τ t ∈ Ptolemy.unipotentSubgroup n) :
    chainCocycle n (push (toSpecialLinear g) 3 (Manifold.toSChain 3 c)) =
      QuotientAddGroup.mk (-(4 * π ^ 2) * CartanForm.cubicPeriod I g c) := by
  obtain ⟨d, hd, hp⟩ := exists_smooth_push g c
  rw [chainCocycle_eq_integral hb hd, hp, neg_sixth_mul]

end Published2.Links.Gauge
