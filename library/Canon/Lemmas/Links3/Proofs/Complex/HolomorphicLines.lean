import Canon.Lemmas.Links3.Complex.HolomorphicLine
import Canon.Lemmas.Links3.Proofs.Complex.FubiniStudyForm
import Canon.Lemmas.Links3.Proofs.Complex.LineFields
import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Global

/-!
# Families of lines in charts

In the proof of the Hodge-Riemann relations a family of lines in `ℂ^m` on a compact complex manifold
is given by a holomorphic vector without zero in every chart.  The lines through these vectors are a
holomorphic family of lines on the manifold glued from the charts, and the form that the proof calls
the curvature is the official curvature form up to the factor `4 π`.

## Main results

* `Published3.Links.HolomorphicLines.exists_lineFamily_iff`: the families of lines.
* `Published3.Links.HolomorphicLines.form_curvature`: the curvature forms.
-/

open HodgeRiemann Filter Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace Published3.Links.HolomorphicLines

open GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m]

/-- A holomorphic vector in a chart as a function on the glued space. -/
theorem contMDiffAt_vec {v : (Fin d → ℂ) → m → ℂ} (hv : ContDiff ℂ ∞ v) {x : Space X} :
    ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, EuclideanSpace ℂ m) ω
      (fun y => WithLp.toLp 2 (v (chart X (index x) y))) x := by
  have h1 : ContDiff ℂ ω v := contDiffOn_univ.1 <|
    StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn isOpen_univ
      (hv.differentiable (by simp)).differentiableOn
  exact ((EuclideanSpace.equiv m ℂ).symm.contDiff.comp h1).contMDiff.contMDiffAt.comp x
    (contMDiffOn_chart_complex.contMDiffAt (isOpenEmbedding_param.isOpen_range.mem_nhds
      ⟨_, chart_symm_index⟩))

/-- **Families of lines.**  Holomorphic vectors in the charts are the vectors of a family of lines
in the sense of the proof exactly when they span the lines of a holomorphic family of lines on the
glued manifold. -/
theorem exists_lineFamily_iff {v : ι → (Fin d → ℂ) → m → ℂ} (hv : ∀ σ, ContDiff ℂ ∞ (v σ)) :
    (∃ L : X.LineFamily m, L.vec = v) ↔ ∃ ℓ : Space X → ℙ ℂ (EuclideanSpace ℂ m),
      IsHolomorphicLine (Fin d → ℂ) ℓ ∧
        ∀ σ z, (ℓ (param X σ z)).submodule = Submodule.span ℂ {WithLp.toLp 2 (v σ z)} := by
  constructor
  · rintro ⟨L, rfl⟩
    have h0 (σ : ι) (z : Fin d → ℂ) : WithLp.toLp 2 (L.vec σ z) ≠ 0 := fun h =>
      L.ne_zero σ z (congrArg WithLp.ofLp h)
    have h1 (σ : ι) (z : Fin d → ℂ) : (Projectivization.mk ℂ (WithLp.toLp 2 (L.vec
        (index (param X σ z)) (chart X (index (param X σ z)) (param X σ z)))) (h0 _ _)).submodule =
          Submodule.span ℂ {WithLp.toLp 2 (L.vec σ z)} := by
      obtain ⟨c, hc⟩ := L.compatible σ _ z (mem_dom_index (X := X))
      have hc0 : c ≠ 0 := fun h => L.ne_zero _ _ (hc.trans (by rw [h, zero_smul]))
      rw [Projectivization.submodule_mk, chart_param_of_mem mem_dom_index, hc, WithLp.toLp_smul,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]
    refine ⟨fun x => .mk ℂ (WithLp.toLp 2 (L.vec (index x) (chart X (index x) x))) (h0 _ _),
      fun x => ⟨_, contMDiffAt_vec (L.contDiff_vec (index x)), ?_⟩, h1⟩
    filter_upwards [isOpenEmbedding_param.isOpen_range.mem_nhds ⟨_, chart_symm_index (x := x)⟩]
    rintro _ ⟨z, rfl⟩
    rw [h1, chart_param]
  · rintro ⟨ℓ, -, h⟩
    refine ⟨⟨v, hv, fun σ z h0 => ComplexForm.ne_zero_of_submodule_eq (h σ z) (by rw [h0]; rfl),
      fun σ τ z hz => ?_⟩, rfl⟩
    have h1 : WithLp.toLp 2 (v τ (X.trans σ τ z)) ∈ Submodule.span ℂ {WithLp.toLp 2 (v σ z)} := by
      rw [← h, ← param_trans hz, h]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨c, (congrArg WithLp.ofLp hc).symm⟩

/-- **The curvature forms.**  The form on the glued manifold which has in every chart the
coefficients of the curvature of a family of lines is `4 π` times the official curvature form of the
lines. -/
theorem form_curvature (L : X.LineFamily m) {ℓ : Space X → ℙ ℂ (EuclideanSpace ℂ m)}
    (hℓ : IsHolomorphicLine (Fin d → ℂ) ℓ)
    (h : ∀ σ z, (ℓ (param X σ z)).submodule = Submodule.span ℂ {WithLp.toLp 2 (L.vec σ z)}) :
    form L.curvature 2 = (4 * Real.pi) • hℓ.curvatureForm := by
  funext x
  let w : Space X → EuclideanSpace ℂ m := fun y => WithLp.toLp 2 (L.vec (index x)
    (chart X (index x) y))
  have hw : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, EuclideanSpace ℂ m) ω w x :=
    contMDiffAt_vec (L.contDiff_vec (index x))
  have h1 : hℓ.curvatureForm x = fubiniStudyForm (Fin d → ℂ) w x := by
    refine HolomorphicLine.curvatureForm_eq hℓ hw ?_
    filter_upwards [isOpenEmbedding_param.isOpen_range.mem_nhds ⟨_, chart_symm_index (x := x)⟩]
    rintro _ ⟨z, rfl⟩
    rw [h]
    simp only [w, chart_param]
  have h2 : ddc (Fin d → ℂ) (fun y => Real.log (‖w y‖ ^ 2)) x = ddc (Fin d → ℂ)
      (fun z => Real.log (‖WithLp.toLp 2 (L.vec (index x) z)‖ ^ 2)) (chart X (index x) x) := by
    refine (ComplexForm.extDeriv_dc_eq_chart ((HolomorphicLine.eventually_contMDiffAt_log
      (fun h0 => L.ne_zero _ _ (congrArg WithLp.ofLp h0))
        ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hw)).mono
          fun y hy => hy.mdifferentiableAt (by simp))).trans ?_
    refine congrArg (fun φ : (Fin d → ℂ) → ℝ => ddc (Fin d → ℂ) φ (chart X (index x) x))
      (funext fun z => ?_)
    exact congrArg (fun y => Real.log (‖WithLp.toLp 2 (L.vec (index x) y)‖ ^ 2)) chart_param
  refine (FubiniStudyForm.alternating_fsForm _ _).trans
    (congrArg ((4 * Real.pi) • ·) (h1.trans ?_).symm)
  exact congrArg ((4 * Real.pi)⁻¹ • ·) h2

end Published3.Links.HolomorphicLines
