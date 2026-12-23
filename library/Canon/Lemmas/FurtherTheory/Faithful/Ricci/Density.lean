/-
Densities on a Kähler manifold with a prescribed Levi form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ClosedOneForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KahlerForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Primitive

/-!
# Densities with a prescribed Levi form

Let `J y` be a family of almost complex structures on a manifold whose closed one-forms are exact,
and `Ω` a Kähler form for all of them.  If the Ricci form of each of these metrics differs from a
multiple of `Ω` by the derivative of the component of type `(0, 1)` of a real one-form, whose
derivatives along conjugate directions are symmetric, then there are densities
`exp (Φ y) Ω ^ m / m!`, smooth in `y` and the point, whose logarithms have a multiple of the metric
as Levi form.

## Main result

* `FurtherTheory.Faithful.exists_density`
-/

open Manifold Filter Matrix
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {m : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace M] in
/-- The forms of a smooth family are smooth. -/
theorem isSmoothForm_of_family {k : ℕ} {β : V → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : IsSmoothFormFamily I β) (v : V) : IsSmoothForm I (β v) := fun x₀ =>
  (hβ x₀).comp (f := fun z => (v, z)) (by fun_prop) fun z hz => ⟨Set.mem_univ _, hz⟩

/-- **Densities for a family of Kähler structures.** -/
theorem exists_density {J : V → M → E →L[ℝ] E} {Ω : M → E → E → ℝ}
    (h : ∀ y, IsKahlerForm I (J y) Ω)
    (hexact : ∀ γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I γ →
      Manifold.extDeriv I γ = 0 → ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w])
    {β : V → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hβ : IsSmoothFormFamily I β) {c : ℝ}
    (hβ' : ∀ y x, ∃ (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ), τ z = x ∧
      IsHolomorphicParam I (fun x => J y x) τ z ∧ ∀ a b,
        dHol (Pi.single a 1) (barPart (pullback 𝓘(ℝ, Fin m → ℂ) I τ (β y)) (Pi.single b 1)) z =
          c * kahlerMatrix I Ω τ z a b -
            levi (fun w => Real.log (kahlerMatrix I Ω τ w).det.re) z a b ∧
        dBar (Pi.single a 1) (barPart (pullback 𝓘(ℝ, Fin m → ℂ) I τ (β y)) (Pi.single b 1)) z =
          dBar (Pi.single b 1)
            (barPart (pullback 𝓘(ℝ, Fin m → ℂ) I τ (β y)) (Pi.single a 1)) z) :
    ∃ Φ : V → M → ℝ, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ) ∞ (fun p : V × M => Φ p.1 p.2) ∧
      ∀ (y : V) (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ), IsHolomorphicParam I (fun x => J y x) τ z →
        levi (logDensity I Ω (Φ y) τ) z = (c : ℂ) • kahlerMatrix I Ω τ z := by
  have hd : ∀ y, Manifold.extDeriv I (β y) = 0 := fun y => funext fun x => by
    obtain ⟨τ, z, rfl, hτ, hH⟩ := hβ' y x
    refine extDeriv_eq_zero_of_barPart (isSmoothForm_of_family hβ y) hτ.contMDiffAt
      hτ.bijective.2 (fun a b => ?_) fun a b => (hH a b).2
    rw [(hH a b).1, (hH b a).1, map_sub, map_mul, Complex.conj_ofReal,
      conj_levi ((h y).contDiffAt_log_det hτ)]
    congr 2
    exact (congrFun₂ ((h y).posDef hτ).isHermitian a b).symm
  obtain ⟨Φ, hΦ, hΦβ⟩ := exists_smooth_primitive hβ fun y =>
    (hexact _ (isSmoothForm_of_family hβ y) (hd y)).imp fun _ hf =>
      ⟨hf.1.mdifferentiable (by simp), hf.2⟩
  refine ⟨Φ, hΦ, fun y τ' z' hτ' => ?_⟩
  have hΦy : ContMDiff I 𝓘(ℝ) ∞ (Φ y) := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨τ, z, hz, hτ, hβ'⟩ := hβ' y (τ' z')
  refine (h y).levi_logDensity_congr hΦy hτ' hτ hz.symm ?_
  have hΦτ : ContDiffAt ℝ ∞ (fun w => Φ y (τ w)) z :=
    (hΦy.contMDiffAt.comp z hτ.contMDiffAt.self_of_nhds).contDiffAt
  unfold logDensity
  rw [levi_add ((h y).contDiffAt_log_det hτ) hΦτ]
  ext a b
  have h1 : barPart (pullback 𝓘(ℝ, Fin m → ℂ) I τ (β y)) (Pi.single b 1) =ᶠ[𝓝 z]
      dBar (Pi.single b 1) fun w => (Φ y (τ w) : ℂ) := by
    filter_upwards [hτ.contMDiffAt] with w hw
    exact barPart_of_mfderiv (hΦy.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
      (hΦβ y _) _
  have h2 : levi (fun w => Φ y (τ w)) z a b = dHol (Pi.single a 1)
      (barPart (pullback 𝓘(ℝ, Fin m → ℂ) I τ (β y)) (Pi.single b 1)) z := by
    rw [dHol, wirtinger_congr h1]
    exact wirtinger_comm (Complex.ofRealCLM.contDiff.contDiffAt.comp z hΦτ) _ _ _ _
  rw [Matrix.add_apply, h2, (hβ' a b).1, Matrix.smul_apply, smul_eq_mul, add_sub_cancel]

end FurtherTheory.Faithful
