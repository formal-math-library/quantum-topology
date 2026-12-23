/-
Limits of solutions of the perturbed Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Limits of solutions

If solutions of the equations of a family converge after gauge transformations, and the parameters
converge, then the limit is a solution.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.equation_eq_zero`: the equation for the limit.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Limits of solutions are solutions.** -/
theorem Family.equation_eq_zero (P : S.Family Λ) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) {v : ℕ → M → PairSpace} (hv : ∀ n, S.pairs.IsSmooth (v n))
    {g : ℕ → M → ℂ} {v₀ : M → PairSpace} (hg : S.TendstoGauge v g v₀) {x : M}
    (heq : ∀ᶠ n in atTop, S.theory.equation (P.metric (l n)) (v n) x + P.term (l n) (v n) x = 0) :
    S.theory.equation (P.metric l₀) v₀ x + P.term l₀ v₀ x = 0 := by
  have hu (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (v n)) :=
    MetricBundle.isSmooth_iff.2 fun y => isSmoothAt_gauge (hg.contMDiff n y)
      (norm_ne_zero_iff.1 (by simp [hg.norm_eq_one])) ((hv n).isSmoothAt y)
  have h1 : Tendsto (fun n => S.theory.equation (P.metric (l n)) (gauge T (g n) (v n)) x) atTop
      (𝓝 (S.theory.equation (P.metric l₀) v₀ x)) :=
    tendsto_equation P.isSmoothFamily_metric hl hu hg.isSmooth
      ((MetricBundle.convergesSmoothly_iff isOpen_univ (fun n y _ => (hu n).isSmoothAt y)
        fun y _ => hg.isSmooth.isSmoothAt y).1 hg.convergesSmoothly x (mem_univ x))
  have h2 : Tendsto (fun n => P.form (l n) x) atTop (𝓝 (P.form l₀ x)) := by
    have h := ((P.contMDiffOn_form (T.index x)).continuousOn.comp_continuous
      (f := fun l : Λ => (l, x)) (Continuous.prodMk_left x) fun l =>
        ⟨mem_univ l, T.mem_source_index x⟩).tendsto l₀
    have h' := ((S.targets.turn (T.index x) x).symm.continuous.tendsto _).comp (h.comp hl)
    simpa [MetricBundle.read, Function.comp_def] using h'
  have h3 (m : P.Index) : Tendsto (fun n => P.coefficient m (l n) •
      (P.neckTerm m).term (P.neckTerm m).weight (gauge T (g n) (v n)) x) atTop
      (𝓝 (P.coefficient m l₀ • (P.neckTerm m).term (P.neckTerm m).weight v₀ x)) := by
    simp only [Neck.term_eq_smul (P.neckTerm m).weight]
    exact (((P.contDiff_coefficient m).continuous.tendsto l₀).comp hl).smul
      (((P.neckTerm m).tendsto_term hu hg.isSmooth hg.convergesSmoothly x).const_smul _)
  refine tendsto_nhds_unique (h1.add (h2.add (tendsto_finsetSum Finset.univ fun m _ => h3 m)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [heq] with n hn
  have h4 := P.term_gauge (hg.contMDiff n) (hg.norm_eq_one n) (hv n) (l n) x
  rw [Family.term] at h4
  rw [h4, theory_equation_gauge _ (hg.contMDiff n) (hg.norm_eq_one n) (hv n), ← map_add, hn,
    map_zero]

end FurtherProofs.MonopoleKnot.SpincBundle
