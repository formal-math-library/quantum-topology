/-
Sums of translates of one-forms that depend on parameters.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.FurtherTheory.Faithful.Charts.OrbitSum
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrix

/-!
# Sums of translates with parameters

The sum over a cocompact group of the translates of a one-form with compact support is smooth, or
holomorphic, in parameters of the form and the representation.

## Main results

* `FurtherTheory.Faithful.contDiffAt_formSum`: smoothness.
* `FurtherTheory.Faithful.differentiableAt_formSum`: holomorphic dependence.
* `FurtherTheory.Faithful.map_formSum`: sums for equivalent representations.
-/

open Complex Set Filter Topology Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {L : Set ℂ} {z : ℂ}

/-- Near a point the sums of translates are finite sums over one set. -/
theorem eventually_formSum_eq (h : IsProperCocompact ι) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) :
    ∃ S : Finset Γ, ∀ᶠ w in 𝓝 z, ∀ (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (F : ℂ → V), support F ⊆ L →
      formSum ι R F w = ∑ γ ∈ S, deriv (moebius (ι γ)) w • R γ⁻¹ (F (moebius (ι γ) w)) := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  exact ⟨S, hS.mono fun w hw R F hF => finsum_eq_sum_of_support_subset _ fun γ hγ =>
    hw γ (hF fun h0 => hγ (by simp only [h0, map_zero, smul_zero]))⟩

/-- **The sum of the translates is smooth** in the point and the parameters. -/
theorem contDiffAt_formSum {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (h : IsProperCocompact ι) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} {F : P → ℂ → V} {q : P}
    (hR : ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q)
    (hF : ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry F) (q, w))
    (hFL : ∀ p, support (F p) ⊆ L) (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (uncurry fun p => formSum ι (R p) (F p)) (q, z) := by
  obtain ⟨S, hS⟩ := eventually_formSum_eq (V := V) h hL hLU hz
  refine ContDiffAt.congr_of_eventuallyEq (f := fun p : P × ℂ => ∑ γ ∈ S,
    deriv (moebius (ι γ)) p.2 • (R p.1 γ⁻¹ : V →L[ℂ] V) (F p.1 (moebius (ι γ) p.2)))
    (ContDiffAt.sum fun γ _ => ?_) ?_
  · obtain ⟨h1, h2⟩ := contDiffAt_moebius_param (Q := P) (q₀ := q) (a := fun _ => ι γ)
      (fun _ _ => contDiffAt_const) hz
    have h3 := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff (n := ∞)
    exact h2.smul ((h3.restrict_scalars ℝ).contDiffAt.comp (q, z) (((hR γ⁻¹).comp (q, z)
      contDiffAt_fst).prodMk ((hF _ (moebius_mem (ι γ) hz)).comp (q, z)
        (f := fun p : P × ℂ => (p.1, moebius (ι γ) p.2)) (contDiffAt_fst.prodMk h1))))
  · filter_upwards [continuousAt_snd.eventually hS] with p hp
    exact hp (R p.1) (F p.1) (hFL p.1)

/-- **The sum of the translates is holomorphic in parameters** of the form. -/
theorem differentiableAt_formSum {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (h : IsProperCocompact ι) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {F : P → ℂ → V} {q : P}
    (hF : ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℂ (fun p => F p w) q)
    (hFL : ∀ p, support (F p) ⊆ L) (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun p => formSum ι R (F p) z) q := by
  obtain ⟨S, hS⟩ := eventually_formSum_eq (V := V) h hL hLU hz
  simp only [fun p => hS.self_of_nhds R (F p) (hFL p)]
  exact DifferentiableAt.fun_sum fun γ _ => ((R γ⁻¹ : V →L[ℂ] V).differentiableAt.comp q
    (hF _ (moebius_mem (ι γ) hz))).const_smul _

/-- The sums of translates for two representations that are related by a family of linear maps. -/
theorem map_formSum {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (h : IsProperCocompact ι) (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {R' : Γ →* (W ≃ₗᵢ[ℂ] W)} {A : ℂ → V →ₗ[ℂ] W}
    (hA : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ v, A (moebius (ι γ) z) (R γ v) = R' γ (A z v))
    {F : ℂ → V} (hF : support F ⊆ L) (hz : z ∈ upperHalfPlaneSet) :
    A z (formSum ι R F z) = formSum ι R' (fun w => A w (F w)) z := by
  obtain ⟨S, hS⟩ := eventually_formSum_eq (V := V) h hL hLU hz
  obtain ⟨S', hS'⟩ := exists_finset_nhds h hL hLU hz
  have e : ∀ γ, R' γ⁻¹ (A (moebius (ι γ) z) (F (moebius (ι γ) z))) =
      A z (R γ⁻¹ (F (moebius (ι γ) z))) := fun γ => by
    have := hA γ z hz (R γ⁻¹ (F (moebius (ι γ) z)))
    rw [map_inv, LinearIsometryEquiv.inv_def, LinearIsometryEquiv.apply_symm_apply] at this
    rw [map_inv R', LinearIsometryEquiv.inv_def, this, LinearIsometryEquiv.symm_apply_apply,
      map_inv, LinearIsometryEquiv.inv_def]
  have hf : (support fun γ => deriv (moebius (ι γ)) z • R γ⁻¹ (F (moebius (ι γ) z))).Finite :=
    S'.finite_toSet.subset fun γ hγ => hS'.self_of_nhds γ (hF fun h0 => hγ (by
      simp only [h0, map_zero, smul_zero]))
  refine ((A z).toAddMonoidHom.map_finsum hf).trans (finsum_congr fun γ => ?_)
  simp only [e]
  exact map_smul (A z) _ _

end FurtherTheory.Faithful
