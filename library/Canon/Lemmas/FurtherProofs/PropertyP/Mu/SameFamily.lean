/-
The linearised equation of a family of perturbations does not depend on its description.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Transverse

/-!
# Descriptions of a family of perturbations

A family of perturbations may be written with different terms and coefficients.  The linearised
equation with the parameters as variables is the same, and so are the transverse insertions.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.linearisation_eq`: the linearised equation.
* `FurtherProofs.PropertyP.SolutionSpace.isLinearization_linearisation`: fixed parameters.
* `FurtherProofs.PropertyP.SolutionSpace.IsTransverse.of_path`: transverse insertions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {κ κ' Λ : Type*} [Fintype κ] [Fintype κ']
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q}
  {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
  {Q' : κ' → Perturbation (I := I) e q} {c' : κ' → Λ → ℝ} (hP' : IsPerturbationPath P Q' c')

variable {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (t : Λ)

private theorem hasFDerivAt_sum_smul : HasFDerivAt
    (fun t' => ∑ m, (c m t' - c m t) • perturbationForm hA (hP.support_ne_top m))
    (∑ m, (fderiv ℝ (c m) t).smulRight (perturbationForm hA (hP.support_ne_top m))) t :=
  HasFDerivAt.fun_sum fun m _ => ((((hP.contDiff m).differentiable one_ne_zero
    t).hasFDerivAt.sub_const _).smul_const _)

private theorem ae_sum_smul_eq (t' : Λ) :
    (∑ m, (c m t' - c m t) • perturbationForm hA (hP.support_ne_top m)).1 =ᵐ[frameVolume e]
      selfDualForm ((P t').toFun A - (P t).toFun A) := by
  filter_upwards [coeFn_sum_smul (fun m => c m t' - c m t) fun m =>
      perturbationForm hA (hP.support_ne_top m),
    ae_all_iff.2 fun m => (memLp_perturbation hA (hP.support_ne_top m)).coeFn_toLp] with x h1 h2
  rw [h1, hP.toFun_eq t t' hA, add_sub_cancel_left, selfDualForm_sum_smul]
  exact Finset.sum_congr rfl fun m _ => congrArg (_ • ·) (h2 m)

/-- **The derivative of a path of perturbations** at a connection. -/
theorem IsPerturbationPath.sum_fderiv_smul_eq (s : Λ) :
    ∑ m, fderiv ℝ (c m) t s • perturbationForm hA (hP.support_ne_top m) =
      ∑ m, fderiv ℝ (c' m) t s • perturbationForm hA (hP'.support_ne_top m) := by
  have h1 : (fun t' => ∑ m, (c m t' - c m t) • perturbationForm hA (hP.support_ne_top m)) =
      fun t' => ∑ m, (c' m t' - c' m t) • perturbationForm hA (hP'.support_ne_top m) :=
    funext fun t' => Subtype.ext (Lp.ext ((ae_sum_smul_eq hP hA t t').trans
      (ae_sum_smul_eq hP' hA t t').symm))
  have h2 := DFunLike.congr_fun ((hasFDerivAt_sum_smul hP hA t).unique
    (h1 ▸ hasFDerivAt_sum_smul hP' hA t)) s
  simpa using h2

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C₁ : ℝ≥0}
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}

namespace SolutionSpace

/-- **The linearised equation** does not depend on the description of the family. -/
theorem linearisation_eq (ht : IsTwist e q) (z : SolutionSpace he P A₀) :
    z.linearisation hP hN hA₀ ht hC₁ hd = z.linearisation hP' hN hA₀ ht hC₁ hd :=
  ContinuousLinearMap.ext fun x => (pathDeriv_apply hP ht _ hC₁ hd _ z.time x).trans
    ((congrArg (_ + ·) (hP.sum_fderiv_smul_eq hP' z.isSolution.isConnection z.time x.1)).trans
      (pathDeriv_apply hP' ht _ hC₁ hd _ z.time x).symm)

variable (hN hA₀ hC₁ hd) in
/-- **The linearised equation for fixed parameters.** -/
theorem isLinearization_linearisation (ht : IsTwist e q) (z : SolutionSpace he P A₀) :
    IsLinearization he (P z.time) z.form (z.linearisation hP hN hA₀ ht hC₁ hd ∘L .inr ℝ Λ _) := by
  have h1 : z.linearisation hP hN hA₀ ht hC₁ hd ∘L .inr ℝ Λ _ = sliceDeriv (P z.time) ht
      z.isSolution.isConnection (z.memLp_deformationPotential hN hA₀) hC₁ hd 0 := by
    ext x
    simp [linearisation, pathDeriv]
  exact h1 ▸ isLinearization_sliceDeriv _ _ _ _ _

variable [ht : Fact (IsTwist e q)] {ι κ'' Φ T : Type*} [Fintype κ''] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup T] [NormedSpace ℝ T] {C : Insertions e G ι κ'' Φ}
  {W : Λ → ι → κ'' → M → ℝ} {φ : Λ → ι → M → Φ} {a : T →L[ℝ] Λ} {x : ι → M}

variable {hP} in
/-- **Transverse insertions** do not depend on the description of the family. -/
theorem IsTransverse.of_path {z : SolutionSpace he P A₀}
    (h : z.IsTransverse hP hN hA₀ hC₁ hd C W φ a x) : z.IsTransverse hP' hN hA₀ hC₁ hd C W φ a x :=
  ⟨z.linearisation_eq hP hP' ht.out ▸ h.1, z.linearisation_eq hP hP' ht.out ▸ h.2⟩

end SolutionSpace

end FurtherProofs.PropertyP
