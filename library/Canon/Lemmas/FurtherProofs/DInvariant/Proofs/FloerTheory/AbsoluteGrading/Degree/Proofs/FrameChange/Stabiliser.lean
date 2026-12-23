import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Apart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.OrientedImage

/-!
# Diffeomorphisms that keep the standard circles

A diffeomorphism that fixes the disc of a model and carries every standard circle onto a standard
circle is the map of a symmetry: the changes of parameter lift to the line, continuously
differentiable and with a derivative without zeros.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isReparametrised`: two families with
  the same curves.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_symmetry`: the symmetry.
  -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {g g' : Fin d → Circle → S}

/-- **Two families of smooth curves with the same images** differ by a change of parameter. -/
theorem exists_isReparametrised (hg : IsCurveFamily g) (hg' : IsCurveFamily g')
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) (hsm' : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g' k))
    {ρ : Equiv.Perm (Fin d)} (hr : ∀ k, range (g' k) = range (g (ρ k))) :
    ∃ H, IsReparametrised g g' ρ H := by
  have : T2Space S := RiemannSurface.toT2Space
  suffices key : ∀ k, ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ x, deriv φ x ≠ 0) ∧
      ∀ x, g' k (Circle.exp x) = g (ρ k) (Circle.exp (φ x)) by
    choose H h₁ h₂ h₃ using key
    exact ⟨H, h₁, h₂, h₃⟩
  intro k
  set γ := fun x : ℝ => g (ρ k) (Circle.exp x)
  set γ' := fun x : ℝ => g' k (Circle.exp x)
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := (hsm _).comp contMDiff_circleExp
  have hγs' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ' := (hsm' _).comp contMDiff_circleExp
  obtain ⟨φ, hφ, hφγ⟩ := Knot.Link.exists_continuous_lift_of_range_subset
    (γ := γ) (γ' := γ') hγs.continuous
    (fun x => congrArg (g (ρ k)) (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]))
    (fun a b h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hg.injective _ h)
      exact ⟨m, by rw [hm]; ring⟩)
    hγs'.continuous (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu⟩ := (hr k).le (mem_range_self (Circle.exp t))
      obtain ⟨v, rfl⟩ := Circle.exp_surjective u
      exact ⟨v, hu⟩)
  have hd : ∀ x, velocity (g (ρ k)) (Circle.exp x) ≠ 0 := fun x => hg.velocity_ne_zero _ _
  have hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ x) := fun x => by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ x =
        ContinuousLinearMap.toSpanSingleton ℝ (velocity (g (ρ k)) (Circle.exp x)) := by
      rw [(hγs.mdifferentiable (by simp) x).mfderiv]
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
        PartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialHomeomorph,
        chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, CompTriple.comp_eq, comp_def, modelWithCornersSelf_coe, range_id,
        id_eq, fderivWithin_univ, γ]
      exact (hasDerivAt_velocity (hg.contMDiff (ρ k)) x).hasFDerivAt.fderiv
    rw [e]
    exact fun v w h => smul_left_injective ℝ (hd x) h
  have hφs : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun x => by
    obtain ⟨P, hP, hPe⟩ := Manifold.exists_localRetraction hγs (hinj (φ x))
    refine contMDiffAt_iff_contDiffAt.1 ?_
    refine (ContMDiffAt.comp_of_eq hP hγs'.contMDiffAt (hφγ x)).congr_of_eventuallyEq ?_
    filter_upwards [hφ.continuousAt.eventually hPe] with y hy
    simp only [comp_apply, hφγ y]
    rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id] at hy
    exact hy.symm
  refine ⟨φ, hφs.of_le (by simp), fun x h0 => hg'.velocity_ne_zero k (Circle.exp x) ?_, hφγ⟩
  have h₁ := hasDerivAt_velocity (hg'.contMDiff k) x
  have h₂ := (hasDerivAt_velocity (hg.contMDiff (ρ k)) (φ x)).scomp x
    ((hφs.differentiable (by simp)) x).hasDerivAt
  rw [h0, zero_smul] at h₂
  simp only [γ, γ'] at hφγ
  simp only [hφγ] at h₁
  exact h₁.unique h₂

namespace GradingModel

variable {n : ℕ} {M : GradingModel n}

/-- **A diffeomorphism that keeps the standard circles** is the map of a symmetry. -/
theorem exists_symmetry {h : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface} (hh : h ∈ M.fixedGroup)
    (hc : ∀ i, ∃ j, h '' range (M.circle i) = range (M.circle j)) :
    ∃ k : Symmetry M, k.map = h := by
  choose ρ hρ using hc
  have hinj : Injective ρ := fun i j e => by
    by_contra hij
    have himg : h '' range (M.circle i) = h '' range (M.circle j) := by rw [hρ, hρ, e]
    have hr : range (M.circle i) = range (M.circle j) := (Set.image_eq_image h.injective).1 himg
    exact disjoint_left.1 (M.circle_attaching.2.1 hij) (mem_range_self (1 : Circle))
      (show M.circle i 1 ∈ range (M.circle j) from hr ▸ mem_range_self _)
  obtain ⟨H, hH⟩ := exists_isReparametrised M.circle_attaching.isCurveFamily
    (M.isCurveFamily_movedCircle h) (fun k => (M.circle_attaching.1 k).contMDiff)
    (fun k => h.contMDiff.comp (M.circle_attaching.1 k).contMDiff)
    (ρ := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hinj))
    fun k => by rw [movedCircle, range_comp, hρ]; rfl
  exact ⟨⟨h, hh, _, H, hH⟩, rfl⟩

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
