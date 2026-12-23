/-
Legendrian tori in the unit cotangent bundle of three-space: reparametrisation and isotopy.
-/
import Canon.KnotContact.LegendrianTorus
import Canon.Lemmas.Manifold.TorusMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Legendrian tori in `U*ℝ³`

The torus is compact, so a Legendrian embedding is an injective map with injective differentials.
Two parametrisations of one torus differ by a diffeomorphism of the source, and so Legendrian
isotopy is an equivalence relation on Legendrian tori.

## Main results

* `KnotContact.isLegendrianEmbedding_iff`: the criterion by injective differentials.
* `KnotContact.IsLegendrianEmbedding.comp`: a change of parameters.
* `KnotContact.IsLegendrianEmbedding.legendrianIsotopic`, `KnotContact.LegendrianIsotopic.symm`,
  `KnotContact.LegendrianIsotopic.trans`: isotopy is an equivalence relation.
-/

open Manifold Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace KnotContact

/-- The first component of a smooth map to `T*ℝ³` has the first component of the differential as
its differential. -/
theorem mfderiv_fst_apply {φ : Circle × Circle → Phase}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ) (x : Circle × Circle)
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Space) (fun y => (φ y).1) x v =
      (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x v).1 := by
  have h := mfderiv_comp x
    ((ContinuousLinearMap.fst ℝ Space Space).contMDiff (n := ∞) |>.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (x := x) (by simp))
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact DFunLike.congr_fun h v

/-- **Criterion.** The Legendrian embeddings are the injective smooth maps of the torus with
injective differentials whose values are unit covectors and whose differentials are killed by the
form `p dq`. -/
theorem isLegendrianEmbedding_iff {φ : Circle × Circle → Phase} :
    IsLegendrianEmbedding φ ↔
      ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ ∧ (∀ x, ‖(φ x).2‖ = 1) ∧
        Function.Injective φ ∧
        (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x)) ∧
        ∀ x v, ⟪(φ x).2,
          (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x v).1⟫ = 0 := by
  constructor
  · rintro ⟨h, hu, hl⟩
    obtain ⟨hs, hi, hd⟩ := isSmoothEmbedding_torus_iff.1 h
    exact ⟨hs, hu, hi, hd, fun x v => by rw [← mfderiv_fst_apply hs]; exact hl x v⟩
  · rintro ⟨hs, hu, hi, hd, hl⟩
    exact ⟨isSmoothEmbedding_torus_iff.2 ⟨hs, hi, hd⟩, hu,
      fun x v => by rw [mfderiv_fst_apply hs]; exact hl x v⟩

/-- A Legendrian embedding composed with an injective smooth map of the torus with injective
differentials is one. -/
theorem IsLegendrianEmbedding.comp {φ : Circle × Circle → Phase} (hφ : IsLegendrianEmbedding φ)
    {σ : Circle × Circle → Circle × Circle}
    (hσ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ) (hinj : Function.Injective σ)
    (hd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x)) :
    IsLegendrianEmbedding (φ ∘ σ) := by
  obtain ⟨hs, hu, hi, him, hl⟩ := isLegendrianEmbedding_iff.1 hφ
  have hchain : ∀ x, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (φ ∘ σ) x =
      (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ (σ x)).comp
        (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x) := fun x =>
    mfderiv_comp x ((hs _).mdifferentiableAt (by simp)) ((hσ x).mdifferentiableAt (by simp))
  refine isLegendrianEmbedding_iff.2 ⟨hs.comp hσ, fun x => hu (σ x), hi.comp hinj, fun x => ?_,
    fun x v => ?_⟩
  · rw [hchain]
    exact (him (σ x)).comp (hd x)
  · rw [hchain]
    exact hl (σ x) _

/-- Of two Legendrian embeddings with the same image, one is the other composed with a smooth
bijection of the torus with injective differentials. -/
theorem IsLegendrianEmbedding.exists_reparametrisation {φ ψ : Circle × Circle → Phase}
    (hφ : IsLegendrianEmbedding φ) (hψ : IsLegendrianEmbedding ψ) (h : range ψ = range φ) :
    ∃ σ : Circle × Circle → Circle × Circle,
      ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ ∧ φ ∘ σ = ψ ∧ Function.Bijective σ ∧
        ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) σ x) := by
  obtain ⟨hψs, -, hψi, hψd, -⟩ := isLegendrianEmbedding_iff.1 hψ
  have hmem : ∀ x, ∃ y, φ y = ψ x := fun x => by
    rw [← mem_range, ← h]
    exact mem_range_self x
  choose σ hσ using hmem
  have hcomp : φ ∘ σ = ψ := funext hσ
  have hcont : Continuous σ := by
    rw [hφ.isSmoothEmbedding.isEmbedding.continuous_iff, hcomp]
    exact hψs.continuous
  have hsm : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ σ := fun x =>
    (ContMDiffAt.iff_comp_isImmersionAt (hφ.isSmoothEmbedding.isImmersion.isImmersionAt (σ x))).2
      ⟨hcont.continuousAt, hcomp ▸ hψs x⟩
  refine ⟨σ, hsm, hcomp, ⟨fun a b hab => hψi (by rw [← hσ, ← hσ, hab]), fun y => ?_⟩,
    fun x => ?_⟩
  · obtain ⟨x, hx⟩ : φ y ∈ range ψ := h ▸ mem_range_self y
    exact ⟨x, hφ.isSmoothEmbedding.isEmbedding.injective (by rw [hσ, hx])⟩
  · have hd := hψd x
    rw [← hcomp, mfderiv_comp x ((hφ.isSmoothEmbedding.contMDiff _).mdifferentiableAt (by simp))
      ((hsm x).mdifferentiableAt (by simp))] at hd
    exact Function.Injective.of_comp hd

/-- A Legendrian torus is Legendrian isotopic to itself. -/
theorem IsLegendrianEmbedding.legendrianIsotopic {φ : Circle × Circle → Phase}
    (hφ : IsLegendrianEmbedding φ) : LegendrianIsotopic (range φ) (range φ) :=
  ⟨fun _ => φ, hφ.isSmoothEmbedding.contMDiff.comp contMDiff_snd, fun _ => hφ, rfl, rfl⟩

/-- Legendrian isotopy is symmetric. -/
theorem LegendrianIsotopic.symm {Λ Λ' : Set Phase} (h : LegendrianIsotopic Λ Λ') :
    LegendrianIsotopic Λ' Λ := by
  obtain ⟨Φ, hs, hL, h0, h1⟩ := h
  refine ⟨fun t => Φ (1 - t), ?_, fun t => hL _, by simpa using h1, by simpa using h0⟩
  exact hs.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd)

/-- Legendrian isotopy of tori is transitive. -/
theorem LegendrianIsotopic.trans {A B C : Set Phase} (h : LegendrianIsotopic A B)
    (h' : LegendrianIsotopic B C) : LegendrianIsotopic A C := by
  obtain ⟨Φ, hΦ, hΦL, hΦ0, hΦ1⟩ := h
  obtain ⟨Ψ, hΨ, hΨL, hΨ0, hΨ1⟩ := h'
  obtain ⟨σ, hσ, hcomp, hbij, hd⟩ :=
    (hΦL 1).exists_reparametrisation (hΨL 0) (hΨ0.trans hΦ1.symm)
  have glue : ∀ u : ℝ, 1 / 3 ≤ u → u ≤ 2 / 3 → ∀ x,
      Φ (Real.smoothTransition (3 * u)) (σ x) = Ψ (Real.smoothTransition (3 * u - 2)) x := by
    intro u h1 h2 x
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), ← hcomp]
    rfl
  refine ⟨fun u x => if u < 1 / 2 then Φ (Real.smoothTransition (3 * u)) (σ x)
    else Ψ (Real.smoothTransition (3 * u - 2)) x, fun p => ?_, fun u => ?_, ?_, ?_⟩
  · have hA : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hB : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    rcases lt_or_ge p.1 (1 / 2) with hp | hp
    · refine (hΦ.comp ((hA.contMDiff.comp contMDiff_fst).prodMk (hσ.comp contMDiff_snd))
        |>.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt
        (continuousAt_const (y := (1 / 2 : ℝ))) hp] with q hq
      simp only [Function.uncurry, if_pos hq, Function.comp_apply]
    · refine (hΨ.comp ((hB.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
        |>.contMDiffAt (x := p)).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_const (y := (1 / 3 : ℝ))).eventually_lt
        continuous_fst.continuousAt (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      rcases lt_or_ge q.1 (1 / 2) with hq' | hq'
      · simp only [Function.uncurry, if_pos hq', Function.comp_apply]
        exact glue q.1 hq.le (by linarith) q.2
      · simp only [Function.uncurry, if_neg hq'.not_gt, Function.comp_apply]
  · by_cases hu : u < 1 / 2
    · simp only [if_pos hu]
      exact (hΦL _).comp hσ hbij.1 hd
    · simp only [if_neg hu]
      exact hΨL _
  · simp only [if_pos (show (0 : ℝ) < 1 / 2 by norm_num), mul_zero, Real.smoothTransition.zero]
    exact (hbij.2.range_comp (Φ 0)).trans hΦ0
  · simp only [if_neg (show ¬ (1 : ℝ) < 1 / 2 by norm_num), show (3 : ℝ) * 1 - 2 = 1 by norm_num,
      Real.smoothTransition.one]
    exact hΨ1

end KnotContact
