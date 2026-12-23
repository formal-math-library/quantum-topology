/-
One-forms on a three-manifold with support in a twist box.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Multiples of the differential of the time

In a twist box every function with compact support gives a one-form on the manifold, the function
times the differential of the time of the box.

* `HalfTwist.IsTwistBox.exists_extend`: a function with compact support in the box as a function on
  the manifold.
* `HalfTwist.IsTwistBox.exists_form`: the form.
-/

open Set Function Filter Topology ContactClass GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ}
  {Φ : ℝ × ℂ → M} {ε : ℝ} {φ : ℝ × ℂ → ℝ} {K : Set (ℝ × ℂ)}

namespace IsTwistBox

variable (hΦ : IsTwistBox o s Φ ε)

include hΦ

/-- A compact part of the box is closed in the manifold. -/
theorem isClosed_image (hK : IsCompact K) (hKb : K ⊆ box ε) : IsClosed (Φ '' K) :=
  (hK.image_of_continuousOn fun p hp =>
    (hΦ.isLocalDiffeomorphAt p (hKb hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed

/-- A function with compact support in the box is the restriction of a function on the manifold that
vanishes elsewhere. -/
theorem exists_extend (hφ : ContDiff ℝ ∞ φ) (hK : IsCompact K) (hKb : K ⊆ box ε)
    (h0 : ∀ p ∉ K, φ p = 0) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ p ∈ box ε, f (Φ p) = φ p) ∧
      ∀ x ∉ Φ '' K, f x = 0 := by
  let f : M → ℝ := extend (fun p : box ε => Φ p) (fun p => φ p) 0
  have hval : ∀ p ∈ box ε, f (Φ p) = φ p := fun p hp =>
    hΦ.injOn.injective.extend_apply (fun p : box ε => φ p) 0 ⟨p, hp⟩
  have hzero : ∀ x ∉ Φ '' K, f x = 0 := fun x hx => by
    by_cases h : ∃ p : box ε, Φ p = x
    · obtain ⟨p, rfl⟩ := h
      exact (hval p p.2).trans (h0 p fun hp => hx (mem_image_of_mem Φ hp))
    · exact extend_apply' _ _ _ h
  refine ⟨f, fun x => ?_, hval, hzero⟩
  by_cases hx : x ∈ Φ '' K
  · obtain ⟨p, hp, rfl⟩ := hx
    have hloc := hΦ.isLocalDiffeomorphAt p (hKb hp)
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hloc.contMDiffAt
      (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective hφ.contMDiff.contMDiffAt ?_
    filter_upwards [(isOpen_box ε).mem_nhds (hKb hp)] with q hq
    exact hval q hq
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hΦ.isClosed_image hK hKb).isOpen_compl.mem_nhds hx] with y hy
    exact hzero y hy

omit [T2Space M] in
/-- The differential of a function in the box. -/
theorem differential_apply {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {p : ℝ × ℂ}
    (hp : p ∈ box ε) (h : f ∘ Φ =ᶠ[𝓝 p] φ) (v : ℝ × ℂ) :
    Manifold.differential (𝓡 3) f (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v] = fderiv ℝ φ p v := by
  have h1 := mfderiv_comp_apply p (hf.mdifferentiable (by simp) (Φ p))
    ((hΦ.isLocalDiffeomorphAt p hp).contMDiffAt.mdifferentiableAt (by simp)) v
  rw [h.mfderiv_eq, mfderiv_eq_fderiv] at h1
  rw [Manifold.differential_apply (hf.mdifferentiable (by simp) _)]
  exact h1.symm

/-- **A multiple of the differential of the time.**  A function with compact support in the box,
times the differential of the time, is a form on the manifold. -/
theorem exists_form (hφ : ContDiff ℝ ∞ φ) (hK : IsCompact K) (hKb : K ⊆ box ε)
    (h0 : ∀ p ∉ K, φ p = 0) :
    ∃ ρ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) ρ ∧
      (∀ x v, contactVolume ρ x v = 0) ∧
      (∀ x ∉ Φ '' K, ρ x = 0 ∧ Manifold.extDeriv (𝓡 3) ρ x = 0) ∧
      ∀ p ∈ K, (∀ v : ℝ × ℂ, ρ (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v] = φ p * v.1) ∧
        ∀ v w : ℝ × ℂ, Manifold.extDeriv (𝓡 3) ρ (Φ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v,
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p w] = fderiv ℝ φ p v * w.1 - fderiv ℝ φ p w * v.1 := by
  obtain ⟨K', hK', hKK', hKb'⟩ := exists_compact_between hK (isOpen_box ε) hKb
  obtain ⟨b, hb1, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℂ)
    (n := (⊤ : ℕ∞)) hK.isClosed hKK'
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b p * p.1 := b.contMDiff.contDiff.mul contDiff_fst
  obtain ⟨f, hf, hfΦ, hf0⟩ := hΦ.exists_extend hφ hK hKb h0
  obtain ⟨g, hg, hgΦ, -⟩ := hΦ.exists_extend hb hK' hKb' fun p hp => by rw [hb0 p hp, zero_mul]
  have hdg := Manifold.isSmoothForm_differential hg
  have hdd : Manifold.extDeriv (𝓡 3) (Manifold.differential (𝓡 3) g) = 0 :=
    Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm hg)
  have hext : ∀ x v w, Manifold.extDeriv (𝓡 3) (fun x => f x • Manifold.differential (𝓡 3) g x) x
      ![v, w] = Manifold.differential (𝓡 3) f x ![v] * Manifold.differential (𝓡 3) g x ![w] -
        Manifold.differential (𝓡 3) f x ![w] * Manifold.differential (𝓡 3) g x ![v] := by
    intro x v w
    rw [Manifold.extDeriv_fun_smul hf hdg, hdd]
    simp [Manifold.wedgeOne_apply_one]
  have hgd : ∀ p ∈ K, ∀ v : ℝ × ℂ, Manifold.differential (𝓡 3) g (Φ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v] = v.1 := fun p hp v => by
    rw [hΦ.differential_apply hg (hKb hp) (φ := Prod.fst), fderiv_fst]
    · rfl
    · filter_upwards [(isOpen_box ε).mem_nhds (hKb hp), eventually_nhdsSet_iff_forall.1 hb1 p hp]
        with q hq hq1
      rw [comp_apply, hgΦ q hq, hq1, one_mul]
  have hfd : ∀ p ∈ K, ∀ v : ℝ × ℂ, Manifold.differential (𝓡 3) f (Φ p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p v] = fderiv ℝ φ p v := fun p hp v => by
    refine hΦ.differential_apply hf (hKb hp) ?_ v
    filter_upwards [(isOpen_box ε).mem_nhds (hKb hp)] with q hq
    exact hfΦ q hq
  refine ⟨fun x => f x • Manifold.differential (𝓡 3) g x, hdg.fun_smul hf, fun x v => ?_,
    fun x hx => ⟨?_, ?_⟩, fun p hp => ⟨fun v => ?_, fun v w => ?_⟩⟩
  · rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl, contactVolume,
      Manifold.wedgeOne_apply_two]
    simp only [hext, ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul]
    ring
  · show f x • _ = _
    rw [hf0 x hx, zero_smul]
  · have h1 : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hΦ.isClosed_image hK hKb).isOpen_compl.mem_nhds hx] with y hy
      exact hf0 y hy
    have h2 : ∀ v, Manifold.differential (𝓡 3) f x ![v] = 0 := fun v => by
      rw [Manifold.differential_apply (hf.mdifferentiable (by simp) x), h1.mfderiv_eq,
        mfderiv_const]
      rfl
    ext v
    rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl, hext, h2, h2]
    simp
  · exact congrArg₂ (· * ·) (hfΦ p (hKb hp)) (hgd p hp v)
  · rw [hext, hgd p hp, hgd p hp, hfd p hp, hfd p hp]

end IsTwistBox

end FurtherProofs.ContactClass.HalfTwist
