import Canon.Lemmas.Surface.CircleImmersion
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Surface.SmoothLoop
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Have

/-!
# Loops on smooth surfaces

Facts about `Surface.IsSmoothLoop`, the image of a smooth embedding of the circle.

## Main statements

* `FurtherProofs.DInvariant.Surface.IsSmoothLoop.isSimpleClosedCurve`: a loop is a simple closed
  curve.
* `FurtherProofs.DInvariant.Surface.isSmoothLoop_range_of_periodic`,
  `FurtherProofs.DInvariant.Surface.IsSmoothLoop.exists_periodic`: the loops are the images of the
  smooth closed curves of period `2π` on the line with nowhere vanishing velocity that take the same
  value only at parameters differing by a multiple of `2π`.
* `FurtherProofs.DInvariant.Surface.IsSmoothLoop.image_diffeomorph`: diffeomorphisms carry loops
  to loops. -/

open scoped Manifold ContDiff

open Set Function

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [T2Space S] [IsManifold I ∞ S] [T2Space S'] [IsManifold I' ∞ S']

/-- A loop is a simple closed curve: a smooth embedding of the circle is a topological
embedding. -/
theorem IsSmoothLoop.isSimpleClosedCurve {C : Set S} (h : IsSmoothLoop I C) :
    IsSimpleClosedCurve C := by
  obtain ⟨γ, hsm, hinj, -, rfl⟩ := h
  exact ⟨γ, (hsm.continuous.isClosedEmbedding hinj).isEmbedding, rfl⟩

/-- The image of a smooth closed curve of period `2π` on the line, with nowhere vanishing
velocity, which takes the same value at two parameters only if they differ by a multiple of
`2π`, is a loop. -/
theorem isSmoothLoop_range_of_periodic {γ : ℝ → S} (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : Periodic γ (2 * Real.pi)) (hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    IsSmoothLoop I (range γ) := by
  obtain ⟨e, he, hd', hr, hexp⟩ := CircleImmersion.exists_of_periodic hsm hper hd
  refine ⟨e, he, fun z w hzw => ?_, hd', hr⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [hexp, hexp] at hzw
  obtain ⟨k, hk⟩ := hinj s t hzw
  exact Circle.exp_eq_exp.mpr ⟨k, le_antisymm (sub_le_iff_le_add'.1 hk.le)
      (le_sub_iff_add_le'.1 hk.ge)⟩

/-- Every loop is the image of a smooth closed curve of period `2π` on the line, with nowhere
vanishing velocity, which takes the same value at two parameters only if they differ by a
multiple of `2π`. -/
theorem IsSmoothLoop.exists_periodic {C : Set S} (h : IsSmoothLoop I C) :
    ∃ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ range γ = C := by
  obtain ⟨e, hsm, hinj, hd, rfl⟩ := h
  refine ⟨e ∘ Circle.exp, hsm.comp contMDiff_circleExp, Circle.periodic_exp.comp e,
    fun t => Manifold.mfderiv_comp_circleExp_ne_zero (hsm.mdifferentiableAt (by simp)) (hd _),
    fun s t hst => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hinj hst)
    exact ⟨m, sub_eq_iff_eq_add'.2 hm⟩
  · rw [range_comp, Circle.exp_surjective.range_eq, image_univ]

/-- A diffeomorphism carries loops to loops. -/
theorem IsSmoothLoop.image_diffeomorph {C : Set S} (h : IsSmoothLoop I C)
    (φ : S ≃ₘ^∞⟮I, I'⟯ S') : IsSmoothLoop I' (φ '' C) := by
  obtain ⟨γ, hsm, hinj, hd, rfl⟩ := h
  refine ⟨φ ∘ γ, φ.contMDiff.comp hsm, φ.injective.comp hinj, fun z => ?_, range_comp φ γ⟩
  have hφγ : MDifferentiableAt (𝓡 1) I' (φ ∘ γ) z :=
    (φ.contMDiff.comp hsm).mdifferentiableAt (by simp)
  have hsymm : MDifferentiableAt I' I φ.symm ((φ ∘ γ) z) :=
    φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hcomp : φ.symm ∘ (φ ∘ γ) = γ := by
    funext w
    simp
  have h1 := mfderiv_comp z hsymm hφγ
  rw [hcomp] at h1
  have h2 := hd z
  rw [h1] at h2
  exact Injective.of_comp (f := mfderiv I' I φ.symm ((φ ∘ γ) z)) h2

end General

/-! ### The plane -/

/-! ### The torus and the standard closed surfaces -/

/-- On the standard closed surface of genus `g`, the boundary circle of the `i`-th hole is a
loop. -/
theorem isSmoothLoop_range_holeLoop (g : ℕ) (i : Fin g) :
    IsSmoothLoop (𝓡 2) (range (holeLoop g i)) := by
  have hr := holeRadius_pos i
  have hpar : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (holeParam g i) := by
    have h1 : ContDiff ℝ ∞ fun w : ℂ =>
        (!₂[holeCentre g i + holeRadius g * w.re, holeRadius g * w.im, 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
      have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · change ContDiff ℝ ∞ fun w : ℂ => holeCentre g i + holeRadius g * w.re
        exact contDiff_const.add (contDiff_const.mul hre)
      · change ContDiff ℝ ∞ fun w : ℂ => holeRadius g * w.im
        exact contDiff_const.mul him
      · change ContDiff ℝ ∞ fun _ : ℂ => (0 : ℝ)
        exact contDiff_const
    exact h1.contMDiff.comp Manifold.contMDiff_circle_coe
  have hsm : ContMDiff (𝓡 1) (𝓡 2) ∞ (holeLoop g i) :=
    contMDiff_standard_of_comp_val g hpar
  refine ⟨holeLoop g i, hsm, holeLoop_injective g i, fun z => ?_, rfl⟩
  refine CircleImmersion.injective_mfderiv_of_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (φ := (Subtype.val : standard g → EuclideanSpace ℝ (Fin 3)))
    ((contMDiff_standard_val g).mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)) ?_
  have hφ : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      ((((q 0 - holeCentre g i) / holeRadius g : ℝ) : ℂ) +
        ((q 1 / holeRadius g : ℝ) : ℂ) * Complex.I) := by
    have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    exact (Complex.ofRealCLM.contDiff.comp ((h0.sub contDiff_const).div_const _)).add
      ((Complex.ofRealCLM.contDiff.comp (h1.div_const _)).mul contDiff_const)
  refine CircleImmersion.injective_mfderiv_of_comp (I' := 𝓘(ℝ, ℂ)) (γ := holeParam g i)
    (hφ.contMDiff.mdifferentiableAt (by simp)) (hpar.mdifferentiableAt (by simp)) ?_
  have hcomp : ((fun q : EuclideanSpace ℝ (Fin 3) =>
      ((((q 0 - holeCentre g i) / holeRadius g : ℝ) : ℂ) +
        ((q 1 / holeRadius g : ℝ) : ℂ) * Complex.I)) ∘ holeParam g i) =
      fun z : Circle => (z : ℂ) := by
    funext z
    apply Complex.ext
    · simp [holeParam, hr.ne']
    · simp [holeParam, hr.ne']
  rw [hcomp]
  exact CircleImmersion.injective_mfderiv_coe z

end FurtherProofs.DInvariant.Surface
