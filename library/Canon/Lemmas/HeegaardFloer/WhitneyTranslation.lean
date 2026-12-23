/-
Whitney disks composed with the automorphisms of the disk that fix `i` and `-i`, and Whitney
disks for convex sets.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.Lemmas.HeegaardFloer.Translation
import Mathlib.Analysis.Convex.Basic

/-!
# Translates of Whitney disks

The automorphisms `τ_c : z ↦ (z - i c) / (1 + i c z)`, `|c| < 1`, of the closed unit disk fix `i`
and `-i` and preserve the two boundary arcs, so that `u ∘ τ_c` is a Whitney disk from `x` to `y`
whenever `u` is one.  The two disks are homotopic through Whitney disks, by the automorphisms
for `t c`, `0 ≤ t ≤ 1`, and hence lie in one class.

## Main results

* `HeegaardFloer.IsWhitneyDisk.comp_diskTranslation`: `u ∘ τ_c` is a Whitney disk.
* `HeegaardFloer.IsWhitneyDisk.homotopicWith_comp_diskTranslation`,
  `HeegaardFloer.IsWhitneyDisk.whitneyClass_mk_comp_diskTranslation`: it lies in the class of `u`.
* `HeegaardFloer.WhitneyClass.mk_eq_mk_iff`: two Whitney disks have the same class exactly when
  they are homotopic through Whitney disks.
* `HeegaardFloer.WhitneyClass.subsingleton_of_convex`: for two convex subsets of a topological
  vector space there is at most one class of Whitney disks from `x` to `y`.
-/

open Complex Metric

namespace HeegaardFloer

variable {X : Type*} [TopologicalSpace X]

/-- The composite of a Whitney disk from `x` to `y` with the automorphism
`z ↦ (z - i c) / (1 + i c z)` of the closed unit disk is a Whitney disk from `x` to `y`. -/
theorem IsWhitneyDisk.comp_diskTranslation {u : C(closedBall (0 : ℂ) 1, X)} {Tα Tβ : Set X}
    {x y : X} (hu : IsWhitneyDisk Tα Tβ x y u) {c : ℝ} (hc : |c| < 1) :
    IsWhitneyDisk Tα Tβ x y (u.comp (diskTranslation c hc)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hc2 : 0 ≤ 1 - c ^ 2 := by
    have := abs_lt.1 hc
    nlinarith
  refine ⟨fun z hz => h1 _ ?_, fun z hz => h2 _ ?_, fun z hz hre => h3 _ ?_ ?_,
    fun z hz hre => h4 _ ?_ ?_⟩
  · rw [coe_diskTranslation, hz, diskTranslationFun_neg_I hc]
  · rw [coe_diskTranslation, hz, diskTranslationFun_I hc]
  · rw [coe_diskTranslation]
    exact norm_diskTranslationFun_eq hc hz
  · rw [coe_diskTranslation, re_diskTranslationFun]
    exact mul_nonneg (div_nonneg hc2 (normSq_nonneg _)) hre
  · rw [coe_diskTranslation]
    exact norm_diskTranslationFun_eq hc hz
  · rw [coe_diskTranslation, re_diskTranslationFun]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc2 (normSq_nonneg _)) hre

/-- The composite of a Whitney disk from `x` to `y` with the automorphism
`z ↦ (z - i c) / (1 + i c z)` is homotopic to the disk through Whitney disks from `x` to `y`:
the automorphism is joined to the identity by those with `t c` in place of `c`, `0 ≤ t ≤ 1`. -/
theorem IsWhitneyDisk.homotopicWith_comp_diskTranslation {u : C(closedBall (0 : ℂ) 1, X)}
    {Tα Tβ : Set X} {x y : X} (hu : IsWhitneyDisk Tα Tβ x y u) {c : ℝ} (hc : |c| < 1) :
    ContinuousMap.HomotopicWith u (u.comp (diskTranslation c hc)) (IsWhitneyDisk Tα Tβ x y) := by
  refine ⟨{ toFun := fun p =>
              u (diskTranslation (p.1 * c) (abs_unitInterval_mul_lt hc p.1) p.2)
            continuous_toFun := u.continuous.comp (continuous_diskTranslation_mul hc)
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun t => hu.comp_diskTranslation (abs_unitInterval_mul_lt hc t) }⟩
  · have : diskTranslation (((0 : unitInterval) : ℝ) * c) (abs_unitInterval_mul_lt hc 0) z = z :=
      Subtype.ext (by simp [diskTranslationFun_zero])
    exact congrArg u this
  · have : diskTranslation (((1 : unitInterval) : ℝ) * c) (abs_unitInterval_mul_lt hc 1) z =
        diskTranslation c hc z :=
      Subtype.ext (by simp)
    exact congrArg u this

/-- The composite of a Whitney disk from `x` to `y` with the automorphism
`z ↦ (z - i c) / (1 + i c z)` lies in the class of the disk. -/
theorem IsWhitneyDisk.whitneyClass_mk_comp_diskTranslation {u : C(closedBall (0 : ℂ) 1, X)}
    {Tα Tβ : Set X} {x y : X} (hu : IsWhitneyDisk Tα Tβ x y u) {c : ℝ} (hc : |c| < 1) :
    (Quot.mk _ ⟨u.comp (diskTranslation c hc), hu.comp_diskTranslation hc⟩ :
      WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u, hu⟩ :=
  (Quot.sound (hu.homotopicWith_comp_diskTranslation hc)).symm

/-- Two Whitney disks from `x` to `y` give the same class exactly when they are homotopic through
Whitney disks from `x` to `y`: being homotopic through such disks is an equivalence relation. -/
theorem WhitneyClass.mk_eq_mk_iff {Tα Tβ : Set X} {x y : X}
    (u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v ↔
      ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyDisk Tα Tβ x y) := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel a b hab => exact hab
  | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For two convex subsets of a real topological vector space, any two Whitney disks from `x` to
`y` are homotopic through Whitney disks from `x` to `y`, along straight segments: there is at
most one class. -/
theorem WhitneyClass.subsingleton_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {Tα Tβ : Set E}
    (hα : Convex ℝ Tα) (hβ : Convex ℝ Tβ) (x y : E) : Subsingleton (WhitneyClass Tα Tβ x y) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with | _ u => ?_
  induction b using Quot.ind with | _ v => ?_
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := u
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := v
  refine Quot.sound ⟨{ toFun := fun p => ((1 : ℝ) - p.1) • u p.2 + (p.1 : ℝ) • v p.2
                       continuous_toFun := by fun_prop
                       map_zero_left := fun z => by simp
                       map_one_left := fun z => by simp
                       prop' := fun t => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
                         fun z hz hre => ?_⟩ }⟩
  · simp only [ContinuousMap.coe_mk]
    rw [hu1 z hz, hv1 z hz, ← add_smul, sub_add_cancel, one_smul]
  · simp only [ContinuousMap.coe_mk]
    rw [hu2 z hz, hv2 z hz, ← add_smul, sub_add_cancel, one_smul]
  · exact hα (hu3 z hz hre) (hv3 z hz hre) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  · exact hβ (hu4 z hz hre) (hv4 z hz hre) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

/-- The real axis of the complex plane is convex. -/
theorem convex_im_eq_zero : Convex ℝ {w : ℂ | w.im = 0} := by
  have : {w : ℂ | w.im = 0} = (LinearMap.ker Complex.imLm : Set ℂ) := by ext; simp
  rw [this]
  exact (LinearMap.ker Complex.imLm).convex

/-- The imaginary axis of the complex plane is convex. -/
theorem convex_re_eq_zero : Convex ℝ {w : ℂ | w.re = 0} := by
  have : {w : ℂ | w.re = 0} = (LinearMap.ker Complex.reLm : Set ℂ) := by ext; simp
  rw [this]
  exact (LinearMap.ker Complex.reLm).convex

end HeegaardFloer
