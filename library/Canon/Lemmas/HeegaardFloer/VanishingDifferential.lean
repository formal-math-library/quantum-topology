/-
Heegaard Floer complexes in which no class of Whitney disks has Maslov index one.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# Complexes with vanishing differential

When no class of Whitney disks between two generators has Maslov index one, no disk is counted:
the count of disks vanishes, and with it the differential of `CF⁻` and every differential
obtained by counting disks of Maslov index one.  This is the case on the diagram of genus zero,
for two lines in the plane, and whenever the tangent lines of the curves are not defined at a
generator.

When the differential vanishes and there is one generator, the homology is spanned by this
generator.

## Main results

* `HeegaardFloer.VanishingDifferential.diskCount_eq_zero`: no disk is counted.
* `HeegaardFloer.VanishingDifferential.minusDifferential_eq_zero`: the differential of `CF⁻`
  vanishes.
* `HeegaardFloer.VanishingDifferential.linearCombination_diskCount_eq_zero`: so does every
  differential over the field with two elements that counts disks of Maslov index one.
* `HeegaardFloer.VanishingDifferential.exists_cycle_of_unique`: the cycle that spans the
  homology of the zero differential on one generator.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

namespace VanishingDifferential

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S}
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- No disk from `x` to `y` is counted when no class from `x` to `y` has Maslov index one. -/
theorem diskCount_eq_zero {x y : X}
    (h : ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) x y, ¬ HasClassMaslovIndex q a b φ 1)
    (P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop) : diskCount q a b J x y P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  exact fun h' => h φ h'.1

/-- A differential over the field with two elements that counts disks of Maslov index one
vanishes when no class between two generators has Maslov index one. -/
theorem linearCombination_diskCount_eq_zero
    (h : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      ¬ HasClassMaslovIndex q a b φ 1)
    (P : ∀ x y : X, WhitneyClass (torus.model q a) (torus.model q b) x y → Prop) :
    Finsupp.linearCombination (ZMod 2) (fun x : ↥(torus.model q a ∩ torus.model q b) =>
      ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
        (diskCount q a b J (x : X) (y : X) (P x y))) = 0 := by
  have h0 : (fun x : ↥(torus.model q a ∩ torus.model q b) =>
      ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
        (diskCount q a b J (x : X) (y : X) (P x y))) = 0 := by
    funext x
    have : ∀ y : ↥(torus.model q a ∩ torus.model q b),
        diskCount q a b J (x : X) (y : X) (P x y) = 0 :=
      fun y => diskCount_eq_zero J (h x y) _
    simp [this]
  rw [h0, Finsupp.linearCombination_zero]

/-- The differential of `CF⁻` vanishes when no class between two generators has Maslov index
one. -/
theorem minusDifferential_eq_zero {l : ℕ}
    (h : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      ¬ HasClassMaslovIndex q a b φ 1) (w : Fin l → S) :
    minusDifferential.model q a b w J = 0 := by
  unfold minusDifferential.model
  have h0 : (fun x : ↥(torus.model q a ∩ torus.model q b) =>
      ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
        (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
          (diskCount q a b J (x : X) (y : X) fun φ =>
            (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
              ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i))) = 0 := by
    funext x
    have : ∀ (y : ↥(torus.model q a ∩ torus.model q b)) (k : Fin l →₀ ℕ),
        diskCount q a b J (x : X) (y : X) (fun φ =>
          (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i) = 0 :=
      fun y k => diskCount_eq_zero J (h x y) _
    simp [this]
  rw [h0, Finsupp.linearCombination_zero]

/-- For the zero differential on the space spanned by one generator of grading zero, the
generator is a cycle of grading zero that is not a boundary, and every cycle is zero or this
generator. -/
theorem exists_cycle_of_unique {G : Type*} [Unique G] {M : G → ℤ} (hM : M default = 0) :
    ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = 0},
      (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) c = 0 ∧
        c ∉ LinearMap.range (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) ∧
        ∀ c', (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) c' = 0 →
          c' ∈ LinearMap.range (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) ∨
            c' - c ∈ LinearMap.range (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) := by
  have hs : ∀ c : G →₀ ZMod 2, c = Finsupp.single default (c default) := fun c =>
    Finsupp.ext fun x => by rw [Unique.eq_default x, Finsupp.single_eq_same]
  refine ⟨Finsupp.single default 1, ?_, LinearMap.zero_apply _, ?_, fun c' _ => ?_⟩
  · rw [Finsupp.mem_supported]
    intro x _
    rw [Unique.eq_default x]
    exact hM
  · rintro ⟨e, he⟩
    rw [LinearMap.zero_apply] at he
    have := congrArg (fun c : G →₀ ZMod 2 => c default) he
    simp at this
  · by_cases h0 : c' default = 0
    · left
      rw [hs c', h0, Finsupp.single_zero]
      exact Submodule.zero_mem _
    · right
      have h1 : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      rw [hs c', h1 _ h0, sub_self]
      exact Submodule.zero_mem _

end VanishingDifferential

end HeegaardFloer
