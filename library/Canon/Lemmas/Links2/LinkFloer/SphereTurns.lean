/-
Indices and multiplicities of the classes of discs of two great circles of the sphere.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex

/-!
# The classes of discs of two great circles

A class of discs between the generators of the two great circles has four turns, one for each
region.  Its Maslov index is their sum, and its multiplicity at a point of a region is the turn of
the region.

## Main result

* `Published2.LinkFloer.Sphere.exists_turns`
-/

open Set FloerAnalysis OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open FloerAnalysis.SpherePair
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace Published2.LinkFloer.Sphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- The turns of a class, for two families equal to the two circles. -/
theorem exists_turns_class {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = unitCircle) {p q : Fin 1 → OnePoint ℂ} {a b : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hp : p = pt a) (hq : q = pt b)
    (φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q)) :
    ∃ n : Fin 4 → ℤ, b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) ∧
      (∀ μ, IsMaslovIndex A B φ μ ↔ μ = ∑ i, n i) ∧
      ∀ (j : Fin 4) (v : ℂ) (m : ℤ), v.im ≠ 0 → ‖v‖ ≠ 1 → SameRegion (regionPoint j) v →
        IsClassMultiplicity A B (v : OnePoint ℂ) φ m → m = n j := by
  subst hA hB
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle p q).surjective φ
  induction ψ using Quot.ind with
  | _ u =>
    choose n hn using fun i => SphereMaslov.exists_turns (im_regionPoint_ne_zero i)
      (norm_regionPoint_ne_one i) u.2
    refine ⟨n, sub_eq_two_mul_turns u.2 ha hb hp hq hn, fun μ => ?_, fun j v m hr h1 hj hm => ?_⟩
    · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
        (FirstPower.symmDiffeomorph (OnePoint ℂ))
        (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ μ).trans
        (hasClassMaslovIndex_mk_iff u.2 hn μ)
    · exact eq_turns_of_hasClassMultiplicity u.2 hr h1 hj (hn j)
        ((ComplexTransport.hasClassMultiplicity_classEquiv_iff
          (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
          (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _ m).1 hm)

/-- The turns of a class of discs of the diagram.  They give the difference of the gradings `0` and
`-1` of its two generators, the index of the class and its multiplicities. -/
theorem exists_turns (x y : diagram.Generator)
    (φ : WhitneyClass (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y) :
    ∃ n : Fin 4 → ℤ, grade x - grade y = n 1 + n 2 - n 0 - n 3 ∧
      (∀ μ, IsMaslovIndex (range ∘ diagram.lower) (range ∘ diagram.upper) φ μ ↔ μ = ∑ i, n i) ∧
      ∀ (j : Fin 4) (v : ℂ) (m : ℤ), v.im ≠ 0 → ‖v‖ ≠ 1 → SameRegion (regionPoint j) v →
        IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper) (v : OnePoint ℂ) φ m →
          m = n j := by
  have key : ∀ (a b : ℝ) (n : Fin 4 → ℤ) (g h : ℤ), (a : ℝ) = 2 * g + 1 → (b : ℝ) = 2 * h + 1 →
      b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) → g - h = n 1 + n 2 - n 0 - n 3 := by
    intro a b n g h hg hh heq
    have h1 : ((g - h : ℤ) : ℝ) = ((n 1 + n 2 - n 0 - n 3 : ℤ) : ℝ) := by
      push_cast at heq ⊢
      linarith
    exact Int.cast_inj.1 h1
  rcases generator_cases x with rfl | rfl <;> rcases generator_cases y with rfl | rfl
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inl rfl) (Or.inl rfl) (p := pt 1) (q := pt 1) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_plus]) (by simp [grade_plus]) h, hr⟩
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inl rfl) (Or.inr rfl) (p := pt 1) (q := pt (-1)) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_plus]) (by simp [grade_minus]; norm_num) h, hr⟩
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inr rfl) (Or.inl rfl) (p := pt (-1)) (q := pt 1) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_minus]; norm_num) (by simp [grade_plus]) h, hr⟩
  · obtain ⟨n, h, hr⟩ := exists_turns_class curves_eq.1 curves_eq.2
      (Or.inr rfl) (Or.inr rfl) (p := pt (-1)) (q := pt (-1)) (by simp) (by simp) φ
    exact ⟨n, key _ _ n _ _ (by simp [grade_minus]; norm_num)
      (by simp [grade_minus]; norm_num) h, hr⟩

/-- The bigon `i` gives a class with multiplicity one in it and zero in the other regions. -/
theorem exists_bigon_class {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = unitCircle) (i : Fin 4) {p q : Fin 1 → OnePoint ℂ} (hp : p = pt (corner i))
    (hq : q = pt (-corner i)) :
    ∃ φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p) (SymmetricProductSpace.mk q),
      IsMaslovIndex A B φ 1 ∧ ∀ (j : Fin 4) (v : ℂ), v.im ≠ 0 → ‖v‖ ≠ 1 →
        SameRegion (regionPoint j) v →
          IsClassMultiplicity A B (v : OnePoint ℂ) φ (if j = i then 1 else 0) := by
  subst hA hB hp hq
  refine ⟨MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _
    (bigonClass i (isWhitneyDisk_bigon i)), ?_, fun j v hr h1 hj => ?_⟩
  · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ 1).2
      ((hasClassMaslovIndex_bigonClass_iff _ 1).2 rfl)
  · exact (ComplexTransport.hasClassMultiplicity_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _ _).2
      ((hasClassMultiplicity_bigonClass_iff _ hr h1 hj _).2 rfl)

/-- A bigon from the generator `1` to the generator `-1`, with multiplicity one in the region of
`-i / 2` and zero in the others. -/
theorem exists_class_plus_minus :
    ∃ φ : WhitneyClass (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper))
      (plus : SymmetricProductSpace diagram.Surface diagram.d) minus,
      IsMaslovIndex (range ∘ diagram.lower) (range ∘ diagram.upper) φ 1 ∧
        ∀ (j : Fin 4) (v : ℂ), v.im ≠ 0 → ‖v‖ ≠ 1 → SameRegion (regionPoint j) v →
          IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper) (v : OnePoint ℂ) φ
            (if j = 1 then 1 else 0) :=
  exists_bigon_class curves_eq.1 curves_eq.2 1 (p := pt 1) (q := pt (-1)) (by simp [corner])
    (by simp [corner])

end Published2.LinkFloer.Sphere
