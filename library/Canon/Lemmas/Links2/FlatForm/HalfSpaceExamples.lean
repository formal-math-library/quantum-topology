/-
The objects for the tests of square integrable forms on hyperbolic 3-space.
-/
import Canon.Lemmas.Links2.FlatForm.HalfSpaceChart
import Canon.Published2.DifferentialForm.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.NumberTheory.Modular

/-!
# The standard representation, translations by integers and the indicator functions
-/

open Hyperbolic MeasureTheory
open scoped Manifold MatrixGroups

namespace Published2.FlatForm

attribute [local instance] halfSpaceChart

/-- The representation of `SL(2, ℂ)` on pairs of complex numbers, with the Euclidean norm. -/
noncomputable def standard :
    SL(2, ℂ) →* EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun g := (Matrix.toEuclideanCLM (𝕜 := ℂ) g.1).restrictScalars ℝ
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp

/-- The matrix of the translation by one. -/
noncomputable def unipotent : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ModularGroup.T

/-- The powers of the matrix of the translation by one. -/
theorem unipotent_zpow (n : ℤ) : (unipotent ^ n).1 = !![1, (n : ℂ); 0, 1] := by
  rw [unipotent, ← map_zpow]
  ext i j
  refine Eq.trans rfl ((congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => ((M i j : ℤ) : ℂ))
    (ModularGroup.coe_T_zpow n)).trans ?_)
  fin_cases i <;> fin_cases j <;> simp

/-- The powers of the translation by one are the translations by integers. -/
theorem unipotent_zpow_smul (n : ℤ) (x : UpperHalfSpace) :
    unipotent ^ n • x = UpperHalfSpace.mk (x.z + n) x.t x.t_pos := by
  refine UpperHalfSpace.ext ?_ ?_
  · change (poincareExtension _ x).z = _
    simp [poincareExtension, unipotent_zpow]
  · change (poincareExtension _ x).t = _
    simp [poincareExtension, unipotent_zpow]

/-- The points with real part between zero and one are a fundamental domain of the translations by
integers. -/
theorem isFundamentalDomain_unipotent : IsFundamentalDomain (Subgroup.zpowers unipotent)
    {x : UpperHalfSpace | x.z.re ∈ Set.Ico 0 1} := by
  refine IsFundamentalDomain.mk' ?_ fun x => ?_
  · have h : Measurable fun x : UpperHalfSpace => x.z.re :=
      (Complex.continuous_re.comp (continuous_fst.comp UpperHalfSpace.continuous_coords)).measurable
    exact (h measurableSet_Ico).nullMeasurableSet
  · have h1 : ∀ n : ℤ, (unipotent ^ n • x).z.re = x.z.re + n • (1 : ℝ) := fun n => by
      simp [unipotent_zpow_smul]
    obtain ⟨n, hn, hn'⟩ := existsUnique_add_zsmul_mem_Ico one_pos x.z.re 0
    rw [zero_add] at hn
    refine ⟨⟨unipotent ^ n, n, rfl⟩, ?_, ?_⟩
    · change (unipotent ^ n • x).z.re ∈ Set.Ico (0 : ℝ) 1
      rwa [h1]
    · rintro ⟨_, m, rfl⟩ hm
      have hm' : (unipotent ^ m • x).z.re ∈ Set.Ico (0 : ℝ) 1 := hm
      rw [h1] at hm'
      rw [hn' m (by simpa using hm')]

/-- The group of the matrices of the translations by Gaussian integers. -/
def gaussianTranslations : Subgroup SL(2, ℂ) where
  carrier := {g | ∃ m n : ℤ, g.1 = !![1, m + n * Complex.I; 0, 1]}
  one_mem' := ⟨0, 0, by simp [Matrix.one_fin_two]⟩
  mul_mem' := by
    rintro g h ⟨m, n, hg⟩ ⟨m', n', hh⟩
    refine ⟨m + m', n + n', (congrArg₂ (· * ·) hg hh).trans ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    ring
  inv_mem' := by
    rintro g ⟨m, n, hg⟩
    refine ⟨-m, -n, (Matrix.SpecialLinearGroup.coe_inv g).trans ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hg, Matrix.adjugate_fin_two]
    ring

/-- The matrix with rows `1, a` and `0, 1` is the translation by `a`. -/
theorem smul_of_eq {g : SL(2, ℂ)} {a : ℂ} (hg : g.1 = !![1, a; 0, 1]) (x : UpperHalfSpace) :
    g • x = UpperHalfSpace.mk (x.z + a) x.t x.t_pos := by
  refine UpperHalfSpace.ext ?_ ?_
  · change (poincareExtension _ x).z = _
    simp [poincareExtension, hg]
  · change (poincareExtension _ x).t = _
    simp [poincareExtension, hg]

/-- There are countably many translations by Gaussian integers. -/
theorem countable_gaussianTranslations : Countable gaussianTranslations :=
  Function.Surjective.countable (f := fun p : ℤ × ℤ =>
    (⟨⟨!![1, p.1 + p.2 * Complex.I; 0, 1], by simp⟩, p.1, p.2, rfl⟩ : gaussianTranslations))
      fun ⟨_, m, n, h⟩ => ⟨(m, n), Subtype.ext (Subtype.ext h.symm)⟩

/-- The points over the unit square are a fundamental domain of the translations by Gaussian
integers. -/
theorem isFundamentalDomain_gaussianTranslations : IsFundamentalDomain gaussianTranslations
    {x : UpperHalfSpace | x.z ∈ Set.Ico 0 1 ×ℂ Set.Ico 0 1} := by
  refine IsFundamentalDomain.mk' ?_ fun x => ?_
  · have h : Measurable fun x : UpperHalfSpace => x.z :=
      (continuous_fst.comp UpperHalfSpace.continuous_coords).measurable
    exact (h ((Complex.measurable_re measurableSet_Ico).inter
      (Complex.measurable_im measurableSet_Ico))).nullMeasurableSet
  · obtain ⟨m, hm, hm'⟩ := existsUnique_add_zsmul_mem_Ico one_pos x.z.re 0
    obtain ⟨n, hn, hn'⟩ := existsUnique_add_zsmul_mem_Ico one_pos x.z.im 0
    rw [zero_add] at hm hn
    have h : ∀ (g : gaussianTranslations) (k l : ℤ), g.1.1 = !![1, k + l * Complex.I; 0, 1] →
        (g • x ∈ {x : UpperHalfSpace | x.z ∈ Set.Ico 0 1 ×ℂ Set.Ico 0 1} ↔
          x.z.re + k • (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ x.z.im + l • (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1) :=
      fun g k l hg => by
        rw [Subgroup.smul_def, smul_of_eq hg]
        simp [Complex.mem_reProdIm]
    refine ⟨⟨⟨!![1, m + n * Complex.I; 0, 1], by simp⟩, m, n, rfl⟩, (h _ m n rfl).2 ⟨hm, hn⟩, ?_⟩
    rintro ⟨g, k, l, hg⟩ hx
    obtain ⟨h1, h2⟩ := (h _ k l hg).1 hx
    refine Subtype.ext (Subtype.ext ?_)
    rw [hg, hm' k (by simpa using h1), hn' l (by simpa using h2)]

/-- The indicator function of a measurable set is measurable as a differential form. -/
theorem aestronglyMeasurable_indicator {s : Set UpperHalfSpace} (hs : MeasurableSet s) :
    AEStronglyMeasurable (β := (ℂ × ℝ) [⋀^Fin 0]→L[ℝ] ℝ)
      (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) (s.indicator fun _ => (1 : ℝ))) := by
  have h : (DifferentialForm.ofFunction 𝓘(ℝ, ℂ × ℝ) (s.indicator fun _ => (1 : ℝ))) =
      s.indicator fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (ℂ × ℝ) (Fin 0) (1 : ℝ) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact congrArg (ContinuousAlternatingMap.constOfIsEmpty ℝ (ℂ × ℝ) (Fin 0))
        (Set.indicator_of_mem hx _)
    · rw [Set.indicator_of_notMem hx]
      ext v
      exact Set.indicator_of_notMem hx fun _ => (1 : ℝ)
  exact h ▸ aestronglyMeasurable_const.indicator hs

end Published2.FlatForm
