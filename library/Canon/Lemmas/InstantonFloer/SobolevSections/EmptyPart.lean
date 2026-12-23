/-
Framings of operators on the sections over the empty part of the cylinder.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderSpaces
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings

/-!
# Sections over the empty part of the cylinder

Over the empty part there is one section, zero.  So a border is a framing exactly when its vectors
and functions are zero and its matrix is invertible, for each operator, and the relative sign of two
framings does not depend on the weight.

## Main results

* `SingularInstanton.isFraming_empty_iff`: the framings.
* `SingularInstanton.hasSteadySigns_empty`: their relative signs do not depend on the weight.
-/

open scoped Quaternion Topology
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton

variable (G : Gram)

theorem isQuadratic_cylinderData_empty :
    (cylinderData ∅ G).IsQuadratic (cylinderData ∅ G).norm :=
  isQuadratic_cylinderData (U := ∅) isOpen_empty (Set.empty_inter _).symm
    (fun _ _ _ h => h.elim) fun _ h => h.elim

theorem squareIntegrable_empty (ε : ℝ) :
    (cylinderData ∅ G).squareIntegrable (cylinderData ∅ G).norm ε = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨(isQuadratic_cylinderData_empty G).zero_mem ε, fun u hu => ?_⟩
  refine AEEqFun.ext ?_
  filter_upwards [hu.1, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p h1 h2
  rw [h1.2.2 fun h => h.elim, h2]
  rfl

theorem testSections_empty : (cylinderData ∅ G).testSections = {0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨contDiffOn_const, fun _ => contDiffOn_const,
    fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅, isCompact_empty, fun _ h => h.elim,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩, fun φ ⟨_, _, _, K, _, hK, h0⟩ => ?_⟩
  have h : ∀ t x, (φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0 := fun t x => h0 t x fun h => hK _ h
  exact funext fun t => Prod.ext (funext fun x => (h t x).1)
    (funext fun a => funext fun x => (h t x).2 a)

theorem testForms_empty : (cylinderData ∅ G).testForms = {fun _ => 0} := by
  rw [SobolevData.testForms, testSections_empty, Set.image_singleton]
  simp [funext_iff, integralAgainst, valueAt]

theorem forms_empty : (cylinderData ∅ G).forms = {fun _ => 0} := by
  simp [SobolevData.forms, testForms_empty]

variable {G} {D : PairPath → PairPath} (hD : D 0 = 0)
include hD

theorem domain_empty (ε : ℝ) : (cylinderData ∅ G).domain D ε = {0} := by
  have hN := isQuadratic_cylinderData_empty G
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨0, SobolevData.isImage_zero_of_map_zero hN hN hD ε⟩, fun u ⟨_, hu, _⟩ => ?_⟩
  rwa [squareIntegrable_empty] at hu

theorem extend_empty (ε : ℝ) : (cylinderData ∅ G).extend D ε = fun _ => 0 := by
  have hN := isQuadratic_cylinderData_empty G
  funext u
  by_cases hu : u ∈ (cylinderData ∅ G).domain D ε
  · rw [domain_empty hD] at hu
    rw [show u = 0 from hu, SobolevData.extend_zero hN hN hD]
  · rw [SobolevData.extend, dif_neg fun h => hu ⟨_, h.choose_spec.1⟩]

/-- Each operator with the value zero at zero is closable. -/
theorem isClosable_empty : (cylinderData ∅ G).IsClosable D where
  map_add_smul := by
    rw [testSections_empty]
    rintro _ rfl _ rfl c
    simp [hD]
  measurable := by
    rw [testSections_empty]
    rintro _ rfl
    rw [hD, valueAt_zero]
    exact aestronglyMeasurable_zero
  supported := by
    rw [testSections_empty]
    rintro _ rfl _ _
    rw [hD]
    rfl
  eq_zero_of_isImage ε w hw := by
    have h := hw.2.1
    rwa [SobolevData.values, show (cylinderData ∅ G).valueNorm = (cylinderData ∅ G).norm from rfl,
      squareIntegrable_empty] at h

/-- The relative signs of framings do not depend on the weight. -/
theorem hasSteadySigns_empty : (cylinderData ∅ G).HasSteadySigns D := fun {b b'} _ _ =>
  ⟨relSign (fun _ => 0) {0} {0} {fun _ => 0} (classBorder b) (classBorder b'),
    Eventually.of_forall fun ε => by
      rw [extend_empty hD, domain_empty hD, forms_empty, SobolevData.values,
        show (cylinderData ∅ G).valueNorm = (cylinderData ∅ G).norm from rfl,
        squareIntegrable_empty]⟩

/-- A border is a framing exactly when its vectors and functions are zero and its matrix is
invertible. -/
theorem isFraming_empty_iff {b : Border PairPath PairPath} :
    (cylinderData ∅ G).IsFraming D b ↔
      b.ψ = 0 ∧ b.Q = 0 ∧ Function.Bijective b.M.mulVec := by
  have hT : (cylinderData ∅ G).IsTestBorder b ↔ b.ψ = 0 ∧ b.Q = 0 := by
    simp only [SobolevData.IsTestBorder, testSections_empty, testForms_empty,
      Set.mem_singleton_iff, funext_iff, Pi.zero_apply]
    exact and_congr_right fun _ => forall_comm
  rw [SobolevData.IsFraming, hT, and_assoc]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have key : ∀ ε, (classBorder b).IsFraming ((cylinderData ∅ G).extend D ε)
      ((cylinderData ∅ G).domain D ε) ((cylinderData ∅ G).values ε) (cylinderData ∅ G).forms ↔
        Function.Bijective b.M.mulVec := by
    intro ε
    rw [extend_empty hD, domain_empty hD, forms_empty, SobolevData.values,
      show (cylinderData ∅ G).valueNorm = (cylinderData ∅ G).norm from rfl,
      squareIntegrable_empty]
    have hψ : (classBorder b).ψ = 0 := funext fun j => by
      show toClass (b.ψ j) = 0
      rw [h1]
      exact toClass_zero
    have hQ : (classBorder b).Q = 0 := funext fun u => by
      show b.Q (ofClass u) = 0
      rw [h2]
      rfl
    have he : ∀ (u : SectionClass) (p : Fin b.m → ℝ) (y : Fin b.n → ℝ),
        Border.extend (fun _ => 0) (0 : Fin b.m → SectionClass) 0 b.M (u, p) = (0, y) ↔
          b.M.mulVec p = y := fun u p y => by simp [Border.extend]
    rw [Border.IsFraming, hψ, hQ, Function.bijective_iff_existsUnique]
    refine ⟨fun h y => ?_, fun h => ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ => (add_zero _).symm,
      fun _ _ _ => (smul_zero _).symm, ?_⟩⟩
    · obtain ⟨⟨u, p⟩, ⟨hu, hp⟩, hu'⟩ := h.2.2.2.2 0 rfl y
      exact ⟨p, (he u p y).1 hp, fun q hq => congrArg Prod.snd (hu' (0, q) ⟨rfl, (he 0 q y).2 hq⟩)⟩
    · rintro f rfl y
      obtain ⟨p, hp, hp'⟩ := h y
      exact ⟨(0, p), ⟨rfl, (he 0 p y).2 hp⟩, fun ⟨u, q⟩ ⟨hu, hq⟩ =>
        Prod.ext hu (hp' q ((he u q y).1 hq))⟩
  simp only [key]
  exact eventually_const

end SingularInstanton
