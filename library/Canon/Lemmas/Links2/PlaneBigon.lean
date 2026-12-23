/-
The disks between the real axis and the unit circle in the first symmetric product of the plane.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.HeegaardFloer.BigonCount
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The bigon of the real axis and the unit circle

The real axis and the unit circle without the point `-i` meet in `-1` and `1` and bound one bigon,
the upper half of the unit disc.  The lemmas of `HeegaardFloer.PlaneModel` on its holomorphic disks
and on the indices and multiplicities of the classes are for the plane as a model of its first
symmetric product.  Here they are carried over to the symmetric product itself.
-/

open Complex HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Published2.PlaneBigon

/-- The real axis. -/
abbrev axis : Fin 1 → Set ℂ := fun _ => {z | z.im = 0}

/-- The unit circle without the point `-i`. -/
abbrev arc : Fin 1 → Set ℂ := fun _ => {z | ‖z‖ = 1 ∧ z ≠ -I}

/-- A point of the plane as a point of its first symmetric product. -/
abbrev point (z : ℂ) : SymmetricProductSpace ℂ 1 := CoefficientDiffeomorph.plane ω fun _ => z

/-- The complex structure of the first symmetric product of the plane. -/
abbrev structurePath : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- The classes of disks in the plane and in its first symmetric product. -/
abbrev classEquiv (x y : ℂ) :
    WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => y) ≃
      WhitneyClass (torus axis) (torus arc) (point x) (point y) :=
  MaslovTransport.classEquiv (CoefficientDiffeomorph.plane ω).toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axis arc _ _

/-- The class of the bigon. -/
abbrev bigon : WhitneyClass (torus axis) (torus arc) (point (-1)) (point 1) :=
  classEquiv _ _ bigonClass

/-- The points `-1` and `1` are common points of the two tori. -/
theorem point_mem {z : ℂ} (hz : z = -1 ∨ z = 1) : point z ∈ torus axis ∩ torus arc := by
  have h : (fun _ : Fin 1 => z) ∈ realAxisTorus ∩ puncturedCircleTorus := by
    rw [realAxisTorus_inter_puncturedCircleTorus]
    rcases hz with rfl | rfl <;> simp
  exact (ComplexTransport.generatorEquiv (CoefficientDiffeomorph.plane ω).toEquiv
    (CoefficientDiffeomorph.plane_apply ω) axis arc ⟨_, h⟩).2

/-- The bigon has multiplicity one at the points of the open upper half of the unit disc. -/
theorem isClassMultiplicity_bigon_iff {p : ℂ} (hp : ‖p‖ < 1) (hp' : 0 < p.im) (n : ℤ) :
    IsClassMultiplicity axis arc p bigon n ↔ n = 1 :=
  (ComplexTransport.hasClassMultiplicity_classEquiv_iff _ _ axis arc p bigonClass n).trans
    (hasClassMultiplicity_bigonClass_iff_of_im_pos hp hp')

/-- The bigon has multiplicity zero at the points of the open lower half of the unit disc. -/
theorem isClassMultiplicity_bigon_iff_of_im_neg {p : ℂ} (hp : ‖p‖ < 1) (hp' : p.im < 0) (n : ℤ) :
    IsClassMultiplicity axis arc p bigon n ↔ n = 0 :=
  (ComplexTransport.hasClassMultiplicity_classEquiv_iff _ _ axis arc p bigonClass n).trans
    (hasClassMultiplicity_bigonClass_iff_of_off (Or.inl ⟨hp, hp'⟩))

/-- The classes from `-1` to `1` have the Maslov index one and no other. -/
theorem isMaslovIndex_iff (φ : WhitneyClass (torus axis) (torus arc) (point (-1)) (point 1))
    (μ : ℤ) : IsMaslovIndex axis arc φ μ ↔ μ = 1 := by
  obtain ⟨φ, rfl⟩ := (classEquiv _ _).surjective φ
  exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) axis arc φ μ).trans (hasClassMaslovIndex_bigon_iff φ μ)

/-- The classes from `1` to `-1` have the Maslov index minus one and no other. -/
theorem isMaslovIndex_reversed_iff
    (φ : WhitneyClass (torus axis) (torus arc) (point 1) (point (-1))) (μ : ℤ) :
    IsMaslovIndex axis arc φ μ ↔ μ = -1 := by
  obtain ⟨φ, rfl⟩ := (classEquiv _ _).surjective φ
  exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) axis arc φ μ).trans
    (hasClassMaslovIndex_bigon_reversed_iff φ μ)

/-- There is one holomorphic disk in the class of the bigon, up to translation. -/
theorem ncard_unparametrizedModuli_bigon :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) structurePath (torus axis) (torus arc) (point (-1))
      (point 1) bigon).ncard = 1 :=
  (ComplexTransport.ncard_unparametrizedModuli_classEquiv (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) axis arc (ModuliTransport.intertwines_smul_I _) _ _
    bigonClass).trans ncard_unparametrizedModuli_bigonClass

/-- Every holomorphic disk from `-1` to `1` is in the class of the bigon. -/
theorem eq_bigon_of_mem {φ : WhitneyClass (torus axis) (torus arc) (point (-1)) (point 1)}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) structurePath (torus axis) (torus arc)
      (point (-1)) (point 1) φ) : φ = bigon := by
  obtain ⟨u, ⟨-, hu, rfl, hu'⟩, -⟩ := hO
  set e := (CoefficientDiffeomorph.plane ω).toHomeomorph
  have h₁ : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1)
      ((e.symm : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp u) :=
    MaslovTransport.isWhitneyDisk_comp _
      (MaslovTransport.mapsTo_symm_torus e (CoefficientDiffeomorph.plane_apply ω) axis)
      (MaslovTransport.mapsTo_symm_torus e (CoefficientDiffeomorph.plane_apply ω) arc)
      (e.symm_apply_apply _) (e.symm_apply_apply _) hu
  have h₂ := isTranslate_planeDisk_bigonDisk_of_isHolomorphicDisk h₁
    (ModuliTransport.isHolomorphicDisk_comp
      (ModuliTransport.intertwines_smul_I (CoefficientDiffeomorph.plane ω)).symm hu')
  have h₃ := congrArg (classEquiv (-1) 1)
    (h₂.whitneyClass_eq isWhitneyDisk_planeDisk_bigonDisk h₁)
  refine Eq.trans (congrArg (Quot.mk _) (Subtype.ext ?_)) h₃.symm
  exact ContinuousMap.ext fun z => (e.apply_symm_apply (u z)).symm

end Published2.PlaneBigon
