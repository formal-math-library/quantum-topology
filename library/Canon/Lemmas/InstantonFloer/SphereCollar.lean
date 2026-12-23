/-
The unit sphere of three-space with its radial collar, and the sphere around a line.
-/
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The radial collar of the two-sphere

The unit sphere of `ℝ³` is locally a plane and has the collar `(x, t) ↦ exp t • x`.  Carried to
`ℝ × ℂ` it is the sphere that the line `ℝ × 0` meets in two points, along lines of the collar.

## Main results

* `InstantonFloer.exists_isOpenEmbedding_sphere`, `InstantonFloer.isOpenEmbedding_sphereCollar`
* `InstantonFloer.lineSphere_spec`: the sphere of `ℝ × ℂ` about the origin.
-/

open Topology Set
open scoped Manifold

noncomputable section

namespace InstantonFloer

/-- The radial collar of the unit sphere. -/
def sphereCollar (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))

/-- The sphere is locally a plane. -/
theorem exists_isOpenEmbedding_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsOpenEmbedding φ ∧ x ∈ range φ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨(stereographic' 2 (-x)).symm, (stereographic' 2 (-x)).symm.isOpenEmbedding
    (by simp), stereographic' 2 (-x) x, (stereographic' 2 (-x)).left_inv ?_⟩
  simpa using ne_neg_of_mem_unit_sphere ℝ x

/-- The radial collar is an open embedding. -/
theorem isOpenEmbedding_sphereCollar : IsOpenEmbedding sphereCollar := by
  have h := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm.isOpenEmbedding.comp
      ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)
  have hc : sphereCollar = Subtype.val ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm
      ∘ ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph) := by
    funext q
    simp [sphereCollar, homeomorphUnitSphereProd_symm_apply_coe, Real.coe_expOrderIso_apply]
  rw [hc]
  exact h

/-- Three-space as `ℝ × ℂ`. -/
def spaceLine : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, ⟨v 1, v 2⟩)
      invFun := fun q => !₂[q.1, q.2.re, q.2.im]
      map_add' := fun v w => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun r v => by simp [Prod.ext_iff, Complex.ext_iff]
      left_inv := fun v => by
        ext i
        fin_cases i <;> simp
      right_inv := fun q => by simp }

theorem spaceLine_apply (v : EuclideanSpace ℝ (Fin 3)) : spaceLine v = (v 0, ⟨v 1, v 2⟩) := rfl

/-- The sphere of `ℝ × ℂ` about the origin. -/
def lineSphere : Set (ℝ × ℂ) := spaceLine '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The sphere about the origin is a compact orientable surface with a collar along whose lines
the line `ℝ × 0` passes, through exactly two of its points. -/
theorem lineSphere_spec :
    IsCompact lineSphere ∧ Nonempty (TopManifold.ROrientation ℤ 2 lineSphere) ∧
      (∀ x : lineSphere, ∃ φ : EuclideanSpace ℝ (Fin 2) → lineSphere,
        IsOpenEmbedding φ ∧ x ∈ range φ) ∧
      ∃ (F : Finset lineSphere) (c : lineSphere × ℝ → ℝ × ℂ), F.card = 2 ∧ IsOpenEmbedding c ∧
        (∀ x, c (x, 0) = x) ∧ c ⁻¹' {q | q.2 = 0} = (F : Set lineSphere) ×ˢ univ := by
  classical
  let σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ lineSphere :=
    spaceLine.toHomeomorph.image _
  refine ⟨(isCompact_sphere 0 1).image spaceLine.continuous,
    nonempty_rOrientation_of_homeomorph σ.symm nonempty_rOrientation_sphere, fun x => ?_, ?_⟩
  · obtain ⟨φ, hφ, u, hu⟩ := exists_isOpenEmbedding_sphere (σ.symm x)
    exact ⟨σ ∘ φ, σ.isOpenEmbedding.comp hφ, u, by simp [hu]⟩
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hval : ∀ y, (σ y : ℝ × ℂ) = spaceLine y := fun _ => rfl
  refine ⟨{σ p, σ (-p)}, fun q => spaceLine (sphereCollar (σ.symm q.1, q.2)), ?_, ?_,
    fun x => ?_, ?_⟩
  · refine Finset.card_pair fun h => ?_
    have := congrArg (fun y : lineSphere => (y : ℝ × ℂ).1) h
    simp [hval, spaceLine_apply, p] at this
    norm_num at this
  · exact spaceLine.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_sphereCollar.comp
      (σ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  · obtain ⟨y, rfl⟩ := σ.surjective x
    simp [sphereCollar, hval]
  · ext ⟨x, t⟩
    obtain ⟨y, rfl⟩ := σ.surjective x
    simp only [mem_preimage, Homeomorph.symm_apply_apply, mem_ofPred_eq, mem_prod,
      Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff, mem_univ,
      and_true, sphereCollar, map_smul, Prod.smul_snd, smul_eq_zero, (Real.exp_pos t).ne',
      false_or, EmbeddingLike.apply_eq_iff_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg Complex.re h
      have h2 : (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im h
      have hn := EuclideanSpace.norm_sq_eq (y : EuclideanSpace ℝ (Fin 3))
      simp [Fin.sum_univ_three, h1, h2] at hn
      rcases sq_eq_one_iff.1 hn.symm with h0 | h0
      · exact Or.inl (Subtype.ext (by ext i; fin_cases i <;> simp [p, h0, h1, h2]))
      · exact Or.inr (Subtype.ext (by ext i; fin_cases i <;> simp [p, h0, h1, h2]))
    · rcases h with rfl | rfl <;> simp [spaceLine_apply, p, Complex.ext_iff]

end InstantonFloer
