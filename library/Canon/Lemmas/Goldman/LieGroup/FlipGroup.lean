import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The group of the isometries of the line

`ℝ ⋊ ℤˣ` as a Lie group with two components.  Its Lie algebra is one-dimensional, hence abelian,
and the reflection acts on it by `-1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Goldman.FlipGroup

/-- The trivial model space. -/
abbrev E₀ : Type := EuclideanSpace ℝ (Fin 0)

/-- The isometries `t ↦ e t + x` of the line, as the pairs `(x, e)`. -/
def Flip : Type := ℝ × ℤˣ

/-- The reflection in the origin. -/
def reflection : Flip := ((0 : ℝ), (-1 : ℤˣ))

instance : Group Flip where
  mul a b := (a.1 + ((a.2 : ℤ) : ℝ) * b.1, a.2 * b.2)
  one := ((0 : ℝ), (1 : ℤˣ))
  inv a := (-(((a.2 : ℤ) : ℝ) * a.1), a.2)
  mul_assoc a b c := by
    refine Prod.ext ?_ (mul_assoc a.2 b.2 c.2)
    show a.1 + _ * b.1 + (((a.2 * b.2 : ℤˣ) : ℤ) : ℝ) * c.1 = a.1 + _ * (b.1 + _ * c.1)
    push_cast
    ring
  one_mul a := Prod.ext (show (0 : ℝ) + (((1 : ℤˣ) : ℤ) : ℝ) * a.1 = a.1 by simp) (one_mul a.2)
  mul_one a := Prod.ext (show a.1 + ((a.2 : ℤ) : ℝ) * 0 = a.1 by simp) (mul_one a.2)
  inv_mul_cancel a := Prod.ext
    (show -(((a.2 : ℤ) : ℝ) * a.1) + ((a.2 : ℤ) : ℝ) * a.1 = 0 by ring)
    (Int.units_mul_self a.2)

theorem mul_def (a b : Flip) :
    a * b = ((a.1 + ((a.2 : ℤ) : ℝ) * b.1, a.2 * b.2) : ℝ × ℤˣ) := rfl

instance : TopologicalSpace Flip := inferInstanceAs (TopologicalSpace (ℝ × ℤˣ))

/-- The model space of `ℤˣ` is one point. -/
abbrev uniqueModel : Unique E₀ := uniqueOfSubsingleton 0

instance : ChartedSpace (ModelProd ℝ E₀) Flip :=
  letI : Unique E₀ := uniqueModel
  letI : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  inferInstanceAs (ChartedSpace (ModelProd ℝ E₀) (ℝ × ℤˣ))

instance : IsManifold ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) ∞ Flip :=
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold 𝓘(ℝ, E₀) ∞ ℤˣ := IsManifold.of_discreteTopology _
  inferInstanceAs (IsManifold ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) ∞ (ℝ × ℤˣ))

instance : LieGroup ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) ∞ Flip := by
  let I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  have hx : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a : Flip => a.1 := contMDiff_fst
  have he : ContMDiff I 𝓘(ℝ, E₀) ∞ fun a : Flip => a.2 := contMDiff_snd
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a : Flip => ((a.2 : ℤ) : ℝ) :=
    (contMDiff_of_discreteTopology (f := fun e : ℤˣ => ((e : ℤ) : ℝ))).comp he
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have h1 : ContMDiff (I.prod I) I ∞ fun p : Flip × Flip =>
        ((p.1.1 + ((p.1.2 : ℤ) : ℝ) * p.2.1, p.1.2 * p.2.2) : ℝ × ℤˣ) :=
      (((hx.comp contMDiff_fst).add ((hs.comp contMDiff_fst).mul (hx.comp contMDiff_snd)))).prodMk
        ((contMDiff_of_discreteTopology (I := (𝓘(ℝ, E₀)).prod 𝓘(ℝ, E₀))
          (f := fun q : ℤˣ × ℤˣ => q.1 * q.2)).comp
          ((he.comp contMDiff_fst).prodMk (he.comp contMDiff_snd)))
    exact h1
  · exact ((hs.mul hx).neg).prodMk he

instance : LieGroup ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) (minSmoothness ℝ 3) Flip :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

/-- The Lie algebra of the group. -/
abbrev lieAlgebra : Type := GroupLieAlgebra ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) Flip

/-- The unit vector of the Lie algebra. -/
def basisVector : lieAlgebra := ((1 : ℝ), (0 : E₀))

theorem eq_smul_basisVector (X : lieAlgebra) : X = (@id (ℝ × E₀) X).1 • basisVector :=
  Prod.ext (show (@id (ℝ × E₀) X).1 = _ * (1 : ℝ) by simp)
    (Subsingleton.elim (α := E₀) _ _)

/-- The Lie algebra is abelian. -/
theorem lie_eq_zero (X Y : lieAlgebra) : ⁅X, Y⁆ = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, X = c • basisVector := ⟨_, eq_smul_basisVector X⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℝ, Y = d • basisVector := ⟨_, eq_smul_basisVector Y⟩
  exact (smul_lie c basisVector (d • basisVector)).trans (by rw [lie_smul, lie_self, smul_zero, smul_zero])

/-- The differential at `1` of the conjugation by the reflection moves the unit vector. -/
theorem mfderiv_conj_reflection_ne :
    mfderiv ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀))
      (fun a : Flip => reflection * a * reflection⁻¹) 1 basisVector ≠ basisVector := by
  intro h
  let I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  have hf : (fun a : Flip => (reflection * a * reflection⁻¹).1) = fun a => -a.1 := funext fun a => by
    show (0 : ℝ) + (((-1 : ℤˣ) : ℤ) : ℝ) * a.1 +
      (((-1 * a.2 : ℤˣ) : ℤ) : ℝ) * -((((-1 : ℤˣ) : ℤ) : ℝ) * 0) = -a.1
    simp
  have hm : ContMDiff I I ∞ fun a : Flip => reflection * a * reflection⁻¹ :=
    (contMDiff_mul_right.comp contMDiff_mul_left)
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a : Flip => a.1 := contMDiff_fst
  have h1 := mfderiv_comp_apply (I' := I) (I'' := 𝓘(ℝ, ℝ)) (1 : Flip) (g := fun a : Flip => a.1)
    (f := fun a : Flip => reflection * a * reflection⁻¹)
    (hg.mdifferentiable (by simp) _) (hm.mdifferentiable (by simp) _) basisVector
  rw [show ((fun a : Flip => a.1) ∘ fun a : Flip => reflection * a * reflection⁻¹) =
    -(fun a : Flip => a.1) from hf, mfderiv_neg] at h1
  have h1' := h1.trans (congrArg _ h)
  have h2 : ∀ p : Flip, mfderiv I 𝓘(ℝ, ℝ) (fun a : Flip => a.1) p =
      ContinuousLinearMap.fst ℝ ℝ E₀ := fun p => mfderiv_fst
  simp only [h2] at h1'
  have h3 : (-1 : ℝ) = 1 := h1'
  norm_num at h3

end Goldman.FlipGroup

end
