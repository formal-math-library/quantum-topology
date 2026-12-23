/-
A link is moved off the core of a tube by a diffeomorphism of the manifold.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Star
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# General position of a link and a knot

In an oriented 3-manifold a link is moved off a knot with a tube by an orientation preserving
diffeomorphism: the two halves of the knot are pushed off the link by an isotopy and the end of
the isotopy is inverted.

## Main results

* `Knot.Tube.injOn_Ioo_prod_univ`: it is injective on less than a period.
* `Knot.Tube.exists_diffeomorph_core_mem_complement`: the diffeomorphism.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Each parametrization of a tube is injective on less than one period. -/
theorem injOn_Ioo_prod_univ (T : Tube L) (i : Fin n) {a b : ℝ} (hab : b - a ≤ 2 * Real.pi) :
    InjOn (T i) (Ioo a b ×ˢ (univ : Set ℂ)) := by
  rintro ⟨s, w⟩ ⟨⟨hs, hs'⟩, -⟩ ⟨t, w'⟩ ⟨⟨ht, ht'⟩, -⟩ h
  obtain ⟨-, rfl, k, hk⟩ := T.injective h
  have hπ := Real.two_pi_pos
  simp only at hs hs' ht ht'
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by nlinarith
    have h2 : (-1 : ℝ) < k := by nlinarith
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [hk]

/-- **A link is moved off a knot.** -/
theorem exists_diffeomorph_core_mem_complement [T2Space M] {K : Link (𝓡 3) M 1} (T : Tube K)
    (C : Link (𝓡 3) M n) (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧ ∀ j t, Ψ (C j t) ∈ K.complement := by
  have hπ := Real.two_pi_pos
  obtain ⟨Φ, hΦ, hΦ0, -, hoff⟩ := Manifold.exists_isotopy_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) (N := (univ : Set M)) (n := 2)
    (q := fun _ => T 0)
    (W := ![Ioo (-Real.pi) Real.pi ×ˢ univ, Ioo 0 (2 * Real.pi) ×ˢ univ])
    (L := ![Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) ×ˢ {0},
      Icc (Real.pi / 3) (5 * Real.pi / 3) ×ˢ {0}])
    (σ := fun _ t => (t, 0))
    (fun j => by fin_cases j <;> exact isOpen_Ioo.prod isOpen_univ)
    (fun _ z _ => T.isLocalDiffeomorphAt_self 0 z)
    (fun j => by fin_cases j <;> exact T.injOn_Ioo_prod_univ 0 (by linarith))
    (fun _ => subset_univ _)
    (fun j => by fin_cases j <;> exact isCompact_Icc.prod isCompact_singleton)
    (fun j => by
      fin_cases j <;> rintro ⟨t, w⟩ ⟨⟨h, h'⟩, -⟩ <;>
        refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only at h h' ⊢ <;> linarith)
    (fun _ => contDiff_id.prodMk contDiff_const)
    (fun j => by fin_cases j <;> rintro ⟨t, w⟩ ⟨-, rfl⟩ <;> exact ⟨t, rfl⟩)
    (ι := Fin n) C.isCompact_carrier.isClosed (c := fun i => C i) (D := fun _ => univ)
    (fun _ => isOpen_univ) (fun i => (C.contMDiff i).contMDiffOn)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨i, by rwa [image_univ]⟩)
  have hmoved : ∀ t, Φ 1 (K 0 t) ∉ C.carrier := by
    intro t
    set s := toIcoMod hπ (-(2 * Real.pi / 3)) t
    have hs := toIcoMod_mem_Ico hπ (-(2 * Real.pi / 3)) t
    have he : K 0 t = T 0 (s, 0) := by
      rw [← T.core, T.apply_eq_iff]
      refine ⟨rfl, rfl, toIcoDiv hπ (-(2 * Real.pi / 3)) t, ?_⟩
      have h := toIcoMod_add_toIcoDiv_zsmul hπ (-(2 * Real.pi / 3)) t
      rw [zsmul_eq_mul] at h
      linarith
    rw [he]
    rcases le_or_gt s (2 * Real.pi / 3) with h | h
    · exact hoff 0 (s, 0) ⟨⟨hs.1, h⟩, rfl⟩
    · exact hoff 1 (s, 0) ⟨⟨by linarith, by linarith [hs.2]⟩, rfl⟩
  refine ⟨(Φ 1).symm, ?_, fun j t h => ?_⟩
  · exact (oM.preserves_of_diffeomorph_family Φ hΦ hΦ0 1).of_inverse
      (Φ 1).apply_symm_apply ((Φ 1).contMDiff.mdifferentiable (by simp))
      ((Φ 1).symm.contMDiff.mdifferentiable (by simp))
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    obtain rfl := Subsingleton.elim i 0
    refine hmoved s ?_
    rw [hs, (Φ 1).apply_symm_apply]
    exact mem_iUnion.2 ⟨j, t, rfl⟩

end Knot.Tube

end
