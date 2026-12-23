import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.GluckCriterion.ProjectivePlaneTubes
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Profile
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Wall.Trading.BlowUp.Model
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Tactic.Have

/-!
# The sum with a projective plane blows up a point

Four-space about the summed point is glued by the inversion to the complement of the point
`[0 : 0 : 1]` of the plane.  Read in the charts `[1 : u : *]` and `[s : 1 : *]` the projection
onto four-space is `(u, z) ↦ (z, u z)` and `(s, w) ↦ (s w, w)`.  If the coordinates at the point
are positive for the complex orientation, the plane is summed with its opposite orientation.
-/

open Set Function Filter Topology

open Kirby (ProjectivePlane toR4)

open Kirby.ProjectivePlane (chartInv chartFun affine vec)

open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinates of the two charts on the affine charts of the plane. -/
def affineCoord : C2 ≃ₘ^∞⟮𝓘(ℝ, C2), 𝓡 4⟯ R4 where
  toFun p := toR4 (p.1, ((1 + Complex.normSq p.1 : ℝ) : ℂ) * conj p.2)
  invFun x := ((toR4.symm x).1,
    (((1 + Complex.normSq (toR4.symm x).1)⁻¹ : ℝ) : ℂ) * conj (toR4.symm x).2)
  left_inv p := by
    have h : (1 + Complex.normSq p.1) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg p.1)).ne'
    refine Prod.ext ?_ ?_
    · simp
    · simp only [ContinuousLinearEquiv.symm_apply_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one, one_mul]
  right_inv x := by
    have h : (1 + Complex.normSq (toR4.symm x).1) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_mul]
    exact toR4.apply_symm_apply x
  contMDiff_toFun := (toR4.contDiff.comp (contDiff_fst.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_normSq.comp contDiff_fst))).mul
      (Complex.conjCLE.contDiff.comp contDiff_snd)))).contMDiff
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    have h : ContDiff ℝ ∞ fun x : R4 => toR4.symm x := toR4.symm.contDiff
    exact (contDiff_fst.comp h).prodMk ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.add (contDiff_normSq.comp (contDiff_fst.comp h))).inv fun x =>
        (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne')).mul
      (Complex.conjCLE.contDiff.comp (contDiff_snd.comp h)))

/-- The affine coordinates. -/
theorem affineCoord_apply (p : C2) :
    affineCoord p = toR4 (p.1, ((1 + Complex.normSq p.1 : ℝ) : ℂ) * conj p.2) :=
  rfl

/-- The chart of the index `i` on the plane. -/
def planeChart (i : Fin 3) (p : C2) : ProjectivePlane :=
  chartInv i (affineCoord p)

/-- The collapse which belongs to a chart. -/
def collapseAt (i : Fin 3) : C2 → C2 :=
  if i = 1 then collapseA else collapseB

/-- A chart misses the summed point. -/
theorem planeChart_ne {i : Fin 3} (hi : i ≠ 2) (p : C2) : planeChart i p ≠ chartInv 2 0 :=
  fun h => Kirby.ProjectivePlane.chartInv_two_zero_notMem hi
    (h ▸ ProjectivePlane.chartInv_mem_affine i _)

/-- Every other point lies in one of the two charts. -/
theorem exists_planeChart {y : ProjectivePlane} (hy : y ≠ chartInv 2 0) :
    ∃ p, planeChart 1 p = y ∨ planeChart 0 p = y := by
  have key : ∀ {i : Fin 3}, y ∈ affine i → planeChart i (affineCoord.symm (chartFun i y)) = y :=
    fun {i} h => by
      rw [planeChart, affineCoord.apply_symm_apply, ProjectivePlane.chartInv_chartFun h]
  by_cases h1 : y ∈ affine 1
  · exact ⟨_, Or.inl (key h1)⟩
  by_cases h0 : y ∈ affine 0
  · exact ⟨_, Or.inr (key h0)⟩
  refine absurd ?_ hy
  obtain ⟨v, rfl⟩ := ProjectivePlane.surjective_mk y
  rw [ProjectivePlane.mk_mem_affine, not_not] at h0 h1
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨v.1 2, funext fun k => ?_⟩
  simp only [map_zero, Kirby.ProjectivePlane.vec_two, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp [h0, h1]

/-- A chart of the plane at a point whose collapse is not zero is the inverted collapse. -/
theorem planeChart_eq_inversion {i : Fin 3} (hi : i ≠ 2) {p : C2} (hp : p.2 ≠ 0) :
    toR4 (collapseAt i p) ≠ 0 ∧ planeChart i p =
      chartInv 2 (EuclideanGeometry.inversion 0 1 (toR4 (collapseAt i p))) := by
  obtain ⟨u, z⟩ := p
  have hc : ‖toR4 (collapseAt i (u, z))‖ ^ 2 = Complex.normSq z * (1 + Complex.normSq u) := by
    rw [Kirby.norm_toR4_sq, Complex.sq_norm, Complex.sq_norm]
    fin_cases i
    · exact rad_collapseB (u, z)
    · exact rad_collapseA (u, z)
    · exact absurd rfl hi
  have hu : 0 < 1 + Complex.normSq u :=
    add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg u)
  have hz : 0 < Complex.normSq z := Complex.normSq_pos.2 hp
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero, zero_pow two_ne_zero] at hc
    exact (mul_pos hz hu).ne hc
  rw [Manifold.inversion_eq_div_sq_smul, div_pow, one_pow, hc]
  simp only [planeChart, chartInv, affineCoord_apply, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]
  refine ProjectivePlane.mk_eq_mk_iff.2
    ⟨((1 + Complex.normSq u : ℝ) : ℂ) * conj z, funext fun k => ?_⟩
  have hzc : (Complex.normSq z : ℂ) = z * conj z := (Complex.mul_conj z).symm
  have hu' : (1 + (Complex.normSq u : ℂ)) ≠ 0 := by exact_mod_cast hu.ne'
  have hz' : z * conj z ≠ 0 := by rw [← hzc]; exact_mod_cast hz.ne'
  have hzn : (z : ℂ) ≠ 0 := hp
  have hcz : conj z ≠ 0 := right_ne_zero_of_mul hz'
  fin_cases i
  · fin_cases k <;>
      simp [Kirby.ProjectivePlane.vec_zero, Kirby.ProjectivePlane.vec_two, collapseAt, collapseB,
          hzc] <;>
      field_simp
  · fin_cases k <;>
      simp [Kirby.ProjectivePlane.vec_one, Kirby.ProjectivePlane.vec_two, collapseAt, collapseA,
          hzc] <;>
      field_simp
  · exact absurd rfl hi

/-- A chart at a point whose collapse is zero is off the inverted four-space. -/
theorem planeChart_ne_inversion {i : Fin 3} (hi : i ≠ 2) {p : C2} (hp : p.2 = 0) (x : R4) :
    planeChart i p ≠ chartInv 2 x := fun h => by
  have := ProjectivePlane.chartInv_mem_affine 2 x
  rw [← h, planeChart, chartInv, ProjectivePlane.mk_mem_affine] at this
  refine this ?_
  show vec i (toR4.symm (affineCoord p)) 2 = 0
  rw [Kirby.ProjectivePlane.vec_last hi]
  simp [affineCoord_apply, hp]

end FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp

end
