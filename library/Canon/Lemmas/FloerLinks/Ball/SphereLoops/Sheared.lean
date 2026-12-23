/-
The pushed norm and the directions along which a link is projected.
-/
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushed norms and slanted projections

The square of the norm, raised a little on a compact set, still does not fall along rays where it
is above one.  A countable family of links is projected regularly along one slanted direction,
which moreover can avoid all lines through the origin and a given link.

## Main definitions and results

* `FloerLinks.SphereLoops.exists_pushedNorm`: the raised square of the norm.
* `FloerLinks.SphereLoops.shearMotion`, `slantProj`: the shear and the projection along it.
* `FloerLinks.SphereLoops.exists_regular_shear`: one direction for countably many links.
-/

open scoped Manifold ContDiff Topology
open Knot Set MeasureTheory Knot.RegularProjection

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The square of the norm, raised on a compact set and kept on another, with no fall along rays
where it is above one. -/
theorem exists_pushedNorm {K A : Set E₃} (hK : IsCompact K) (hA : IsCompact A)
    (hd : Disjoint K A) :
    ∃ (N : E₃ → ℝ) (κ : ℝ), 0 < κ ∧ ContDiff ℝ ∞ N ∧ (∀ x, ‖x‖ ^ 2 ≤ N x) ∧
      (∀ x ∈ A, N x = ‖x‖ ^ 2) ∧ (∀ x ∈ K, ‖x‖ ^ 2 + κ ≤ N x) ∧
      ∀ x, 1 < N x → 0 ≤ fderiv ℝ N x x := by
  obtain ⟨M, hM0, hM⟩ := hK.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : E₃) := ⟨M, M + 1, hM0, lt_add_of_pos_right _ zero_lt_one⟩
  obtain ⟨φ, hφA, hφK, hφ⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E₃) (n := ⊤) hA.isClosed hK.isClosed
      hd.symm
  set β : E₃ → ℝ := fun x => χ x * φ x with hβ
  have hβs : ContDiff ℝ ∞ β := χ.contDiff.mul φ.contMDiff.contDiff
  have hβ0 : ∀ x, 0 ≤ β x := fun x => mul_nonneg χ.nonneg (hφ x).1
  have hβ1 : ∀ x, β x ≤ 1 := fun x => mul_le_one₀ χ.le_one (hφ x).1 (hφ x).2
  have hsupp : HasCompactSupport β := χ.hasCompactSupport.mul_right
  obtain ⟨B, hB⟩ := (hsupp.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hβs.continuous_fderiv (by simp))
  obtain ⟨M', -, hM'⟩ := hsupp.isCompact.isBounded.exists_pos_norm_le
  have hBx : ∀ x, |fderiv ℝ β x x| ≤ |B| * |M'| := fun x => by
    rcases em (x ∈ tsupport β) with hx | hx
    · refine ((fderiv ℝ β x).le_opNorm x).trans ?_
      exact mul_le_mul ((hB x).trans (le_abs_self B)) ((hM' x hx).trans (le_abs_self M'))
        (norm_nonneg _) (abs_nonneg _)
    · rw [fderiv_of_notMem_tsupport ℝ hx]
      simpa using mul_nonneg (abs_nonneg B) (abs_nonneg M')
  set κ : ℝ := 1 / (2 * (|B| * |M'| + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ2 : κ ≤ 1 / 2 := by
    rw [hκ]
    exact one_div_le_one_div_of_le two_pos (by nlinarith [abs_nonneg B, abs_nonneg M'])
  refine ⟨fun x => ‖x‖ ^ 2 + κ * β x, κ, hκ0,
    (contDiff_norm_sq ℝ).add (contDiff_const.mul hβs),
    fun x => le_add_of_nonneg_right (mul_nonneg hκ0.le (hβ0 x)), fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · simp [hβ, hφA hx]
  · simp [hβ, hφK hx, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hM x hx))]
  · have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).add
      (((hβs.differentiable (by simp)) x).hasFDerivAt.const_mul κ)
    simp only [id_eq] at hd
    rw [(hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl) :
      HasFDerivAt (fun y => ‖y‖ ^ 2 + κ * β y) _ x).fderiv]
    have h₁ : κ * |fderiv ℝ β x x| ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (hBx x) hκ0.le).trans ?_
      rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg B, abs_nonneg M']
    have h₂ : 1 / 2 ≤ ‖x‖ ^ 2 := by nlinarith [hβ1 x, hκ0]
    have h₃ := mul_le_mul_of_nonneg_left (neg_abs_le (fderiv ℝ β x x)) hκ0.le
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
    linarith

/-- The shears along a horizontal vector. -/
def shearMotion (w : E₃) (hw : w 2 = 0) : Lasagna.SpaceMotion ℝ :=
  Lasagna.SpaceMotion.linear (fun u => shear w u)
    (contDiff_const.sub (contDiff_id.smul contDiff_const)) fun u => shear_injective hw u

theorem shearMotion_apply (w : E₃) (hw : w 2 = 0) (u : ℝ) (x : E₃) :
    (shearMotion w hw).toFun u x = shear w u x := rfl

theorem shearMotion_zero (w : E₃) (hw : w 2 = 0) (x : E₃) :
    (shearMotion w hw).toFun 0 x = x := by
  simp [shearMotion_apply, shear_apply]

/-- The projection along the direction that the shear along `w` makes vertical. -/
def slantProj (w : E₃) : E₃ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Diagram.vertProjL.comp (shear w 1)

theorem slantProj_apply (w x : E₃) : slantProj w x = Diagram.vertProj (shear w 1 x) := rfl

/-- On the horizontal plane it is the vertical projection. -/
theorem slantProj_of_horizontal (w : E₃) {x : E₃} (hx : x 2 = 0) :
    slantProj w x = Diagram.vertProj x := by
  simp [slantProj_apply, shear_apply, hx]

variable {n : ℕ}

/-- **One shear makes countably many links regular** and projects no point off the origin of a
further link to the origin. -/
theorem exists_regular_shear {ι : Type*} [Countable ι] (L : Link (𝓡 3) E₃ n)
    (γ : ι → Link (𝓡 3) E₃ n) :
    ∃ (w : E₃) (hw : w 2 = 0), (∀ j θ, L j θ ≠ 0 → slantProj w (L j θ) ≠ 0) ∧
      ∀ k, ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf ((shearMotion w hw).move (γ k) 1) := by
  have h1 : ∀ j, ContDiff ℝ 1 (L j) := fun j => (L.contDiff j).of_le (by simp)
  have h2 : ∀ k j, ContDiff ℝ 2 (γ k j) := fun k j =>
    ((γ k).contDiff j).of_le (WithTop.coe_le_coe.2 le_top)
  have hnull : volume ((⋃ j, range (tangentCone (L j))) ∪
      ⋃ k, badDirections fun j => γ k j) = 0 :=
    measure_union_null (measure_iUnion_null fun j => volume_range_tangentCone (h1 j))
      (measure_iUnion_null fun k => volume_badDirections (h2 k))
  have hopen : IsOpen {v : E₃ | v 2 ≠ 0} := isOpen_ne_fun (coord 2).continuous continuous_const
  obtain ⟨v, hv, hgood⟩ := (interior_eq_empty_iff_dense_compl.1
    (Measure.interior_eq_empty_of_null hnull)).inter_open_nonempty _ hopen
      ⟨EuclideanSpace.single 2 1, by simp⟩
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hgood
  obtain ⟨hcone, hbad⟩ := hgood
  refine ⟨!₂[v 0 / v 2, v 1 / v 2, 0], by simp, fun j θ hne h0 => ?_, fun k => ?_⟩
  · have h := sub_eq_smul_of_vertProj_shear_eq hv (p := L j θ) (q := 0)
      (by rw [← slantProj_apply, h0, ← slantProj_apply, map_zero])
    simp only [sub_zero, PiLp.zero_apply] at h
    have hc : L j θ 2 / v 2 ≠ 0 := fun hc => hne (by rw [h, hc, zero_smul])
    refine hcone j ⟨!₂[θ, (L j θ 2 / v 2)⁻¹, 0], ?_⟩
    show (L j θ 2 / v 2)⁻¹ • L j θ = v
    conv_lhs => arg 2; rw [h]
    rw [inv_smul_smul₀ hc]
  · have hk := hbad k
    simp only [badDirections, mem_union, mem_iUnion, not_or, not_exists] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    obtain ⟨L', -, hL', himm, htr, htriple⟩ := exists_isotopic_shear_regular (γ k) hv
      (fun i t ht => notMem_span_of_notMem_range_tangentCone (hk1 i) ht)
      (fun i j s t r hr h => linearIndependent_of_notMem_secantCritical (hk2 i j) hr h)
      fun i j l s t u a b ha hb hab h₁₂ h₂₃ =>
        not_collinear_of_notMem (hk2 i l) (hk3 i j l) ha hb hab h₁₂ h₂₃
    have e : (shearMotion !₂[v 0 / v 2, v 1 / v 2, 0] (by simp)).move (γ k) 1 = L' :=
      Link.ext fun i t => (hL' i t).symm
    refine ⟨Diagram.PlaneDiagram.ofLink L' himm htr htriple, ?_⟩
    rw [e]
    exact Diagram.PlaneDiagram.isProjectionOf_ofLink L' himm htr htriple

end FloerLinks.SphereLoops

end
