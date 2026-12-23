/-
The hyperbolic plane without half discs.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.Area
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The hyperbolic plane without half discs

The universal covering of a hyperbolic surface with geodesic boundary is the hyperbolic plane
without half discs.  In the Klein model it is convex, so it is simply connected.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.halfDisc`, `GarsideBaxter.HigherTeichmuller.withoutHalfDiscs`
* `GarsideBaxter.HigherTeichmuller.simplyConnectedSpace_withoutHalfDiscs`
-/

open Set Topology Teichmuller
open scoped UpperHalfPlane MatrixGroups

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {ι : Type*} {P : SL(2, ℝ)} {z : ℍ}

/-- The **half disc** of the hyperbolic plane on the right of the geodesic that `P` makes of the
imaginary axis. -/
def halfDisc (P : SL(2, ℝ)) : Set ℍ :=
  {z | 0 < (P⁻¹ • z).re}

/-- The hyperbolic plane without the half discs of a family. -/
def withoutHalfDiscs (P : ι → SL(2, ℝ)) : Set ℍ :=
  (⋃ i, halfDisc (P i))ᶜ

theorem mem_withoutHalfDiscs {P : ι → SL(2, ℝ)} :
    z ∈ withoutHalfDiscs P ↔ ∀ i, ((P i)⁻¹ • z).re ≤ 0 := by
  simp [withoutHalfDiscs, halfDisc]

/-- The geodesic of a half disc belongs to its closure. -/
theorem mem_closure_halfDisc (h : 0 ≤ (P⁻¹ • z).re) : z ∈ closure (halfDisc P) := by
  have hf : IsOpenMap fun z : ℍ => (P⁻¹ • z).re :=
    Complex.isOpenMap_re.comp (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.comp
      (Homeomorph.smul P⁻¹).isOpenMap)
  exact hf.preimage_closure_subset_closure_preimage (s := Ioi 0) (by rwa [closure_Ioi])

/-- The hyperbolic plane without half discs, in the Klein model. -/
def kleinRegion (P : ι → SL(2, ℝ)) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 < p.2 ∧ ∀ i, (P i)⁻¹ 0 0 * (P i)⁻¹ 1 0 * p.2 +
    ((P i)⁻¹ 0 0 * (P i)⁻¹ 1 1 + (P i)⁻¹ 0 1 * (P i)⁻¹ 1 0) * p.1 + (P i)⁻¹ 0 1 * (P i)⁻¹ 1 1 ≤ 0}

theorem convex_kleinRegion (P : ι → SL(2, ℝ)) : Convex ℝ (kleinRegion P) := by
  rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ a b ha hb hab
  refine ⟨?_, fun i => ?_⟩
  · have h3 : (a * x + b * x') ^ 2 ≤ a * x ^ 2 + b * x' ^ 2 := by
      obtain rfl : b = 1 - a := by linarith
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - x'))]
    refine h3.trans_lt ?_
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using h1'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha)
        (mul_le_mul_of_nonneg_left h1'.le hb)
  · have := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h2 i))
      (mul_nonpos_of_nonneg_of_nonpos hb (h2' i))
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this ⊢
    linear_combination this - (P i)⁻¹ 0 1 * (P i)⁻¹ 1 1 * hab

/-- The Klein model. -/
def kleinHomeomorph (P : ι → SL(2, ℝ)) : withoutHalfDiscs P ≃ₜ kleinRegion P where
  toFun z := ⟨((z : ℍ).re, Complex.normSq (z : ℍ)), by
    have := (z : ℍ).im_pos
    rw [Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith, fun i => (re_smul_nonpos_iff _ _).1 (mem_withoutHalfDiscs.1 z.2 i)⟩
  invFun p := ⟨⟨kleinPoint p.1.2 p.1.1 1, kleinPoint_im_pos one_pos (by linarith [p.2.1])⟩,
    mem_withoutHalfDiscs.2 fun i => (re_smul_nonpos_iff _ _).2 (by
      obtain ⟨h1, h2⟩ := (eq_kleinPoint_iff one_pos ⟨kleinPoint p.1.2 p.1.1 1,
        kleinPoint_im_pos one_pos (by linarith [p.2.1])⟩).1 rfl
      rw [one_mul] at h1 h2
      rw [h1, h2]
      exact p.2.2 i)⟩
  left_inv z := by
    refine Subtype.ext (UpperHalfPlane.ext ?_)
    exact ((eq_kleinPoint_iff one_pos (z : ℍ)).2 ⟨one_mul _, one_mul _⟩).symm
  right_inv p := by
    obtain ⟨h1, h2⟩ := (eq_kleinPoint_iff one_pos ⟨kleinPoint p.1.2 p.1.1 1,
      kleinPoint_im_pos one_pos (by linarith [p.2.1])⟩).1 rfl
    exact Subtype.ext (Prod.ext ((one_mul _).symm.trans h1) ((one_mul _).symm.trans h2))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact UpperHalfPlane.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_normSq.comp
        (UpperHalfPlane.continuous_coe.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_) _
    exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun p : kleinRegion P =>
      (p.1.1 / 1, Real.sqrt (p.1.2 * 1 - p.1.1 ^ 2) / 1)) (by fun_prop)

/-- **The hyperbolic plane without half discs is simply connected**, if anything is left. -/
theorem simplyConnectedSpace_withoutHalfDiscs {P : ι → SL(2, ℝ)}
    (h : (withoutHalfDiscs P).Nonempty) : SimplyConnectedSpace (withoutHalfDiscs P) := by
  have := (convex_kleinRegion P).contractibleSpace
    (nonempty_coe_sort.1 (h.to_subtype.map (kleinHomeomorph P)))
  have := (kleinHomeomorph P).contractibleSpace
  infer_instance

end GarsideBaxter.HigherTeichmuller
