import Canon.Lemmas.Links3.Proofs.Hyperbolic.KleinHull
import Canon.Lemmas.Links3.Proofs.Hyperbolic.StraightSimplices
import Canon.Manifold3.GromovNorm.Proofs.RegularSimplex
import Canon.Manifold3.GromovNorm.Proofs.Smearing.LowerBound

/-!
# Straight tetrahedra and smeared simplices

The lower bound for the Gromov norm of a hyperbolic 3-manifold comes from straight simplices with
large regular tetrahedra as images.  The tetrahedra are the official convex hulls of four points.
The simplices, in the second upper half-space of the proofs and in the manifold, are the images of
the official straight simplices.

## Main results

* `Published3.Links.StraightTetrahedra.hull_eq_closedConvexHull`: the tetrahedra.
* `Published3.Links.StraightTetrahedra.toSheet_straightOther`: the simplices in the second model.
* `Published3.Links.StraightTetrahedra.baseSimplex_apply`: the simplices in the manifold.
-/

open _root_.Hyperbolic _root_.Hyperbolic.IsBorromeanStructure Manifold3.GromovThurston
open Hyperbolic.UpperHalfSpace (toOther)

noncomputable section

namespace Published3.Links.StraightTetrahedra

/-- The Hermitian matrix with trace two of a point with given Klein coordinates. -/
def kleinMatrix (k : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨1 + k 2, 0⟩, ⟨k 0, k 1⟩; ⟨k 0, -k 1⟩, ⟨1 - k 2, 0⟩]

/-- The Hermitian matrix of a point in its Klein coordinates. -/
theorem herm_eq (p : Hyperbolic.UpperHalfSpace) :
    HalfSpaceAux.herm p.z p.t = KleinSegment.height p • kleinMatrix (kleinCoord p) := by
  have ht := p.t_pos.ne'
  have h : Complex.normSq p.z + p.t ^ 2 + 1 ≠ 0 := by
    have := Complex.normSq_nonneg p.z
    positivity
  have h0 : KleinSegment.height p * kleinCoord p 0 = p.z.re / p.t := by
    rw [KleinSegment.height, kleinCoord_zero]; field_simp
  have h1 : KleinSegment.height p * kleinCoord p 1 = p.z.im / p.t := by
    rw [KleinSegment.height, kleinCoord_one]; field_simp
  have h2 : KleinSegment.height p * (1 + kleinCoord p 2) =
      (Complex.normSq p.z + p.t ^ 2) / p.t := by
    rw [KleinSegment.height, kleinCoord_two]; field_simp; ring
  have h3 : KleinSegment.height p * (1 - kleinCoord p 2) = 1 / p.t := by
    rw [KleinSegment.height, kleinCoord_two]; field_simp; ring
  generalize KleinSegment.height p = H at *
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [HalfSpaceAux.herm, kleinMatrix, h0, h1, h2, h3, neg_div, -Complex.ofReal_add,
      -one_div]

/-- The matrix of a convex combination. -/
theorem kleinMatrix_sum {a : Fin 4 → ℝ} (ha : ∑ i, a i = 1) (k : Fin 4 → Fin 3 → ℝ) :
    kleinMatrix (∑ i, a i • k i) = ∑ i, a i • kleinMatrix (k i) := by
  rw [Fin.sum_univ_four] at ha
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [kleinMatrix, Fin.sum_univ_four] <;> linarith

/-- The matrix determines the coordinates. -/
theorem kleinMatrix_injective : Function.Injective kleinMatrix := fun k l h => by
  have h0 := congrArg Complex.re (congrFun (congrFun h 0) 1)
  have h1 := congrArg Complex.im (congrFun (congrFun h 0) 1)
  have h2 := congrArg Complex.re (congrFun (congrFun h 0) 0)
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact add_left_cancel h2

/-- **Straight tetrahedra.**  The tetrahedron with four given vertices is their closed convex
hull. -/
theorem hull_eq_closedConvexHull (w : Fin 4 → Hyperbolic.UpperHalfSpace) :
    hull w = Published3.Hyperbolic.closedConvexHull (Set.range w) := by
  ext p
  have hp := KleinSegment.height_pos p
  have hw i := KleinSegment.height_pos (w i)
  rw [mem_closedConvexHull_iff_kleinCoord,
    (((Set.finite_range w).image _).isClosed_convexHull ℝ).closure_eq, ← Set.range_comp]
  constructor
  · rintro ⟨b, hb, h⟩
    simp only [herm_eq, smul_smul] at h
    have h0 : KleinSegment.height p = ∑ i, b i * KleinSegment.height (w i) := by
      have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re + (A 1 1).re) h
      simp [kleinMatrix, Fin.sum_univ_four] at h' ⊢
      linarith
    have h1 : ∑ i, b i * KleinSegment.height (w i) / KleinSegment.height p = 1 := by
      rw [← Finset.sum_div, ← h0, div_self hp.ne']
    have h2 : kleinCoord p =
        ∑ i, (b i * KleinSegment.height (w i) / KleinSegment.height p) • kleinCoord (w i) := by
      refine kleinMatrix_injective ?_
      rw [kleinMatrix_sum h1, ← inv_smul_smul₀ hp.ne' (kleinMatrix (kleinCoord p)), h,
        Finset.smul_sum]
      simp only [smul_smul, div_eq_inv_mul]
    rw [h2]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ => div_nonneg (mul_nonneg (hb i) (hw i).le) hp.le) h1
      fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  · intro h
    obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ : ∃ a ∈ stdSimplex ℝ (Fin 4),
        ∑ i, a i • kleinCoord (w i) = kleinCoord p := by
      have e : Set.range (kleinCoord ∘ w) = Fintype.linearCombination ℝ (kleinCoord ∘ w) ''
          Set.range fun i => Pi.single i 1 := by
        rw [← Set.range_comp]
        refine congrArg Set.range (funext fun i => ?_)
        simp [Fintype.linearCombination_apply_single]
      rw [e, ← LinearMap.image_convexHull, convexHull_rangle_single_eq_stdSimplex] at h
      exact h
    refine ⟨fun i => a i * KleinSegment.height p / KleinSegment.height (w i), fun i =>
      div_nonneg (mul_nonneg (ha0 i) hp.le) (hw i).le, ?_⟩
    simp only [herm_eq, smul_smul, div_mul_cancel₀ _ (hw _).ne']
    rw [← ha, kleinMatrix_sum ha1, Finset.smul_sum]
    simp only [smul_smul, mul_comm]

variable {n : ℕ}

/-- **Straight simplices in the second model.**  The isometry from the second upper half-space to
the hyperboloid carries the straight simplices to the official ones. -/
theorem toSheet_straightOther (v : Fin (n + 1) → Canon.UpperHalfSpace3)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    StraightSimplices.toSheet (toOther.symm (straightOther v t)) =
      Published3.Hyperbolic.straightSimplex
        (fun l => StraightSimplices.toSheet (toOther.symm (v l))) t := by
  rw [straightOther_apply, IsometryEquiv.symm_apply_apply]
  exact StraightSimplices.toSheet_straightPoint _ t

/-- **Straight simplices in a hyperbolic 3-manifold.**  They are the projections of the official
straight simplices in hyperbolic space. -/
theorem baseSimplex_apply {X : Type*} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)
    (v : Fin (n + 1) → Canon.UpperHalfSpace3) (t : stdSimplex ℝ (Fin (n + 1))) :
    baseSimplex S v t = S.proj (StraightSimplices.toSheet.symm
      (Published3.Hyperbolic.straightSimplex
        (fun l => StraightSimplices.toSheet (toOther.symm (v l))) t)) := by
  refine congrArg S.proj (StraightSimplices.toSheet.eq_symm_apply.2 ?_)
  exact StraightSimplices.toSheet_straightPoint _ t

end Published3.Links.StraightTetrahedra
