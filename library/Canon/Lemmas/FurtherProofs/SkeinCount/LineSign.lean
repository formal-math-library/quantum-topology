/-
How complex lines through ℝ³ meet a four-manifold.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatCurves

/-!
# Complex lines through `ℝ³`

## Main definition

* `SkeinCount.complexLine`: the complex lines through the points of `ℝ³`.

## Main result

* `SkeinCount.intersectionSign_of_frame`: the sign with which such a line meets a four-manifold that
  contains `ℝ³`.
-/

noncomputable section

open Module SkeinsOnBranes
open scoped Manifold ContDiff

namespace SkeinCount

/-- The line `x + z A` with the parameter `z = a₀ + i a₁`. -/
def complexLine (x : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℂ) (a : EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → ℂ :=
  Flat.real x + (⟨a 0, a 1⟩ : ℂ) • A

/-- The line starts at the point `x`. -/
theorem complexLine_zero (x : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℂ) :
    complexLine x A 0 = Flat.real x := by
  funext k
  apply Complex.ext <;> simp [complexLine]

/-- Its differential. -/
def complexLineDeriv (A : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 3 → ℂ) :=
  (EuclideanSpace.proj 0).smulRight A + (EuclideanSpace.proj 1).smulRight (Complex.I • A)

/-- The values of the differential of the line. -/
theorem complexLineDeriv_apply (A : Fin 3 → ℂ) (a : EuclideanSpace ℝ (Fin 2)) :
    complexLineDeriv A a = (⟨a 0, a 1⟩ : ℂ) • A := by
  funext k
  refine Complex.ext ?_ (by simp [complexLineDeriv])
  simp [complexLineDeriv]
  ring

/-- The differential of the line is the same at every point. -/
theorem mfderiv_complexLine (x : EuclideanSpace ℝ (Fin 3)) (A : Fin 3 → ℂ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℂ) (complexLine x A) a = complexLineDeriv A := by
  have h : complexLine x A = fun a => Flat.real x + complexLineDeriv A a :=
    funext fun a => congrArg (Flat.real x + ·) (complexLineDeriv_apply A a).symm
  rw [h, mfderiv_eq_fderiv, fderiv_const_add, ContinuousLinearMap.fderiv]

/-- The standard basis. -/
abbrev stdBasis (n : ℕ) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
    (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- Joined families of vectors, with their lengths written in another way. -/
theorem append_cast {V : Type*} {p q m n N : ℕ} (hp : m = p) (hq : n = q) (h : m + n = N)
    (u : Fin p → V) (v : Fin q → V) (k : Fin N) :
    Fin.append u v (k.cast (by rw [← h, hp, hq])) =
      Fin.append (fun i => u (i.cast hp)) (fun i => v (i.cast hq)) (k.cast h.symm) := by
  subst hp hq h
  rfl

/-- The sign with which a complex line meets a four-manifold with the tangent vectors `iu` and those
of `ℝ³`, which form a positive frame in this order. -/
theorem intersectionSign_of_frame {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → Fin 3 → ℂ} {p : W}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : f p = Flat.real x)
    {c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4))}
    (hc : c.orientation = w.toFun p) {u : EuclideanSpace ℝ (Fin 3)}
    (h0 : ∀ i : Fin 4, (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f p
      (c (i.cast finrank_euclideanSpace_fin.symm))) =
        (Fin.cons (Complex.I • Flat.real u) fun k => Flat.real (EuclideanSpace.single k 1) :
          Fin 4 → Fin 3 → ℂ) i) (A : Fin 3 → ℂ) :
    Manifold.intersectionSign (.euclidean 2) w
      (almostComplexOrientation Flat.isAlmostComplexStructure) (complexLine x A) f 0 p =
        -SignType.sign (Matrix.of ![fun k => (A k).re, fun k => (A k).im, u]).det := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      finrank ℝ (Fin 3 → ℂ) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Flat.finrank_complex_three]
  rw [FurtherTheory.intersectionSign_eq_sign_det _ _ _ hd ((complexLine_zero x A).trans hf.symm)
    (Manifold.orientation_basisFun_reindex 2 0) hc (almostComplexOrientation_flat _).symm,
    ← Matrix.det_reindex_self (finCongr Flat.finrank_complex_three)]
  have h : Matrix.reindex (finCongr Flat.finrank_complex_three)
      (finCongr Flat.finrank_complex_three) (Flat.frame.toMatrix
        (FurtherTheory.imageFamily (𝓡 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) hd (complexLine x A) f 0 p
          (stdBasis 2) c)) =
      !![(A 0).re, -(A 0).im, 0, 1, 0, 0; (A 0).im, (A 0).re, u 0, 0, 0, 0;
        (A 1).re, -(A 1).im, 0, 0, 1, 0; (A 1).im, (A 1).re, u 1, 0, 0, 0;
        (A 2).re, -(A 2).im, 0, 0, 0, 1; (A 2).im, (A 2).re, u 2, 0, 0, 0] := by
    have key : ∀ j : Fin 6, FurtherTheory.imageFamily (𝓡 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) hd
        (complexLine x A) f 0 p (stdBasis 2) c (j.cast Flat.finrank_complex_three.symm) =
        ![A, Complex.I • A, Complex.I • Flat.real u, Flat.real (EuclideanSpace.single 0 1),
          Flat.real (EuclideanSpace.single 1 1), Flat.real (EuclideanSpace.single 2 1)] j := by
      intro j
      refine (append_cast (m := 2) (n := 4) finrank_euclideanSpace_fin.symm
        finrank_euclideanSpace_fin.symm rfl _ _ j).trans ?_
      have e : ∀ i : Fin 2, (show Fin 3 → ℂ from mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℂ)
          (complexLine x A) 0 (stdBasis 2 (i.cast finrank_euclideanSpace_fin.symm))) =
            ![A, Complex.I • A] i := by
        intro i
        refine (DFunLike.congr_fun (mfderiv_complexLine x A 0) _).trans
          ((complexLineDeriv_apply A _).trans ?_)
        fin_cases i <;> funext k <;> apply Complex.ext <;> simp
      fin_cases j
      exacts [e 0, e 1, h0 0, h0 1, h0 2, h0 3]
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, Disc.frame_repr]
    refine (if_congr Iff.rfl (congrArg Complex.re (congrFun (key j) _))
      (congrArg Complex.im (congrFun (key j) _))).trans ?_
    fin_cases i <;> fin_cases j <;> simp [Flat.real_apply]
  have h1 : Matrix.det !![(A 0).re, -(A 0).im, 0, 1, 0, 0; (A 0).im, (A 0).re, u 0, 0, 0, 0;
        (A 1).re, -(A 1).im, 0, 0, 1, 0; (A 1).im, (A 1).re, u 1, 0, 0, 0;
        (A 2).re, -(A 2).im, 0, 0, 0, 1; (A 2).im, (A 2).re, u 2, 0, 0, 0] =
      -(Matrix.of ![fun k => (A k).re, fun k => (A k).im, u]).det := by
    rw [Matrix.det_fin_three]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [h, h1, Left.sign_neg, SignType.coe_neg]

end SkeinCount

end
