/-
The products of a torus with the circle are similar to the three-torus.
-/
import Canon.Lemmas.Manifold.FlatTorusMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CircleCovers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SimilarCurves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Split
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ThreeTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Products of a torus with the circle

A product of a torus with the circle is diffeomorphic to the flat three-torus, and the surface is
given by the third coordinate.  An integer matrix makes the degrees of the curve in the first two
coordinates even.  So the curve has the class of the third coordinate circle, modulo two.

## Main results

* `InstantonKnot.exists_toFun_circleLoop_flatTorus_eq`: double covers of the flat three-torus.
* `InstantonKnot.Marked.IsProductOf.isSimilar_threeTorus`: the similarity.
-/

open scoped Manifold ContDiff
open Set FundamentalGroup InstantonFloer InstantonFloer.Admissible
open Manifold (FlatTorus)
open Manifold.FlatTorus (matrixDiffeo preserves_matrixDiffeo)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A double cover of the flat three-torus** is given by three numbers. -/
theorem exists_toFun_circleLoop_flatTorus_eq (ρ : PathTransport (FlatTorus 3) ℤˣ) :
    ∃ a : Fin 3 → ℤ, ∀ γ : C(Circle, FlatTorus 3), ρ.toFun (circleLoop γ) =
      (-1) ^ ∑ i, a i * Circle.degree ((torusCoordinate i).comp γ) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let u : C((Circle × Circle) × Circle, FlatTorus 3) :=
    ⟨fun p => (![e.symm p.1.1, e.symm p.1.2, e.symm p.2] : Fin 3 → AddCircle (1 : ℝ)),
      continuous_pi fun i => by fin_cases i <;> fun_prop⟩
  have hu (q : FlatTorus 3) :
      u ((torusCoordinate 0 q, torusCoordinate 1 q), torusCoordinate 2 q) = q := by
    have h (i) : e.symm (torusCoordinate i q) = q i :=
      e.symm_apply_eq.2 (AddCircle.homeomorphCircle_apply one_ne_zero _).symm
    funext i
    fin_cases i
    exacts [h 0, h 1, h 2]
  obtain ⟨a, b, c, h⟩ := exists_toFun_circleLoop_torus_eq (ρ.comap u)
  refine ⟨![a, b, c], fun γ => ?_⟩
  rw [Fin.sum_univ_three]
  refine Eq.trans ?_ (h ((((torusCoordinate 0).prodMk (torusCoordinate 1)).prodMk
    (torusCoordinate 2)).comp γ))
  exact ρ.toFun_congr _ _ fun t => (hu _).symm

/-- The coordinates of the image of a point under an integer matrix. -/
theorem torusCoordinate_matrixDiffeo (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) (i : Fin 3)
    (q : FlatTorus 3) : torusCoordinate i (matrixDiffeo M q) = torusCoordinate 0 q ^ M.1 i 0 *
      torusCoordinate 1 q ^ M.1 i 1 * torusCoordinate 2 q ^ M.1 i 2 := by
  refine (congrArg AddCircle.toCircle (Fin.sum_univ_three fun j => M.1 i j • q j)).trans ?_
  rw [AddCircle.toCircle_add, AddCircle.toCircle_add, AddCircle.toCircle_zsmul,
    AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul]
  rfl

/-- The degrees of the image of a closed curve under an integer matrix. -/
theorem degree_matrixDiffeo (M : Matrix.SpecialLinearGroup (Fin 3) ℤ) (i : Fin 3)
    (γ : C(Circle, FlatTorus 3)) :
    Circle.degree ((torusCoordinate i).comp
      ((⟨matrixDiffeo M, (matrixDiffeo M).continuous⟩ : C(FlatTorus 3, FlatTorus 3)).comp γ)) =
        ∑ j, M.1 i j * Circle.degree ((torusCoordinate j).comp γ) := by
  rw [Fin.sum_univ_three, ← Circle.degree_zpow_mul_zpow]
  refine Eq.trans (congrArg _ (ContinuousMap.ext fun z => ?_))
    ((Circle.degree_zpow_mul_zpow _ _ 1 _).trans (congrArg (· + _) (one_mul _)))
  exact (torusCoordinate_matrixDiffeo M i (γ z)).trans (congrArg (· * _) (zpow_one _).symm)

/-- **The products of a torus with the circle** are similar to the three-torus. -/
theorem Marked.IsProductOf.isSimilar_threeTorus {A : Marked} (hA : A.IsProductOf 1) :
    A.IsSimilar threeTorus := by
  obtain ⟨hS, act, hact⟩ := hA
  obtain ⟨hS', act', hact'⟩ := isProductOf_threeTorus
  obtain ⟨S, _, _, _, _, _, _, o, F, ⟨e⟩, hF, -, ho⟩ :=
    hact.exists_diffeomorph (isConnected_iff_connectedSpace.2 hS.isOfType.connectedSpace)
  obtain ⟨S', _, _, _, _, _, _, o', F', ⟨e'⟩, hF', -, ho'⟩ :=
    hact'.exists_diffeomorph (isConnected_iff_connectedSpace.2 hS'.isOfType.connectedSpace)
  obtain ⟨ψ, hψ⟩ := Surface.exists_diffeomorph_of_isOfType o o'
    (hS.isOfType.of_homeomorph e.symm) (hS'.isOfType.of_homeomorph e'.symm)
  let f : A.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3 :=
    F.symm.trans ((ψ.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans F')
  have hf (p) : f (F p) = F' (ψ p.1, p.2) := by
    show F' (Prod.map ψ id (F.symm (F p))) = _
    rw [F.symm_apply_apply]
    rfl
  have hfs (y) : A.surface y = torusCoordinate 2 (f y) := by
    rw [← surface_threeTorus, ← F.apply_symm_apply y, hf, hF', hF]
  -- the degrees of the curve
  obtain ⟨n, c, h1, h2, h3, h4⟩ := hS.isTransverseCurve
  have hc : IsCircles A.curve c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  let u : C(A.Y, FlatTorus 3) := ⟨f, f.continuous⟩
  let d (i : Fin 3) (k : Fin n) : ℤ := Circle.degree ((torusCoordinate i).comp (u.comp (c k)))
  have hd : Odd (∑ k, d 2 k) := (hc.odd_ncard_iff hS.toIsCircleMap hS.isTransverseCurve fun k => by
    rw [funext hfs]
    exact PropertyP.hasDegree_circle ((torusCoordinate 2).comp u) (c k)).1 hS.odd_ncard
  let M : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    ⟨!![1, 0, ∑ k, d 0 k; 0, 1, ∑ k, d 1 k; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
  refine isSimilar_of_forall_hasSign (f := f.trans (matrixDiffeo M))
    ((preserves_matrixDiffeo M).comp (preserves_of_apply_eq ho ho' hψ hf)
      ((matrixDiffeo M).mdifferentiable (by simp)) (f.mdifferentiable (by simp)))
    (fun y => ?_) fun ρ => ?_
  · rw [hfs]
    refine (surface_threeTorus _).trans (congrArg _ ((torusCoordinate_matrixDiffeo M 2 _).trans ?_))
    simp [M]
  obtain ⟨a, ha⟩ := exists_toFun_circleLoop_flatTorus_eq ρ
  refine ⟨(-1) ^ a 2, ?_, ?_⟩
  · refine HasSign.image (f := (⟨matrixDiffeo M, (matrixDiffeo M).continuous⟩ :
      C(FlatTorus 3, FlatTorus 3)).comp u) (f.trans (matrixDiffeo M)).toHomeomorph.isEmbedding
        ⟨n, fun k => c k, h1, h2, h3, ?_⟩
    have h5 (k : Fin n) : ρ.toFun (circleLoop ((⟨matrixDiffeo M, (matrixDiffeo M).continuous⟩ :
        C(FlatTorus 3, FlatTorus 3)).comp (u.comp (c k)))) = zpowersHom ℤˣ (-1)
          (.ofAdd (a 0 * (d 0 k + (∑ k, d 0 k) * d 2 k) + a 1 * (d 1 k + (∑ k, d 1 k) * d 2 k) +
            a 2 * d 2 k)) := by
      refine (ha _).trans (congrArg _ ?_)
      simp only [degree_matrixDiffeo]
      simp [Fin.sum_univ_three, M, d]
      ring
    obtain ⟨p, hp⟩ := hd
    refine (Finset.prod_congr rfl fun k _ => (ρ.toFun_congr _ _ fun _ => rfl).trans (h5 k)).trans ?_
    rw [← map_prod, ← ofAdd_sum, zpowersHom_apply, toAdd_ofAdd]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp]
    let m : ℤ := (a 0 * (∑ k, d 0 k) + a 1 * ∑ k, d 1 k) * (p + 1) + a 2 * p
    refine (congrArg _ (by simp only [m]; ring : _ = a 2 + (m + m))).trans ?_
    rw [zpow_add, zpow_add, Int.units_mul_self, mul_one]
  · let γ : C(Circle, FlatTorus 3) :=
      ⟨TorusAxis.circle 2 0, (TorusAxis.isSmoothEmbedding_circle 2 0).contMDiff.continuous⟩
    rw [curve_threeTorus]
    refine ⟨1, fun _ => γ, fun _ => (TorusAxis.isSmoothEmbedding_circle 2 0).isEmbedding,
      fun k l hkl => absurd (Subsingleton.elim k l) hkl, (iUnion_const _).symm, ?_⟩
    have h5 (i : Fin 3) : Circle.degree ((torusCoordinate i).comp γ) = if i = 2 then 1 else 0 := by
      split_ifs with h
      · refine Eq.trans (congrArg _ (ContinuousMap.ext fun z => ?_)) Circle.degree_id
        exact (torusCoordinate_circle i z).trans (if_pos h)
      · refine Eq.trans (congrArg _ (ContinuousMap.ext fun z => ?_)) (Circle.degree_const 1)
        exact (torusCoordinate_circle i z).trans (if_neg h)
    refine (Fin.prod_univ_one _).trans ((ha γ).trans (congrArg _ ?_))
    simp [h5]

end FurtherProofs.InstantonKnot
