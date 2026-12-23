/-
Lines that move straight, in a rotated frame and a changed parameter.
-/
import Canon.Lemmas.Jacobi.Convergence.Form
import Canon.Lemmas.Jacobi.Strands.MovingLines.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Lines that move straight

Let the lines on an interval of the parameter be, after a rotation `Q`, vertical lines through the
feet `p i + λ v i` in units `c > 0` of their direction, with `λ` increasing.  The change of
coordinates `X ↦ Q⁻¹ X`, `h ↦ c h`, `u ↦ λ u` has non-negative Jacobian, so the iterated integrals
of the pieces are those of vertical lines between the values of `λ` at the ends.

## Main definitions

* `Jacobi.Strands.straightCoord`: the change of coordinates.

## Main results

* `Jacobi.Strands.movingDensity_eq_det_mul`: the form in the new coordinates.
* `Jacobi.Strands.iterated_moving_eq`: the iterated integrals.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold Set
open scoped Kronecker

noncomputable section

namespace Jacobi.Strands

open Convergence renaming Space → Point

/-- Rotations keep the solid angle form. -/
theorem solidAngleForm_rotate (Q : Point ≃ₗᵢ[ℝ] Point)
    (hQ : LinearMap.det (Q.toLinearEquiv : Point →ₗ[ℝ] Point) = 1) (G A B : Point) :
    solidAngleForm (Q G) ![Q A, Q B] = solidAngleForm G ![A, B] := by
  have : Fact (Module.finrank ℝ Point = 3) := ⟨finrank_euclideanSpace_fin⟩
  rw [Convergence.solidAngleForm_apply, Convergence.solidAngleForm_apply,
    LinearIsometryEquiv.norm_map]
  congr 1
  have e : (![Q G, Q A, Q B] : Fin 3 → Point) = Q ∘ ![G, A, B] := by
    funext i; fin_cases i <;> rfl
  rw [e]
  exact
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation).volumeForm_comp_linearIsometryEquiv
      Q (by rw [hQ]; exact one_pos) ![G, A, B]

variable {t s n : ℕ}

/-- Rotations keep the product of the direction forms. -/
theorem directionFormValue_rotate (Q : Point ≃ₗᵢ[ℝ] Point)
    (hQ : LinearMap.det (Q.toLinearEquiv : Point →ₗ[ℝ] Point) = 1) (D : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s))) (q : Fin t ⊕ Fin s → Point)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Point) :
    D.directionFormValue T (fun b => Q (q b)) (fun a b => Q (w a b)) =
      D.directionFormValue T q w := by
  simp only [Diagram.directionFormValue, ← map_sub, solidAngleForm_rotate Q hQ]

variable (p v : Feet n) (col : Fin s → Fin n) (root : Fin s) (Q : Point ≃ₗᵢ[ℝ] Point) (c : ℝ)
  (lam : ℝ → ℝ)

/-- The configuration on vertical lines of a configuration on straight moving lines. -/
def straightCoord (x : Coord t s) : Coord t s :=
  Sum.elim (fun a => Q.symm (WithLp.toLp 2 fun j => x (Sum.inl (a.1, j))) a.2)
    fun l => if l = root then lam (x (Sum.inr root)) else c * x (Sum.inr l)

/-- The matrix of `Q⁻¹`. -/
def inverseMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Q.symm.toLinearEquiv : Point →ₗ[ℝ] Point)

/-- The derivative of the change of coordinates. -/
def straightDeriv (x : Coord t s) : Coord t s →L[ℝ] Coord t s :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.fromBlocks
    ((1 : Matrix (Fin t) (Fin t) ℝ) ⊗ₖ inverseMatrix Q) 0 0
    (Matrix.diagonal fun l => if l = root then deriv lam (x (Sum.inr root)) else c)))

/-- The Jacobian. -/
theorem det_straightDeriv (hQ : LinearMap.det (Q.toLinearEquiv : Point →ₗ[ℝ] Point) = 1)
    (x : Coord t s) :
    (straightDeriv root Q c lam x).det =
      ∏ l, if l = root then deriv lam (x (Sum.inr root)) else c := by
  have hinv : (inverseMatrix Q).det = 1 := by
    rw [inverseMatrix, LinearMap.det_toMatrix]
    have h := congrArg LinearMap.det (show (Q.symm.toLinearEquiv : Point →ₗ[ℝ] Point) ∘ₗ
      (Q.toLinearEquiv : Point →ₗ[ℝ] Point) = LinearMap.id from LinearMap.ext fun y => by simp)
    rwa [LinearMap.det_comp, hQ, mul_one, LinearMap.det_id] at h
  rw [straightDeriv, ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap]
  rw [LinearMap.det_toLin', Matrix.det_fromBlocks_zero₂₁, Matrix.det_kronecker, Matrix.det_one,
    hinv, Matrix.det_diagonal]
  simp

/-- The derivative is the derivative. -/
theorem hasFDerivAt_straightCoord {x : Coord t s}
    (hlam : DifferentiableAt ℝ lam (x (Sum.inr root))) :
    HasFDerivAt (straightCoord root Q c lam) (straightDeriv root Q c lam x) x := by
  have hcoord : ∀ (v : Coord t s) (a : Fin t) (i : Fin 3),
      straightDeriv root Q c lam x v (Sum.inl (a, i)) =
        Q.symm (WithLp.toLp 2 fun j => v (Sum.inl (a, j))) i := by
    intro v a i
    have h := congrFun (LinearMap.toMatrix_mulVec_repr
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (Q.symm.toLinearEquiv : Point →ₗ[ℝ] Point) (WithLp.toLp 2 fun j => v (Sum.inl (a, j)))) i
    simp [straightDeriv, inverseMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, EuclideanSpace.basisFun_repr] at h ⊢
    exact h
  have hleg : ∀ (v : Coord t s) (l : Fin s), straightDeriv root Q c lam x v (Sum.inr l) =
      if l = root then deriv lam (x (Sum.inr root)) * v (Sum.inr root) else c * v (Sum.inr l) := by
    intro v l
    by_cases h : l = root <;>
      simp [straightDeriv, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, h]
  refine hasFDerivAt_pi'.2 fun b => ?_
  rcases b with ⟨a, i⟩ | l
  · let F : Coord t s →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
      ((Q.symm : Point →L[ℝ] Point).comp
        (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Point).comp
          (ContinuousLinearMap.pi fun j =>
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
              (Sum.inl (a, j)))))
    refine (F.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    exact (hcoord w a i).symm
  · by_cases h : l = root
    · subst h
      have hd := hlam.hasDerivAt.comp_hasFDerivAt x
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) (Sum.inr l) x)
      simp only [straightCoord, Sum.elim_inr, if_true]
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [hleg]
    · have hd := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
        (Sum.inr l) x).const_mul c
      simp only [straightCoord, Sum.elim_inr, if_neg h]
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [hleg, h]

/-- The heights are multiplied by the length of the direction. -/
theorem height_straightCoord (l : Fin s) (x : Coord t s) :
    height root l (straightCoord root Q c lam x) = c * height root l x := by
  by_cases h : l = root <;> simp [height, coordinate, straightCoord, h]

section moving

variable (T : ℝ → Point) (A : Fin n → ℝ → Point) {a b : ℝ}
  (hT : ∀ u ∈ Ioo a b, T u = c • Q (EuclideanSpace.single 2 1))
  (hA : ∀ i, ∀ u ∈ Ioo a b, A i u = Q !₂[p i 0 + lam u * v i 0, p i 1 + lam u * v i 1, 0])

include hT hA in
/-- The points are the rotated points on vertical lines. -/
theorem movingPoint_eq {x : Coord t s} (hx : x (Sum.inr root) ∈ Ioo a b) (w : Fin t ⊕ Fin s) :
    movingPoint T A col root x w = Q (point p v col root (straightCoord root Q c lam x) w) := by
  rcases w with a' | l
  · have e : point p v col root (straightCoord root Q c lam x) (Sum.inl a') =
        Q.symm (WithLp.toLp 2 fun j => x (Sum.inl (a', j))) := by
      ext i
      simp [point, pointMap, coordinate, straightCoord]
    rw [e, LinearIsometryEquiv.apply_symm_apply]
    rfl
  · simp only [movingPoint, Sum.elim_inr, hT _ hx, hA _ _ hx]
    rw [smul_smul, ← map_smul, ← map_add]
    refine congrArg Q ?_
    ext i
    fin_cases i
    · simp [point, pointMap, straightCoord, coordinate, mul_comm]
    · simp [point, pointMap, straightCoord, coordinate, mul_comm]
    · simp [point, pointMap, height_straightCoord, mul_comm]

include hT hA in
/-- **The form in the coordinates of vertical lines.** -/
theorem movingDensity_eq_det_mul (hQ : LinearMap.det (Q.toLinearEquiv : Point →ₗ[ℝ] Point) = 1)
    (D : Diagram (Fin t) (Fin s)) {x : Coord t s} (hx : x (Sum.inr root) ∈ Ioo a b)
    (hlam : DifferentiableAt ℝ lam (x (Sum.inr root))) :
    movingDensity T A col root D x = (straightDeriv root Q c lam x).det *
      D.directionFormValue D.edgeTails (point p v col root (straightCoord root Q c lam x))
        (velocityVector v col root) := by
  set Φ := straightCoord root Q c lam
  set Φ' := straightDeriv root Q c lam x
  let Pl : Coord t s →L[ℝ] Fin t ⊕ Fin s → Point := ContinuousLinearMap.pi fun w =>
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Point).comp
      (ContinuousLinearMap.pi fun i => SlopeSystem.linearPart (pointMap p v col root w i))
  have hpoint : HasFDerivAt (point p v col root) Pl (Φ x) := hasFDerivAt_pi.2 fun w =>
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp (Φ x)
      (hasFDerivAt_pi.2 fun i => SlopeSystem.hasFDerivAt_affine _ _)
  let Qpi : (Fin t ⊕ Fin s → Point) →L[ℝ] Fin t ⊕ Fin s → Point := ContinuousLinearMap.pi fun w =>
    (Q : Point →L[ℝ] Point).comp (ContinuousLinearMap.proj w)
  have hev : movingPoint T A col root =ᶠ[nhds x] fun y => Qpi (point p v col root (Φ y)) := by
    filter_upwards [(isOpen_Ioo.preimage (continuous_apply (Sum.inr root))).mem_nhds hx] with y hy
    exact funext fun w => movingPoint_eq p v col root Q c lam T A hT hA hy w
  have hd := (Qpi.hasFDerivAt.comp x (hpoint.comp x
    (hasFDerivAt_straightCoord root Q c lam hlam))).congr_of_eventuallyEq hev
  rw [movingDensity, hd.fderiv, show movingPoint T A col root x =
    fun w => Q (point p v col root (Φ x) w) from funext fun w =>
      movingPoint_eq p v col root Q c lam T A hT hA hx w]
  change D.directionFormValue D.edgeTails (fun w => Q (point p v col root (Φ x) w))
    (fun h w => Q (Pl (Φ' (Pi.single h 1)) w)) = _
  rw [directionFormValue_rotate Q hQ]
  have hT' := Invariance.isEdgeDirection_edgeTails D
  rw [Convergence.directionFormValue_eq_pairForm D hT',
    Convergence.directionFormValue_eq_pairForm D hT']
  rw [mul_left_comm]
  congr 1
  have hvel : ∀ h, Pl (Pi.single h 1) = velocityVector v col root h := fun h => by
    funext w
    ext i
    exact linear_pointMap p v col root w i h
  change _ = LinearMap.det (Φ' : Coord t s →ₗ[ℝ] Coord t s) * _
  rw [show velocityVector v col root = fun h => Pl (Pi.basisFun ℝ _ h) from funext fun h => by
    rw [Pi.basisFun_apply, hvel]]
  rw [Convergence.pairForm_apply, Convergence.pairForm_apply]
  have key := Convergence.pairForm_comp (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT')
    (fun h => point p v col root (Φ x) (Diagram.vertexOf (D.pair h)) -
      point p v col root (Φ x) (Diagram.vertexOf h))
    (fun h => (Convergence.edgeVelocity D h).comp (Pl : Coord t s →ₗ[ℝ] Fin t ⊕ Fin s → Point))
    (Pi.basisFun ℝ (HalfEdge (Fin t) (Fin s))) (Φ' : Coord t s →ₗ[ℝ] Coord t s)
  rw [Convergence.pairForm_apply, Convergence.pairForm_apply] at key
  simpa [Pi.basisFun_apply] using key

/-- The linear part of the vertical difference of two vertices is not zero. -/
theorem linear_edge_ne_zero {w w' : Fin t ⊕ Fin s} (h : w ≠ w') :
    (pointMap p v col root w 2 - pointMap p v col root w' 2).linear ≠ 0 := by
  have key : ∀ a, velocityVector v col root a w 2 - velocityVector v col root a w' 2 ≠ 0 →
      (pointMap p v col root w 2 - pointMap p v col root w' 2).linear ≠ 0 := fun a ha e => ha (by
    rw [← linear_pointMap p v col root w 2 a, ← linear_pointMap p v col root w' 2 a]
    exact LinearMap.congr_fun e (Pi.single a 1))
  rcases w with k | l
  · exact key (Sum.inl (k, 2)) (by simp [velocityVector, h.symm])
  · by_cases hl : l = root
    · rcases w' with k | l'
      · exact key (Sum.inl (k, 2)) (by simp [velocityVector, h])
      · have hl' : l' ≠ root := fun e => h (by rw [hl, e])
        exact key (Sum.inr l') (by simp [velocityVector, hl', h])
    · exact key (Sum.inr l) (by simp [velocityVector, hl, h.symm])

/-- Horizontal edges carry nothing. -/
theorem setIntegral_movingDomain (D : Diagram (Fin t) (Fin s)) (J : Set ℝ) (G : Coord t s → ℝ) :
    ∫ x in movingDomain col root J,
        D.directionFormValue D.edgeTails (point p v col root x) (velocityVector v col root) * G x =
      ∫ x in admissible p v col root D J,
        D.directionFormValue D.edgeTails (point p v col root x) (velocityVector v col root) *
          G x := by
  by_cases hloop : ∃ h, Diagram.vertexOf (D.pair h) = Diagram.vertexOf h
  · obtain ⟨h₀, hh⟩ := hloop
    obtain ⟨h, hT, hh⟩ : ∃ h ∈ D.edgeTails, Diagram.vertexOf (D.pair h) = Diagram.vertexOf h := by
      by_cases hm : h₀ ∈ D.edgeTails
      · exact ⟨h₀, hm, hh⟩
      · exact ⟨D.pair h₀, (Invariance.isEdgeDirection_edgeTails D _).2 (by rwa [D.pair_pair]),
          by rw [D.pair_pair, hh]⟩
    have h0 : ∀ x : Coord t s,
        D.directionFormValue D.edgeTails (point p v col root x) (velocityVector v col root) = 0 :=
      fun x => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
        mul_eq_zero_of_right _ (Finset.prod_eq_zero hT
          ((solidAngleForm _).map_coord_zero 0 (by simp [hh]))))
    simp [h0]
  · push Not at hloop
    refine setIntegral_congr_set ?_
    have hreg : ∀ᵐ x : Coord t s, (system p v col root D).Regular x := by
      refine ae_all_iff.2 fun h => measure_eq_zero_iff_ae_notMem.1 ?_
      exact SlopeSystem.volume_levelSet _ (linear_edge_ne_zero p v col root (hloop _)) 0
    filter_upwards [hreg] with x hx
    exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-- The configuration integral with a weight of the parameter, in the slopes. -/
theorem setIntegral_admissible_mul (D : Diagram (Fin t) (Fin s)) {J : Set ℝ}
    (hJ : MeasurableSet J) (G : ℝ → ℝ) :
    ∫ x in admissible p v col root D J,
        D.directionFormValue D.edgeTails (point p v col root x) (velocityVector v col root) *
          G (x (Sum.inr root)) =
      ∫ u in admissibleSlopes p v col root D J, weightDensity p v col root D u *
        G ((system p v col root D).solve u (Sum.inr root)) := by
  set S := system p v col root D
  rw [admissibleSlopes, ← S.setIntegral_eq (measurableSet_admissible p v col root D hJ)
    (fun x hx => hx.1)]
  refine setIntegral_congr_fun (measurableSet_admissible p v col root D hJ) fun x hx => ?_
  by_cases hdet : (S.matrix (S.slope x)).det = 0
  · rw [directionFormValue_eq_det p v col root D hx.1]
    simp only [show (system p v col root D).slopeDeriv x = S.slopeDeriv x from rfl,
      S.det_slopeDeriv, hdet, mul_zero, abs_zero, zero_mul]
  · rw [directionFormValue_eq p v col root D hx.1 hdet, ← S.eq_solve hdet hx.1 rfl, mul_assoc]

variable (hQ : LinearMap.det (Q.toLinearEquiv : Point →ₗ[ℝ] Point) = 1) (hc : 0 < c)
  (hcont : ContinuousOn lam (Icc a b)) (hmono : StrictMonoOn lam (Icc a b))
  (hdiff : DifferentiableOn ℝ lam (Ioo a b))

include hc hcont hmono in
/-- The configurations go onto those between the values of the parameter. -/
theorem image_straightCoord {a' : ℝ} (ha : a ≤ a') (hb : a' ≤ b) :
    straightCoord root Q c lam '' movingDomain (t := t) col root (Ioo a' b) =
      movingDomain col root (Ioo (lam a') (lam b)) := by
  have hsub : Icc a' b ⊆ Icc a b := Icc_subset_Icc_left ha
  have horder : ∀ (x : Coord t s) l l', height root l (straightCoord root Q c lam x) <
      height root l' (straightCoord root Q c lam x) ↔ height root l x < height root l' x := by
    intro x l l'
    rw [height_straightCoord, height_straightCoord]
    exact mul_lt_mul_iff_of_pos_left hc
  ext y
  constructor
  · rintro ⟨x, ⟨hx, ho⟩, rfl⟩
    refine ⟨?_, fun l l' h1 h2 => (horder x l l').2 (ho l l' h1 h2)⟩
    simp only [straightCoord, Sum.elim_inr, if_true]
    exact ⟨(hmono.mono hsub) (left_mem_Icc.2 hb) (Ioo_subset_Icc_self hx) hx.1,
      (hmono.mono hsub) (Ioo_subset_Icc_self hx) (right_mem_Icc.2 hb) hx.2⟩
  · rintro ⟨hy, ho⟩
    obtain ⟨u, hu, hlu⟩ := intermediate_value_Ioo hb (hcont.mono hsub) hy
    let x : Coord t s := Sum.elim (fun w => Q (WithLp.toLp 2 fun j => y (Sum.inl (w.1, j))) w.2)
      fun l => if l = root then u else y (Sum.inr l) / c
    have hxy : straightCoord root Q c lam x = y := by
      funext h
      rcases h with ⟨w, i⟩ | l
      · change Q.symm (WithLp.toLp 2 fun j => Q (WithLp.toLp 2 fun j => y (Sum.inl (w, j))) j) i = _
        rw [WithLp.toLp_ofLp, LinearIsometryEquiv.symm_apply_apply]
      · by_cases h : l = root
        · subst h; simp [straightCoord, x, hlu]
        · simp [straightCoord, x, h, mul_div_cancel₀ _ hc.ne']
    refine ⟨x, ⟨by simpa [x] using hu, fun l l' h1 h2 => (horder x l l').1 ?_⟩, hxy⟩
    rw [hxy]
    exact ho l l' h1 h2

include hc hmono in
/-- The change of coordinates is one-to-one. -/
theorem injOn_straightCoord {a' : ℝ} (ha : a ≤ a') :
    InjOn (straightCoord root Q c lam) (movingDomain (t := t) col root (Ioo a' b)) := by
  intro x hx y hy e
  have hmem : ∀ {z : Coord t s}, z ∈ movingDomain col root (Ioo a' b) →
      z (Sum.inr root) ∈ Icc a b := fun hz => ⟨ha.trans hz.1.1.le, hz.1.2.le⟩
  have hroot : x (Sum.inr root) = y (Sum.inr root) :=
    hmono.injOn (hmem hx) (hmem hy) (by simpa [straightCoord] using congrFun e (Sum.inr root))
  funext h
  rcases h with ⟨w, i⟩ | l
  · have h1 : (WithLp.toLp 2 fun j => x (Sum.inl (w, j)) : Point) =
        WithLp.toLp 2 fun j => y (Sum.inl (w, j)) :=
      Q.symm.injective (PiLp.ext fun j => by
        simpa [straightCoord] using congrFun e (Sum.inl (w, j)))
    exact congrFun (WithLp.toLp_injective 2 h1) i
  · by_cases h : l = root
    · rw [h, hroot]
    · simpa [straightCoord, h, hc.ne'] using congrFun e (Sum.inr l)

include hQ hc hcont hmono hdiff hT hA in
/-- **One piece with a weight of the parameter.** -/
theorem setIntegral_movingPieceDensity_mul {J : Set ℝ} (hJ : Ioo a b ⊆ J) (P : Piece n) {a' : ℝ}
    (ha : a ≤ a') (hb : a' ≤ b) (G : ℝ → ℝ) :
    ∫ x in {x | movingPieceParameter P x ∈ Ioo a' b},
        movingPieceDensity T A J P x * G (lam (movingPieceParameter P x)) =
      ∫ u in {u | pieceParameter p v P u ∈ Ioo (lam a') (lam b)},
        pieceDensity p v P u * G (pieceParameter p v P u) := by
  have hI : Ioo a' b ⊆ Ioo a b := Ioo_subset_Ioo_left ha
  set S := movingDomain (t := P.t) P.col 0 (Ioo a' b)
  have hS : MeasurableSet S := measurableSet_movingDomain P.col 0 measurableSet_Ioo
  have hdet : ∀ x ∈ S, 0 ≤ (straightDeriv 0 Q c lam x).det := by
    intro x hx
    rw [det_straightDeriv 0 Q c lam hQ]
    refine Finset.prod_nonneg fun l _ => ?_
    split_ifs
    · rw [← derivWithin_of_isOpen isOpen_Ioo (hI hx.1)]
      exact (hmono.monotoneOn.mono Ioo_subset_Icc_self).derivWithin_nonneg
    · exact hc.le
  have hleft : ∫ x in {x | movingPieceParameter P x ∈ Ioo a' b},
      movingPieceDensity T A J P x * G (lam (movingPieceParameter P x)) =
      ∫ x in S, |(straightDeriv 0 Q c lam x).det| •
        ((fun y : Coord P.t (P.s + 1) => P.graph.directionFormValue P.graph.edgeTails
          (point p v P.col 0 y) (velocityVector v P.col 0) * G (y (Sum.inr 0)))
            (straightCoord 0 Q c lam x)) := by
    have hpar : MeasurableSet
        {x : Coord P.t (P.s + 1) | movingPieceParameter P x ∈ Ioo a' b} :=
      (measurable_pi_apply (Sum.inr 0)) measurableSet_Ioo
    rw [← integral_indicator hpar, ← integral_indicator hS]
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x | movingPieceParameter P x ∈ Ioo a' b}
          from hx.1), movingPieceDensity,
        indicator_of_mem (show x ∈ movingDomain P.col 0 J from ⟨hJ (hI hx.1), hx.2⟩),
        movingDensity_eq_det_mul p v P.col 0 Q c lam T A hT hA hQ P.graph (hI hx.1)
          ((hdiff _ (hI hx.1)).differentiableAt (isOpen_Ioo.mem_nhds (hI hx.1))),
        abs_of_nonneg (hdet x hx), smul_eq_mul, mul_assoc]
      simp [straightCoord, movingPieceParameter]
    · rw [indicator_of_notMem hx]
      refine Set.indicator_apply_eq_zero.2 fun h => ?_
      rw [movingPieceDensity, indicator_of_notMem (fun hm => hx ⟨h, hm.2⟩), zero_mul]
  have hd : ∀ x ∈ S, HasFDerivWithinAt (straightCoord 0 Q c lam)
      (straightDeriv 0 Q c lam x) S x := fun x hx =>
    (hasFDerivAt_straightCoord 0 Q c lam
      ((hdiff _ (hI hx.1)).differentiableAt (isOpen_Ioo.mem_nhds (hI hx.1)))).hasFDerivWithinAt
  rw [hleft, ← integral_image_eq_integral_abs_det_fderiv_smul volume hS hd
      (injOn_straightCoord P.col 0 Q c lam hc hmono ha)
      (fun y : Coord P.t (P.s + 1) => P.graph.directionFormValue P.graph.edgeTails
        (point p v P.col 0 y) (velocityVector v P.col 0) * G (y (Sum.inr 0))),
    image_straightCoord P.col 0 Q c lam hc hcont hmono ha hb,
    setIntegral_movingDomain p v P.col 0 P.graph _ fun y => G (y (Sum.inr 0)),
    setIntegral_admissible_mul p v P.col 0 P.graph measurableSet_Ioo]
  have hpar : MeasurableSet {u | pieceParameter p v P u ∈ Ioo (lam a') (lam b)} :=
    (isDensityFamily_piece p v).measurable P measurableSet_Ioo
  rw [← integral_indicator hpar,
    ← integral_indicator (measurableSet_admissibleSlopes p v P.col 0 P.graph measurableSet_Ioo)]
  refine congrArg _ (funext fun u => ?_)
  by_cases h : u ∈ admissibleSlopes p v P.col 0 P.graph (Ioo (lam a') (lam b))
  · rw [indicator_of_mem h, indicator_of_mem (show u ∈ {u | pieceParameter p v P u ∈
        Ioo (lam a') (lam b)} from h.2.2.1), pieceDensity,
      indicator_of_mem (show u ∈ admissibleSlopes p v P.col 0 P.graph univ from
        ⟨h.1, h.2.1, mem_univ _, h.2.2.2⟩)]
    rfl
  · rw [indicator_of_notMem h]
    refine (Set.indicator_apply_eq_zero.2 fun hu => ?_).symm
    rw [pieceDensity, indicator_of_notMem (fun h' => h ⟨h'.1, h'.2.1, hu, h'.2.2.2⟩), zero_mul]

include hQ hc hcont hmono hdiff hT hA in
/-- **Straight lines give the iterated integrals of vertical lines.** -/
theorem iterated_moving_eq {J : Set ℝ} (hJ : Ioo a b ⊆ J) (L : List (Piece n)) {a' : ℝ}
    (ha : a ≤ a') (hb : a' ≤ b) :
    iterated (movingPieceDensity T A J) movingPieceParameter L a' b =
      iterated (pieceDensity p v) (pieceParameter p v) L (lam a') (lam b) := by
  induction L generalizing a' with
  | nil => rfl
  | cons P L ih =>
    rw [iterated, iterated, ← setIntegral_movingPieceDensity_mul p v Q c lam T A hT hA hQ hc hcont
      hmono hdiff hJ P ha hb fun r => iterated (pieceDensity p v) (pieceParameter p v) L r (lam b)]
    refine setIntegral_congr_fun ((measurable_pi_apply (Sum.inr 0)) measurableSet_Ioo)
      fun x hx => ?_
    exact congrArg (_ * ·) (ih (ha.trans hx.1.le) hx.2.le)

end moving

end Jacobi.Strands

end
