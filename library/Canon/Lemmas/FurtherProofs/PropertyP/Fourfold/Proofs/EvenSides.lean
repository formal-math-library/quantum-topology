/-
The degree of the sides of a neck of genus two.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.NeckHalves
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces

/-!
# The sides of a neck of genus two

Let the complex structure of a twisted space be constant on a neck of genus two.  Then all halves
which end at this neck have even degree, for each stable frame of the surface.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.inFrame`: another frame of the slice.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_isCylinder_even_degree`
-/

open scoped Quaternion Matrix Manifold ContDiff
open Set Function Manifold
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

/-- **Another frame** of the slice with the same orientation. -/
theorem SurfaceNeck.IsCylinder.inFrame {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N]
    {o : Manifold.Orientation (𝓡 3) N} {f₀ : OrientedFrame o} {K : SurfaceNeck}
    {Φ : ℝ × N → K.piece} (h : K.IsCylinder Φ f₀.toFun) (f : OrientedFrame o) :
    K.IsCylinder Φ f.toFun := by
  refine ⟨h.isCylinderMap, h.surjective, fun p => ?_, h.exists_plane_eq⟩
  obtain ⟨A, hA, hAe⟩ := h.exists_matrix p
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (f₀.transition f p.2 i)
  have hT : T.det = (f₀.transition f p.2).det := by
    have h1 : T.submatrix Fin.succ (Fin.succAbove 0) = f₀.transition f p.2 := rfl
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_, h1]
    · simp [T]
    · simp [T]
  have hTe (i) : cylinderFrame f.toFun i p = ∑ j, T i j • cylinderFrame f₀.toFun j p := by
    refine Eq.trans ?_ (InstantonFloer.sum_smul_cons (E := EuclideanSpace ℝ (Fin 3))
      (fun i => f₀.toFun i p.2) (T i)).symm
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
    · show (0 : EuclideanSpace ℝ (Fin 3)) = ∑ j : Fin 3, (0 : ℝ) • f₀.toFun j p.2
      exact (Finset.sum_eq_zero fun j _ => zero_smul ℝ (f₀.toFun j p.2)).symm
    · exact f₀.isFrame.coeff_sum_eq (f.toFun i) (mem_univ p.2)
  refine ⟨T * A, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, hT]
    exact mul_pos (det_transition_pos f₀ f p.2) hA
  · rw [hTe, map_sum]
    simp only [map_smul, hAe, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [ChartedSpace ℂ R]
  [IsManifold 𝓘(ℝ, ℂ) ∞ R] {up low : ℂ → R} {α : Fin 2 → C(R, Circle)} {n n' : Fin 3 → R → ℝ}
  {u u' : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
  [MeasurableSpace (circleProductRoots α 0).Cover] [BorelSpace (circleProductRoots α 0).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α 0).Cover} {f₀ f : OrientedFrame o}

/-- **Halves which end at a neck of genus two** have even degree if the complex structure is
constant on the neck. -/
theorem SurfaceNeck.exists_isCylinder_even_degree (oR : Manifold.Orientation 𝓘(ℝ, ℂ) R)
    (hR : Surface.IsOfType R 2 0 0) (h : IsFramedDoubleTorus up low α n u)
    (hf₀ : f₀.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n u))
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n' u')
    (hf : f.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n' u')) (K : SurfaceNeck)
    (hK : K.complexity = 2) :
    ∃ Φ : ℝ × (circleProductRoots α 0).Cover → K.piece, K.IsCylinder Φ f.toFun ∧ K.IsStandard Φ ∧
      ∀ ⦃X Y : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄, Piece.IsPart k →
        Piece.CarriesField k (fun _ => unitI) X.complexField →
        ∀ ⦃i : X.toPiece → Y.toPiece⦄, Piece.IsPart i → ∀ ⦃b : ℝ⦄,
        (∀ y m, mfderiv (𝓡 4) (𝓡 4) i (k (Φ (b, y))) (X.frame m (k (Φ (b, y)))) =
          Y.frame m (i (k (Φ (b, y))))) → ∀ ⦃S : Set ℝ⦄ ⦃τ : Y → ℝ⦄
        ⦃A : (circleProductRoots α 0).Cover → Matrix (Fin 4) (Fin 4) ℝ⦄
        ⦃j : OpenPartialHomeomorph (ℝ × (circleProductRoots α 0).Cover) Y⦄,
        IsProductPart (Fin 2 → ℤˣ) f.toFun Y.frame S τ A j → 0 ∈ S → (∀ p, j p = i (k (Φ p))) →
        ∀ ⦃c : (circleProductRoots α 0).Cover → ℍ[ℝ]⦄, (∀ y, X.complexField (k (Φ (0, y))) = c y) →
        ∀ (L : TwistedHalf f.toFun A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
          (ht : IsTwist f.toFun pairTwist) ⦃δ : ℝ⦄,
          Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
            (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)) → Even (L.degree δ) := by
  obtain ⟨Φ, c, d, v, hc, h1, h2, h3, h4, hv1, h5, h6⟩ := K.exists_isCylinderMap oR hR h hK
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hΦ : K.IsCylinder Φ f.toFun := by
    refine IsCylinder.inFrame (f₀ := f₀) ⟨h1, h2, hf₀ ▸ h3, c,
      fun y => (((circleProductRoots α 0).proj y).1⁻¹ : Circle) *
        v ((circleProductRoots α 0).proj y).2, hc0, fun y => ?_, fun p => ?_⟩ f
    · rw [norm_mul, hv1, Circle.norm_coe, mul_one]
    · rw [plane, h6, mul_assoc]
  refine ⟨Φ, hΦ, h5, fun X Y k hk hkJ i hi b hib S τ A j hj h0 hji e he L _ _ ht δ hδ => ?_⟩
  obtain rfl := funext he
  obtain ⟨e, he, h7⟩ := hasStrictDerivAt_neckRadius (c * 0)
  have h8 := h7.hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)
  rw [mul_one] at h8
  obtain ⟨w, hw, hw'⟩ := SurfaceNeck.exists_isConjField_turn (l := 0)
    (r := fun t => neckRadius (c * t)) hn
    (contDiff_neckRadius.comp (contDiff_const.mul contDiff_id)) h4 hv1 h1 h6
    (mul_ne_zero (neckRadius_pos _).ne' (h8.deriv.trans_ne (mul_ne_zero he.ne' hc0))) hf
    hΦ.exists_matrix hk hkJ hi hib hj h0 hji
  exact L.even_degree ht (hf ▸ isTwist_halfRotation hn) hw (fun h9 => by
    simpa [endDegree] using congrFun h9 0) hw' hδ

end FurtherProofs.PropertyP
