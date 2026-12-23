/-
Halves of twisted spaces at a neck around a surface on which the complex structure is constant.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.CylinderPath
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.EvenDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.NeckField
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.StandardNeck

/-!
# Halves at a neck with a constant complex structure

Let a twisted space contain a neck around a surface of genus two, and let its complex structure be
constant in the frame of the neck.  If the space is cut there, then the degrees of the halves are
even.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isConjField_turn`
-/

open scoped Quaternion Matrix Manifold ContDiff
open Set Function Manifold
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [ChartedSpace ℂ R]
  [IsManifold 𝓘(ℝ, ℂ) ∞ R] {α : Fin 2 → C(R, Circle)} {l : Fin 3} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x} {K : SurfaceNeck} {r : ℝ → ℝ} {v : R → ℂ}
  {d : R ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K} {Φ : ℝ × (circleProductRoots α l).Cover → K.piece}
  [MeasurableSpace (circleProductRoots α l).Cover] [BorelSpace (circleProductRoots α l).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover} {f : OrientedFrame o}

/-- **The complex structure on the slices** of a neck which becomes a product part when the frame is
changed between two times. -/
theorem SurfaceNeck.exists_isConjField_turn (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hr : ContDiff ℝ ∞ r)
    (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v) (hv1 : ∀ x, ‖v x‖ = 1)
    (hΦ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ)
    (hb : ∀ p, K.base (Φ p) = ((r p.1 : ℂ) * (((circleProductRoots α l).proj p.2).1⁻¹ : Circle) *
      v ((circleProductRoots α l).proj p.2).2, d ((circleProductRoots α l).proj p.2).2))
    (hr0 : r 0 * deriv r 0 ≠ 0)
    (hf : f.toFun = (circleProductRoots α l).liftFrame (circleProductFrame n u))
    (hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p (cylinderFrame f.toFun i p) =
        ∑ j, A i j • K.piece.frame j (Φ p)) {X Y : TwistedSpace} {k : K.piece → X.toPiece}
    (hk : Piece.IsPart k) (hkJ : Piece.CarriesField k (fun _ => unitI) X.complexField)
    {i : X.toPiece → Y.toPiece} (hi : Piece.IsPart i) {b : ℝ}
    (hib : ∀ y m, mfderiv (𝓡 4) (𝓡 4) i (k (Φ (b, y))) (X.frame m (k (Φ (b, y)))) =
      Y.frame m (i (k (Φ (b, y))))) {S : Set ℝ} {τ : Y → ℝ}
    {A : (circleProductRoots α l).Cover → Matrix (Fin 4) (Fin 4) ℝ}
    {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) Y}
    (hj : IsProductPart (Fin 2 → ℤˣ) f.toFun Y.frame S τ A j) (h0 : 0 ∈ S)
    (hji : ∀ p, j p = i (k (Φ p))) :
    ∃ w : (circleProductRoots α l).Cover → ℍ[ℝ],
      IsHalfTurn f (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ)
        (⟨halfRotation α l, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (halfRotation α l))
        (fun y => normalField n ((circleProductRoots α l).proj y).2) w unitI ∧
      IsConjField f (Fin 2 → ℤˣ) unitI w
        fun y => quaternionTurn (A y) (X.complexField (k (Φ (0, y)))) := by
  have hft : IsTwist f.toFun pairTwist := hf ▸ RootData.isTwist _ _
  obtain ⟨B, hBs, hB0, hBG, hB⟩ := hΦ.exists_matrix K.piece.isLocalFrameOn K.piece.isTwist f.isFrame
    hft
  have hB1 : ∀ y, 0 < (B (0, y)).det := fun y => by
    obtain ⟨B', hB1, hB2⟩ := hpos (0, y)
    rwa [matrix_eq_of_sum_smul_eq K.piece.isLocalFrameOn fun i => (hB (0, y) i).symm.trans (hB2 i)]
  obtain ⟨w, hw, h1⟩ := SurfaceNeck.exists_isConjField hn hr hv hv1
    (contMDiffOn_univ.1 (hΦ.contMDiffOn.mono fun p _ => mem_univ p.1)) hb hr0 hf
    (A := fun y => B (0, y)) (fun y i => hf ▸ hB (0, y) i) hB1 unitI_mul_self
  exact ⟨w, hw, h1.of_isProductPart unitI_mul_self hkJ hk hi hΦ hft X.isComplexField.contMDiff
    X.isComplexField.mul_self X.isComplexField.smul (fun y => hB (0, y)) hib hj h0 hji⟩

end FurtherProofs.PropertyP
