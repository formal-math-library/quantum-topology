/-
Surjective parts are diffeomorphisms which carry frames to each other.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Path
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Forms

/-!
# Surjective parts

## Main result

* `FurtherProofs.PropertyP.Piece.IsPart.exists_isFrameDiffeo`: a part which is the whole space
  carries a second frame to the frame of this space.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold VectorField

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Y : TwistedSpace} {f : X.toPiece → Y.toPiece}

/-- **A surjective part** is a diffeomorphism which carries a frame to the given one. -/
theorem Piece.IsPart.exists_isFrameDiffeo (hf : Piece.IsPart f) (hs : Function.Surjective f) :
    ∃ (φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y) (e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x),
      (∀ x, φ x = f x) ∧ IsFrameDiffeo (Fin 2 → ℤˣ) e' Y.frame φ ∧
      IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ ∧ IsTwist e' pairTwist ∧
      ∀ (x : X) (A : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ i, mfderiv (𝓡 4) (𝓡 4) f x (X.toPiece.frame i x) =
          ∑ j, A i j • Y.toPiece.frame j (f x)) → A * frameMatrix X.isLocalFrameOn e' x = 1 := by
  have hb := hf.bijective_mfderiv
  set φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y := hf.isLocalDiffeomorph.diffeomorphOfBijective ⟨hf.injective, hs⟩
  set e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x := fun i =>
    mpullback (𝓡 4) (𝓡 4) φ (Y.frame i)
  have he' : ∀ x i, mfderiv (𝓡 4) (𝓡 4) φ x (e' i x) = Y.frame i (φ x) := fun x i =>
    mfderiv_mpullback_of_bijective (hb x) (Y.frame i)
  have hl : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ :=
    isLocalFrameOn_mpullback_of_bijective Y.isLocalFrameOn φ.contMDiff hb
  have hφ : ∀ (g : Fin 2 → ℤˣ) x, φ (g • x) = g • φ x := hf.map_smul
  refine ⟨φ, e', fun x => rfl, ⟨hφ, he'⟩, hl, { X.isTwist with mfderiv_smul := fun g i x => ?_ },
    fun x A hA => ?_⟩
  · refine (hb (g • x)).1 ?_
    have hg : ∀ {Z : TwistedSpace} (z : Z), MDifferentiableAt (𝓡 4) (𝓡 4) (g • · : Z → Z) z :=
      fun {Z} z => (Z.isTwist.contMDiff_smul g).mdifferentiableAt (by simp)
    have hd : ∀ z, MDifferentiableAt (𝓡 4) (𝓡 4) φ z := fun z =>
      φ.contMDiff.mdifferentiable (by simp) z
    have h1 : mfderiv (𝓡 4) (𝓡 4) φ (g • x) (mfderiv (𝓡 4) (𝓡 4) (g • · : X → X) x (e' i x)) =
        mfderiv (𝓡 4) (𝓡 4) (g • · : Y → Y) (φ x) (mfderiv (𝓡 4) (𝓡 4) φ x (e' i x)) := by
      rw [← mfderiv_comp_apply x (hd _) (hg x), ← mfderiv_comp_apply x (hg _) (hd x)]
      exact congrArg (fun F : X → Y =>
        (mfderiv (𝓡 4) (𝓡 4) F x (e' i x) : EuclideanSpace ℝ (Fin 4))) (funext (hφ g))
    refine h1.trans ?_
    rw [he' x i, Y.isTwist.mfderiv_smul]
    exact (congrArg (fun y => (Y.frame i y : EuclideanSpace ℝ (Fin 4))) (hφ g x)).symm.trans
      (he' (g • x) i).symm
  · have h1 : frameMatrix hl X.frame x = A := frameMatrix_eq hl fun i => (hb x).1 (by
      refine (hA i).trans (Eq.trans ?_ (map_sum (mfderiv (𝓡 4) (𝓡 4) φ x) (fun j => A i j • e' j x)
        Finset.univ).symm)
      exact Finset.sum_congr rfl fun j _ => (congrArg (A i j • ·) (he' x j).symm).trans
        (_root_.map_smul (mfderiv (𝓡 4) (𝓡 4) φ x) (A i j) (e' j x)).symm)
    rw [← h1]
    exact (frameMatrix_mul X.isLocalFrameOn hl x).trans
      (frameMatrix_eq _ fun i => by simp [Matrix.one_apply])

end FurtherProofs.PropertyP
