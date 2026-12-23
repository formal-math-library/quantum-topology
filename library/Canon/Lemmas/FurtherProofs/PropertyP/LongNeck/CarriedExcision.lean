/-
Halves of a twisted space with the complex structure of an embedding.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FrameRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.StraightFrame

/-!
# Excision along an embedding which carries the complex structures

A half without torus ends is embedded in a twisted space.  If the embedding carries the complex
structures, the space is turned so that the half is a half of it, and the rest is the other half.

## Main result

* `FurtherProofs.PropertyP.TwistedSpace.exists_isComplement_of_carriesField`
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The rest of a twisted space** outside the image of a half without torus ends, if the embedding
of the half carries the complex structures: it is the other half of a turned space. -/
theorem TwistedSpace.exists_isComplement_of_carriesField [CompactSpace N] [Nonempty N]
    (X : TwistedSpace) (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) (hR : R.card = 0)
    {φ : R.toPiece → X.toPiece} (hφ : Piece.IsPart φ)
    (hφc : Piece.CarriesField φ R.complexField X.complexField)
    (hj : ∀ x ∉ φ '' {x | R.neckTime x ≤ 6}, ∀ t, ∃ y, t < X.time y ∧
      JoinedIn (φ '' {x | R.neckTime x ≤ 6})ᶜ x y) :
    ∃ (Y : TwistedSpace) (g : Y.toPiece → X.toPiece) (φ' : R.toPiece → Y.toPiece)
      (L : TwistedHalf f A c) (l : L.toPiece → Y.toPiece), Piece.IsPart g ∧ Surjective g ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, Piece.IsRotationAt g x) ∧ (∀ x, g (φ' x) = φ x) ∧
      L.IsComplement l φ' := by
  have : Nonempty X.toPiece := ⟨φ (R.neck (1, Classical.arbitrary N))⟩
  obtain ⟨T, hT, hTc⟩ := hφc
  obtain ⟨Y, h, U, -, hh, hhs, hU, hUc, ⟨K, hK, hKU⟩, -, hr⟩ := X.exists_isReflAt hφ
    (R.isCompact_neckTime_le hR 6) (fun g x hx => (R.isNeckTimeFunction.smul g x).trans_le hx)
    (C' := ∅) isCompact_empty (fun g x hx => hx.elim) (fun x _ => id)
    (by rwa [union_empty]) T
  have hφh := hh.comp hφ
  have hr' : ∀ x, R.neckTime x < 5 →
      (U.comp hφ.contMDiff hφ.map_smul T).IsReflAt x := fun x hx =>
    hr.self_of_nhdsSet x (show R.neckTime x ≤ 6 by linarith)
  obtain ⟨L, l, hL⟩ := Y.exists_isComplement_of_frame R hR hφh (fun x hx i => by
    have h1 := hU.comp hT hh.contMDiff hφ.contMDiff hφ.map_smul i x
    simp only [(hr' x hx).matrix_eq_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact h1) fun x hx => by
      have h1 : T.left x * U.left (φ x) = 1 := (hr' x hx).1
      show Y.complexField (h (φ x)) = _
      rw [hUc, hTc, show star (U.left (φ x)) * (star (T.left x) * R.complexField x * T.left x) *
        U.left (φ x) = star (T.left x * U.left (φ x)) * R.complexField x *
          (T.left x * U.left (φ x)) by simp only [star_mul, mul_assoc], h1, star_one, one_mul,
        mul_one]
  obtain ⟨g, hg, hgh, hhg⟩ := hh.exists_symm hhs
  refine ⟨Y, g, h ∘ φ, L, l, hg, hgh.surjective, ⟨h '' K, hK.image hh.contMDiff.continuous,
    fun y hy => ?_⟩, fun x => hgh (φ x), hL⟩
  obtain ⟨x, rfl⟩ := hhs y
  have h1 : Piece.IsRotationAt h x := ⟨_, hKU x fun hx => hy ⟨x, hx, rfl⟩, fun i => hU i x⟩
  refine Piece.IsRotationAt.of_comp (f := h) hg hh ?_ h1
  rw [hgh.comp_eq_id]
  exact (Piece.IsEmbedding.id (X := X.toPiece)).isRotationAt x

end FurtherProofs.PropertyP
