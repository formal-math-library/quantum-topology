/-
The crossing change step for algebras that ignore framings.
-/
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.Winding.CrossingChange
import Canon.Lemmas.Lasagna.Twist.Winding.Separate

/-!
# Ignored framings after a crossing change

An algebra which sends ignored framings forward along merges off the pole and to split unions,
and ignores the framing of linked ovals, ignores the framing of a link after a crossing change if
it does before.

## Main results

* `Lasagna.Theory.IgnoresFraming.of_isCrossingChange`: the step.
-/

open scoped Manifold ContDiff
open Set Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.Theory

universe v w

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}

/-- **Ignored framings after a crossing change.** -/
theorem IgnoresFraming.of_isCrossingChange {O : Set S3}
    (hband : ∀ {q : Slice → S3} {V : Set Slice} {G : ℝ × ℂ → ℝ} {K K' : SphereLink},
      range q ⊆ O → K.carrier ⊆ O → K'.carrier ⊆ O → SphereLink.IsMergeMove q V G K K' →
      A.IgnoresFraming K → A.IgnoresFraming K')
    (hhalves : ∀ {K H U : SphereLink}, (∀ x ∈ K.carrier, (x : EuclideanSpace ℝ (Fin 4)) 0 < 0) →
      (∀ x ∈ H.carrier, 0 < (x : EuclideanSpace ℝ (Fin 4)) 0) →
      U.tangents = K.tangents ∪ H.tangents → U.framing = K.framing ∪ H.framing →
      A.IgnoresFraming K → A.IgnoresFraming H → A.IgnoresFraming U)
    (hovals : ∀ {q : Slice → S3} {H : SphereLink}, ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q →
      Injective q → (∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) →
      SphereLink.IsLinkedOvals q H → A.IgnoresFraming H)
    {q : Slice → S3} {K K' : SphereLink} (hK : A.IgnoresFraming K)
    (h : SphereLink.IsCrossingChange q K K') (hqO : range q ⊆ O) (hKO : K.carrier ⊆ O)
    (hK'O : K'.carrier ⊆ O) : A.IgnoresFraming K' :=
  h.of_bands (P := A.IgnoresFraming) (fun hi hm hP => IgnoresFraming.of_isMappedTo hP hi hm)
    hband
    (fun hq hinj himm hr hH hd ht hf hPK hPH => SphereLink.of_split_union (P := A.IgnoresFraming)
      (fun hi hm hP => IgnoresFraming.of_isMappedTo hP hi hm) hhalves hq hinj himm hr hH hd ht hf
      hPK hPH)
    hovals hqO hKO hK'O hK

end Lasagna.Theory

end
