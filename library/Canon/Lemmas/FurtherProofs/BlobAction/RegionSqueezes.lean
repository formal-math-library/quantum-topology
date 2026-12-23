import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions
import Canon.Lemmas.FurtherProofs.BlobAction.Resolution

/-!
# Squeezing regions

Let `f` be a function on a blob `T` of a region `v`.  Parts of `v` that contain the part of `T`
below some level of `f` can be squeezed: the part of `T` below this level is replaced by its part
above a lower level `β`, and nothing above the level `γ` is moved.

## Main definitions

* `PLBlob.Blob.IsPreimage T f I E`: the blob `E` is the part of `T` where the values of `f` lie in
  the set `I`.
* `PLBlob.Region.IsFilledBelow e T f t`: the region `e` contains the part of `T` below the level
  `t`.
* `FurtherProofs.BlobAction.HasSqueeze`: squeezing does not change the values of a functor.
-/

open Set PLTopology

universe u w

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- The blob `E` is the part of the blob `T` where the values of the function `f` lie in `I`. -/
def Blob.IsPreimage (T : Blob X) (f : T.ball → ℝ) (I : Set ℝ) (E : Blob X) : Prop :=
  ∃ i : E.ball → T.ball, IsPiece i (f ⁻¹' I) ∧ IsPart i ∧ T.map ∘ i = E.map

/-- The part of the blob `T` below the level `t` is a blob of the region `e`, and the other blobs of
`e` inside `T` lie above this level. -/
def Region.IsFilledBelow (e : Region S X) (T : Blob X) (f : T.ball → ℝ) (t : ℝ) : Prop :=
  ∃ E ∈ e.blobs, T.IsPreimage f (Iic t) E ∧ ∀ c ∈ e.blobs, c ≤ T → c ≠ E →
    ∃ s : c.ball → T.ball, IsPart s ∧ T.map ∘ s = c.map ∧ ∀ y, t ≤ f (s y)

end PLBlob

namespace FurtherProofs.BlobAction

open PLBlob

variable {K : Type u} [CommRing K] {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- Regions in `v` that contain the part of `T` below a generic level `t > γ` can be **squeezed**
above the level `β`, monotonically, and this does not change the values of `L`.  Which levels are
generic depends on the field of the region. -/
def HasSqueeze (L : Coefficients.{u, 0, w} K (Region S X)) (v : Region S X) (T : Blob X)
    (f : T.ball → ℝ) (β γ : ℝ) : Prop :=
  ∃ (N : S.Field X → Set ℝ) (sq : ℝ → Region S X → Region S X), (∀ x, IsMeagre (N x)) ∧
    ∀ e ≤ v, ∀ t ∉ N e.field, γ < t → e.IsFilledBelow T f t →
      (∃ h : sq t e ≤ e, ∀ n, Function.Bijective (L.res n h)) ∧
      (∀ c ∈ (sq t e).blobs, T.IsPreimage f (Icc β t) c ∨ c ∈ e.blobs ∧ ¬T.IsPreimage f (Iic t) c) ∧
      ∀ e', e ≤ e' → e' ≤ v → ∀ t' ∉ N e'.field, t < t' → e'.IsFilledBelow T f t' →
        sq t e ≤ sq t' e'

end FurtherProofs.BlobAction
