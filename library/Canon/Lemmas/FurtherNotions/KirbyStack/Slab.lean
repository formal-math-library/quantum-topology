/-
Pictures in a horizontal slab of space, and rows of feet in them.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Drawn
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FollowsLegs

/-!
# Pictures in a slab

The picture of a framed link that runs over 1-handles is cut at horizontal planes.  Each part is
drawn in a slab of space, which is carried onto the cube.

The picture of a relative 2-handlebody in standard form has two parts that contain feet of
1-handles, and the picture of a stack has three.  In each of them the feet stand in a row: `s`
handles have one strand below and one strand above each foot, and on their right `m` handles stand a
little higher and have strands above their feet only.

## Main definitions

* `FurtherNotions.RelativeHandlebody.toSlab`: the coordinates of a slab.
* `FurtherNotions.RelativeHandlebody.slabFigure`: the part of a picture in a slab.
* `FurtherNotions.RelativeHandlebody.rowLegs`, `FurtherNotions.RelativeHandlebody.rowFeet`: a row of feet.
* `FurtherNotions.RelativeHandlebody.FollowsRow`: the ribbons of a picture follow the legs of a row.
* `FurtherNotions.RelativeHandlebody.IsVerticalAt`: the ribbons cross a plane in the standard way.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs`: the arrangement of 1-handles and bands that
  is cut into such parts.
-/

open Set Metric EuclideanSpace RibbonGraphB CategoryTheory Skein
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinates of the cube onto which the slab of height `h` above the height `a` is
carried. -/
def toSlab (a h : ℝ) (p : Space) : ℝ × ℝ × ℝ :=
  (toUnitInterval (-p 1), toUnitInterval (p 0), (p 2 - a) / h)

/-- The coordinates of the slab of height `h + 2` above `-1` are those of the cube. -/
theorem toSlab_neg_one (h : ℝ) : toSlab (-1) (h + 2) = toCube h :=
  funext fun p => by rw [toSlab, toCube, sub_neg_eq_add]

/-- The part of a picture in the slab of height `h` above the height `a`: the points `p` of the
ribbons, with velocity `τ` and framing vector `ν`, are those with `P p τ ν`, and their colour is
`X`; the coupons are those of `F` that meet the slab. -/
def slabFigure {C : Type*} [Category C] (a h : ℝ) (P : Space → Space → Space → Prop) (X : C)
    (F : Set ((ℝ × ℝ → Space) × Arrow C)) : Figure C :=
  ({z | ∃ p τ ν, P p τ ν ∧ p 2 ∈ Icc a (a + h) ∧ ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
    z = (toSlab a h p, c • fderiv ℝ (toSlab a h) p τ,
      b • fderiv ℝ (toSlab a h) p ν + k • fderiv ℝ (toSlab a h) p τ, X)},
    {w | ∃ x ∈ F, (∃ q ∈ unitSquare, x.1 q 2 ∈ Icc a (a + h)) ∧
      w = (unitSquare.domRestrict fun q => toSlab a h (x.1 q), x.2)})

/-- The legs of a row of feet at the height `z`: one below and one above each foot of the first `s`
standard handles, and `k i` above each foot of the standard handle `s + i` at the height
`z + 1 / 2`, for `i < m`. -/
def rowLegs (s m : ℕ) (k : ℕ → ℕ) (z : ℝ) : Set Space :=
  raise z '' lowerLegs s m k 0 ∪ upperLegs s z 0

/-- The handles of this row. -/
def rowFeet (s m : ℕ) (z : ℝ) : Set AttachingMap :=
  standardFeet s z ∪ {φ | ∃ i < m, φ = standardFoot (s + i) (z + 1 / 2)}

/-- The ribbons of a picture **follow the legs** of a row of feet at the height `z`, up to the
distance `1` from this height, and the framing points to the viewer, up to tangent vectors. -/
structure FollowsRow (P : Space → Space → Space → Prop) (s m : ℕ) (k : ℕ → ℕ) (z : ℝ) : Prop where
  of_point : ∀ p τ ν, P p τ ν → |p 2 - z| ≤ 1 → p ∈ rowLegs s m k z ∧
    (∀ φ ∈ rowFeet s m z, ∀ e, p ∉ φ e '' ball 0 1) ∧ ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y
  exists_point : ∀ p ∈ rowLegs s m k z, (∀ φ ∈ rowFeet s m z, ∀ e, p ∉ φ e '' ball 0 1) →
    ∃ τ ν, P p τ ν

/-- Near the height `z` the ribbons of a picture run in finitely many vertical lines in the plane of
the picture, with a framing that points to the viewer, up to tangent vectors. -/
def IsVerticalAt (P : Space → Space → Space → Prop) (z : ℝ) : Prop :=
  ∃ δ > 0, ∃ G : Set ℝ, G.Finite ∧ ∀ p τ ν, P p τ ν → |p 2 - z| < δ → p 1 = 0 ∧ p 0 ∈ G ∧
    ∃ x y : ℝ, 0 < y ∧ ν = x • τ - single 1 y

/-- The 1-handles of `V` are `m` standing ones, and the cores of the bands `b` follow the legs of
the standard form. -/
structure OneHandlebody.HasLegs {s t n : ℕ} (V : OneHandlebody s t) (m : ℕ) (k : ℕ → ℕ) (w : ℝ)
    (b : Fin n → ℝ × ℝ → V.region.Front) : Prop where
  handles_eq : V.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}
  four_le_height : 4 ≤ V.height
  isBandGerm : IsBandGerm (𝓡 3) b
  followsLegs : V.region.FollowsLegs s m t k V.height w b

/-- The bands of two 1-handlebodies, in their stack. -/
def OneHandlebody.stackBands {s t u n n' : ℕ} {V : OneHandlebody s t} {V' : OneHandlebody t u}
    (b : Fin n → ℝ × ℝ → V.region.Front) (b' : Fin n' → ℝ × ℝ → V'.region.Front) :
    Fin (n + n') → ℝ × ℝ → (V.stack V').region.Front :=
  Fin.append (fun i q => (V.isEmbedding_id V').map (b i q))
    fun i q => (V.isEmbedding_raise V').map (b' i q)

end FurtherNotions.RelativeHandlebody

end
