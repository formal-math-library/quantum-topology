/-
Lasagna algebras of foam homology read by drawn links, and radial rows of balls.
-/
import Canon.FoamCategories.Lasagna.KhRAlgebra
import Canon.Lemmas.FurtherTheory.TreeChart.SphereGerm
import Canon.Lemmas.Lasagna.UnitBall.Straight

/-!
# Readings of lasagna algebras and rows of balls

The identifications of `FoamCat.IsFoamKhRAlgebra`, between the homology of vertically framed links
and that of drawn links, are called a reading of the lasagna algebra here.  A radial row is a
lasagna diagram whose balls touch concentric spheres from inside along caps, and whose surface
consists of the segments from the links in these caps to the outer sphere.

## Main definitions

* `FurtherTheory.TreeChart.IsReading A e`: readings.
* `FurtherTheory.TreeChart.IsRadialRow D K s`: radial rows.
* `FurtherTheory.TreeChart.IsTranslation N k c X X' f`: the map `f` of a translation.
* `FurtherTheory.TreeChart.IsPair X Y Z`: drawn links side by side.
-/

open Set Function Filter Metric Knot GlFoam FoamCat
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherTheory.TreeChart

/-- `ℝ³`. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k]

/-- The identifications `e` read the lasagna algebra `A` as foam homology: they are natural, split
unions multiply by putting foams side by side, and shells act by movies. -/
structure IsReading (A : Lasagna.Theory.{0} k N)
    (e : ∀ (X : DrawnLink) (K : Lasagna.SphereLink), Lasagna.IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)) : Prop where
  natural : IsTransportNatural A e
  split : ∀ (X Y Z : DrawnLink) (L : Bool → Lasagna.SphereLink) (T : Lasagna.SphereLink)
    (hX : Lasagna.IsVerticalLink (L false) X.link) (hY : Lasagna.IsVerticalLink (L true) Y.link)
    (hZ : Lasagna.IsVerticalLink T Z.link) (E : Lasagna.Diagram L T),
    IsSplitUnion X Y Z → IsStraightSplit E →
    ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) (z : KhR N k Z.diagram),
      IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z →
        (e Z T hZ _ (A.evaluate E d v)).1 = z
  shell : ∀ (X Y : DrawnLink) (K K' : Lasagna.SphereLink) (hK : Lasagna.IsVerticalLink K X.link)
    (hK' : Lasagna.IsVerticalLink K' Y.link) (S : LinkCobordism X.link Y.link)
    (f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram)
    (E : Lasagna.Diagram (fun _ : Unit => K) K'),
    IsOrientedShellOver E S → IsMovieMap N k X Y S f → ∀ p (x : A.space K p),
      (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1

/-- The diagram `D` is a **radial row**: its `i`-th ball touches the sphere of radius `s i` along a
cap, the image of a neighbourhood of the convex set `K i`, which holds the `i`-th link; and its
surface, with orientation and framing, consists of the segments from these links to the outer
sphere. -/
structure IsRadialRow {ι : Type} [Finite ι] {L : ι → Lasagna.SphereLink} {T : Lasagna.SphereLink}
    (D : Lasagna.Diagram L T) (K : ι → Set Space) (s : ι → ℝ) : Prop where
  isCompact : ∀ i, IsCompact (K i)
  convex : ∀ i, Convex ℝ (K i)
  nonempty : ∀ i, (K i).Nonempty
  mem : ∀ i, ∀ p ∈ (L i).carrier, ∃ x ∈ K i, stereoInv x = p
  half_lt : ∀ i, 1 / 2 < s i
  lt_one : ∀ i, s i < 1
  cap : ∀ i, ∀ᶠ x in 𝓝ˢ (K i), (D.ball i).sphereMap (stereoInv x) = s i • (stereoInv x : R4)
  carrier : D.surface.carrier =
    {y | ∃ i, ∃ p ∈ (L i).carrier, ∃ t ∈ Icc (s i) 1, y = t • (p : R4)}
  frames : ∀ i, ∀ v ∈ (L i).tangents, ∀ t ∈ Icc (s i) 1,
    ((⟨t • (v.proj : R4), (v.proj : R4)⟩, ⟨t • (v.proj : R4), Lasagna.sphereVec v⟩) :
      TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ D.surface.frames
  normal : ∀ i, ∀ v ∈ (L i).framing, ∀ t ∈ Icc (s i) 1,
    (⟨t • (v.proj : R4), t • Lasagna.sphereVec v⟩ : TangentBundle (𝓡 4) R4) ∈ D.surface.normal

variable (N k) in
/-- The drawn link `X'` is `X` moved by `-c` along the first axis of space, and `f` is the map of
every movie of this motion. -/
def IsTranslation (c : ℝ) (X X' : DrawnLink)
    (f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram) : Prop :=
  (∃ h : X'.numComponents = X.numComponents, ∀ i t,
    X'.link i t = X.link (Fin.cast h i) t - EuclideanSpace.single 0 c) ∧
  ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∃ ε > 0, (∀ t < ε, τ t = 0) ∧ ∀ t > 1 - ε, τ t = 1) →
    ∃ S : LinkCobordism X.link X'.link, IsMovieMap N k X X' S f ∧
      ∀ x t, (x, t) ∈ S.carrier ↔ x + EuclideanSpace.single 0 (τ t * c) ∈ X.link.carrier

/-- The drawn link `Z` sets the drawn links `X` and `Y` side by side. -/
structure IsPair (X Y Z : DrawnLink) : Prop where
  carrier : Z.link.carrier = X.link.carrier ∪ Y.link.carrier
  joined : IsJoined X.diagram Y.diagram Z.diagram
  chart_left : EqOn Z.chart X.chart (diagramSupport X.diagram)
  chart_right : EqOn Z.chart Y.chart (diagramSupport Y.diagram)

end FurtherTheory.TreeChart

end
