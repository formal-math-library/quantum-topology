/-
Tangles of the cylinder over a surface with banded points which are drawn in the strips over the
points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.CylinderPictures
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle

/-!
# Tangles drawn in the strips over banded points

A drawing lies over the interval of a banded point at the levels from `-2` to `9`, between the
strands of two cables.  With the lines of the strands to the edges of the strip it makes the middle
lines of flat pictures, and pictures at all points make a tangle that runs through the cylinder.
The lower edge of the strips is the outgoing end of the cylinder.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.stripLines`: a drawing with the lines to the edges.
* `FurtherTheorems.GraphLikeBasis.stackDrawing`: one drawing on top of another.
* `FurtherTheorems.GraphLikeBasis.stripLevel`: the levels of the strips in the cylinder.
* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle`: the tangles with given drawings at the points.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.isThrough`
-/

noncomputable section

open Function Set BordismB GilmerMasbaum FurtherNotions.PointAction
open WRT (BandedPoints)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- The drawing `T` between the strands of a cable of `m` and those of a cable of `n`, continued by
the lines of the strands to the edges of the strip. -/
def stripLines (m n : ℕ) (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  T ∪ strandLines m (Icc (-24) (-2)) ∪ strandLines n (Icc 9 24)

/-- The drawing `T'` on top of the drawing `T`, with the lines of the `k` strands between them. -/
def stackDrawing (k : ℕ) (T T' : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, -2 + 5 / 11 * (p.2 + 2))) '' T ∪ strandLines k (Icc 3 4) ∪
    (fun p : ℝ × ℝ => (p.1, 4 + 5 / 11 * (p.2 + 2))) '' T'

/-- The levels of the strips in the cylinder over a surface. -/
def stripLevel : ℝ → ℝ := exists_spotLevels.choose

/-- The levels are those of the collars near the edges, and in the middle those of the line of the
thickened surface. -/
theorem stripLevel_spec : IsPictureLevels stripLevel 1 ∧
    ∀ v ∈ Icc (-22 : ℝ) 22, stripLevel v = Real.sigmoid (7 / 2 - v) :=
  exists_spotLevels.choose_spec

variable {S : ExtendedSurface} (B : BandedPoints S)

/-- The set `V` of the cylinder over a surface with banded points is *drawn by* `T`: it is made of
flat pictures at all points, that of the point `l` running from the strands of a cable of `c l`, at
the outgoing end, to those of a cable of `c' l` along the drawing `T l`. -/
def IsDrawnTangle (c c' : Fin B.count → ℕ) (T : Fin B.count → Set (ℝ × ℝ))
    (V : Set (cylinder S.surface).carrier) : Prop :=
  ∃ (N M : Fin B.count → ℕ) (b : ∀ l, Fin (N l) → ℝ × ℝ → ℝ × ℝ)
    (a : ∀ l, Fin (M l) → ℝ × ℝ → ℝ × ℝ),
    (∀ l, IsFlatPicture (c l) (c' l) (stripLines (c l) (c' l) (T l)) (b l) (a l)) ∧
    V = ⋃ l, pictureChart B stripLevel l '' (Skein.bandSet (b l) ∪ Skein.arcSet (a l))

variable {B}

/-- **Flat pictures run through.** -/
theorem isThrough_pictures {θ : Fin B.count → ℝ → ℝ} (hθ : ∀ l, IsPictureLevels (θ l) 1)
    {c c' : Fin B.count → ℕ} {N M : Fin B.count → ℕ} {b : ∀ l, Fin (N l) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ l, Fin (M l) → ℝ × ℝ → ℝ × ℝ} {T : Fin B.count → Set (ℝ × ℝ)}
    (hp : ∀ l, IsFlatPicture (c l) (c' l) (T l) (b l) (a l)) :
    IsThrough (B.recolour c') (B.recolour c) (cylinder S.surface)
      (⋃ l, pictureChart B (θ l) l '' (Skein.bandSet (b l) ∪ Skein.arcSet (a l))) := by
  obtain ⟨n, l, b', a', hp, hset, -, -, -, ⟨ε, hε, hend⟩, -⟩ :=
    exists_cylinderBands B hθ c c' hp (b₀ := fun j : Fin 0 => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) fun i => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
  have he : Skein.bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  rw [he, empty_union] at hset
  exact ⟨⟨n, l, b', a', hp, hset.symm⟩, ⟨ε, hε, fun q hq => hset ▸ (hend q hq).2⟩,
    ⟨ε, hε, fun q hq => hset ▸ (hend q hq).1⟩⟩

/-- **Drawn tangles run through.** -/
theorem IsDrawnTangle.isThrough {c c' : Fin B.count → ℕ} {T : Fin B.count → Set (ℝ × ℝ)}
    {V : Set (cylinder S.surface).carrier} (h : IsDrawnTangle B c c' T V) :
    IsThrough (B.recolour c') (B.recolour c) (cylinder S.surface) V := by
  obtain ⟨N, M, b, a, hp, rfl⟩ := h
  exact isThrough_pictures (fun _ => stripLevel_spec.1) hp

end FurtherTheorems.GraphLikeBasis
