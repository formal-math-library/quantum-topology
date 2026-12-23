/-
Coordinates at a mark of the stable curves.
-/
import Canon.Lemmas.GromovWitten.Hodge.Total
import Canon.Lemmas.GromovWitten.LocalDegree.Basic
import Canon.Lemmas.GromovWitten.Tangent.Basic
import Canon.Lemmas.GromovWitten.Tangent.PointLimit

/-!
# Coordinates at a mark

A coordinate at the mark `i` of every stable curve, with values in the tangent lines at this mark,
is continuous near the mark when the curve moves too, respected by isomorphisms, and zero near the
mark at the mark alone.

## Main definitions

* `GromovWitten.IsCoordinateField`: such coordinates.
-/

open Set Filter Topology StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The functions `ζ C` are coordinates at the marks `i` of the stable curves `C`, with values in
the tangent lines, which are continuous at the points of the sets `S C`. -/
structure IsCoordinateField (i : Fin n) (ζ : ∀ C : StableNodalCurve g n, C.carrier → ℂ)
    (S : ∀ C : StableNodalCurve g n, Set C.carrier) : Prop where
  markDeriv_apply : ∀ {C C' : StableNodalCurve g n} {e : Biholomorph C.carrier C'.carrier},
    IsNodalIso C C' e → ∀ y, markDeriv i e (ζ C y) = ζ C' (e.toEquiv y)
  apply_mark : ∀ C, ζ C (C.mark i) = 0
  mark_mem : ∀ C, C.mark i ∈ S C
  tendsto : ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} {y : ∀ k, (D k).carrier} {x : C.carrier},
    IsNearLimit C D h → TendsToPoint i h y x → x ∈ S C →
    Tendsto (fun k => CurveBundle.Total.mk (V := tangentBundle i) (C := D k) (ζ (D k) (y k))) atTop
      (𝓝 (CurveBundle.Total.mk (V := tangentBundle i) (C := C) (ζ C x)))
  eventually_mem : ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} {y : ∀ k, (D k).carrier},
    IsNearLimit C D h → TendsToMark i h y →
    ∀ᶠ k in atTop, y k ∈ S (D k) ∧ (ζ (D k) (y k) = 0 → y k = (D k).mark i)
  hasDegreeOneAt : ∀ C : StableNodalCurve g n, C.nodes = 0 →
    ∃ ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, C.mark i ∈ ξ.source ∧ ξ (C.mark i) = 0 ∧
      HasDegreeOneAt (fun z => ζ C (ξ.symm z)) 0

end GromovWitten
