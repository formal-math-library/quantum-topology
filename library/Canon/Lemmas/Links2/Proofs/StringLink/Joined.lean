/-
Arcs joined by a smooth family of string links are the arcs of equivalent string links.
-/
import Canon.Lemmas.Links2.Proofs.StringLink.Surface

/-!
# Joined string links

The proofs call two families of arcs in a thickened surface joined if a smooth one-parameter family
of string links with fixed end points leads from the one to the other.  This holds exactly when the
arcs are, on `[0, 1]`, those of two official string links that are equivalent, that is, ambient
isotopic relative to the end points.

## Main results

* `Published2.Links.StringLink.joined_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.StringLink

open Clasper

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S} [IsManifold I ∞ S]
  [T2Space S]

/-- Families of arcs over interior points of a surface are joined in the sense of the proofs exactly
when they are, on the interval `[0, 1]`, the arcs of two official string links that are
equivalent. -/
theorem joined_iff (hx : ∀ i, I.IsInteriorPoint (x i)) (a a' : Fin n → ℝ → S × unitInterval) :
    Canon.SurfaceStringLink.Joined I x a a' ↔ ∃ γ γ' : StringLink I x, γ.Equivalent γ' ∧
      (∀ i (t : Icc (0 : ℝ) 1), a i t = γ.arc i t) ∧
        ∀ i (t : Icc (0 : ℝ) 1), a' i t = γ'.arc i t := by
  constructor
  · rintro ⟨Ψ, hΨ, e⟩
    let L (u : ℝ) : Canon.SurfaceStringLink I x :=
      ⟨⟨fun i => i.elim0, fun i t => Ψ i (u, t), hΨ.link u⟩, fun i => hΨ.start i u,
        fun i => hΨ.finish i u⟩
    obtain ⟨γ, hγ, -⟩ := existsUnique_arc_eq hx (L 0)
    obtain ⟨γ', hγ', -⟩ := existsUnique_arc_eq hx (L 1)
    refine ⟨γ, γ', (equivalent_iff_isIsotopic hx γ γ').2
      (Canon.SurfaceStringLink.isIsotopic_of_joined ⟨Ψ, hΨ, fun i t ht => ⟨?_, ?_⟩⟩),
      fun i t => ((hγ i t).trans (e i t t.2).1).symm,
      fun i t => ((hγ' i t).trans (e i t t.2).2).symm⟩
    · exact ((toSurface_arc γ i ⟨t, ht⟩).trans (hγ i ⟨t, ht⟩)).symm
    · exact ((toSurface_arc γ' i ⟨t, ht⟩).trans (hγ' i ⟨t, ht⟩)).symm
  · rintro ⟨γ, γ', h, ha, ha'⟩
    obtain ⟨Ψ, hΨ, e⟩ := Canon.SurfaceStringLink.joined_of_isIsotopic
      ((equivalent_iff_isIsotopic hx γ γ').1 h)
    exact ⟨Ψ, hΨ, fun i t ht =>
      ⟨(e i t ht).1.trans ((toSurface_arc γ i ⟨t, ht⟩).trans (ha i ⟨t, ht⟩).symm),
        (e i t ht).2.trans ((toSurface_arc γ' i ⟨t, ht⟩).trans (ha' i ⟨t, ht⟩).symm)⟩⟩

end Published2.Links.StringLink
