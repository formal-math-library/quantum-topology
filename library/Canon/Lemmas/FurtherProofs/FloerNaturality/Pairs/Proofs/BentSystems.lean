/-
Pairs of families of circles with one more circle on a torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks

/-!
# Systems of families of circles on a surface with one more handle

Families of circles off a disc become families on the surface with a torus in its place, with one
more circle on the torus each.  A system of families, settings and tuples of points on the surface
bends to one on the surface with the torus if it is carried along.

## Main definitions

* `FurtherProofs.FloerNaturality.NeckPlace.Misses`: circles off the disc.
* `FurtherProofs.FloerNaturality.NeckPlace.ofCircles`: the disc, for other circles.
* `FurtherProofs.FloerNaturality.NeckPlace.addCircle`: one more circle on the torus.
* `FurtherProofs.FloerNaturality.NeckPlace.Bends`: systems that are carried along.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

namespace NeckPlace

variable {E : PointedDiagram} (N : NeckPlace E)

/-- The circles are off the disc. -/
def Misses (a : CircleFamily E) : Prop :=
  ∀ i t, a i t ∉ (N.coord.coord 0).source

section Circles

variable {N} {a b : CircleFamily E} (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b)
  (hx : CurveFamily.Crosses a b) (ha' : N.Misses a) (hb' : N.Misses b)

/-- The disc, for other circles. -/
def ofCircles : NeckPlace (withCircles ha hb hx) where
  coord := N.coord
  target := N.target
  disjoint := by
    refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
      N.disjoint.mono_right subset_union_right⟩ <;>
    · refine disjoint_left.2 fun x hx h => ?_
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      first | exact ha' i t hx | exact hb' i t hx

end Circles

variable {c : BoundaryCoordinates E.Surface 1} {l : ℝ} (hc : IsShrunkCoordinate c N.coord l)

/-- The circles with one more on the torus. -/
abbrev addCircle (a : CircleFamily E) (δ : Circle → AngleTorus) : CircleFamily (N.model hc) :=
  modelCircles E c a δ

/-- The ranges of the circles only depend on that of the last one. -/
theorem range_addCircle (a : CircleFamily E) {δ δ' : Circle → AngleTorus} (h : range δ = range δ')
    (i) : range (N.addCircle hc a δ i) = range (N.addCircle hc a δ' i) :=
  (range_modelCircles a δ i).trans ((range_modelCircles a δ' i).trans (by
    rw [range_comp, range_comp, h])).symm

variable {hc} in
/-- A family is related to the circles with any parameters of the last one. -/
theorem areEquivalentFamilies_of_range_eq {m : Fin E.k} {a₀ : CircleFamily (N.model hc)}
    {a : CircleFamily E} {δ δ' : Circle → AngleTorus}
    (h : AreEquivalentFamilies ((N.model hc).w m) a₀ (N.addCircle hc a δ))
    (hδ : IsDiagramFamily (N.model hc) (N.addCircle hc a δ')) (hr : range δ' = range δ) :
    AreEquivalentFamilies ((N.model hc).w m) a₀ (N.addCircle hc a δ') :=
  h.tail (.inl ⟨fun i p => N.addCircle hc a δ' i p.2,
    fun i => (hδ.isSmoothEmbedding i).contMDiff.comp contMDiff_snd,
    congrArg range (funext (N.range_addCircle hc a hr)), rfl, fun _ _ =>
      ⟨fun i => ⟨hδ.isSmoothEmbedding i, disjoint_singleton_right.2 fun hi =>
        hδ.w_notMem m (mem_iUnion.2 ⟨i, hi⟩)⟩, hδ.disjoint⟩⟩)

variable (m : Fin E.k) (S : TupleSystem E)
  (Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ b₀ : CircleFamily E) (S' : TupleSystem (N.model hc))
  (Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop) (a₀' b₀' : CircleFamily (N.model hc))

/-- The families off the disc that are related to `a₀` and `b₀`, with one more circle on the torus
each, are related to `a₀'` and `b₀'`, and their settings and tuples are carried along. -/
structure Bends : Prop where
  /-- The lower circles. -/
  lower {a : CircleFamily E} {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} :
    N.Misses a → IsDiagramFamily E a → IsTorusMotion σ → AreEquivalentFamilies (E.w m) a₀ a →
      AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc a (σ ∘ torusLower))
  /-- The upper circles. -/
  upper {b : CircleFamily E} {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} :
    N.Misses b → IsDiagramFamily E b → IsTorusMotion σ → AreEquivalentFamilies (E.w m) b₀ b →
      AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc b (σ ∘ torusUpper))
  /-- Settings of two families. -/
  pair {f : Flavour} {a b : CircleFamily E} : N.Misses a → N.Misses b → Q f ![a, b] {0} {1} →
    Q' f ![N.addCircle hc a torusLower, N.addCircle hc b torusUpper] {0} {1}
  /-- Settings for a change of the lower circles. -/
  lower_triple {f : Flavour} {a' a b : CircleFamily E}
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} : N.Misses a' → N.Misses a → N.Misses b →
    IsTorusMotion σ → IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper] →
    IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id → Q f ![a', a, b] {0, 1} {2} →
      Q' f ![N.addCircle hc a' torusLower, N.addCircle hc a (σ ∘ torusLower),
        N.addCircle hc b torusUpper] {0, 1} {2}
  /-- Settings for a change of the upper circles, with any parameters of those of the torus. -/
  upper_triple {f : Flavour} {a b b' : CircleFamily E}
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} {δ : Fin 3 → Circle → AngleTorus} :
    N.Misses a → N.Misses b → N.Misses b' → IsTorusMotion σ → IsTorusSystem δ →
    range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] → IsThinSystem δ ![1, 2, 0] →
      Q f ![a, b, b'] {0} {1, 2} → Q' f ![N.addCircle hc a (δ 0), N.addCircle hc b (δ 1),
        N.addCircle hc b' (δ 2)] {0} {1, 2}
  /-- The tuples of points, for two circles on the torus to which an isotopy carries the coordinate
  circles. -/
  mem_iff {a b : CircleFamily E} {σ σ' ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} :
    N.Misses a → N.Misses b → IsDiagramFamily E a → IsDiagramFamily E b → CurveFamily.Crosses a b →
    IsTorusMotion σ → IsTorusMotion σ' → IsTorusMotion ρ →
    ρ '' range torusLower = range (σ ∘ torusLower) →
    ρ '' range torusUpper = range (σ' ∘ torusUpper) →
    AreEquivalentFamilies (E.w m) a₀ a → AreEquivalentFamilies (E.w m) b₀ b →
    ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ p ∈ range (σ ∘ torusLower) ∩ range (σ' ∘ torusUpper), gluePoint (oldMap c) (x, newMap c p) ∈
        S' (N.addCircle hc a (σ ∘ torusLower)) (N.addCircle hc b (σ' ∘ torusUpper)) ↔ x ∈ S a b

end NeckPlace

end FurtherProofs.FloerNaturality
