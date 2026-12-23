/-
Chains of limits of twisted curves.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Subsequence

/-!
# Level systems of twisted curves

Late maps of twisted curves look near finitely many heights that drift apart like limits, and
between these heights they are near tuples of crossings.  One of the heights is that of the moving
part of the twist, and this level may be constant; those below it see the static twist far down
and those above it none.

## Main definitions

* `BorderedFloer.Isotopy.IsLevelSystem`: the chain with its limits.

## Main results

* `BorderedFloer.Isotopy.IsLevelSystem.comp`: the levels of a subsequence.
-/

open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {G : Type*} [MetricSpace G]
  {m : ℕ}

variable (H) in
/-- The maps `w n`, read by `e`, converge to the chain of the maps `W i` through the tuples of
crossings `Q j` from the tuple of `x` to that of `y`.  The `W i` are limits of the translates by the
heights `c n i`, with exceptional points `B i`: at the level `i₀`, which does not move, for the
twist itself, below it for the static twist and above it for none.  The other levels are not
constant. -/
structure IsLevelSystem (J : H.StructureFamily) (M : ℕ)
    (e : SymmetricProductSpace H.Surface H.genus → G) (x y : H.Generator)
    (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (i₀ : Fin m)
    (Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus)
    (W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Fin m → Set ℂ)
    (c : ℕ → Fin m → ℝ) : Prop where
  /-- The convergence to the chain. -/
  chain : IsChainLimit (fun n z => e (stripForm (w n) z)) m (e ∘ Q) (fun i z => e (W i z)) c
  /-- The levels are limits of translates. -/
  limit : ∀ i, IsLimitMap (H.stage (compare i i₀)) J M
    (fun n => FloerAnalysis.translate (c n i) (w n)) (W i) (B i)
  /-- The level of the moving part stays. -/
  fixed : ∀ n, c n i₀ = 0
  /-- The others are not constant. -/
  nontrivial : ∀ i, i ≠ i₀ → ∃ p ∈ closedStrip, W i p ≠ Q i.castSucc
  /-- The tuples between them are those of generators. -/
  generator : ∀ j, (SymmetricProductSpace.points (Q j)).Nodup ∧
    ∃ z : H.Generator, ∀ a, a ∈ SymmetricProductSpace.points (Q j) ↔ a ∈ z.1
  /-- The chain runs from `x`. -/
  bottom : ∀ a, a ∈ SymmetricProductSpace.points (Q 0) ↔ a ∈ x.1
  /-- The chain runs to `y`. -/
  top : ∀ a, a ∈ SymmetricProductSpace.points (Q (Fin.last m)) ↔ a ∈ y.1

variable {J : H.StructureFamily} {M : ℕ} {e : SymmetricProductSpace H.Surface H.genus → G}
  {x y : H.Generator} {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {i₀ : Fin m} {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
  {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin m → Set ℂ}
  {c : ℕ → Fin m → ℝ}

/-- The levels of a subsequence. -/
theorem IsLevelSystem.comp (h : IsLevelSystem H J M e x y w i₀ Q W B c) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) :
    IsLevelSystem H J M e x y (fun j => w (ψ j)) i₀ Q W B fun j => c (ψ j) where
  chain :=
    ⟨fun i i' hii' => (h.chain.gap i i' hii').comp hψ.tendsto_atTop,
      fun i R ε hε => hψ.tendsto_atTop.eventually (h.chain.tendsto i R ε hε),
      h.chain.end_bot, h.chain.end_top, fun ε hε => (h.chain.neck ε hε).imp fun _ hR =>
        hψ.tendsto_atTop.eventually hR⟩
  limit i := (h.limit i).comp hψ
  fixed _ := h.fixed _
  nontrivial := h.nontrivial
  generator := h.generator
  bottom := h.bottom
  top := h.top

end BorderedFloer.Isotopy

end
