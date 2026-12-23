/-
Bordered diagrams placed at sides in the interior of a bordered manifold.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.DiagramExistence.CoreLoop

/-!
# Placed bordered diagrams

A side is a set `U` in a model `ι : P → Y` of the interior of a bordered manifold.  A diagram is
placed at it when its closed surface is the frontier, oriented with the normal out of the side
last, its β-circles contract outside the side and its α-circles in what lies below, and each loop
of an arc, seen there, is the loop of its core along one path from the puncture to the centre of
the polygon on the boundary.  Only homotopies are asked, so placed diagrams follow isotopies.

## Main definitions

* `FloerTheory.BorderedSides.lowerBody`: what is not above a side.
* `FloerTheory.BorderedSides.coreFrom`, `FloerTheory.BorderedSides.arcTurn`: loops leaving by an end.
* `FloerTheory.BorderedSides.IsPlaced`: placed diagrams.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.map`: homeomorphisms fixing the boundary carry placed
  diagrams, given the smoothness and the orientation of the moved surface.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter BorderedFloer

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- What does not lie in the part above a side of the interior: the closed side and the
boundary. -/
def lowerBody {P Y : Type*} [TopologicalSpace P] (ι : P → Y) (U : Set P) : Set Y :=
  (ι '' (closure U)ᶜ)ᶜ

/-- The loop of a core at the centre of the polygon which leaves by the radius `q`. -/
def coreFrom (Z : PointedMatchedCircle k) (q : Fin (4 * k)) (t : ℝ) : Z.Surface :=
  Z.coreLoop q (Circle.exp (-(2 * Real.pi * t)))

/-- The loop of the arc with the end `q`, run in the sense `s`. -/
def arcTurn (H : AnalyticBorderedDiagram Z) (q : Fin (4 * k)) (s t : ℝ) : H.Surface :=
  H.arc (Z.matching q) (Circle.exp (2 * Real.pi * (s * t)))

/-- The arc run in the sense `s` leaves the puncture by the ray `q`. -/
def LeavesBy (H : AnalyticBorderedDiagram Z) (q : Fin (4 * k)) (s : ℝ) : Prop :=
  |s| = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, arcTurn H q s t =
    H.endChart.symm ((r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]

/-- The diagram `H` is placed at the side `U` by `e`. -/
structure IsPlaced (H : AnalyticBorderedDiagram Z) (o : Manifold.Orientation (𝓡∂ 3) Y)
    (φ : Z.Surface → Y) (ι : P → Y) (U : Set P) (e : H.Surface → P) : Prop where
  /-- The closed surface is embedded. -/
  isEmbedding : Topology.IsEmbedding e
  /-- It is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e
  /-- It is immersed. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)
  /-- It is the frontier of the side. -/
  range_eq : range e = frontier U
  /-- Followed by a vector out of the side its orientation is that of the manifold. -/
  oriented : H.IsCooriented o (ι ∘ e) (ι '' Uᶜ)
  /-- The β-circles contract outside the side. -/
  beta_null : ∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, P), range F ⊆ Uᶜ ∧
    ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (H.beta j u)
  /-- The α-circles contract below it. -/
  alpha_null : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, Y), range F ⊆ lowerBody ι U ∧
    ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (e (H.alpha i u))
  /-- The arcs are the cores along one path, below the side. -/
  arcs : ∃ τ : C(I, Y), τ 0 = ι (e H.puncture) ∧ τ 1 = φ (Z.planePoint 0) ∧
    range τ ⊆ lowerBody ι U ∧ ∀ q, ∀ s : ℝ, LeavesBy H q s →
      ∃ F : C(I × I, Y), range F ⊆ lowerBody ι U ∧
        (∀ t, F (t, 0) = ι (e (arcTurn H q s t))) ∧
        (∀ t, F (t, 1) = φ (coreFrom Z q t)) ∧ ∀ r, F (0, r) = τ r ∧ F (1, r) = τ r

variable {H : AnalyticBorderedDiagram Z} {o : Manifold.Orientation (𝓡∂ 3) Y}
  {φ : Z.Surface → Y} {ι : P → Y} {U : Set P} {e : H.Surface → P}

omit [T2Space Y] in
/-- A homeomorphism of the manifold over one of the interior carries placed diagrams, when it
fixes the parametrisation and the moved surface is smooth and still oriented. -/
theorem IsPlaced.map (h : IsPlaced H o φ ι U e) (G : Y ≃ₜ Y) (g : P ≃ₜ P)
    (hG : ∀ y, G (ι y) = ι (g y)) (hφ : ∀ z, G (φ z) = φ z)
    (hge : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (g ∘ e))
    (hgi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (g ∘ e) x))
    (ho : H.IsCooriented o (ι ∘ g ∘ e) (ι '' (g '' U)ᶜ)) :
    IsPlaced H o φ ι (g '' U) (g ∘ e) := by
  have hlow : G '' lowerBody ι U = lowerBody ι (g '' U) := by
    rw [lowerBody, lowerBody, G.image_compl, ← g.image_closure, ← g.image_compl, image_image,
      image_image]
    exact congrArg compl (image_congr fun y _ => hG y)
  refine ⟨g.isEmbedding.comp h.isEmbedding, hge, hgi,
    by rw [range_comp, h.range_eq, g.image_frontier], ho, fun j => ?_, fun i => ?_, ?_⟩
  · obtain ⟨F, hF, hFb⟩ := h.beta_null j
    refine ⟨(g : C(P, P)).comp F, ?_, fun ζ u hu => congrArg g (hFb ζ u hu)⟩
    rintro _ ⟨ζ, rfl⟩ ⟨y, hy, hyζ⟩
    exact hF (mem_range_self ζ) (g.injective hyζ ▸ hy)
  · obtain ⟨F, hF, hFb⟩ := h.alpha_null i
    refine ⟨(G : C(Y, Y)).comp F, ?_, fun ζ u hu => (congrArg G (hFb ζ u hu)).trans (hG _)⟩
    rintro _ ⟨ζ, rfl⟩
    exact hlow ▸ mem_image_of_mem G (hF (mem_range_self ζ))
  · obtain ⟨τ, h0, h1, hτ, harc⟩ := h.arcs
    refine ⟨(G : C(Y, Y)).comp τ, (congrArg G h0).trans (hG _), (congrArg G h1).trans (hφ _),
      ?_, fun q s hs => ?_⟩
    · rintro _ ⟨r, rfl⟩
      exact hlow ▸ mem_image_of_mem G (hτ (mem_range_self r))
    obtain ⟨F, hF, hFa, hFc, hFs⟩ := harc q s hs
    refine ⟨(G : C(Y, Y)).comp F, ?_, fun t => (congrArg G (hFa t)).trans (hG _),
      fun t => (congrArg G (hFc t)).trans (hφ _),
      fun r => ⟨congrArg G (hFs r).1, congrArg G (hFs r).2⟩⟩
    rintro _ ⟨p, rfl⟩
    exact hlow ▸ mem_image_of_mem G (hF (mem_range_self p))

end FloerTheory.BorderedSides

end
