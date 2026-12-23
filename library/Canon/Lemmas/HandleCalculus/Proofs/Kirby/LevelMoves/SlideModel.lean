/-
Slides of diagrams as exchanges of arcs in space.
-/
import Canon.Bridge.Proofs.Kirby.OrientedSlideConverse
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.DottedSlide
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideExchange
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum

/-!
# Slides of diagrams as exchanges of arcs

Up to isotopies and the directions of the components, the two diagrams of a slide are two links of
space which differ by the exchange of two arcs in coordinates about the component slid over.

## Main definitions

* `HandleCalculus.HasModel`: a link in space is a model of a framed link with some directions.

## Main results

* `HandleCalculus.KirbyDiagram.IsSlide.exists_exchange_models`
-/

noncomputable section

open Set Function Metric
open scoped Manifold
open Canon (SpatialFramedLink)

namespace HandleCalculus

variable {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {U V : SpatialFramedLink} {a : Fin m ≃ Fin U.numComponents}

/-- The framed link `U` in space, numbered by `a`, is a model of `L` with some of its components
reversed. -/
def HasModel (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (U : SpatialFramedLink) (a : Fin m ≃ Fin U.numComponents) : Prop :=
  ∃ b, SpatialModel ⟨L.toLink.reorient b, L.framing⟩ U a

/-- A model moved by an isotopy up to directions is a model. -/
theorem HasModel.isotopicVia (h : HasModel L U a) {r : Fin U.numComponents → Bool}
    {E : Fin U.numComponents ≃ Fin V.numComponents}
    (hi : (U.reverseComponents r).IsIsotopicVia V E) : HasModel L V (a.trans E) := by
  obtain ⟨b, hiso, hfr⟩ := h
  obtain ⟨h1, h2⟩ := SpatialFramedLink.isotopicB_reorient_of_isIsotopicVia hi a (a.trans E) rfl
  refine ⟨fun k => xor (b k) (r (a k)), ⟨?_, fun k => (hfr k).trans (h2 k)⟩⟩
  have h3 := (hiso.trans h1).reorient (r ∘ a)
  rw [Knot.Link.reorient_reorient, Knot.Link.reorient_reorient_self] at h3
  exact h3

/-- **The diagrams of a slide differ by an exchange of arcs in space**, up to isotopy and
directions.  A dotted circle slides only over a dotted circle. -/
theorem KirbyDiagram.IsSlide.exists_exchange_models {D D' : KirbyDiagram} (h : D.IsSlide D') :
    ∃ (e : Fin D.numComponents ≃ Fin D'.numComponents) (i j : Fin D.numComponents)
      (G : ℝ → ℂ → EuclideanSpace ℝ (Fin 3)) (W W' : SpatialFramedLink)
      (a : Fin D.numComponents ≃ Fin W.numComponents)
      (E : Fin W.numComponents ≃ Fin W'.numComponents) (σ : ℝ),
      i ≠ j ∧ (∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) ∧ (i ∈ D.dotted → j ∈ D.dotted) ∧
      SpatialFramedLink.IsTubeExchangeVia G W W' E (a i) (a j) σ ∧
      HasModel D.link W a ∧ HasModel D'.link W' ((e.symm.trans a).trans E) := by
  classical
  obtain ⟨e, i, j, hdot, h⟩ := h
  have hde : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted := fun k => by
    rw [hdot, e.injective.mem_set_image]
  obtain ⟨hs, hji⟩ : Kirby.IsHandleSlideAt e i j D.link D'.link ∧ (i ∈ D.dotted → j ∈ D.dotted) :=
    h.elim (fun h => ⟨h.2, fun hi => absurd hi h.1⟩) fun h =>
      ⟨isHandleSlideAt_of_isDottedSlideAt hdot h, fun _ => h.2.2.1⟩
  obtain ⟨δ, A, B, a₀, b₀, -, hA, hAf, hB, hBf, ε, φ, hband, -⟩ := hs.exists_isOrientedBandSlide
  obtain ⟨G, W, W', E₁, E₂, σ, r, r', hex, hAW, hBW⟩ :=
    exists_isTubeExchangeVia_of_isBandedAlong hband
  have mA : HasModel D.link A a₀ := ⟨_, ⟨hA, hAf⟩⟩
  have mB : HasModel D'.link B b₀ :=
    ⟨fun _ => false, ⟨(Knot.Link.IsotopicB.of_eq
      (Knot.Link.ext fun k t => by simp)).trans hB, hBf⟩⟩
  refine ⟨e, i, j, G, W, W', a₀.trans E₁, E₂, σ, hs.1, hde, hji, hex, mA.isotopicVia hAW, ?_⟩
  have hmap : b₀.trans ((((a₀.symm.trans e).trans b₀).symm.trans E₁).trans E₂) =
      (e.symm.trans (a₀.trans E₁)).trans E₂ := by
    ext k
    simp
  rw [← hmap]
  exact mB.isotopicVia hBW

end HandleCalculus

end
