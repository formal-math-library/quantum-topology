/-
The forms of the coloured edges of a family in the coordinates of pieces and on their faces.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.FamilyInterface
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Configurations
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceForms

/-!
# Coloured edges of a polar family

A colour of a graph puts a vector of the basis at every slot.  Then an edge carries a scalar
two-form, the component of the family, and the form of the graph with parameter is the
combination of the products of these.  In the coordinates of a piece they are read in one parallel
section whose domain holds all places of the piece.

On a face the component of an edge inside a block becomes the diagonal part at the place of the
block less the inner product times the angular form of the difference of the offsets; between two
blocks it is the component at the two places.

## Main definitions

* `Gauge.AxelrodSinger.graphParameterForm`: the form of a graph with parameter.
* `Gauge.AxelrodSinger.pieceColourForms`: the coloured edges in the coordinates of a piece.
* `Gauge.AxelrodSinger.colourFaceTwoForm`, `Gauge.AxelrodSinger.colourFaceForms`: their values on
  a face.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff
open Manifold3.KKT (familyModel position BlockMap ParameterForm)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {P : PrincipalBundle G M}
  (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))

variable {m : ℕ} {κ : Type*} (b : κ → E) (D : Jacobi.Diagram (Fin m) Empty)

/-- The component of the edge at a slot on the motions of the parameter and of all points. -/
def colourSlotForm (q : M → P.E) (c : Fin m × Fin 3 → κ) (t : ℝ) (x : Fin m → M)
    (h : Fin m × Fin 3) : (ℝ × (Fin m → E3)) →ₗ[ℝ] (ℝ × (Fin m → E3)) →ₗ[ℝ] ℝ :=
  (Manifold3.KKT.twoFormBilin
    ((show (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ from
        familyComponent Ω q (b (c h)) (b (c (D.slotPair h))) (t, x h.1, x (D.slotPair h).1))
      |>.compContinuousLinearMap ((ContinuousLinearMap.fst ℝ ℝ (Fin m → E3)).prod
        (((ContinuousLinearMap.proj h.1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))).prod
          ((ContinuousLinearMap.proj (D.slotPair h).1).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3))))))).toLinearMap₁₂

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H G]
  [LieGroup I ∞ G] (B : LinearMap.BilinForm ℝ E) (e : Basis (Fin (finrank ℝ E)) ℝ E)

/-- The weight of a colouring: the normalisation times the structure constants of the vertices. -/
def colouringWeight (c : Fin m × Fin 3 → Fin (finrank ℝ E)) : ℝ :=
  ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
    ∏ v : Fin m, structureConstant I (G := G) B e (c (v, 0)) (c (v, 1)) (c (v, 2))

/-- The form of the graph on the parameter and configurations, read at the points `q`. -/
def graphParameterForm (q : M → P.E) : ParameterForm m M := fun t x =>
  ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E), colouringWeight (G := G) D I B e c •
    Manifold3.KKT.edgeForm (Jacobi.PointClusters.slotPair_involutive D)
      (Jacobi.PointClusters.mem_tailSlots_iff D) (colourSlotForm Ω e D q c t x)

variable (s : M → P.E) (f₀ : EuclideanSpace ℝ (Fin 3) → M) (z : Fin m → M)

/-- The coloured edges in the coordinates of the piece at `z`, read in the section `s`. -/
def pieceColourForms (c : Fin m × Fin 3 → κ) (h : Fin m × Fin 3) :
    ℝ × (Fin m → E3) → (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  Manifold3.KKT.pieceForms
    (familyComponent Ω s (b (c h)) (b (c (D.slotPair h)))) f₀ z D h

variable {ι : Type*} {cl : Option (Fin m) → ι} (f : BlockMap cl)
  (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))

/-- The place of the block of `a`. -/
def blockPlace (a : Fin m) (q : Fin m → E3) : M :=
  placeMap f₀ (z a) (position (f.first (some a)) q)

/-- The differential of the parameter and the place of the block of `a`. -/
def blockDifferential (a : Fin m) (q : Fin m → E3) : ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin m → E3)).prod
    (((show E3 →L[ℝ] E3 from
      mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)).comp
        (position (f.first (some a)))).comp (ContinuousLinearMap.snd ℝ ℝ (Fin m → E3)))

/-- The framed direction from `a` to `b` in their block. -/
def blockDirection (a b : Fin m) (w : ℝ × (Fin m → E3)) : E3 :=
  (f.blockPoint f₀ z (τ w.1) a b w).2.2

/-- The one-form of the family pulled back to the place of the block of `a`. -/
def blockConnection (a : Fin m) (w : ℝ × (Fin m → E3)) : ℝ × (Fin m → E3) →L[ℝ] E3 :=
  (α (w.1, blockPlace f₀ z f a w.2)).comp (blockDifferential f₀ z f a w.2)

/-- The diagonal part at the place of the block of `a`. -/
def blockDiagonalPart (a : Fin m) (ξ ζ : E) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (((ContinuousLinearMap.apply ℝ ℝ ζ).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)).compContinuousAlternatingMap
      (ρ (w.1, s (blockPlace f₀ z f a w.2)))).compContinuousLinearMap
    (blockDifferential f₀ z f a w.2)

/-- The value on a face of the component along `ξ ⊗ ζ` of the pair `a`, `b`. -/
def colourFaceTwoForm (ξ ζ : E) (a b : Fin m) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  if f.first (some a) = f.first (some b) then
    blockDiagonalPart s f₀ z f ρ a ξ ζ w -
      B ξ ζ • angularForm (blockDirection f₀ z f τ a b) (blockConnection f₀ z f α a) w
  else
    Manifold3.KKT.familyPull (familyComponent Ω s ξ ζ)
      (fun q => f.scaledPoint f₀ z a (0, q)) (fun q => f.scaledPoint f₀ z b (0, q)) w

/-- The coloured edges on a face. -/
def colourFaceForms (c : Fin m × Fin 3 → κ) (h : Fin m × Fin 3) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  Manifold3.KKT.twoFormBilin (colourFaceTwoForm Ω B s f₀ z f τ α ρ (b (c h))
    (b (c (D.slotPair h))) h.1 (D.slotPair h).1 w)

end Gauge.AxelrodSinger

end
