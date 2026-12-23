/-
The data passed between the steps of the uniqueness of values.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Sheets
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Data of the uniqueness of values

Transversely isotopic standard fillings are compared in four steps: the sheets of the stages are
followed, the stages are made flat near the cocores by diffeomorphisms which are products in the
tubes, the isotopy is then cut off near the cocores, and finally a stretch of the cores pushes
everything that is left into the 0-handle.  These are the data which the steps hand on.

## Main definitions

* `Lasagna.HandleChart.IsFlatNear`: a surface which near the cocores is made of the flat discs.
* `Lasagna.Filling.IsCarriedWithin`: one filling is carried to another by an isotopy supported
  in a set, up to a homotopy of the framing supported there.
* `Lasagna.HandleChart.IsSheetPath`: the sheets of the stages of an isotopy.
* `Lasagna.HandleChart.IsFlatIsotopy`: an isotopy with flat stages near the cocores.
* `Lasagna.HandleChart.IsShellMove`: a product of motions of the points of the strands and the
  core discs, cut off away from the cocores.
* `Lasagna.HandleChart.IsSqueeze`: a stretch of the cores towards the 0-handle.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

/-- An isotopy of `W` that starts at the identity and fixes the boundary. -/
def IsFixingBoundary (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × W => ψ q.1 q.2) ∧
    (∀ x, ψ 0 x = x) ∧ ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x

/-- An isotopy `θ` supported in `C` carries balls, points and positive bases of `F` to those of
`G`, and the framing of `F` is joined to the pulled back one of `G` by fields `M u`, nowhere
tangent, which outside `C` and on the boundary of the surface do not change. -/
def Filling.IsCarriedWithin (C : Set W)
    (F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  ∃ (θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (M : ℝ → W → TangentBundle (𝓡∂ 4) W),
    IsFixingBoundary θ ∧ (∀ u, ∀ x ∉ C, θ u x = x) ∧
    (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      θ 1 ((F.ball j).toFun p) = (G.ball j).toFun p) ∧
    θ 1 '' F.surface.carrier = G.surface.carrier ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) ''
      F.surface.frames = G.surface.frames ∧
    ContinuousOn (uncurry M) (Icc (0 : ℝ) 1 ×ˢ F.surface.carrier) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ F.surface.carrier,
      (M u x).proj = x ∧ (x ∉ C ∨ x ∈ F.surface.boundary → M u x = M 0 x)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ F.surface.frames,
      ((M u p.1.proj).snd : EuclideanSpace ℝ (Fin 4)) ∉
        Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4)))) ∧
    F.surface.normal = M 0 '' F.surface.carrier ∧
    G.surface.normal = tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) '' (M 1 '' F.surface.carrier)

namespace HandleChart

variable (H : HandleChart o g η T)

/-- Over the discs of radius `δ` the surface consists of the flat discs through the strands, with
their orientations and the field `I` of the second coordinate. -/
def IsFlatNear (k : (Fin m → ℕ) × (Fin m → ℕ)) (δ : ℝ) (S : Surface (𝓡∂ 4) W) : Prop :=
  H.IsSheets δ S (fun (a : Strand k) _ => a.point) fun _ _ => (0, Complex.I)

/-- The sheets `z t`, with the fields `ν t`, of the stages at the times `smoothTransition t` of
an isotopy from `F` to `G`: smooth in time and place, flat for `F` and, up to `σ`, for `G`, and
with the balls off the tubes. -/
def IsSheetPath {k : (Fin m → ℕ) × (Fin m → ℕ)} (σ : CablePerm k) (ε : ℝ)
    (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (z : ℝ → Strand k → ℂ → ℂ)
    (ν : ℝ → Strand k → ℂ → ℂ × ℂ)
    (F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  F.IsIsotopyTo ψ G ∧ 0 < ε ∧
    (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => z p.1 a p.2) (univ ×ˢ ball 0 ε)) ∧
    (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => ν p.1 a p.2) (univ ×ˢ ball 0 ε)) ∧
    (∀ t, H.IsSheets ε (F.surface.push (ψ (Real.smoothTransition t))) (z t) (ν t)) ∧
    (∀ t j i, ∀ q ∈ handleTube ε, H i q ∉ ψ (Real.smoothTransition t) '' (F.ball j).image) ∧
    (∀ a, ∀ w ∈ ball (0 : ℂ) ε, z 0 a w = a.point ∧ ν 0 a w = (0, Complex.I)) ∧
    ∀ a, ∀ w ∈ ball (0 : ℂ) ε, z 1 a w = (σ.onStrands a).point ∧ ν 1 a w = (0, Complex.I)

/-- An isotopy from `F` to `G` with stages flat over the discs of radius `δ`, their fields having
the normal part `I` there, and with balls off these tubes. -/
def IsFlatIsotopy (k : (Fin m → ℕ) × (Fin m → ℕ)) (δ : ℝ)
    (φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  F.IsIsotopyTo φ G ∧ H.IsFlatNear k δ F.surface ∧ H.IsFlatNear k δ G.surface ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ j i, ∀ q ∈ handleTube δ, H i q ∉ φ u '' (F.ball j).image) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∃ ν : Strand k → ℂ → ℂ × ℂ,
      H.IsSheets δ (F.surface.push (φ u)) (fun a _ => a.point) ν ∧
      ∀ a, ∀ w ∈ ball (0 : ℂ) δ, (ν a w).2 = Complex.I

/-- The isotopy `Q` is `(w, x) ↦ (w, Θ i (u β ‖w‖) x)` in the charts and fixes the rest, for
families `Θ i` of the disc which end as translations near the strands, carrying their points to
those of their images under `σ`, and a profile `β` which is `1` up to `δ` and `0` from `2δ`. -/
def IsShellMove {k : (Fin m → ℕ) × (Fin m → ℕ)} (σ : CablePerm k) (δ : ℝ)
    (Θ : Fin m → ℝ → ℂ → ℂ) (β : ℝ → ℝ) (Q : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) : Prop :=
  0 < δ ∧ 2 * δ ≤ 1 ∧ (∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Θ i)) ∧
    (∀ a : Strand k, ∀ᶠ x in 𝓝 a.point,
      Θ a.1 1 x = x + ((σ.onStrands a).point - a.point)) ∧
    ContDiff ℝ ∞ β ∧ (∀ s ≤ δ, β s = 1) ∧ (∀ s, 2 * δ ≤ s → β s = 0) ∧
    IsFixingBoundary Q ∧
    (∀ u i, ∀ q ∈ handleDomain, Q u (H i q) = H i (q.1, Θ i (u * β ‖q.1‖) q.2)) ∧
    ∀ u x, (∀ i, x ∉ H i '' (ball (0 : ℂ) (2 * δ) ×ˢ ball (0 : ℂ) 1)) → Q u x = x

/-- The isotopy `S` fixes `g (r₀ B)`, is `(w, x) ↦ (h ‖w‖ / ‖w‖ w, x)` in the charts for
`‖x‖ ≤ R`, where `h` increases and takes `δ` beyond `2 - ρ`, and carries `C` into `g (ρ B)`. -/
def IsSqueeze (r₀ R δ ρ : ℝ) (C : Set W) (h : ℝ → ℝ)
    (S : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) : Prop :=
  IsFixingBoundary S ∧ r₀ < ρ ∧ ρ < 1 ∧
    (∀ u, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r₀, S u (g p) = g p) ∧
    ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ h 0 = 0 ∧ (∃ c, ∀ᶠ s in 𝓝 0, h s = c * s) ∧
    (∀ s, 2 - r₀ ≤ s → h s = s) ∧ 2 - ρ < h δ ∧
    (∀ i (w x : ℂ), ‖w‖ < 2 → ‖x‖ ≤ R →
      S 1 (H i (w, x)) = H i (((h ‖w‖ / ‖w‖ : ℝ) : ℂ) * w, x)) ∧
    S 1 '' C ⊆ (fun x => g (ρ • x)) '' Metric.ball 0 1

end HandleChart

end Lasagna

end
