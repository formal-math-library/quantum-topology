/-
Sides whose two parts add nothing to the circles of a placed diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Placed
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled

/-!
# Exact placements

When a diagram is placed at a side, the part above the side is what the β-circles compress and
the part below it what the α-circles compress.  In terms of local cocycles this says that one
with potentials on these circles extends to the part, after a change by a potential.  Then a
curve of the surface that contracts in a part is killed by the circles of that part.

## Main definitions

* `FloerTheory.BorderedSides.ExtendsKilled`: the extension of cocycles with potentials on a family.
* `FloerTheory.BorderedSides.IsExact`: placements whose two parts are those of the circles.

## Main results

* `FloerTheory.BorderedSides.ExtendsKilled.comp`: homeomorphisms carry extensions.
* `FloerTheory.BorderedSides.IsExact.map`: and exact placements.
-/

open Set Filter Topology BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

/-- Every local cocycle on `X` with potentials on the sets `A` is, after a change by a potential,
the pullback of one on `S` by the map `f` of `X` into `S`. -/
def ExtendsKilled {X Y κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (S : Set Y) (A : κ → Set X) : Prop :=
  ∃ hf : ∀ x, f x ∈ S,
    ∀ (G : Type) [Group G] (φ : X → X → G), IsLocalCocycle φ → (∀ j, Killed φ (A j)) →
      ∃ (ψ : S → S → G) (u : X → G), IsLocalCocycle ψ ∧
        ∀ x, ∀ᶠ y in 𝓝 x, ψ ⟨f x, hf x⟩ ⟨f y, hf y⟩ = (u x)⁻¹ * φ x y * u y

/-- A homeomorphism carries extensions along. -/
theorem ExtendsKilled.comp {X Y Y' κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] {f : X → Y} {S : Set Y} {A : κ → Set X} (h : ExtendsKilled f S A)
    (G : Y ≃ₜ Y') : ExtendsKilled (G ∘ f) (G '' S) A := by
  obtain ⟨hf, hext⟩ := h
  refine ⟨fun x => mem_image_of_mem G (hf x), fun Γ _ φ hφ hA => ?_⟩
  obtain ⟨ψ, u, hψ, hu⟩ := hext Γ φ hφ hA
  set r : G '' S ≃ₜ S := (G.image S).symm
  refine ⟨fun a b => ψ (r a) (r b), u, ⟨fun a => hψ.self _, fun a => ?_⟩,
    fun x => (hu x).mono fun y hy => ?_⟩
  · filter_upwards [(r.continuous.tendsto a).eventually (hψ.trans (r a))] with b hb
    exact (r.continuous.tendsto b).eventually hb
  · have hr : ∀ z, r ⟨(G ∘ f) z, mem_image_of_mem G (hf z)⟩ = ⟨f z, hf z⟩ := fun z =>
      (G.image S).symm_apply_eq.2 rfl
    simpa only [hr] using hy

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y P : Type*} [TopologicalSpace Y]
  [TopologicalSpace P]

/-- The parts of the side `U` into which `e` places `H` are compressed only by the circles of
`H`. -/
structure IsExact (H : AnalyticBorderedDiagram Z) (ι : P → Y) (U : Set P) (e : H.Surface → P) :
    Prop where
  /-- Above the side it is the β-circles. -/
  beta_extends : ExtendsKilled e Uᶜ fun j => range (H.beta j)
  /-- Below it the α-circles. -/
  alpha_extends : ExtendsKilled (ι ∘ e) (lowerBody ι U) fun i => range (H.alpha i)

/-- A homeomorphism of the manifold over one of the interior carries exact placements. -/
theorem IsExact.map {H : AnalyticBorderedDiagram Z} {ι : P → Y} {U : Set P} {e : H.Surface → P}
    (h : IsExact H ι U e) (G : Y ≃ₜ Y) (g : P ≃ₜ P) (hG : ∀ y, G (ι y) = ι (g y)) :
    IsExact H ι (g '' U) (g ∘ e) := by
  have hlow : G '' lowerBody ι U = lowerBody ι (g '' U) := by
    rw [lowerBody, lowerBody, G.image_compl, ← g.image_closure, ← g.image_compl, image_image,
      image_image]
    exact congrArg compl (image_congr fun y _ => hG y)
  refine ⟨?_, ?_⟩
  · rw [← g.image_compl]
    exact h.beta_extends.comp g
  · rw [← hlow, show ι ∘ g ∘ e = G ∘ ι ∘ e from funext fun x => (hG (e x)).symm]
    exact h.alpha_extends.comp G

end FloerTheory.BorderedSides

end
