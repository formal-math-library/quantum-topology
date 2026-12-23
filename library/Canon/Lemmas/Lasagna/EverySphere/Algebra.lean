/-
Lasagna algebras for links in arbitrary 3-spheres.
-/
import Canon.Lemmas.Lasagna.EverySphere.Diagram

/-!
# Lasagna algebras in arbitrary 3-spheres and 4-balls

* `Lasagna.SphereAlgebra R N`: lasagna algebras over `R` for links in all oriented 3-spheres.
* `Lasagna.SphereAlgebra.IsIsomorphism 𝓛 𝓛' φ`: their isomorphisms.
* `Lasagna.SphereAlgebra.Extension 𝓛 A`: `𝓛` extends the algebra `A` of links in `S³`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v v' w

/-- A lasagna algebra over the commutative ring `R`, for links in all oriented 3-spheres, with the
gradings of `gl_N` Khovanov–Rozansky homology.

* `space X p` is the part of bidegree `p` (homological, quantum) of the module of the link `X`.
* A diffeomorphism of 3-spheres that carries `X` to `Y` gives an isomorphism, functorially.
* A lasagna diagram in a 4-ball, with surface `Σ` and an order of its balls, gives a multilinear
  map, from labels of bidegrees `d i` to bidegree `∑ d i + (0, (1 - N) χ(Σ))`.
* Surfaces that are isotopic rel boundary give equal maps.
* The maps commute with diffeomorphisms of diagrams, up to the Koszul sign of renumbering the balls.
* A radial diagram gives the identity.
* Gluing a diagram into the first removed ball of another gives the composite of the maps.

See more: mww-invariants-4-manifolds p.25
Convention: diffeomorphisms keep orientation; the bidegree rule is that of `gl_N` homology and the tensor product of labels that of bigraded modules, as in `Lasagna.Theory`. -/
structure SphereAlgebra (R : Type w) [CommRing R] (N : ℕ) where
  /-- The part of a bidegree of the module of a link. -/
  space : LinkInSphere → ℤ × ℤ → ModuleCat.{v} R
  /-- The isomorphism of a diffeomorphism of 3-spheres. -/
  transport : ∀ {X Y : LinkInSphere}
    (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier),
    X.sphere.orientation.Preserves Y.sphere.orientation g → X.link.IsMappedTo g Y.link →
    ∀ p, space X p ≃ₗ[R] space Y p
  /-- The identity gives the identity. -/
  transport_refl' : ∀ {X : LinkInSphere} h hX p (x : space X p),
    transport (Diffeomorph.refl (𝓡 3) X.sphere.carrier ∞) h hX p x = x
  /-- A composite gives the composite. -/
  transport_trans' : ∀ {X Y Z : LinkInSphere}
    (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier)
    (g' : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z.sphere.carrier) hg hg' hgg' hX hY hX' p
    (x : space X p),
    transport (g.trans g') hgg' hX' p x = transport g' hg' hY p (transport g hg hX p x)
  /-- The map of a diagram. -/
  evaluate : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {B : FourBall} {X : ι → LinkInSphere}
    {Y : LinkInSphere} (D : BallDiagram B X Y) (d : ι → ℤ × ℤ),
    MultilinearMap R (fun i => space (X i) (d i)) (space Y (D.surface.degree N d))
  /-- Surfaces isotopic rel boundary give equal maps. -/
  evaluate_isotopic' : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {B : FourBall}
    {X : ι → LinkInSphere} {Y : LinkInSphere} (D D' : BallDiagram B X Y), D.IsIsotopicRel D' →
    ∀ (d : ι → ℤ × ℤ) (v : ∀ i, space (X i) (d i)),
    DirectSum.of (fun p => space Y p) (D'.surface.degree N d) (evaluate D' d v) =
      DirectSum.of (fun p => space Y p) (D.surface.degree N d) (evaluate D d v)
  /-- The maps commute with diffeomorphisms of diagrams, up to the sign of renumbering. -/
  evaluate_natural' : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι']
    {B B' : FourBall} {X : ι → LinkInSphere} {X' : ι' → LinkInSphere} {Y Y' : LinkInSphere}
    (D : BallDiagram B X Y) (D' : BallDiagram B' X' Y')
    (f : B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B'.carrier) (e : ι ≃ ι')
    (g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (X' (e i)).sphere.carrier)
    (g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.sphere.carrier)
    (_ : D.IsCarriedTo f e (fun i => g i) g₀ D') (_ : B.orientation.Preserves B'.orientation f)
    (hg : ∀ i, (X i).sphere.orientation.Preserves (X' (e i)).sphere.orientation (g i))
    (hX : ∀ i, (X i).link.IsMappedTo (g i) (X' (e i)).link)
    (hg₀ : Y.sphere.orientation.Preserves Y'.sphere.orientation g₀)
    (hY : Y.link.IsMappedTo g₀ Y'.link) (d : ι → ℤ × ℤ) (d' : ι' → ℤ × ℤ)
    (v : ∀ i, space (X i) (d i)) (v' : ∀ i, space (X' i) (d' i))
    (_ : ∀ i, DirectSum.of (fun p => space (X' (e i)) p) (d' (e i)) (v' (e i)) =
      DirectSum.of (fun p => space (X' (e i)) p) (d i) (transport (g i) (hg i) (hX i) (d i) (v i))),
    DirectSum.of (fun p => space Y' p) (D'.surface.degree N d') (evaluate D' d' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => space Y' p) (D.surface.degree N d)
        (transport g₀ hg₀ hY _ (evaluate D d v))
  /-- A radial diagram gives the identity. -/
  evaluate_radial' : ∀ {B : FourBall} {X : LinkInSphere} (D : BallDiagram B (fun _ : Unit => X) X),
    D.IsRadial → ∀ (p : ℤ × ℤ) (x : space X p),
      DirectSum.of (fun q => space X q) (D.surface.degree N fun _ => p)
          (evaluate D (fun _ => p) fun _ => x) =
        DirectSum.of (fun q => space X q) p x
  /-- Gluing a diagram into the first removed ball gives the composite. -/
  evaluate_comp' : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    {B₁ B : FourBall} {X₁ : ι₁ → LinkInSphere} {X₂ : ι₂ → LinkInSphere} {Z Y : LinkInSphere}
    (D₁ : BallDiagram B₁ X₁ Z) (D₂ : BallDiagram B (fun i : Option ι₂ => i.elim Z X₂) Y)
    (D : BallDiagram B (Sum.elim X₁ X₂) Y) (_ : D₁.IsGluing D₂ D)
    (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ)
    (v₁ : ∀ i, space (X₁ i) (d₁ i)) (v₂ : ∀ i, space (X₂ i) (d₂ i)),
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    DirectSum.of (fun q => space Y q) (D.surface.degree N (Sum.elim d₁ d₂))
        (evaluate D (Sum.elim d₁ d₂) fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
      DirectSum.of (fun q => space Y q)
        (D₂.surface.degree N fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
        (evaluate D₂ (fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂) fun i => match i with
          | none => evaluate D₁ d₁ v₁
          | some j => v₂ j)

/-- The isomorphisms `φ X p` of the modules of all links in 3-spheres form an **isomorphism** of the
lasagna algebras `𝓛` and `𝓛'`: they commute with the isomorphisms of diffeomorphisms and with the
maps of diagrams. -/
def SphereAlgebra.IsIsomorphism {R : Type w} [CommRing R] {N : ℕ} (𝓛 : SphereAlgebra.{v} R N)
    (𝓛' : SphereAlgebra.{v'} R N) (φ : ∀ X p, 𝓛.space X p ≃ₗ[R] 𝓛'.space X p) : Prop :=
  (∀ {X Y : LinkInSphere} (f : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier) hf hX p
    (x : 𝓛.space X p), φ Y p (𝓛.transport f hf hX p x) = 𝓛'.transport f hf hX p (φ X p x)) ∧
  ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {B : FourBall} {X : ι → LinkInSphere} {Y : LinkInSphere}
    (D : BallDiagram B X Y) (d : ι → ℤ × ℤ) (v : ∀ i, 𝓛.space (X i) (d i)),
    φ Y _ (𝓛.evaluate D d v) = 𝓛'.evaluate D d fun i => φ (X i) (d i) (v i)

/-- The lasagna algebra `𝓛` of links in all 3-spheres **extends** the algebra `A` of links in `S³`.

* Each diffeomorphism `g` of the 3-sphere of `X` with `S³` that carries the link `X` to `K` gives an
  isomorphism of their modules.
* It takes the isomorphisms of diffeomorphisms of 3-spheres to those of diffeomorphisms of `S³`.
* It takes the map of each diagram to the map of every reading of this diagram in the unit ball. -/
structure SphereAlgebra.Extension {R : Type w} [CommRing R] {N : ℕ} (𝓛 : SphereAlgebra.{v} R N)
    (A : Theory.{v'} R N) where
  /-- The isomorphism of a diffeomorphism with `S³`. -/
  equiv : ∀ {X : LinkInSphere} {K : SphereLink}
    (g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    X.sphere.orientation.Preserves (Manifold.sphereOrientation 3) g → X.link.IsMappedTo g K →
    ∀ p, 𝓛.space X p ≃ₗ[R] A.space K p
  /-- It is natural. -/
  equiv_transport' : ∀ {X Y : LinkInSphere} {K M : SphereLink}
    {f : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.sphere.carrier}
    {g : X.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g' : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
    (∀ x, h (g x) = g' (f x)) → ∀ hf hX hg hK hg' hY hh hM p (x : 𝓛.space X p),
      equiv g' hg' hY p (𝓛.transport f hf hX p x) = A.transport h hh K M hM p (equiv g hg hK p x)
  /-- It is compatible with the maps of diagrams. -/
  equiv_evaluate' : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {B : FourBall} {X : ι → LinkInSphere}
    {Y : LinkInSphere} (D : BallDiagram B X Y) {j : B.carrier → EuclideanSpace ℝ (Fin 4)}
    {g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {L : ι → SphereLink} {T : SphereLink} (D₀ : Diagram L T) (h : D.IsReading j g g₀ D₀)
    (d : ι → ℤ × ℤ) (v : ∀ i, 𝓛.space (X i) (d i)),
    DirectSum.of (fun p => A.space T p) (D.surface.degree N d)
        (equiv g₀ h.outer.1 h.outer.2.1 _ (𝓛.evaluate D d v)) =
      DirectSum.of (fun p => A.space T p) (D₀.surface.degree N d)
        (A.evaluate D₀ d fun i => equiv (g i) (h.inner i).1 (h.inner i).2.1 (d i) (v i))

end Lasagna

end
