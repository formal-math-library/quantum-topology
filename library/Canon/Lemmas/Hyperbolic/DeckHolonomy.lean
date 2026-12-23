/-
Deck transformations of a simply connected cover and the classes of `Hyperbolic.deckClass`.
-/
import Canon.Lemmas.Hyperbolic.ShearBendIndependence
import Canon.Topology.Covering.Deck

/-!
# The class of a deck transformation in the fundamental group of the base

Let `p : X → S` be a continuous map from a simply connected space, with a base point `x₀'` of
`X`.  A deck transformation `D` of `p` has a class in the fundamental group of `S` at `p x₀'`:
the class `Hyperbolic.deckClass` of the constant path at `x₀'` and of a path from `x₀'` to
`D x₀'`, which is the class of the image of that path, run backwards.  The same class is
obtained from any point `x`, a path to `x` and a path to `D x`, and the classes of the deck
transformations multiply as the deck transformations compose.  This turns the equivariance of
`Hyperbolic.IsPleatedSurface`, stated for pairs of points of one fibre, into an equivariance for
the deck transformations, and back when the deck transformations are transitive on the fibres.
-/

universe u

namespace Hyperbolic

open Matrix

variable {S : Type u} [TopologicalSpace S] {F E : Type*} {X : Type*} [TopologicalSpace X]

/-- A deck transformation of `p` sends every point into its fibre. -/
theorem map_deck (p : C(X, S)) (D : deckTransformations (p : X → S)) (x : X) :
    p (D.1 x) = p x :=
  congrFun (show (p : X → S) ∘ D.1 = p from D.2) x

/-- On a simply connected space the class of `Hyperbolic.deckClass` depends only on the end
points of the two paths. -/
theorem deckClass_eq_of_simplyConnected [SimplyConnectedSpace X] (p : C(X, S)) {x₀' x y : X}
    (a a' : Path x₀' x) (b b' : Path x₀' y) (h : p x = p y) :
    deckClass p rfl a b h = deckClass p rfl a' b' h := by
  have ha : a.Homotopic a' := SimplyConnectedSpace.paths_homotopic a a'
  have hb : b.Homotopic b' := SimplyConnectedSpace.paths_homotopic b b'
  unfold deckClass
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  exact Path.Homotopic.hcomp ((ha.map p).pathCast _ _) ((hb.map p).symm₂.pathCast _ _)

/-- The classes of `Hyperbolic.deckClass` compose: the class moving `y` to `z` times the class
moving `x` to `y` is the class moving `x` to `z`. -/
theorem deckClass_mul_deckClass (p : C(X, S)) {x₀' x y z : X} (a : Path x₀' x) (b : Path x₀' y)
    (c : Path x₀' z) (hxy : p x = p y) (hyz : p y = p z) :
    deckClass p rfl b c hyz * deckClass p rfl a b hxy = deckClass p rfl a c (hxy.trans hyz) :=
  Pleated.fromPath_trans_symm_mul _ _ _ hxy hyz

/-- For a deck transformation `D` of a simply connected cover, the class of
`Hyperbolic.deckClass` that moves a point `x` to `D x` is the same for all points `x`. -/
theorem deckClass_deck_eq [SimplyConnectedSpace X] (p : C(X, S)) {x₀' : X}
    (D : deckTransformations (p : X → S)) {x : X} (a : Path x₀' x) (b : Path x₀' (D.1 x))
    (b₀ : Path x₀' (D.1 x₀')) :
    deckClass p rfl a b (map_deck p D x).symm =
      deckClass p rfl (Path.refl x₀') b₀ (map_deck p D x₀').symm := by
  have h1 := deckClass_trans_of_map_eq p rfl (Path.refl x₀') b₀ a (a.map D.1.continuous)
    (map_deck p D x₀').symm (fun t => (map_deck p D (a t)).symm) (map_deck p D x).symm
  rw [← h1]
  exact deckClass_eq_of_simplyConnected p _ _ _ _ _

/-- The class in the fundamental group of the base, at the point under `x₀'`, of a deck
transformation `D` of a simply connected cover `p`: the class `Hyperbolic.deckClass` that moves
`x₀'` to `D x₀'`.  The classes multiply as the deck transformations compose. -/
noncomputable def deckLoopHom [SimplyConnectedSpace X] (p : C(X, S)) (x₀' : X) :
    deckTransformations (p : X → S) →* FundamentalGroup S (p x₀') :=
  MonoidHom.mk'
    (fun D => deckClass p rfl (Path.refl x₀') (PathConnectedSpace.somePath x₀' (D.1 x₀'))
      (map_deck p D x₀').symm)
    (fun D₁ D₂ => by
      have h1 := deckClass_mul_deckClass p (Path.refl x₀')
        (PathConnectedSpace.somePath x₀' (D₂.1 x₀'))
        (PathConnectedSpace.somePath x₀' ((D₁ * D₂).1 x₀')) (map_deck p D₂ x₀').symm
        (map_deck p D₁ (D₂.1 x₀')).symm
      have h2 := deckClass_deck_eq p D₁ (PathConnectedSpace.somePath x₀' (D₂.1 x₀'))
        (PathConnectedSpace.somePath x₀' ((D₁ * D₂).1 x₀'))
        (PathConnectedSpace.somePath x₀' (D₁.1 x₀'))
      exact h1.symm.trans (congrArg (· * deckClass p rfl (Path.refl x₀')
        (PathConnectedSpace.somePath x₀' (D₂.1 x₀')) (map_deck p D₂ x₀').symm) h2))

/-- The class of a deck transformation `D` is the class `Hyperbolic.deckClass` that moves any
point `x` to `D x`, for any two paths from the base point to `x` and to `D x`. -/
theorem deckClass_eq_deckLoopHom [SimplyConnectedSpace X] (p : C(X, S)) {x₀' : X}
    (D : deckTransformations (p : X → S)) {x : X} (a : Path x₀' x) (b : Path x₀' (D.1 x)) :
    deckClass p rfl a b (map_deck p D x).symm = deckLoopHom p x₀' D :=
  deckClass_deck_eq p D a b _

/-- A pleated surface in the sense of `Hyperbolic.IsPleatedSurface` is equivariant for the deck
transformations of the cover: the map sends `D x` to the image of the point of `x` under the
matrix of the class of `D`. -/
theorem apply_deck_of_isPleatedSurface [SimplyConnectedSpace X]
    {T : Surface.IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ} {f : X → UpperHalfSpace}
    (h : IsPleatedSurface T p x₀' ρ f) (D : deckTransformations (p : X → S)) (x : X) :
    f (D.1 x) = ρ (deckLoopHom p x₀' D) • f x := by
  obtain ⟨_, _, _, _, _, _, heq⟩ := h
  have h1 := heq x (D.1 x) (PathConnectedSpace.somePath x₀' x)
    (PathConnectedSpace.somePath x₀' (D.1 x)) (map_deck p D x).symm
  rw [deckClass_eq_deckLoopHom p D] at h1
  exact h1

/-- Conversely, a map on a simply connected cover whose deck transformations are transitive on
the fibres, equivariant for the deck transformations through their classes, is equivariant in
the sense of `Hyperbolic.IsPleatedSurface`. -/
theorem isPleatedSurface_of_apply_deck [SimplyConnectedSpace X]
    {T : Surface.IdealTriangulation S F E} {p : C(X, S)} {x₀' : X}
    {ρ : FundamentalGroup S (p x₀') →* SpecialLinearGroup (Fin 2) ℂ} {f : X → UpperHalfSpace}
    (hcov : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hedge : ∀ e : E, ∀ x ∈ p ⁻¹' T.edgeSet e,
      Topology.IsEmbedding ((connectedComponentIn (p ⁻¹' T.edgeSet e) x).domRestrict f) ∧
        IsGeodesicLine (f '' connectedComponentIn (p ⁻¹' T.edgeSet e) x))
    (hface : ∀ x ∈ (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ,
      Topology.IsEmbedding
          ((closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)).domRestrict f) ∧
        IsIdealTriangle (f '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)))
    (hD : ∀ x y : X, p x = p y → ∃ D : deckTransformations (p : X → S), D.1 x = y)
    (heq : ∀ (D : deckTransformations (p : X → S)) (x : X),
      f (D.1 x) = ρ (deckLoopHom p x₀' D) • f x) :
    IsPleatedSurface T p x₀' ρ f := by
  refine ⟨hcov, hsurj, inferInstance, hedge, hface, rfl, fun x y a b h => ?_⟩
  obtain ⟨D, rfl⟩ := hD x y h
  rw [deckClass_eq_deckLoopHom p D a b]
  exact heq D x

end Hyperbolic
