/-
Associativity of gluing along collars: the two notions agree.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Assoc
import Canon.Published2.CollarGluing.Assoc
import Canon.Published2.CollarGluing.Congr

/-!
# Gluing along collars is associative

The proofs glue three manifolds `W₁`, `W₂`, `W₃` in a row in two ways, with the same collars, and
compare the results by a diffeomorphism.  It is the official one,
`Published2.CollarGluing.assoc`, once the glued manifolds of the proofs are replaced by the
official ones.

## Main definitions

* `Published2.Links.CollarGluing.carry`: gluing data carried along diffeomorphisms of the pieces.
* `Published2.Links.CollarGluing.carryDiffeomorph`: the glued manifolds are then diffeomorphic.

## Main results

* `Published2.Links.CollarGluing.isRebracketing`: the two gluings of the proofs are the two official
  ways to glue three manifolds in a row.
* `Published2.Links.CollarGluing.assoc_trans_carryDiffeomorph`: the diffeomorphisms agree.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CollarGluing

section Carry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {Z Z' : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Z'] [ChartedSpace H Z'] [IsManifold I ∞ Z']

/-- Gluing data for `X` and `X'` carried along diffeomorphisms of `X` and `X'` with other
manifolds. -/
def carry (c : Published2.CollarGluing I J X X' Y) (e : X ≃ₘ⟮I, I⟯ Z) (e' : X' ≃ₘ⟮I, I⟯ Z') :
    Published2.CollarGluing I J Z Z' Y where
  left := e ∘ c.left
  right := e' ∘ c.right
  isLocalDiffeomorph_left p := (c.isLocalDiffeomorph_left p).comp _ _ (e.isLocalDiffeomorph _)
  isLocalDiffeomorph_right p := (c.isLocalDiffeomorph_right p).comp _ _ (e'.isLocalDiffeomorph _)
  injective_left := e.injective.comp c.injective_left
  injective_right := e'.injective.comp c.injective_right
  isClosed_left := by
    have h := e.toHomeomorph.isClosedMap _ c.isClosed_left
    rwa [← range_comp] at h
  isClosed_right := by
    have h := e'.toHomeomorph.isClosedMap _ c.isClosed_right
    rwa [← range_comp] at h

/-- The diffeomorphisms of the pieces glue to a diffeomorphism onto the manifold that is glued from
the carried data. -/
def carryDiffeomorph (c : Published2.CollarGluing I J X X' Y) (e : X ≃ₘ⟮I, I⟯ Z)
    (e' : X' ≃ₘ⟮I, I⟯ Z') : c.Space ≃ₘ⟮I, I⟯ (carry c e e').Space :=
  CollarGluing.congr e e' (Diffeomorph.refl J Y ∞)
    ⟨fun _ => .of_forall fun _ => rfl, fun _ => .of_forall fun _ => rfl⟩

end Carry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold J ∞ Y]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold J ∞ Z]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {W₃ : Type*} [TopologicalSpace W₃] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₃]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₃]
  {G₁ : Canon.Manifold.CollarGluing J Y W₁ W₂} {G₂ : Canon.Manifold.CollarGluing J Z W₂ W₃}
  {G : Canon.Manifold.CollarGluing J Z G₁.Space W₃}
  {G' : Canon.Manifold.CollarGluing J Y W₁ G₂.Space}

/-- **Gluing three manifolds in a row.**  The two ways in which the proofs glue `W₁`, `W₂` and `W₃`
are the two official ways. -/
theorem isRebracketing (h : Canon.Manifold.CollarGluing.AssocData G₁ G₂ G G') :
    CollarGluing.IsRebracketing (equiv G₁) (equiv G₂)
      (carry (equiv G) (diffeomorph G₁) (Diffeomorph.refl _ W₃ ∞))
      (carry (equiv G') (Diffeomorph.refl _ W₁ ∞) (diffeomorph G₂)) where
  left_left _ := .of_forall fun p => congrArg (diffeomorph G₁) (h.left₁ p.swap)
  left_right _ := .of_forall fun p => h.left₂ p.swap
  right_left _ := .of_forall fun p => h.right₁ p.swap
  right_right _ := .of_forall fun p => congrArg (diffeomorph G₂) (h.right₂ p.swap)

/-- **The associativity diffeomorphisms agree**: the diffeomorphism with which the proofs change the
brackets is the official one, when the glued manifolds of the proofs are identified with the
official ones. -/
theorem assoc_trans_carryDiffeomorph (h : Canon.Manifold.CollarGluing.AssocData G₁ G₂ G G') :
    h.diffeomorph.trans ((diffeomorph G').trans
        (carryDiffeomorph (equiv G') (Diffeomorph.refl _ W₁ ∞) (diffeomorph G₂))) =
      ((diffeomorph G).trans
        (carryDiffeomorph (equiv G) (diffeomorph G₁) (Diffeomorph.refl _ W₃ ∞))).trans
          (CollarGluing.assoc (isRebracketing h)) := by
  refine Diffeomorph.ext fun p => ?_
  rcases G.exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨w, rfl⟩
  · rcases G₁.exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  · rfl

end Published2.Links.CollarGluing
