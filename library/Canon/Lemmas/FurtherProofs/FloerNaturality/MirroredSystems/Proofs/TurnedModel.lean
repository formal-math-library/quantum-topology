/-
Pairs of handlebodies from the other side, over one surface of each genus and over all surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryModel

/-!
# Pairs from the other side in a model

From the other side of their common boundary the two handlebodies of a pair are exchanged, and the
boundary has the opposite orientation.  Let the pairs on one surface of each genus have objects, and
let a diffeomorphism from the surface with the opposite orientation give an isomorphism with the
object of the image of the pair from the other side.  Then there are such isomorphisms for all
surfaces.

## Main definitions

* `FurtherProofs.FloerNaturality.ModelTheory.Mirrors`: the isomorphisms over the models.
* `FurtherProofs.FloerNaturality.ModelTheory.Mirrors.all`: those over all surfaces.

## Main results

* `FurtherProofs.FloerNaturality.ModelTheory.Mirrors.all_mapAll`,
  `FurtherProofs.FloerNaturality.ModelTheory.Mirrors.mapAll_all`: diffeomorphisms.
* `FurtherProofs.FloerNaturality.ModelTheory.Mirrors.hom_all`: natural maps of the objects.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {C : Type u} [Category.{v} C]

namespace ModelTheory

/-- Isomorphisms of the objects of pairs with those of their images from the other side, over the
models. -/
structure Mirrors (M : ModelTheory bodyPairs C) where
  /-- The isomorphism of a diffeomorphism from the surface with the opposite orientation. -/
  iso {g : ℕ} (s : Diffeo (M.surface g).reverse (M.surface g)) {P P' : BodyPair (M.surface g)}
    (h : BodyPair.move s P.turn = P') : M.obj P ≅ M.obj P'
  iso_map {g : ℕ} (s : Diffeo (M.surface g).reverse (M.surface g))
    (e : Diffeo (M.surface g) (M.surface g)) {P P' P'' : BodyPair (M.surface g)}
    (h : BodyPair.move s P.turn = P') (h' : BodyPair.move e P' = P'')
    (h'' : BodyPair.move (s.trans e) P.turn = P'') : iso s h ≪≫ M.map e h' = iso (s.trans e) h''
  map_iso {g : ℕ} (e : Diffeo (M.surface g) (M.surface g))
    (s : Diffeo (M.surface g).reverse (M.surface g)) {P P' P'' : BodyPair (M.surface g)}
    (h : BodyPair.move e P = P') (h' : BodyPair.move s P'.turn = P'')
    (h'' : BodyPair.move (e.reverse.trans s) P.turn = P'') :
    M.map e h ≪≫ iso s h' = iso (e.reverse.trans s) h''

namespace Mirrors

variable {M : ModelTheory bodyPairs C} (μ : M.Mirrors) {g g' g'' : ℕ} {F F' F'' : BasedSurface}

/-- Diffeomorphic models have the same genus, for any orientations. -/
theorem eq_of_diffeo_reverse (s : Diffeo (M.surface g).reverse (M.surface g')) : g = g' :=
  ((M.isOfType g).isSurfaceOfType_other.of_homeomorph s.toDiffeomorph.toHomeomorph |>.unique
    (M.isOfType g').isSurfaceOfType_other).1

/-- The isomorphism of a diffeomorphism between two models. -/
def isoModels (s : Diffeo (M.surface g).reverse (M.surface g')) {P : BodyPair (M.surface g)}
    {P' : BodyPair (M.surface g')} (h : BodyPair.move s P.turn = P') : M.obj P ≅ M.obj P' := by
  obtain rfl := eq_of_diffeo_reverse s
  exact μ.iso s h

/-- A mirror, followed by a diffeomorphism. -/
theorem isoModels_mapModels (s : Diffeo (M.surface g).reverse (M.surface g'))
    (e : Diffeo (M.surface g') (M.surface g'')) {P : BodyPair (M.surface g)}
    {P' : BodyPair (M.surface g')} {P'' : BodyPair (M.surface g'')}
    (h : BodyPair.move s P.turn = P') (h' : BodyPair.move e P' = P'')
    (h'' : BodyPair.move (s.trans e) P.turn = P'') :
    μ.isoModels s h ≪≫ M.mapModels e h' = μ.isoModels (s.trans e) h'' := by
  obtain rfl := eq_of_diffeo_reverse s
  obtain rfl := M.eq_of_diffeo e
  exact μ.iso_map s e h h' h''

/-- A diffeomorphism, followed by a mirror. -/
theorem mapModels_isoModels (e : Diffeo (M.surface g) (M.surface g'))
    (s : Diffeo (M.surface g').reverse (M.surface g'')) {P : BodyPair (M.surface g)}
    {P' : BodyPair (M.surface g')} {P'' : BodyPair (M.surface g'')}
    (h : BodyPair.move e P = P') (h' : BodyPair.move s P'.turn = P'')
    (h'' : BodyPair.move (e.reverse.trans s) P.turn = P'') :
    M.mapModels e h ≪≫ μ.isoModels s h' = μ.isoModels (e.reverse.trans s) h'' := by
  obtain rfl := M.eq_of_diffeo e
  obtain rfl := eq_of_diffeo_reverse s
  exact μ.map_iso e s h h' h''

/-- **The isomorphism of a diffeomorphism** from the surface with the opposite orientation. -/
def all (s : Diffeo F.reverse F') {P : BodyPair F} {P' : BodyPair F'}
    (h : BodyPair.move s P.turn = P') : M.objAll P ≅ M.objAll P' :=
  μ.isoModels ((M.chart F).symm.reverse.trans (s.trans (M.chart F'))) (by
    have h₁ : BodyPair.move (M.chart F).symm.reverse (BodyPair.move (M.chart F) P).turn = P.turn :=
      bodyPairs.move_symm_eq (g := (M.chart F).reverse) rfl
    exact (bodyPairs.move_trans _ _ _).trans ((congrArg (BodyPair.move (s.trans (M.chart F')))
      h₁).trans ((bodyPairs.move_trans _ _ _).trans (congrArg (BodyPair.move (M.chart F')) h))))

/-- Diffeomorphisms with the same values have the same isomorphisms. -/
private theorem isoModels_eq {s s' : Diffeo (M.surface g).reverse (M.surface g')}
    {P : BodyPair (M.surface g)} {P' : BodyPair (M.surface g')} (h : BodyPair.move s P.turn = P')
    (hs : ∀ x, s x = s' x) : ∃ h', μ.isoModels s h = μ.isoModels s' h' := by
  obtain rfl := Diffeo.ext hs
  exact ⟨h, rfl⟩

/-- **A mirror, followed by a diffeomorphism.** -/
theorem all_mapAll (s : Diffeo F.reverse F') (e : Diffeo F' F'') {P : BodyPair F} {P' : BodyPair F'}
    {P'' : BodyPair F''} (h : BodyPair.move s P.turn = P') (h' : BodyPair.move e P' = P'')
    (h'' : BodyPair.move (s.trans e) P.turn = P'') :
    μ.all s h ≪≫ M.mapAll e h' = μ.all (s.trans e) h'' := by
  obtain ⟨h₁, key⟩ := μ.isoModels_eq (s := (M.chart F).symm.reverse.trans
    ((s.trans e).trans (M.chart F''))) (s' := ((M.chart F).symm.reverse.trans
      (s.trans (M.chart F'))).trans ((M.chart F').symm.trans (e.trans (M.chart F'')))) _ fun x =>
        (congrArg (e.trans (M.chart F'')) ((M.chart F').toDiffeomorph.symm_apply_apply _)).symm
  exact (μ.isoModels_mapModels _ _ _ _ h₁).trans key.symm

/-- **A diffeomorphism, followed by a mirror.** -/
theorem mapAll_all (e : Diffeo F F') (s : Diffeo F'.reverse F'') {P : BodyPair F} {P' : BodyPair F'}
    {P'' : BodyPair F''} (h : BodyPair.move e P = P') (h' : BodyPair.move s P'.turn = P'')
    (h'' : BodyPair.move (e.reverse.trans s) P.turn = P'') :
    M.mapAll e h ≪≫ μ.all s h' = μ.all (e.reverse.trans s) h'' := by
  obtain ⟨h₁, key⟩ := μ.isoModels_eq (s := (M.chart F).symm.reverse.trans
    ((e.reverse.trans s).trans (M.chart F''))) (s' := ((M.chart F).symm.trans
      (e.trans (M.chart F'))).reverse.trans ((M.chart F').symm.reverse.trans
        (s.trans (M.chart F'')))) _ fun x => (congrArg (s.trans (M.chart F''))
          ((M.chart F').toDiffeomorph.symm_apply_apply _)).symm
  exact (μ.mapModels_isoModels _ _ _ _ h₁).trans key.symm

section Homs

variable {R R' : ∀ ⦃F : BasedSurface⦄, BodyPair F → BodyPair F → Prop} {φ : M.NaturalHoms R}
  {ψ : M.NaturalHoms R'}

/-- **Maps of the objects** that a mirror carries to each other over the models. -/
theorem hom_all (H : ∀ {g : ℕ} (s : Diffeo (M.surface g).reverse (M.surface g))
      {P Q P' Q' : BodyPair (M.surface g)} (h : R P Q) (h' : R' P' Q')
      (hP : BodyPair.move s P.turn = P') (hQ : BodyPair.move s Q.turn = Q'),
        φ.hom h ≫ (μ.iso s hQ).hom = (μ.iso s hP).hom ≫ ψ.hom h')
    (s : Diffeo F.reverse F') {P Q : BodyPair F} {P' Q' : BodyPair F'} (h : R P Q) (h' : R' P' Q')
    (hP : BodyPair.move s P.turn = P') (hQ : BodyPair.move s Q.turn = Q') :
    φ.all h ≫ (μ.all s hQ).hom = (μ.all s hP).hom ≫ ψ.all h' := by
  have key : ∀ {g g' : ℕ} (s : Diffeo (M.surface g).reverse (M.surface g'))
      {P Q : BodyPair (M.surface g)} {P' Q' : BodyPair (M.surface g')} (h : R P Q) (h' : R' P' Q')
      (hP : BodyPair.move s P.turn = P') (hQ : BodyPair.move s Q.turn = Q'),
        φ.hom h ≫ (μ.isoModels s hQ).hom = (μ.isoModels s hP).hom ≫ ψ.hom h' := by
    intro g g' s P Q P' Q' h h' hP hQ
    obtain rfl := eq_of_diffeo_reverse s
    exact H s h h' hP hQ
  exact key _ _ _ _ _

end Homs

end Mirrors

end ModelTheory

end FurtherProofs.FloerNaturality

end
