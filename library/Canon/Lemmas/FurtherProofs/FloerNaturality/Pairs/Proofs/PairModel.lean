/-
The Floer complexes of pairs of handlebodies over one surface of each genus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendCoherence
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ComposedRights
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelSurfaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.MonoBirth
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TwistedSums
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NestedPlaces

/-!
# The model of the Floer complexes of pairs of handlebodies

Over one surface of each genus a pair of handlebodies has the Floer complexes of its circles, with
the isomorphisms of diffeomorphisms and of bends, and the products with the top classes of
exchanges.  They are a model of a theory of bends.

## Main definitions

* `FurtherProofs.FloerNaturality.ModelStage.bendIso`: the isomorphism of a bend;
* `FurtherProofs.FloerNaturality.pairModel`: the complexes over the model surfaces.
-/

noncomputable section

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.FloerNaturality

open BasedSurface

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace ModelStage

variable (S : ModelStage) (f : Flavour)

/-- Discs between the two discs of the stage. -/
theorem exists_disc : ∃ L₀ L : NeckPlace S.diagram, IsShrunkCoordinate L.coord L₀.coord (1 / 2) ∧
    IsShrunkCoordinate S.place.coord L.coord (1 / 64) := by
  have h := S.isShrunkCoordinate_place
  obtain ⟨L₀, -, h⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 128)
    (by norm_num at h ⊢; exact h) (by norm_num) (by norm_num)
  obtain ⟨L, h₀, h⟩ := NeckPlace.exists_between (r := 1 / 2) (l := 1 / 64)
    (by norm_num at h ⊢; exact h) (by norm_num) (by norm_num)
  exact ⟨L₀, L, h₀, h⟩

/-- The disc of twice the size of the place. -/
theorem exists_half_disc :
    ∃ M : NeckPlace S.diagram, IsShrunkCoordinate S.place.coord M.coord (1 / 2) := by
  have h := S.isShrunkCoordinate_place
  obtain ⟨M, -, hM⟩ := NeckPlace.exists_between (r := 1 / 256) (l := 1 / 2)
    (by norm_num at h ⊢; exact h) (by norm_num) (by norm_num)
  exact ⟨M, hM⟩

/-- The disc over which the bends are standard. -/
def disc : NeckPlace S.diagram := S.exists_disc.choose_spec.choose

/-- Circles of a pair of handlebodies, with a path of almost complex structures. -/
def vertex (P : BodyPair S.surface) : PairVertex S.chart S.index f P :=
  (nonempty_pairVertex P S.k_eq_one S.isReadOn_chart f (.refl _)).choose

/-- The complex of a pair of handlebodies. -/
abbrev obj (P : BodyPair S.surface) : VariableComplex.{0, 0} (ZMod 2) := (S.vertex f P).complex

/-- The isomorphism of a diffeomorphism. -/
def map (φ : Diffeo S.surface S.surface) {P P' : BodyPair S.surface} (h : BodyPair.move φ P = P') :
    S.obj f P ≅ S.obj f P' :=
  pairMap S.k_eq_one S.isReadOn_chart h (S.vertex f P) (S.vertex f P')

/-- The product with the top class of an exchange. -/
def right {P Q : BodyPair S.surface} (h : P.IsExchange Q) : S.obj f P ⟶ S.obj f Q :=
  rightHom S.k_eq_one S.isReadOn_chart h (S.vertex f P) (S.vertex f Q)

/-- Bends of the pairs of a stage. -/
abbrev IsBend {P : BodyPair S.surface} {P' : BodyPair S.next.surface}
    (hP : BodyPair.bend S.handle.cut S.handle.dual (BodyPair.move S.handle.base P) = P')
    (g : S.obj f P ⟶ S.next.obj f P') : Prop :=
  IsPairBend (N := S.place) (hc := S.isShrunkCoordinate_half) S.disc S.k_eq_one S.isReadOn_chart
    S.next.isReadOn_chart S.handle.range_cut S.handle.range_dual S.handle.base_chart hP
    (S.vertex f P) (S.next.vertex f P') g

/-- Every pair has a bend, and it is an isomorphism. -/
theorem exists_isBend (P : BodyPair S.surface) : ∃ g : S.obj f P ≅ S.next.obj f
    (BodyPair.bend S.handle.cut S.handle.dual (BodyPair.move S.handle.base P)),
      S.IsBend f rfl g.hom := by
  have h := S.exists_disc.choose_spec.choose_spec
  obtain ⟨g, hg, -⟩ := existsUnique_isBend _ _
    (fun _ hX => carries_pair_of_isTrivial S.k_eq_one S.isReadOn_chart hX)
    (S.place.bends_bodyPair S.isShrunkCoordinate_half S.k_eq_one S.isReadOn_chart
      S.next.isReadOn_chart S.handle.range_cut S.handle.range_dual S.handle.base_chart rfl) _ _
    (dependsOnCircles_pairTuples S.next.k_eq_one _)
    (fun _ hX => carries_pair_of_isTrivial S.next.k_eq_one S.next.isReadOn_chart hX) h.1 h.2
    (S.vertex f P) (S.next.vertex f _)
  exact ⟨g, hg⟩

/-- The isomorphism of a bend. -/
def bendIso (P : BodyPair S.surface) : S.obj f P ≅
    S.next.obj f (BodyPair.bend S.handle.cut S.handle.dual (BodyPair.move S.handle.base P)) :=
  (S.exists_isBend f P).choose

/-- It is a bend. -/
theorem isBend_bendIso (P : BodyPair S.surface) : S.IsBend f rfl (S.bendIso f P).hom :=
  (S.exists_isBend f P).choose_spec

/-- Bends and diffeomorphisms. -/
theorem bendIso_map {g : Diffeo S.next.surface S.next.surface} {h : Diffeo S.surface S.surface}
    (hg : S.handle.cut.Induces S.handle.cut g (S.handle.base.symm.trans (h.trans S.handle.base)))
    (he : g '' S.handle.dual.curve.range = S.handle.dual.curve.range) {P P' : BodyPair S.surface}
    (hP : BodyPair.move h P = P') (hP' : BodyPair.move g (BodyPair.bend S.handle.cut S.handle.dual
      (BodyPair.move S.handle.base P)) = BodyPair.bend S.handle.cut S.handle.dual
        (BodyPair.move S.handle.base P')) :
    S.bendIso f P ≪≫ S.next.map f g hP' = S.map f h hP ≪≫ S.bendIso f P' :=
  have h := S.exists_disc.choose_spec.choose_spec
  Iso.ext (IsPairBend.comp_pairMap S.k_eq_one S.isReadOn_chart S.next.isReadOn_chart
    S.handle.range_cut S.handle.range_dual S.handle.base_chart h.1 h.2 hg he hP hP'
    (S.isBend_bendIso f P) (S.isBend_bendIso f P'))

/-- Bends and exchanges. -/
theorem bendIso_right {P Q : BodyPair S.surface} (h : P.IsExchange Q) :
    (S.bendIso f P).hom ≫ S.next.right f (bodyPairs.exchange_bend S.handle.cut S.handle.dual
      (bodyPairs.exchange_move S.handle.base h)) = S.right f h ≫ (S.bendIso f Q).hom :=
  have h' := S.exists_disc.choose_spec.choose_spec
  IsPairBend.comp_rightHom S.k_eq_one S.isReadOn_chart S.next.isReadOn_chart S.handle.range_cut
    S.handle.range_dual S.handle.base_chart h'.1 h'.2 h _ (S.isBend_bendIso f P)
    (S.isBend_bendIso f Q)

/-- Births are monomorphisms. -/
theorem mono_birth (P : BodyPair S.surface) : Mono ((S.bendIso f P).hom ≫ S.next.right f
    (bodyPairs.exchange_bend_sum S.handle.cut S.handle.dual
      (bodyPairs.exchange_refl (BodyPair.move S.handle.base P)))) :=
  @mono_comp _ _ _ _ _ (S.bendIso f P).hom inferInstance _
    (mono_rightHom_birth S.isShrunkCoordinate_half S.k_eq_one S.isReadOn_chart
      S.next.isReadOn_chart S.handle.range_cut S.handle.range_dual S.handle.base_chart
      S.exists_half_disc.choose_spec _ _ _)

/-- Births and twists along the circle of the handle. -/
theorem birth_twist {P : BodyPair S.surface} {g : Diffeo S.next.surface S.next.surface}
    (hg : S.handle.cut.IsTwist g)
    (h : BodyPair.move g (BodyPair.sum S.handle.cut (BodyPair.move S.handle.base P)) =
      BodyPair.sum S.handle.cut (BodyPair.move S.handle.base P)) :
    ((S.bendIso f P).hom ≫ S.next.right f (bodyPairs.exchange_bend_sum S.handle.cut S.handle.dual
      (bodyPairs.exchange_refl (BodyPair.move S.handle.base P)))) ≫ (S.next.map f g h).hom =
    (S.bendIso f P).hom ≫ S.next.right f (bodyPairs.exchange_bend_sum S.handle.cut S.handle.dual
      (bodyPairs.exchange_refl (BodyPair.move S.handle.base P))) :=
  (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp (S.bendIso f P).hom)
    (rightHom_comp_pairMap_of_isTwist (hc := S.isShrunkCoordinate_half) S.k_eq_one S.isReadOn_chart
      S.next.isReadOn_chart S.handle.range_cut S.handle.base_chart S.exists_half_disc.choose_spec hg
      h _ (S.next.vertex f _) (S.next.vertex f _)))

end ModelStage

variable (f : Flavour)

/-- The complex of a pair of handlebodies over a model surface. -/
def pairObj : {g : ℕ} → BodyPair (modelSurface g) → VariableComplex.{0, 0} (ZMod 2)
  | 0, P => isEmptyElim P
  | g + 1, P => (modelStage g).obj f P

/-- **The Floer complexes of pairs of handlebodies** over the model surfaces. -/
def pairModel : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2)) where
  surface := modelSurface
  isOfType := isOfType_modelSurface
  cut := modelCut
  dual := modelDual
  base := modelBase
  obj := pairObj f
  map {g} φ P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).map f φ h
  map_trans {g} _ _ P _ _ _ _ _ := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => pairMap_trans _ _ _ _ _ _ _ _
  map_of_isTrivial {g} _ hφ P _ := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => (pairMap_of_isTrivial _ _ hφ _ _ _).trans (vertexIso_self _ _ _)
  bendIso {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).bendIso f P
  bendIso_map {g} _ _ hf he P _ hP hP' := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).bendIso_map f hf he hP hP'
  right {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).right f h
  right_refl {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => (rightHom_refl _ _ _ _ _).trans (congrArg Iso.hom (vertexIso_self _ _ _))
  right_map {g} _ P _ _ _ _ _ _ _ := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => rightHom_comp_pairMap _ _ _ _ _ _ _ _ _ _
  bendIso_right {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).bendIso_right f h
  right_bend_sum {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => rightHom_bend_sum _ _ _ h _ _ _
  right_bend_sum' {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => rightHom_bend_sum' _ _ _ h _ _ _
  mono_birth {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).mono_birth f P
  birth_twist {g} _ hφ P h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).birth_twist f hφ h

end FurtherProofs.FloerNaturality

end
