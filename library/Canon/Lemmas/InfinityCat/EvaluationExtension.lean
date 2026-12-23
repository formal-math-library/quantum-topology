import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.RestrictionFamilies
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Functors linear in a variable are determined by their value at a generator

Let `S` be an object of `U` at which evaluation is an equivalence from the colimit-preserving
functors `U ⟶ E` to `E`, as for spectra, the sphere and a presentable stable `E`.  Then for every
`Y` a functor `U × Y ⟶ E` that preserves colimits in the first variable is determined by its
restriction to `S`: every functor `Y ⟶ E` extends, extensions are unique up to natural
equivalence, and transformations between two of them are those between their restrictions.

See more: Lurie, *Higher algebra*, Corollary 1.4.4.6.

## Main results

* `InfinityCat.exists_evaluationExtension`: existence.
* `InfinityCat.areNaturallyEquivalent_of_evaluation`: uniqueness.
* `InfinityCat.bijective_whiskerLeft_rowMap`: transformations.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

namespace InfinityCat

variable {U E Y : SSet.{u}} {S : U _⦋0⦌}

/-- The functors of two variables that preserve small colimits in the first one. -/
def firstCocontinuous (U Y E : SSet.{u}) : Set (((ihom (U ⊗ Y)).obj E) _⦋0⦌) :=
  {G | ∀ y : Y _⦋0⦌,
    SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ homOfVertex G)}

/-- An isomorphism restricts to one between full simplicial subsets on classes of vertices that
correspond. -/
theorem exists_iso_fullSubcomplex {A B : SSet.{u}} (i : A ≅ B) {P : Set (A _⦋0⦌)}
    {Q : Set (B _⦋0⦌)} (h : ∀ x, x ∈ P ↔ i.hom.app _ x ∈ Q) :
    ∃ e : (fullSubcomplex A P : SSet.{u}) ≅ fullSubcomplex B Q,
      e.hom ≫ (fullSubcomplex B Q).ι = (fullSubcomplex A P).ι ≫ i.hom := by
  let φ := Subcomplex.lift ((fullSubcomplex A P).ι ≫ i.hom) (range_le_fullSubcomplex (P := Q) _
    fun x => (h x.1).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let ψ := Subcomplex.lift ((fullSubcomplex B Q).ι ≫ i.inv) (range_le_fullSubcomplex (P := P) _
    fun x => (h _).2 (by
      rw [← NatTrans.comp_app_apply, Category.assoc, i.inv_hom_id, Category.comp_id]
      exact (vertex_mem_fullSubcomplex_iff _).1 x.2))
  refine ⟨⟨φ, ψ, (cancel_mono (fullSubcomplex A P).ι).1 ?_,
    (cancel_mono (fullSubcomplex B Q).ι).1 ?_⟩, ?_⟩
  · rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      i.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      i.inv_hom_id, Category.comp_id, Category.id_comp]
  · change φ ≫ _ = _
    exact Subcomplex.lift_ι _ _

/-- The vertex of a map preserves colimits in the first variable when the map does. -/
theorem diagramVertex_mem_firstCocontinuous {F : U ⊗ Y ⟶ E}
    (hF : ∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ F)) :
    SSet.diagramVertex F ∈ firstCocontinuous.{w} U Y E := fun y => by
  rw [SSet.homOfVertex_diagramVertex_eq]
  exact hF y

variable [Quasicategory E]

/-- **Restriction to `S` in families** is an equivalence. -/
theorem exists_isEquivalence_firstCocontinuous
    (h : IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S)) (Y : SSet.{u}) :
    ∃ R : (fullSubcomplex _ (firstCocontinuous.{w} U Y E) : SSet.{u}) ⟶
        fullSubcomplex ((ihom Y).obj E) Set.univ,
      R ≫ (fullSubcomplex _ _).ι =
          (fullSubcomplex _ _).ι ≫ (pre (lift (SSet.const S) (𝟙 Y))).app E ∧
        IsEquivalence R := by
  let Q : Set (((ihom U).obj E) _⦋0⦌) := {g | SSet.PreservesSmallColimits.{w} (homOfVertex g)}
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_rowFunctors_const (P := Q) h Y
  have hrow : ∀ G : ((ihom (U ⊗ Y)).obj E) _⦋0⦌, G ∈ firstCocontinuous.{w} U Y E ↔
      ((pre (β_ Y U).hom).app E).app _ G ∈ rowFunctors Q Y := fun G => forall_congr' fun y => by
    change _ ↔ SSet.PreservesSmallColimits.{w} _
    rw [SSet.homOfVertex_diagramVertex_eq, SSet.homOfVertex_pre_app_vertex, ← Category.assoc,
      lift_braiding_hom]
  let i : (ihom (U ⊗ Y)).obj E ≅ (ihom (Y ⊗ U)).obj E :=
    (MonoidalClosed.internalHom.mapIso (β_ Y U).op).app E
  obtain ⟨e, he⟩ := exists_iso_fullSubcomplex i hrow
  refine ⟨e.hom ≫ R, ?_, (isEquivalence_of_isIso_map e.hom).comp hRe⟩
  rw [Category.assoc, hR, reassoc_of% he]
  refine congrArg ((fullSubcomplex _ _).ι ≫ ·) ?_
  change (pre (β_ Y U).hom).app E ≫ _ = _
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, lift_braiding_hom]

/-- **Existence.**  Every functor on `Y` is the restriction to `S` of one on `U × Y` that
preserves colimits in the first variable. -/
theorem exists_evaluationExtension
    (h : IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S)) (G : Y ⟶ E) :
    ∃ F : U ⊗ Y ⟶ E,
      (∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ F)) ∧
        AreNaturallyEquivalent (lift (SSet.const S) (𝟙 Y) ≫ F) G := by
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_firstCocontinuous h Y
  obtain ⟨-, -, T, -, hT⟩ := hRe
  let v : (fullSubcomplex ((ihom Y).obj E) Set.univ : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv Y E G, (vertex_mem_fullSubcomplex_iff _).2 (Set.mem_univ _)⟩
  refine ⟨homOfVertex (T.app _ v).1, (vertex_mem_fullSubcomplex_iff _).1 (T.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso]
  have hv := nonempty_hoIso_map (fullSubcomplex ((ihom Y).obj E) Set.univ).ι
    (vertexIso_app_of_areNaturallyEquivalent hT v)
  have e : (fullSubcomplex ((ihom Y).obj E) Set.univ).ι.app _ (R.app _ (T.app _ v)) =
      homVertexEquiv Y E (lift (SSet.const S) (𝟙 Y) ≫ homOfVertex (T.app _ v).1) := by
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply,
      ← SSet.homOfVertex_pre_app_vertex]
    exact (SSet.diagramVertex_homOfVertex_eq _).symm
  exact e ▸ hv

/-- **Uniqueness.**  Functors that preserve colimits in the first variable and have naturally
equivalent restrictions to `S` are naturally equivalent. -/
theorem areNaturallyEquivalent_of_evaluation
    (h : IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S)) {F F' : U ⊗ Y ⟶ E}
    (hF : ∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ F))
    (hF' : ∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ F'))
    (e : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 Y) ≫ F)
      (lift (SSet.const S) (𝟙 Y) ≫ F')) : AreNaturallyEquivalent F F' := by
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_firstCocontinuous h Y
  obtain ⟨-, -, T, hT, -⟩ := hRe
  let v : ∀ G : U ⊗ Y ⟶ E,
      (∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ G)) →
      (fullSubcomplex _ (firstCocontinuous.{w} U Y E) : SSet.{u}) _⦋0⦌ := fun G hG =>
    ⟨SSet.diagramVertex G,
      (vertex_mem_fullSubcomplex_iff _).2 (diagramVertex_mem_firstCocontinuous hG)⟩
  have hv : ∀ G hG, (R.app _ (v G hG)).1 =
      homVertexEquiv Y E (lift (SSet.const S) (𝟙 Y) ≫ G) := fun G hG => by
    change ((fullSubcomplex _ _).ι.app _ (R.app _ (v G hG))) = _
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply]
    exact SSet.pre_app_diagramVertex _ G
  have h' : ((ihom Y).obj E).VertexIso (R.app _ (v F hF)).1 (R.app _ (v F' hF')).1 := by
    rw [hv F hF, hv F' hF']
    exact areNaturallyEquivalent_iff_vertexIso.1 e
  obtain ⟨m⟩ := nonempty_hoIso_map T (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hT (v F hF)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hT (v F' hF')
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (fullSubcomplex _ _).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells (timesQCat rowMap vertex)

omit [Quasicategory E] in
/-- **Transformations.**  Whiskering with the row at `S` is bijective on transformations between
functors that preserve colimits in the first variable. -/
theorem bijective_whiskerLeft_rowMap {U Y E : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    (h : IsEquivalence ((cocontinuousFunctors.{w} U.obj E.obj).ι ≫ SSet.evalAt E.obj S))
    {f g : timesQCat U Y ⟶ E}
    (hf : ∀ y : Y.obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const y) ≫ f.hom))
    (hg : ∀ y : Y.obj _⦋0⦌, SSet.PreservesSmallColimits.{w}
      (lift (𝟙 U.obj) (SSet.const y) ≫ g.hom)) :
    Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft (rowMap Y S) m := by
  have : Quasicategory E.obj := E.property
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_firstCocontinuous h Y.obj
  exact TwoCells.bijective_whiskerLeft_of_isEquivalence (rowMap Y S) R hR hRe
    (diagramVertex_mem_firstCocontinuous hf) (diagramVertex_mem_firstCocontinuous hg)

end InfinityCat
