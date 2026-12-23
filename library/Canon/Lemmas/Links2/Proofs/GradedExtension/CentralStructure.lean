/-
Central structures on graded extensions: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.CentralStructure.Unit
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ModelCentral
import Canon.Published2.CentralStructure

/-!
# Central structures on graded extensions

Let `E` be a graded extension of a braided fusion category `C`.  A central structure in the sense of
the proofs has half-braidings of the objects of `E` with the objects of the trivial component.  This
is the same as an official central structure on the inclusion of `C`, with the inverse braiding on
`C`.  The extension made from invertible module categories has such a structure.

## Main definitions

* `Published2.Links.GradedExtension.InclusionCentral E`: the official central structures on the
  inclusion of `C`.
* `Published2.Links.GradedExtension.centralEquiv E`: the two notions are equivalent.

## Main results

* `Published2.Links.GradedExtension.eq_centralEquiv_central_iff`: the central structure of a model
  of gluing data is the only official one that exchanges the two actions on the components.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

noncomputable section

namespace Published2.Links.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] {E : TensorCat.GradedExtension C G}

section ToOfficial

variable (s : E.CentralStructure)

/-- The half-braiding with an object of `C`. -/
private def exchange (y : E.total.carrier) (x : C.carrier) :
    y ⊗ E.incl.obj x ≅ E.incl.obj x ⊗ y :=
  (s.σ y).β (E.incl.obj x) (E.ι.obj x).property

private theorem exchange_naturality {y y' : E.total.carrier} (g : y ⟶ y') {x x' : C.carrier}
    (f : x ⟶ x') : (g ⊗ₘ E.incl.map f) ≫ (exchange s y' x').hom =
      (exchange s y x).hom ≫ (E.incl.map f ⊗ₘ g) := by
  have hg : g ▷ E.incl.obj x ≫ (exchange s y' x).hom = (exchange s y x).hom ≫ E.incl.obj x ◁ g :=
    s.naturality g _ _
  have hf : y' ◁ E.incl.map f ≫ (exchange s y' x').hom =
      (exchange s y' x).hom ≫ E.incl.map f ▷ y' := (s.σ y').naturality _ _ _
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def', Category.assoc, hf,
    ← Category.assoc, hg, Category.assoc]

private theorem tensor_exchange (y : E.total.carrier) (x x' : C.carrier) :
    y ◁ μ E.incl x x' ≫ (exchange s y (x ⊗ x')).hom =
      (α_ _ _ _).inv ≫ (exchange s y x).hom ▷ E.incl.obj x' ≫ (α_ _ _ _).hom ≫
        E.incl.obj x ◁ (exchange s y x').hom ≫ (α_ _ _ _).inv ≫ μ E.incl x x' ▷ y := by
  have h0 := (E.ι.obj x ⊗ E.ι.obj x').property
  have h := (s.σ y).monoidal (E.incl.obj x) (E.incl.obj x') (E.ι.obj x).property
    (E.ι.obj x').property h0
  refine ((s.σ y).naturality h0 (E.ι.obj (x ⊗ x')).property (μ E.incl x x')).trans ?_
  refine (congrArg (· ≫ μ E.incl x x' ▷ y) h).trans ?_
  simp only [Category.assoc]
  rfl

private theorem exchange_incl (x x' : C.carrier) :
    (exchange s (E.incl.obj x) x').hom ≫ μ E.incl x' x =
      μ E.incl x x' ≫ E.incl.map (β_ x' x).inv := by
  rw [exchange, s.braiding, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]

/-- Central structures with the same half-braidings are equal. -/
private theorem central_ext {s s' : E.CentralStructure}
    (h : ∀ X U hU, ((s.σ X).β U hU).hom = ((s'.σ X).β U hU).hom) : s = s' := by
  obtain ⟨σ, _, _, _⟩ := s
  obtain ⟨σ', _, _, _⟩ := s'
  obtain rfl : σ = σ' := funext fun X => by
    have hX : (σ X).β = (σ' X).β := funext fun U => funext fun hU => Iso.ext (h X U hU)
    revert hX
    obtain ⟨β, _, _⟩ := σ X
    obtain ⟨β', _, _⟩ := σ' X
    rintro rfl
    rfl
  rfl

end ToOfficial

/-! ### The half-braidings with all objects of the trivial component -/

section OfOfficial

variable (τ : Published2.CentralStructure E.incl)

/-- An object of `C` that names an object of the trivial component. -/
private def preimageObj (U : E.total.carrier) (hU : E.grading.component 1 U) : C.carrier :=
  haveI := E.ι_isEquivalence
  E.ι.objPreimage ⟨U, hU⟩

/-- It names the object. -/
private def preimageIso (U : E.total.carrier) (hU : E.grading.component 1 U) :
    E.incl.obj (preimageObj U hU) ≅ U :=
  haveI := E.ι_isEquivalence
  (E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨U, hU⟩)

/-- The half-braiding of an object with an object of the trivial component. -/
private def extend (X U : E.total.carrier) (hU : E.grading.component 1 U) : X ⊗ U ≅ U ⊗ X :=
  whiskerLeftIso X (preimageIso U hU).symm ≪≫ τ.iso X (preimageObj U hU) ≪≫
    whiskerRightIso (preimageIso U hU) X

private theorem whiskerLeft_extend {U : E.total.carrier} (hU : E.grading.component 1 U)
    {b : C.carrier} (f : E.incl.obj b ⟶ U) (X : E.total.carrier) :
    X ◁ f ≫ (extend τ X U hU).hom = (τ.iso X b).hom ≫ f ▷ X := by
  have := E.ι_isEquivalence
  obtain ⟨f', hf⟩ := E.incl.map_surjective (f ≫ (preimageIso U hU).inv)
  simp only [extend, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← whiskerLeft_comp_assoc, ← hf, ← Category.assoc, τ.whiskerLeft_iso_hom, Category.assoc,
    ← comp_whiskerRight, hf, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem whiskerLeft_extend_assoc {U : E.total.carrier} (hU : E.grading.component 1 U)
    {b : C.carrier} (f : E.incl.obj b ⟶ U) {X Z : E.total.carrier} (h : U ⊗ X ⟶ Z) :
    X ◁ f ≫ (extend τ X U hU).hom ≫ h = (τ.iso X b).hom ≫ f ▷ X ≫ h := by
  rw [← Category.assoc, whiskerLeft_extend, Category.assoc]

private theorem iso_δ_assoc (X : E.total.carrier) (b b' : C.carrier) {Z : E.total.carrier}
    (h : (E.incl.obj b ⊗ E.incl.obj b') ⊗ X ⟶ Z) :
    (τ.iso X (b ⊗ b')).hom ≫ δ E.incl b b' ▷ X ≫ h =
      X ◁ δ E.incl b b' ≫ (α_ _ _ _).inv ≫ (τ.iso X b).hom ▷ E.incl.obj b' ≫ (α_ _ _ _).hom ≫
        E.incl.obj b ◁ (τ.iso X b').hom ≫ (α_ _ _ _).inv ≫ h := by
  rw [← cancel_epi (X ◁ μ E.incl b b'), ← Category.assoc, τ.tensor_iso]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
    ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The half-braiding of an object with the trivial component. -/
private def halfBraiding (X : E.total.carrier) :
    RelativeHalfBraiding (E.grading.component 1) X where
  β U hU := extend τ X U hU
  monoidal V V' hV hV' h := by
    let e := preimageIso V hV
    let e' := preimageIso V' hV'
    refine (cancel_epi (X ◁ (δ E.incl _ _ ≫ (e.hom ⊗ₘ e'.hom)))).1 ?_
    rw [whiskerLeft_extend, comp_whiskerRight, iso_δ_assoc, whiskerLeft_comp_assoc, cancel_epi,
      MonoidalCategory.tensorHom_def, comp_whiskerRight, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_extend,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_extend, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← associator_inv_naturality_left_assoc, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle, ← whisker_exchange_assoc]
  naturality {V V'} hV hV' f := by
    refine (cancel_epi (X ◁ (preimageIso V hV).hom)).1 ?_
    rw [← whiskerLeft_comp_assoc, whiskerLeft_extend,
      whiskerLeft_extend_assoc τ hV, comp_whiskerRight]

private theorem extend_naturality {X Y : E.total.carrier} (f : X ⟶ Y) (U : E.total.carrier)
    (hU : E.grading.component 1 U) :
    f ▷ U ≫ (extend τ Y U hU).hom = (extend τ X U hU).hom ≫ U ◁ f := by
  refine (cancel_epi (X ◁ (preimageIso U hU).hom)).1 ?_
  rw [whisker_exchange_assoc, whiskerLeft_extend, whiskerLeft_extend_assoc τ hU,
    ← Category.assoc, τ.whiskerRight_iso_hom, Category.assoc, whisker_exchange]

private theorem extend_tensor (X Y U : E.total.carrier) (hU : E.grading.component 1 U) :
    (extend τ (X ⊗ Y) U hU).hom = (α_ X Y U).hom ≫ X ◁ (extend τ Y U hU).hom ≫
      (α_ X U Y).inv ≫ (extend τ X U hU).hom ▷ Y ≫ (α_ U X Y).hom := by
  refine (cancel_epi ((X ⊗ Y) ◁ (preimageIso U hU).hom)).1 ?_
  rw [whiskerLeft_extend, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    whiskerLeft_extend, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, whiskerLeft_extend, comp_whiskerRight_assoc,
    associator_naturality_left, τ.iso_tensor]
  simp only [Category.assoc]

private theorem extend_incl (X : E.total.carrier) (b : C.carrier) :
    extend τ X (E.incl.obj b) (E.ι.obj b).property = τ.iso X b := by
  have h := whiskerLeft_extend τ (E.ι.obj b).property (𝟙 (E.incl.obj b)) X
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id] at h
  exact Iso.ext h

/-- Official central structures with the same half-braidings are equal. -/
private theorem official_ext {τ τ' : Published2.CentralStructure E.incl}
    (h : ∀ y x, τ.iso y x = τ'.iso y x) : τ = τ' := by
  obtain ⟨i, _, _, _, _⟩ := τ
  obtain ⟨i', _, _, _, _⟩ := τ'
  obtain rfl : i = i' := funext fun y => funext (h y)
  rfl

end OfOfficial

/-! ### The equivalence -/

/-- The official central structures on the inclusion of `C` into a graded extension, for the inverse
of the braiding of `C`. -/
abbrev InclusionCentral (E : TensorCat.GradedExtension C G) : Type _ :=
  letI := reverseBraiding C.carrier
  Published2.CentralStructure E.incl

/-- The half-braidings of an official central structure on the inclusion. -/
abbrev InclusionCentral.iso (τ : InclusionCentral E) (y : E.total.carrier) (x : C.carrier) :
    y ⊗ E.incl.obj x ≅ E.incl.obj x ⊗ y :=
  @Published2.CentralStructure.iso _ _ _ (reverseBraiding C.carrier) _ _ _ _ _ τ y x

/-- **Central structures.** The central structures of the proofs on a graded extension of `C` are
the official central structures on the inclusion of `C`, for the inverse of the braiding of `C`: the
half-braidings with the objects of `C` are the same. -/
def centralEquiv (E : TensorCat.GradedExtension C G) : E.CentralStructure ≃ InclusionCentral E where
  toFun s := @Published2.CentralStructure.mk _ _ _ (reverseBraiding C.carrier) _ _ _ E.incl _
    (exchange s) (exchange_naturality s) (fun y y' _ => s.tensor y y' _ _) (tensor_exchange s)
    (exchange_incl s)
  invFun τ :=
    { σ := @halfBraiding k _ C (reverseBraiding C.carrier) G _ E τ
      naturality := @extend_naturality k _ C (reverseBraiding C.carrier) G _ E τ
      tensor := @extend_tensor k _ C (reverseBraiding C.carrier) G _ E τ
      braiding := fun a b => by
        have h : _ ≫ μ E.incl b a = μ E.incl a b ≫ E.incl.map (β_ b a).inv :=
          @Published2.CentralStructure.iso_obj _ _ _ (reverseBraiding C.carrier) _ _ _ _ _ τ a b
        refine (congrArg Iso.hom (@extend_incl k _ C (reverseBraiding C.carrier) G _ E τ
          (E.incl.obj a) b)).trans ?_
        rw [← Category.assoc, ← h, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] }
  left_inv s := central_ext fun X U hU => by
    refine (cancel_epi (X ◁ (preimageIso U hU).hom)).1 ?_
    refine (@whiskerLeft_extend k _ C (reverseBraiding C.carrier) G _ E _ U hU _ _ X).trans ?_
    exact ((s.σ X).naturality _ hU (preimageIso U hU).hom).symm
  right_inv τ := @official_ext k _ C (reverseBraiding C.carrier) G _ E _ τ
    (@extend_incl k _ C (reverseBraiding C.carrier) G _ E τ)

/-- The half-braidings with the objects of `C` are the same. -/
theorem centralEquiv_iso (s : E.CentralStructure) (y : E.total.carrier) (x : C.carrier) :
    (centralEquiv E s).iso y x = (s.σ y).β (E.incl.obj x) (E.ι.obj x).property :=
  rfl

/-- **The central structure of a model** of gluing data is the only official central structure on
the inclusion of `C` whose half-braidings with the objects of the components exchange the right
action of `C` and the left one. -/
theorem eq_centralEquiv_central_iff [IsSemisimple C.carrier] {D : ModuleGluingData C G}
    (P : D.Model) (τ : InclusionCentral P.extension) :
    τ = centralEquiv _ P.central ↔
      ∀ g m b, (τ.iso ((P.compFunctor g).obj m) b).hom = (P.exchangeIso g m b).hom := by
  refine ⟨fun h g m b => ?_, fun h => ?_⟩
  · rw [h]
    exact P.central_β_comp g m b
  · refine @official_ext k _ C (reverseBraiding C.carrier) G _ _ _ _ fun X b => Iso.ext ?_
    refine P.isCover.hom_ext (tensorRight (P.extension.incl.obj b)) fun g m i => ?_
    have h1 := @Published2.CentralStructure.whiskerRight_iso_hom _ _ _ (reverseBraiding C.carrier)
      _ _ _ _ _ τ _ _ i b
    have h2 := @Published2.CentralStructure.whiskerRight_iso_hom _ _ _ (reverseBraiding C.carrier)
      _ _ _ _ _ (centralEquiv _ P.central) _ _ i b
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (· ≫ _) ((h g m b).trans (P.central_β_comp g m b).symm)

end Published2.Links.GradedExtension

end
