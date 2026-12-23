/-
The action of the Brauer–Picard group on the invertible objects of the centre.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors
import Canon.Lemmas.TensorCat.KongZheng.InvertibleCentre
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso
import Canon.CategoryTheory.Monoidal.CategoricalGroup.UnitAutModule
import Canon.TensorCat.BimoduleCentreFactors
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Picard.CentreIdentification

/-!
# Conjugation in the Brauer–Picard group and autoequivalences of the centre

An invertible bimodule category `M` over a fusion category `C` gives the autoequivalence `α` of
the centre with `α z ⊙ₗ - ≅ - ⊙ᵣ z`. It is braided, because the two actions of the centre
centralize each other. Conjugation by an object that names `M` acts on the automorphisms of the
unit through `α`.

* `FurtherTheory.CentreAction.exists_braided_comparison`: two centralizing functors to a centre
  that are equivalences over the category differ by a braided autoequivalence.
* `FurtherTheory.CentreAction.exists_monoidal_centreAutoequivalence`: the autoequivalence `α` of an
  invertible bimodule category.
* `FurtherTheory.CentreAction.unitAutModule_ρ_centre`: conjugation acts through it.
-/

noncomputable section

namespace FurtherTheory.CentreAction

open TensorCat CategoryTheory MonoidalCategory Functor.LaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w t v u v' u'

open TensorCat.DrinfeldCenter (forget halfBraiding halfBraiding_naturality
  halfBraiding_naturality_assoc)

section Comparison

variable {Z : Type u} [Category.{v} Z] [MonoidalCategory Z] [BraidedCategory Z]
  {E : Type u'} [Category.{v'} E] [MonoidalCategory E]

/-- Let `L` be braided, `R` braided for the reversed braiding, with centralizing images. A
monoidal functor `α` with `α ⋙ L ≅ R` monoidally over `E` preserves the braiding. -/
theorem braided_of_centralize {L R : Z ⥤ DrinfeldCenter E} [L.Monoidal] [R.Monoidal]
    [(L ⋙ forget E).Faithful] (α : Z ⥤ Z) [α.Monoidal]
    (φ : α ⋙ L ⋙ forget E ≅ R ⋙ forget E) [NatTrans.IsMonoidal φ.hom]
    (hL : ∀ a b : Z, μ L a b ≫ L.map (β_ a b).hom = (β_ (L.obj a) (L.obj b)).hom ≫ μ L b a)
    (hR : ∀ a b : Z, μ R a b ≫ R.map (β_ b a).inv = (β_ (R.obj a) (R.obj b)).hom ≫ μ R b a)
    (hLR : ∀ a b : Z, Centralize (L.obj a) (R.obj b)) (a b : Z) :
    μ α a b ≫ α.map (β_ a b).hom = (β_ (α.obj a) (α.obj b)).hom ≫ μ α b a := by
  let L' := L ⋙ forget E
  let R' := R ⋙ forget E
  let l (x : Z) := L'.obj x
  let r (x : Z) := R'.obj x
  apply L'.map_injective
  rw [← cancel_epi (μ L' (α.obj a) (α.obj b)), ← cancel_mono (φ.hom.app (b ⊗ a)),
    Functor.map_comp, Functor.map_comp]
  have tens : ∀ x y, μ L' (α.obj x) (α.obj y) ≫ L'.map (μ α x y) ≫ φ.hom.app (x ⊗ y) =
      (φ.hom.app x ⊗ₘ φ.hom.app y) ≫ μ R' x y := fun x y => by
    have := NatTrans.IsMonoidal.tensor (τ := φ.hom) x y
    simpa [L', R'] using this
  have nat := φ.hom.naturality (β_ a b).hom
  have hl : μ L' (α.obj a) (α.obj b) ≫ L'.map (β_ (α.obj a) (α.obj b)).hom =
      (halfBraiding (L.obj (α.obj a)) (l (α.obj b))).hom ≫ μ L' (α.obj b) (α.obj a) := by
    have h := congrArg (forget E).map (hL (α.obj a) (α.obj b))
    rw [Functor.map_comp, Functor.map_comp] at h
    refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
    exact congrArg (· ≫ _) (Category.id_comp _)
  have hr : (halfBraiding (R.obj b) (r a)).hom ≫ μ R' a b =
      μ R' b a ≫ R'.map (β_ a b).inv := by
    have h := congrArg (forget E).map (hR b a)
    rw [Functor.map_comp, Functor.map_comp] at h
    refine Eq.trans ?_ (h.symm.trans (congrArg (· ≫ _) (Category.id_comp _).symm))
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have hc : ∀ x y, (halfBraiding (L.obj x) (r y)).hom ≫ (halfBraiding (R.obj y) (l x)).hom =
      𝟙 _ := fun x y => by
    have h := congrArg (forget E).map (hLR x y)
    rw [Functor.map_comp, (forget E).map_id] at h
    exact h
  have hc' : (halfBraiding (L.obj (α.obj a)) (r b)).hom =
      (halfBraiding (R.obj b) (l (α.obj a))).inv :=
    (cancel_mono (halfBraiding (R.obj b) (l (α.obj a))).hom).1
      ((hc _ _).trans (Iso.inv_hom_id _).symm)
  have e : (halfBraiding (L.obj (α.obj a)) (l (α.obj b))).hom ≫
      (φ.hom.app b ⊗ₘ φ.hom.app a) =
      (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ (halfBraiding (R.obj b) (r a)).inv := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
    rw [← halfBraiding_naturality_assoc, hc', Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact halfBraiding_naturality _ _
  calc _ = (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ μ R' a b ≫ R'.map (β_ a b).hom := by
        rw [← reassoc_of% tens]
        simp only [Category.assoc]
        exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) nat)
    _ = (φ.hom.app a ⊗ₘ φ.hom.app b) ≫ (halfBraiding (R.obj b) (r a)).inv ≫ μ R' b a := by
        congr 1
        rw [Iso.eq_inv_comp, ← Category.assoc, hr, Category.assoc, ← Functor.map_comp,
          Iso.inv_hom_id, R'.map_id, Category.comp_id]
    _ = _ := by
        rw [← reassoc_of% e, reassoc_of% hl, ← tens]
        simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Centralizing functors `L` braided and `R` braided for the reversed braiding, both equivalences
over `E`, differ by a braided autoequivalence, up to a monoidal isomorphism. -/
theorem exists_braided_comparison {L R : Z ⥤ DrinfeldCenter E} [L.Monoidal] [R.Monoidal]
    [(L ⋙ forget E).IsEquivalence] [(R ⋙ forget E).IsEquivalence]
    (hL : ∀ a b : Z, μ L a b ≫ L.map (β_ a b).hom = (β_ (L.obj a) (L.obj b)).hom ≫ μ L b a)
    (hR : ∀ a b : Z, μ R a b ≫ R.map (β_ b a).inv = (β_ (R.obj a) (R.obj b)).hom ≫ μ R b a)
    (hLR : ∀ a b : Z, Centralize (L.obj a) (R.obj b)) :
    ∃ (α : Z ⥤ Z) (_ : α.Braided), α.IsEquivalence ∧
      α = (R ⋙ forget E) ⋙ (L ⋙ forget E).inv ∧
        ∃ φ : α ⋙ L ⋙ forget E ≅ R ⋙ forget E, NatTrans.IsMonoidal φ.hom := by
  let e := (L ⋙ forget E).asEquivalence
  let hLm : (L ⋙ forget E).Monoidal := inferInstance
  let : e.functor.Monoidal := hLm
  let : e.inverse.Monoidal := e.inverseMonoidal
  let R' := R ⋙ forget E
  let α := R' ⋙ e.inverse
  let φ : α ⋙ L ⋙ forget E ≅ R' :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R' e.counitIso ≪≫ R'.rightUnitor
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs
    (NatTrans.IsMonoidal e.toAdjunction.counit)
  have : NatTrans.IsMonoidal φ.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator R' e.inverse e.functor).hom ≫
      Functor.whiskerLeft R' e.counitIso.hom ≫ R'.rightUnitor.hom))
  exact ⟨α, { braided := braided_of_centralize α φ hL hR hLR }, inferInstance, rfl, φ, this⟩

end Comparison

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- An invertible bimodule category over a fusion category attaches a braided autoequivalence to
the centre, which turns the right action of the centre into the left one, as monoidal functors. -/
theorem exists_monoidal_centreAutoequivalence [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    {M : FinBimodCat k C C} (hM : M.IsInvertible) :
    ∃ (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) (_ : α.Braided),
      α.IsEquivalence ∧ α.Additive ∧ α.Linear k ∧
        ∃ φ : α ⋙ (leftCentreModule M).functor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
          @MonoidalRightModule.functor _ _ _ _ _ _ _ (reverseBraiding (DrinfeldCenter C.carrier)) _
            (rightCentreModule M).toMonoidalRightModule ⋙ DrinfeldCenter.forget M.oppositeEndCat,
          NatTrans.IsMonoidal φ.hom := by
  let L := M.leftCentreFunctor
  let R := M.rightCentreFunctor
  let L' := L ⋙ DrinfeldCenter.forget M.oppositeEndCat
  let R' := R ⋙ DrinfeldCenter.forget M.oppositeEndCat
  have hL : L'.IsEquivalence := hM.isEquivalence_leftCentreFunctor
  have hR : R'.IsEquivalence := hM.isEquivalence_rightCentreFunctor
  obtain ⟨α, hα, he, rfl, hφ⟩ :=
    exists_braided_comparison (L := L) (R := R)
      (leftCentreModule M).braided
      (@MonoidalRightModule.braided _ _ _ _ _ _ _ (reverseBraiding _) _
        (rightCentreModule M).toMonoidalRightModule)
      M.centralize_leftCentre_rightCentre
  refine ⟨_, hα, he, ?_, ?_, hφ⟩
  · have : L'.asEquivalence.functor.Additive := inferInstanceAs L'.Additive
    have := L'.asEquivalence.inverse_additive
    exact inferInstanceAs (R' ⋙ L'.asEquivalence.inverse).Additive
  · have : L'.asEquivalence.functor.Linear k := inferInstanceAs (L'.Linear k)
    have : L'.asEquivalence.functor.Additive := inferInstanceAs L'.Additive
    exact inferInstanceAs ((R' ⋙ L'.asEquivalence.inverse).Linear k)

/-- The same, forgetting that the comparison is monoidal. -/
theorem exists_centreAutoequivalence [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    {M : FinBimodCat k C C} (hM : M.IsInvertible) :
    ∃ (α : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier) (_ : α.Braided),
      α.IsEquivalence ∧ α.Additive ∧ α.Linear k ∧
        Nonempty (α ⋙ (leftCentreModule M).functor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
          @MonoidalRightModule.functor _ _ _ _ _ _ _ (reverseBraiding (DrinfeldCenter C.carrier)) _
            (rightCentreModule M).toMonoidalRightModule ⋙ DrinfeldCenter.forget M.oppositeEndCat) :=
  let ⟨α, h, he, ha, hl, φ, _⟩ := exists_monoidal_centreAutoequivalence hM
  ⟨α, h, he, ha, hl, ⟨φ⟩⟩

attribute [local instance] IsCategoricalGroup.commGroupAutUnit

open IsCategoricalGroup (unitAct unitActRight)

section Names

variable {S : BimodClass.{w, w, w + 1, t} k C} {P : Type u} [Category.{v} P]
  [MonoidalCategory P] {pres : S.GroupPresentation P}

/-- Let a composite of `N` and the category named by `X` name `t : Y ⊗ X ⟶ X`, and carry `f` on
the first factor to `g` on the target. An automorphism `a` that names `f` then makes
`b = t⁻¹ (a ▷ X) t` name `g`. -/
theorem nonempty_iso_of_names {Y X : P} {N : S.Obj} {t : Y ⊗ X ⟶ X}
    {U : pres.named Y ⟶ S.toBimod N} {c : FinBimodCat.Composite (S.toBimod N) (pres.named X)
      (pres.named X)} (ht : pres.Names c U (𝟙 _) (𝟙 _) t) {a : Y ⟶ Y} {b : X ⟶ X}
    {f : S.toBimod N ⟶ S.toBimod N} {g : pres.named X ⟶ pres.named X}
    (hc : c.IsInduced c f (𝟙 _) g) (ha : Nonempty (pres.map a ≫ U ≅ U ≫ f))
    (hb : a ▷ X ≫ t = t ≫ b) : Nonempty (pres.map b ≅ g) := by
  rw [← tensorHom_id] at hb
  obtain ⟨ea⟩ := ha
  obtain ⟨i⟩ := pres.map_id X
  obtain ⟨e⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso
    (IsInducedFunctor.comp (pres.map_tensor a (𝟙 X)) ht) (IsInducedFunctor.comp ht hc) ea
    (Bicategory.whiskerRightIso i _)
  obtain ⟨c₁⟩ := pres.map_comp (a ⊗ₘ 𝟙 X) t
  obtain ⟨c₂⟩ := pres.map_comp t b
  obtain ⟨J, -, ⟨η⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence (pres.map t)
    (pres.map_isEquiv t).2
  have e' : pres.map t ≫ g ≅ pres.map t ≫ pres.map b :=
    Bicategory.whiskerRightIso (Bicategory.rightUnitor _).symm g ≪≫
      (show (pres.map t ≫ 𝟙 _) ≫ g ≅ pres.map _ ≫ pres.map t ≫ 𝟙 _ from e.symm) ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor _) ≪≫ c₁.symm ≪≫
        eqToIso (congrArg pres.map hb) ≪≫ c₂
  exact ⟨(Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso η.symm _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso J e'.symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso η _ ≪≫
    Bicategory.leftUnitor _⟩

/-- The same for a composite of `M` and `N` into `M`. -/
theorem nonempty_iso_of_names_right {Y X : P} {N : S.Obj} {t : X ⊗ Y ⟶ X}
    {U : pres.named Y ⟶ S.toBimod N} {c : FinBimodCat.Composite (pres.named X) (S.toBimod N)
      (pres.named X)} (ht : pres.Names c (𝟙 _) U (𝟙 _) t) {a : Y ⟶ Y} {b : X ⟶ X}
    {f : S.toBimod N ⟶ S.toBimod N} {g : pres.named X ⟶ pres.named X}
    (hc : c.IsInduced c (𝟙 _) f g) (ha : Nonempty (pres.map a ≫ U ≅ U ≫ f))
    (hb : X ◁ a ≫ t = t ≫ b) : Nonempty (pres.map b ≅ g) := by
  rw [← id_tensorHom] at hb
  obtain ⟨ea⟩ := ha
  obtain ⟨i⟩ := pres.map_id X
  obtain ⟨e⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso
    (IsInducedFunctor.comp (pres.map_tensor (𝟙 X) a) ht) (IsInducedFunctor.comp ht hc)
    (Bicategory.whiskerRightIso i _) ea
  obtain ⟨c₁⟩ := pres.map_comp (𝟙 X ⊗ₘ a) t
  obtain ⟨c₂⟩ := pres.map_comp t b
  obtain ⟨J, -, ⟨η⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence (pres.map t)
    (pres.map_isEquiv t).2
  have e' : pres.map t ≫ g ≅ pres.map t ≫ pres.map b :=
    Bicategory.whiskerRightIso (Bicategory.rightUnitor _).symm g ≪≫
      (show (pres.map t ≫ 𝟙 _) ≫ g ≅ pres.map _ ≫ pres.map t ≫ 𝟙 _ from e.symm) ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.rightUnitor _) ≪≫ c₁.symm ≪≫
        eqToIso (congrArg pres.map hb) ≪≫ c₂
  exact ⟨(Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso η.symm _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso J e'.symm ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso η _ ≪≫
    Bicategory.leftUnitor _⟩

end Names

section Action

variable {P : Type u} [Category.{u} P] [MonoidalCategory P] [IsCategoricalGroup P]
  (S : BrauerPicardPresentation k C P)

/-- Conjugation by `X` acts on the automorphisms of the unit through every `α` that turns the
right action of the centre on the category named by `X` into the left one. -/
theorem unitAutModule_ρ_centre {θ : (Skeleton (DrinfeldCenter C.carrier))ˣ ≃* Aut (𝟙_ P)}
    (hθ : S.IsCentreIdentification θ) (X : P)
    {z w : DrinfeldCenter C.carrier}
    (h : Nonempty (((brauerPicardClass k C).toBimod (S.obj X)).actCenterObj w ≅
      ((brauerPicardClass k C).toBimod (S.obj X)).actCenterRightObj z))
    {z' w' : (Skeleton (DrinfeldCenter C.carrier))ˣ}
    (hz : (z' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton z)
    (hw : (w' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton w) :
    (IsCategoricalGroup.unitAutModule P).ρ (toSkeleton X) (Additive.ofMul (θ z')) =
      Additive.ofMul (θ w') := by
  obtain ⟨U, hU, hU'⟩ := hθ
  obtain ⟨hrw⟩ := h
  let M := S.obj X
  have h1 : (brauerPicardClass k C).IsEquiv (𝟙 ((brauerPicardClass k C).toBimod M)) :=
    ⟨(brauerPicardClass k C).isHom_id M, (brauerPicardClass k C).isHom_id M⟩
  have hUe : (brauerPicardClass k C).IsEquiv (M := S.obj (𝟙_ P))
      (N := (brauerPicardClass k C).unit) U := ⟨hU, hU⟩
  obtain ⟨t, ht⟩ := BimodClass.GroupPresentation.exists_names (pres := S)
    (M := (brauerPicardClass k C).unit) (N := M) (L := M)
    (c := FinBimodCat.Composite.leftUnit ((brauerPicardClass k C).toBimod M)) trivial hUe h1 h1
  obtain ⟨s, hs⟩ := BimodClass.GroupPresentation.exists_names (pres := S)
    (M := M) (N := (brauerPicardClass k C).unit) (L := M)
    (c := FinBimodCat.Composite.rightUnit ((brauerPicardClass k C).toBimod M)) trivial h1 hUe h1
  have hl : Nonempty (S.map (unitAct (θ w') X).hom ≅
      ((brauerPicardClass k C).toBimod M).actCenterObj w) := by
    refine nonempty_iso_of_names ht
      ⟨_, (FinBimodCat.Composite.leftUnit _).isInducedIso_actCenter w⟩ (hU' w w' hw) ?_
    calc _ = (λ_ X).hom ≫ (unitAct (θ w') X).hom ≫ (λ_ X).inv ≫ t := by
          simp [IsCategoricalGroup.unitAct_hom]
      _ = _ := by
          rw [IsCategoricalGroup.unitAct_naturality, Category.assoc, Iso.hom_inv_id_assoc]
  have hr : Nonempty (S.map (unitActRight X (θ z')).hom ≅
      ((brauerPicardClass k C).toBimod M).actCenterRightObj z) := by
    obtain ⟨e⟩ := hU' z z' hz
    refine nonempty_iso_of_names_right hs
      ⟨_, (FinBimodCat.Composite.rightUnit _).isInducedIso_actCenterRight z⟩
      ⟨e ≪≫ Bicategory.whiskerLeftIso U (FinBimodCat.regularActCenterIso C z)⟩ ?_
    calc _ = (ρ_ X).hom ≫ (unitActRight X (θ z')).hom ≫ (ρ_ X).inv ≫ s := by
          simp [IsCategoricalGroup.unitActRight_hom]
      _ = _ := by
          rw [IsCategoricalGroup.unitActRight_naturality, Category.assoc, Iso.hom_inv_id_assoc]
  obtain ⟨el⟩ := hl
  obtain ⟨er⟩ := hr
  exact congrArg Additive.ofMul (IsCategoricalGroup.conj_eq_iff.2
    (Iso.ext (S.map_injective ⟨el ≪≫ hrw ≪≫ er.symm⟩)))

end Action

end FurtherTheory.CentreAction
