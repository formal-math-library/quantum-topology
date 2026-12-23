import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.DefectTQFT.RTDefect.LabelDimension
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.RevBraided
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Folded products with more copies of an object

A folded product is determined up to equivalence only, so an object of it may have any number of
copies (`exists_copies`).  If it carries no Δ-separable symmetric Frobenius structure, there are
then more copies than labels of surfaces (`exists_more_copies`).  This is so for a haploid algebra
of dimension zero, be it Δ-separable (`exists_more_separable_of_ribbonDim`) or symmetric
(`exists_more_symmetric_of_ribbonDim`).
-/

open CategoryTheory Monoidal MonoidalCategory MonObj ComonObj TensorCat DefectTQFT.RTDefect

noncomputable section

universe v u v' u'

namespace FurtherNotions.RTDefect

section Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {G : C ⥤ D}

/-- A Frobenius structure on the image of an object under a fully faithful monoidal functor comes
from one on the object. -/
@[instance_reducible]
def frobeniusOfObj [G.Monoidal] (hG : G.FullyFaithful) (X : C) [FrobeniusObj (G.obj X)] :
    FrobeniusObj X where
  toMonObj := hG.monObj X
  counit := hG.preimage (ε[G.obj X] ≫ Functor.LaxMonoidal.ε G)
  comul := hG.preimage (Δ[G.obj X] ≫ Functor.LaxMonoidal.μ G X X)
  counit_comul := hG.map_injective (by simp [Functor.Monoidal.map_whiskerRight])
  comul_counit := hG.map_injective (by simp [Functor.Monoidal.map_whiskerLeft])
  comul_assoc := hG.map_injective (by
    simp [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight])
  mul_comul := hG.map_injective (by
    simp [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
      reassoc_of% FrobeniusObj.mul_comul (G.obj X)])
  mul_comul' := hG.map_injective (by
    simp [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
      reassoc_of% FrobeniusObj.mul_comul' (G.obj X)])

/-- If the structure on the image is Δ-separable, so is the one on the object. -/
theorem comul_mul_frobeniusOfObj [G.Monoidal] (hG : G.FullyFaithful) (X : C)
    [FrobeniusObj (G.obj X)] (h : Δ[G.obj X] ≫ μ[G.obj X] = 𝟙 _) :
    letI := frobeniusOfObj hG X
    Δ[X] ≫ μ[X] = 𝟙 X :=
  hG.map_injective (by
    change G.map (hG.preimage _ ≫ hG.preimage _) = _
    simp [h])

/-- If an endomorphism in one factor turns the braided pairing of the image into the pairing, it
does so for the pairing of the object. -/
theorem pairing_frobeniusOfObj [BraidedCategory C] [BraidedCategory D] [G.Braided]
    (hG : G.FullyFaithful) {X : C} [FrobeniusObj (G.obj X)] {f : X ⟶ X}
    (h : G.map f ▷ G.obj X ≫ (β_ (G.obj X) (G.obj X)).hom ≫ μ[G.obj X] ≫ ε[G.obj X] =
      μ[G.obj X] ≫ ε[G.obj X]) :
    letI := frobeniusOfObj hG X
    f ▷ X ≫ (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] :=
  hG.map_injective (by
    change G.map (f ▷ X ≫ (β_ X X).hom ≫ hG.preimage _ ≫ hG.preimage _) =
      G.map (hG.preimage _ ≫ hG.preimage _)
    simp only [Functor.map_comp, hG.map_preimage, Functor.Monoidal.map_whiskerRight,
      Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ_assoc, reassoc_of% h])

open scoped CategoryTheory.Obj in
/-- Frobenius structures with the same image under a faithful monoidal functor are equal. -/
theorem frobenius_map_injective (G : C ⥤ D) [G.Monoidal] [G.Faithful] (X : C) :
    Function.Injective fun F : FrobeniusObj X => @FrobeniusObj.map _ _ _ _ _ _ G _ X F := by
  intro F₁ F₂ h
  have hm : F₁.mul = F₂.mul := G.map_injective <| (cancel_epi (Functor.LaxMonoidal.μ G X X)).1 <|
    congrArg (fun F : FrobeniusObj (G.obj X) => F.mul) h
  have hc : F₁.comul = F₂.comul := G.map_injective <|
    (cancel_mono (Functor.OplaxMonoidal.δ G X X)).1 <|
      congrArg (fun F : FrobeniusObj (G.obj X) => F.comul) h
  have hε : F₁.counit = F₂.counit := G.map_injective <|
    (cancel_mono (Functor.OplaxMonoidal.η G)).1 <|
      congrArg (fun F : FrobeniusObj (G.obj X) => F.counit) h
  obtain @⟨m₁, c₁, _, _⟩ := F₁
  obtain @⟨m₂, c₂, _, _⟩ := F₂
  obtain rfl : m₁ = m₂ := MonObj.ext _ _ hm
  obtain ⟨_, _, _, _⟩ := c₁
  obtain ⟨_, _, _, _⟩ := c₂
  cases hε
  cases hc
  rfl

end Frobenius

section Copies

variable {k : Type v} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- A linear category that is equivalent to a folded product is one. -/
theorem exists_foldedProduct_of_equivalence (P : FoldedProduct k θ θ') {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] (F : E ⥤ P.carrier) [F.IsEquivalence]
    [F.Additive] [F.Linear k] :
    ∃ (Q : FoldedProduct k θ θ') (e : E ≃ Q.carrier) (G : Q.carrier ⥤ P.carrier) (_ : G.Braided),
      G.IsEquivalence ∧ (∀ Z, G.obj (e Z) = F.obj Z) ∧
        ∀ Z, G.map (Q.twist.hom.app Z) = P.twist.hom.app (G.obj Z) := by
  let e : P.carrier ≌ E := F.asEquivalence.symm
  let _ : Preadditive (Transported e) := ‹Preadditive E›
  let _ : Linear k (Transported e) := ‹Linear k E›
  let G : Transported e ⥤ P.carrier := (equivalenceTransported e).inverse
  let H : P.carrier ⥤ Transported e := (equivalenceTransported e).functor
  let _ : G.Braided := inferInstanceAs (equivalenceTransported e).inverse.Braided
  let _ : H.Braided := inferInstanceAs (equivalenceTransported e).functor.Braided
  have : G.IsEquivalence := inferInstanceAs (equivalenceTransported e).inverse.IsEquivalence
  have : H.IsEquivalence := inferInstanceAs (equivalenceTransported e).functor.IsEquivalence
  have : G.Additive := ‹F.Additive›
  have : G.Linear k := ‹F.Linear k›
  have : F.asEquivalence.functor.Additive := ‹F.Additive›
  have : F.asEquivalence.functor.Linear k := ‹F.Linear k›
  have : H.Additive := inferInstanceAs F.asEquivalence.inverse.Additive
  have : H.Linear k := inferInstanceAs (F.asEquivalence.inverse.Linear k)
  have : MonoidalPreadditive (Transported e) := monoidalPreadditive_of_faithful G
  have : MonoidalLinear k (Transported e) := MonoidalLinear.ofFaithful k G
  let _ : RightRigidCategory (Transported e) :=
    rightRigidCategoryOfEquivalence (equivalenceTransported e).symm.toAdjunction
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  let _ : T.Monoidal := P.pairingMonoidal
  have hT₀ : IsDeligneProduct k T := P.isDeligneProduct
  have hb₀ : IsProdBraided T := P.isProdBraided
  have hT : IsDeligneProduct k (T ⋙ H) := hT₀.comp_isEquivalence H
  have hb : IsProdBraided (T ⋙ H) := BraidedDualizability.isProdBraided_comp hb₀ H
  obtain ⟨t, ht⟩ := hT.exists_isProdTwist θ θ'.symm
  have hr : IsTwist (RevBraided.twist θ') := P.isTwist_right.symm_reverseBraiding (C := D)
  have := P.monoidalPreadditive_left
  have := P.monoidalPreadditive_right
  have := P.monoidalLinear_left
  have := P.monoidalLinear_right
  exact ⟨{
    carrier := Transported e
    isSplitSemisimple_left := P.isSplitSemisimple_left
    isSplitSemisimple_right := P.isSplitSemisimple_right
    nonempty_rightRigidCategory_left := P.nonempty_rightRigidCategory_left
    nonempty_rightRigidCategory_right := P.nonempty_rightRigidCategory_right
    isTwist_left := P.isTwist_left
    isTwist_right := P.isTwist_right
    pairing := T ⋙ H
    twist := t
    isTwist := isTwist_of_isDeligneProduct P.isTwist_left hr hT hb ht
    isDeligneProduct := hT
    isProdBraided := hb
    isProdTwist := ht }, Equiv.refl _, G, ‹_›, ‹_›, fun _ => rfl, fun Z =>
      ht.map_app_of_iso hT P.isProdTwist G
        (Functor.associator T H G ≪≫
          Functor.isoWhiskerLeft T (equivalenceTransported e).unitIso.symm ≪≫ T.rightUnitor) Z⟩

/-- An object of a folded product has any number of copies in another one. -/
theorem exists_copies (P : FoldedProduct k θ θ') (X : P.carrier) (κ : Type u) :
    ∃ (Q : FoldedProduct k θ θ') (e : P.carrier ⊕ κ ≃ Q.carrier) (G : Q.carrier ⥤ P.carrier)
      (_ : G.Braided), G.IsEquivalence ∧ (∀ Y, G.obj (e (.inl Y)) = Y) ∧
        (∀ a, G.obj (e (.inr a)) = X) ∧
          ∀ Z, G.map (Q.twist.hom.app Z) = P.twist.hom.app (G.obj Z) := by
  let F : InducedCategory P.carrier (Sum.elim id fun _ : κ => X) ⥤ P.carrier := inducedFunctor _
  have : F.EssSurj := ⟨fun Y => ⟨Sum.inl Y, ⟨Iso.refl Y⟩⟩⟩
  have : F.IsEquivalence := { }
  obtain ⟨Q, e, G, hG, hE, h, ht⟩ := exists_foldedProduct_of_equivalence P F
  exact ⟨Q, e, G, hG, hE, fun Y => h (Sum.inl Y), fun a => h (Sum.inr a), ht⟩

end Copies

section Labels

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj

/-- If an object carries no Δ-separable symmetric Frobenius structure, there is a folded product
with more copies of it than labels of surfaces. -/
theorem exists_more_copies (P : FoldedProduct k θ θ') (X : P.carrier)
    (hX : ∀ _ : FrobeniusObj X, letI := P.pivotal; ¬ IsDeltaSeparableSymmetric X) :
    ∃ (Q : FoldedProduct k θ θ') (G : Q.carrier ⥤ P.carrier) (_ : G.Braided), G.IsEquivalence ∧
      (∀ Z, G.map (Q.twist.hom.app Z) = P.twist.hom.app (G.obj Z)) ∧
        ∀ f : SurfaceLabel Q → Q.carrier, ∃ Z, G.obj Z = X ∧ Z ∉ Set.range f := by
  obtain ⟨Q, e, G, _, _, hl, hr, ht⟩ :=
    exists_copies P X (Set (Σ Y : P.carrier, FrobeniusObj Y))
  refine ⟨Q, G, ‹_›, ‹_›, ht, fun f => ?_⟩
  have hX' (Y) (hY : Y = X) (F : FrobeniusObj Y) :
      letI := P.pivotal; ¬ IsDeltaSeparableSymmetric Y := by
    subst hY
    exact hX F
  by_contra! H
  have H' (a) : ∃ A, f A = e (.inr a) := H _ (hr a)
  choose g hg using H'
  let m (A : SurfaceLabel Q) : Σ Y : P.carrier, FrobeniusObj Y :=
    ⟨G.obj A.obj, FrobeniusObj.map G A.obj⟩
  have hm : Function.Injective m := by
    have key (A : SurfaceLabel Q) : ∃ Y, e (.inl Y) = A.obj := by
      obtain ⟨Y | a, hY⟩ := e.surjective A.obj
      · exact ⟨Y, hY⟩
      · exact absurd (A.isDeltaSeparableSymmetric.image Q.isTwist P.isTwist G ht)
          (hX' _ (by rw [← hY, hr]) _)
    intro A B h
    obtain ⟨Y, hY⟩ := key A
    obtain ⟨Y', hY'⟩ := key B
    have hYY' : Y = Y' := by
      rw [← hl Y, ← hl Y', hY, hY']
      exact congrArg Sigma.fst h
    have hAB : A.obj = B.obj := by rw [← hY, ← hY', hYY']
    obtain @⟨Z, F₁, h₁⟩ := A
    obtain @⟨Z', F₂, h₂⟩ := B
    obtain rfl : Z = Z' := hAB
    obtain rfl := frobenius_map_injective G Z (eq_of_heq (Sigma.mk.inj h).2)
    rfl
  exact Function.cantor_injective (m ∘ g) (hm.comp fun a b h => by
    have := (hg a).symm.trans ((congrArg f h).trans (hg b))
    exact Sum.inr_injective (e.injective this))

/-- If `X` has a Δ-separable Frobenius structure but none that is symmetric as well, there is a
folded product with more Δ-separable Frobenius algebras than labels of surfaces. -/
theorem exists_more_separable (P : FoldedProduct k θ θ') (X : P.carrier) [F : FrobeniusObj X]
    (h : Δ[X] ≫ μ[X] = 𝟙 X)
    (hX : ∀ _ : FrobeniusObj X, letI := P.pivotal; ¬ IsDeltaSeparableSymmetric X) :
    ∃ Q : FoldedProduct k θ θ', ∀ f : SurfaceLabel Q → Q.carrier,
      ∃ (Z : Q.carrier) (_ : FrobeniusObj Z), Δ[Z] ≫ μ[Z] = 𝟙 Z ∧ Z ∉ Set.range f := by
  obtain ⟨Q, G, _, _, -, hQ⟩ := exists_more_copies P X hX
  refine ⟨Q, fun f => ?_⟩
  obtain ⟨Z, rfl, hZ⟩ := hQ f
  exact ⟨Z, frobeniusOfObj (.ofFullyFaithful G) Z, comul_mul_frobeniusOfObj _ Z h, hZ⟩

/-- If `X` has a symmetric Frobenius structure but none that is Δ-separable as well, there is a
folded product with more symmetric Frobenius algebras than labels of surfaces. -/
theorem exists_more_symmetric (P : FoldedProduct k θ θ') (X : P.carrier) [F : FrobeniusObj X]
    (h : P.twist.hom.app X ▷ X ≫ (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X])
    (hX : ∀ _ : FrobeniusObj X, letI := P.pivotal; ¬ IsDeltaSeparableSymmetric X) :
    ∃ Q : FoldedProduct k θ θ', ∀ f : SurfaceLabel Q → Q.carrier,
      ∃ (Z : Q.carrier) (_ : FrobeniusObj Z),
        Q.twist.hom.app Z ▷ Z ≫ (β_ Z Z).hom ≫ μ[Z] ≫ ε[Z] = μ[Z] ≫ ε[Z] ∧ Z ∉ Set.range f := by
  obtain ⟨Q, G, _, _, ht, hQ⟩ := exists_more_copies P X hX
  refine ⟨Q, fun f => ?_⟩
  obtain ⟨Z, rfl, hZ⟩ := hQ f
  exact ⟨Z, frobeniusOfObj (.ofFullyFaithful G) Z,
    pairing_frobeniusOfObj (X := Z) (f := Q.twist.hom.app Z) _ (by rw [ht]; exact h), hZ⟩

end Labels

section Left

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : Type (v + 1)} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D}
  (P : FoldedProduct k θ θ')

attribute [local instance] PrTensor.sectLMonoidal

/-- The functor `A ↦ A ⊠ 𝟙` to a folded product. -/
def left : C ⥤ P.carrier :=
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  Prod.sectL C (𝟙_ (RevBraided D)) ⋙ T

instance : (left P).Braided :=
  let T : C × RevBraided D ⥤ P.carrier := P.pairing
  letI : T.Monoidal := P.pairingMonoidal
  letI : (left P).Monoidal := inferInstanceAs (Prod.sectL C (𝟙_ (RevBraided D)) ⋙ T).Monoidal
  have hb : IsProdBraided T := P.isProdBraided
  { braided := PrTensorLemmas.braided_sectL (D := RevBraided D) hb }

/-- It carries the twist to the twist. -/
theorem left_map_twist (X : C) :
    (left P).map (θ.hom.app X) = P.twist.hom.app ((left P).obj X) := by
  have e : θ'.inv.app (𝟙_ D) = 𝟙 (𝟙_ D) :=
    (cancel_epi (θ'.hom.app (𝟙_ D))).1 (by
      rw [Iso.hom_inv_id_app, P.isTwist_right.app_unit]
      exact (Category.comp_id _).symm)
  exact (congrArg (fun g => P.pairing.map (Prod.mkHom (θ.hom.app X) g)) e.symm).trans
    (P.isProdTwist X (𝟙_ D)).symm

/-- It is fully faithful if the endomorphisms of the unit are the scalars. -/
theorem exists_fullyFaithful_left (h : Function.Bijective (algebraMap k (End (𝟙_ D)))) :
    Nonempty (left P).FullyFaithful := by
  have hT := P.isDeligneProduct
  have : (left P).Full := hT.full_prod'_const_comp (𝟭 C) (𝟙_ D) fun g =>
    (h.2 g).imp fun a ha => ha.symm.trans (Algebra.algebraMap_eq_smul_one a)
  have : (left P).Faithful := hT.faithful_prod'_const_comp (𝟭 C) (𝟙_ D) fun h0 =>
    one_ne_zero (h.1 ((map_one _).trans (h0.trans (map_zero _).symm)))
  exact ⟨.ofFullyFaithful _⟩

/-- The image of a haploid algebra of dimension zero carries no Δ-separable symmetric Frobenius
structure. -/
theorem not_isDeltaSeparableSymmetric_left [RightRigidCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
    (h : Function.Bijective (algebraMap k (End (𝟙_ D)))) {A : C}
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) (h0 : ribbonDim θ A = 0)
    (_ : FrobeniusObj ((left P).obj A)) :
    letI := P.pivotal
    ¬ IsDeltaSeparableSymmetric ((left P).obj A) := by
  intro H
  obtain ⟨hG⟩ := exists_fullyFaithful_left P h
  obtain ⟨h₁, h₂⟩ := (isDeltaSeparableSymmetric_iff_pairing P.isTwist _).1 H
  let _ := frobeniusOfObj hG A
  refine DefectTQFT.Walls.unit_counit_ne_zero hA
    ((one_counit_eq_ribbonDim P.isTwist_left A ?_).trans h0)
  exact (isDeltaSeparableSymmetric_iff_pairing P.isTwist_left A).2
    ⟨comul_mul_frobeniusOfObj hG A h₁, pairing_frobeniusOfObj (X := A) (f := θ.hom.app A) hG
      (by rw [left_map_twist]; exact h₂)⟩

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj

section Dimension

variable [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]
  [IsSemisimple C]

include P in
/-- A haploid Δ-separable Frobenius algebra of dimension zero has more copies in some folded product
than this has labels of surfaces. -/
theorem exists_more_separable_of_ribbonDim (h : Function.Bijective (algebraMap k (End (𝟙_ D))))
    {A : C} [FrobeniusObj A] (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) (h0 : ribbonDim θ A = 0)
    (hs : Δ[A] ≫ μ[A] = 𝟙 A) :
    ∃ Q : FoldedProduct k θ θ', ∀ f : SurfaceLabel Q → Q.carrier,
      ∃ (Z : Q.carrier) (_ : FrobeniusObj Z), Δ[Z] ≫ μ[Z] = 𝟙 Z ∧ Z ∉ Set.range f := by
  refine exists_more_separable P ((left P).obj A) ?_
    (not_isDeltaSeparableSymmetric_left P h hA h0)
  simp only [Functor.obj.Δ_def, Functor.obj.μ_def, Category.assoc, Functor.Monoidal.δ_μ_assoc,
    ← (left P).map_comp, hs, (left P).map_id]

include P in
/-- So has a haploid symmetric one. -/
theorem exists_more_symmetric_of_ribbonDim (h : Function.Bijective (algebraMap k (End (𝟙_ D))))
    {A : C} [FrobeniusObj A] (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) (h0 : ribbonDim θ A = 0)
    (hs : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) :
    ∃ Q : FoldedProduct k θ θ', ∀ f : SurfaceLabel Q → Q.carrier,
      ∃ (Z : Q.carrier) (_ : FrobeniusObj Z),
        Q.twist.hom.app Z ▷ Z ≫ (β_ Z Z).hom ≫ μ[Z] ≫ ε[Z] = μ[Z] ≫ ε[Z] ∧ Z ∉ Set.range f := by
  refine exists_more_symmetric P ((left P).obj A) ?_
    (not_isDeltaSeparableSymmetric_left P h hA h0)
  have e := Functor.LaxMonoidal.μ_natural_left (left P) (θ.hom.app A) A
  simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc, ← left_map_twist]
  rw [← Functor.LaxBraided.braided_assoc, reassoc_of% e]
  simp only [← (left P).map_comp_assoc, hs]

end Dimension

end Left

end FurtherNotions.RTDefect

end
