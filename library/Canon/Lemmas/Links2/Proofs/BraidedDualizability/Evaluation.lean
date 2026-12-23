import Canon.Lemmas.BraidedDualizability.BopDual.Evaluation
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.BraidedDualizability.VectCenterUnique
import Canon.PrTensor.CentralStructure
import Canon.Published2.BraidedDual

/-!
# The evaluation and the coevaluation of a braided tensor category

A braided tensor category `A` in the presentable setting is dual to its braiding reverse. The
evaluation and the coevaluation of this duality are the tensor category `A` with two central
structures, and both rest on a chosen braided functor from `A ⊠ Aᵇᵒᵖ` to the Drinfeld centre of
`A`. The proofs make this choice once more. The two choices give isomorphic central structures.

## Main results

* `Published2.Links.BraidedDualizability.exists_iso_evaluation`
* `Published2.Links.BraidedDualizability.exists_iso_coevaluation`
-/

universe u

namespace Published2.Links.BraidedDualizability

open CategoryTheory MonoidalCategory _root_.PrTensor _root_.BraidedDualizability

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {X Y : BrTensCat k} {C : TensCat k}

/-- The central structure of a central algebra on its tensor category. -/
private def centralStructure (B : CentralAlg X Y) : CentralStructure X Y B.toTensCat where
  functor := B.functor
  monoidal := B.monoidal
  isProdBraided := B.isProdBraided
  isCocontinuousBilinear := B.isCocontinuousBilinear

/-- The restriction of a central functor to the first factor is cocontinuous and linear. -/
private theorem isCocontinuousLinear_left (s : CentralStructure X Y C) :
    IsCocontinuousLinear k ((Prod.sectL X.carrier (𝟙_ Y.bop.carrier) ⋙ s.functor) ⋙
      Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) (s.isCocontinuousBilinear.2 (𝟙_ _))

/-- The restriction of a central functor to the second factor is cocontinuous and linear. -/
private theorem isCocontinuousLinear_right (s : CentralStructure X Y C) :
    IsCocontinuousLinear k ((Prod.sectR (𝟙_ X.carrier) Y.bop.carrier ⋙ s.functor) ⋙
      Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) (s.isCocontinuousBilinear.1 (𝟙_ _))

/-- Functors from a product to a Drinfeld centre that agree on pairs are isomorphic. -/
private theorem exists_iso_of_restrict {A₁ A₂ Q : BrTensCat k} (T : BrTensCat.Product A₁ A₂ Q)
    {F F' : Q.carrier ⥤ Center C.carrier} [F.Monoidal] [F'.Monoidal]
    (hF : IsCocontinuousLinear k (F ⋙ Center.forget C.carrier))
    (hF' : IsCocontinuousLinear k (F' ⋙ Center.forget C.carrier))
    {G : A₁.carrier × A₂.carrier ⥤ Center C.carrier} [G.Monoidal]
    (H : ∃ e : T.functor ⋙ F ≅ G, NatTrans.IsMonoidal e.hom)
    (H' : ∃ e : T.functor ⋙ F' ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ a : F ≅ F', NatTrans.IsMonoidal a.hom := by
  obtain ⟨e, he⟩ := H
  obtain ⟨e', he'⟩ := H'
  obtain ⟨a, ha, -⟩ := Checks.existsUnique_iso_of_restrict_iso (B := A₂.bop) T hF hF' (e ≪≫ e'.symm)
  have h₁ : Functor.whiskerLeft T.functor a.hom = e.hom ≫ e'.inv := NatTrans.ext (funext ha)
  exact ⟨a, Checks.isMonoidal_of_restrict (B := A₂.bop) T hF hF' a.hom
    (h₁ ▸ inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ e'.inv)))⟩

/-- Functors from vector spaces to a Drinfeld centre are isomorphic. -/
private theorem exists_iso_vect {F F' : (BrTensCat.vect k).bop.carrier ⥤ Center C.carrier}
    [m : F.Monoidal] [m' : F'.Monoidal] (hF : IsCocontinuousLinear k (F ⋙ Center.forget C.carrier))
    (hF' : IsCocontinuousLinear k (F' ⋙ Center.forget C.carrier)) :
    ∃ b : F ≅ F', NatTrans.IsMonoidal b.hom :=
  @exists_monoidal_natIso_center k _ C F F' m m' hF hF'

/-- Central structures over a product and vector spaces that agree on pairs are isomorphic. -/
private theorem exists_iso_of_left {A₁ A₂ Q : BrTensCat k} (T : BrTensCat.Product A₁ A₂ Q)
    (s t : CentralStructure Q (BrTensCat.vect k) C)
    {G : A₁.carrier × A₂.carrier ⥤ Center C.carrier} [G.Monoidal]
    (H : ∃ e : T.functor ⋙ Prod.sectL Q.carrier (𝟙_ (BrTensCat.vect k).bop.carrier) ⋙
      s.functor ≅ G, NatTrans.IsMonoidal e.hom)
    (H' : ∃ e : T.functor ⋙ Prod.sectL Q.carrier (𝟙_ (BrTensCat.vect k).bop.carrier) ⋙
      t.functor ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ e : s.functor ≅ t.functor, NatTrans.IsMonoidal e.hom := by
  obtain ⟨a, ha⟩ := exists_iso_of_restrict T (isCocontinuousLinear_left s)
    (isCocontinuousLinear_left t) H H'
  obtain ⟨b, hb⟩ := exists_iso_vect (isCocontinuousLinear_right s) (isCocontinuousLinear_right t)
  exact exists_monoidal_natIso_of_sections s.isProdBraided t.isProdBraided a b

/-- Central structures over vector spaces and a product that agree on pairs are isomorphic. -/
private theorem exists_iso_of_right {A₁ A₂ Q : BrTensCat k} (T : BrTensCat.Product A₁ A₂ Q.bop)
    (s t : CentralStructure (BrTensCat.vect k) Q C)
    {G : A₁.carrier × A₂.carrier ⥤ Center C.carrier} [G.Monoidal]
    (H : ∃ e : T.functor ⋙ Prod.sectR (𝟙_ (BrTensCat.vect k).carrier) Q.bop.carrier ⋙
      s.functor ≅ G, NatTrans.IsMonoidal e.hom)
    (H' : ∃ e : T.functor ⋙ Prod.sectR (𝟙_ (BrTensCat.vect k).carrier) Q.bop.carrier ⋙
      t.functor ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ e : s.functor ≅ t.functor, NatTrans.IsMonoidal e.hom := by
  obtain ⟨a, ha⟩ := exists_iso_vect (isCocontinuousLinear_left s) (isCocontinuousLinear_left t)
  obtain ⟨b, hb⟩ := exists_iso_of_restrict T (isCocontinuousLinear_right s)
    (isCocontinuousLinear_right t) H H'
  exact exists_monoidal_natIso_of_sections s.isProdBraided t.isProdBraided a b

section Pair

variable {W : Type*} [Category W] [MonoidalCategory W] {G : W ⥤ Center C.carrier} [G.Monoidal]
  {L : X.carrier ⥤ Center C.carrier} {R : Y.bop.carrier ⥤ Center C.carrier} {_ : L.Braided}
  {_ : R.Braided} {hL : IsCocontinuousLinear k (L ⋙ Center.forget C.carrier)}
  {hR : IsCocontinuousLinear k (R ⋙ Center.forget C.carrier)}
  {h : ∀ x y, TensorCat.Centralize (L.obj x) (R.obj y)}

/-- The central functor of two functors is the first functor on the first factor. -/
private theorem exists_left_comp_iso {F : W ⥤ X.carrier} [F.Monoidal]
    (H : ∃ e : F ⋙ L ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ e : F ⋙ (CentralPair.centralAlg C L R hL hR h).left ≅ G, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := H
  have := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso L R rfl fun _ _ => rfl
  exact ⟨Functor.isoWhiskerLeft F (PrTensorLemmas.sectLCompProdCompTensorIso L R) ≪≫ e,
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft F (PrTensorLemmas.sectLCompProdCompTensorIso L R).hom ≫ e.hom))⟩

/-- The central functor of two functors is the second functor on the second factor. -/
private theorem exists_right_comp_iso {F : W ⥤ Y.bop.carrier} [F.Monoidal]
    (H : ∃ e : F ⋙ R ≅ G, NatTrans.IsMonoidal e.hom) :
    ∃ e : F ⋙ (CentralPair.centralAlg C L R hL hR h).right ≅ G, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := H
  have := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso L R rfl fun _ _ => rfl
  exact ⟨Functor.isoWhiskerLeft F (PrTensorLemmas.sectRCompProdCompTensorIso L R) ≪≫ e,
    inferInstanceAs (NatTrans.IsMonoidal
      (Functor.whiskerLeft F (PrTensorLemmas.sectRCompProdCompTensorIso L R).hom ≫ e.hom))⟩

end Pair

variable {A P : BrTensCat k}

attribute [local instance] regularPairsMonoidal

/-- The evaluation of the proofs is the official one: both are the tensor category `A`, and their
central functors are isomorphic by a monoidal isomorphism. -/
theorem exists_iso_evaluation (T : BrTensCat.Product A A.bop P) :
    ∃ e : (_root_.BraidedDualizability.evaluation T).functor ≅
      (Published2.BraidedDual.evaluation T).functor,
      @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom
        (_root_.BraidedDualizability.evaluation T).monoidal.toLaxMonoidal
        (Published2.BraidedDual.evaluation T).monoidal.toLaxMonoidal := by
  have H : ∃ e : T.functor ⋙ (Published2.BraidedDual.evaluation T).left ≅
      (CentralAlg.regular A).functor, NatTrans.IsMonoidal e.hom :=
    exists_left_comp_iso (Checks.exists_braided_of_centralAlg T
      (CentralAlg.regular A)).choose_spec.choose_spec.2
  exact exists_iso_of_left T (centralStructure (_root_.BraidedDualizability.evaluation T))
    (centralStructure (Published2.BraidedDual.evaluation T)) (G := regularPairs A)
    ⟨evaluationIso T, isMonoidal_evaluationIso T⟩ H

/-- The coevaluation of the proofs is the official one: both are the tensor category `A`, and their
central functors are isomorphic by a monoidal isomorphism. -/
theorem exists_iso_coevaluation (T : BrTensCat.Product A.bop A P) :
    ∃ e : (_root_.BraidedDualizability.coevaluation T).functor ≅
      (Published2.BraidedDual.coevaluation T).functor,
      @NatTrans.IsMonoidal _ _ _ _ _ _ _ _ e.hom
        (_root_.BraidedDualizability.coevaluation T).monoidal.toLaxMonoidal
        (Published2.BraidedDual.coevaluation T).monoidal.toLaxMonoidal := by
  have H : ∃ e : (Links.PrTensor.bopProduct T).functor ⋙
      (Published2.BraidedDual.coevaluation T).right ≅ (CentralAlg.regular A).functor,
      NatTrans.IsMonoidal e.hom :=
    exists_right_comp_iso (Checks.exists_braided_of_centralAlg _
      (CentralAlg.regular A)).choose_spec.choose_spec.2
  exact exists_iso_of_right (Links.PrTensor.bopProduct T)
    (centralStructure (_root_.BraidedDualizability.coevaluation T))
    (centralStructure (Published2.BraidedDual.coevaluation T)) (G := regularPairs A)
    ⟨coevaluationIso T, isMonoidal_coevaluationIso T⟩ H

end Published2.Links.BraidedDualizability
