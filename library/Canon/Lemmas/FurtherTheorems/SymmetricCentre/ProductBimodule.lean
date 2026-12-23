/-
Products of monoidal bimodules between semisimple braided categories exist.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.Coherence
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.PairMonoidal
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.TensorCat.CentralizeSum
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.CentralBimodule

/-!
# Products of monoidal bimodules

Let `A` and `B` be Deligne products of semisimple braided categories `A₁`, `A₂` and `B₁`, `B₂`, let
`P` be a monoidal `A₁`–`B₁`-bimodule and `P'` a monoidal `A₂`–`B₂`-bimodule, and let `E` be a
semisimple Deligne product of their carriers. Then `E` is the carrier of a monoidal `A`–`B`-bimodule
whose functor to the centre sends `(a ⊠ a', b ⊠ b')` to `φ_P (a, b) ⊠ φ_P' (a', b')`.

* `FurtherTheorems.SymmetricCentre.pairCentral`: the functor
  `((a, a'), (b, b')) ↦ φ_P (a, b) ⊠ φ_P' (a', b')` to the centre of `E`. Its restrictions to the
  pairs `(a, a')` and to the pairs `(b, b')` extend to `A` and to `B` (`exists_left`,
  `exists_right`).
* `FurtherTheorems.SymmetricCentre.tensorBimodule`: the bimodule given by the two extensions.
* `FurtherTheorems.SymmetricCentre.exists_productBimodule`: the conclusion.
-/

noncomputable section

namespace FurtherTheorems.SymmetricCentre

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Functor.LaxMonoidal
  Functor.OplaxMonoidal FurtherTheory.RTDefect BraidedDualizability.ProductExtension

open CentreMonoidality (pairFunctor_map_smul_left pairFunctor_map_smul_right
  halfBraiding_pairFunctor isMonoidal_of_pair)

universe w v u

attribute [local instance] exchangeMonoidal PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  prodFstMonoidal prodSndMonoidal

variable {k : Type w} [Field k]

section Bilinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] {U : C × D ⥤ E} [U.Monoidal]

/-- Pairs of values of linear functors to two centres depend bilinearly on the arguments. -/
theorem isBilinear_prod_comp_pairFunctor (hU : IsDeligneProduct k U)
    {X X' : Type*} [Category.{v} X] [Preadditive X] [Linear k X] [Category.{v} X'] [Preadditive X']
    [Linear k X'] (F : X ⥤ DrinfeldCenter C) [F.Additive] [F.Linear k]
    (F' : X' ⥤ DrinfeldCenter D) [F'.Additive] [F'.Linear k] :
    IsBilinear k (F.prod F' ⋙ DrinfeldCenter.pairFunctor hU) := fun x x' y y' =>
  ⟨TensorProduct.lift (LinearMap.mk₂ k
      (fun f g => (DrinfeldCenter.pairFunctor hU).map (Prod.mkHom (F.map f) (F'.map g)))
      (fun f f' g => by rw [F.map_add, DrinfeldCenter.pairFunctor_map_add_left])
      (fun r f g => by rw [F.map_smul, pairFunctor_map_smul_left])
      (fun f g g' => by rw [F'.map_add, DrinfeldCenter.pairFunctor_map_add_right])
      (fun r f g => by rw [F'.map_smul, pairFunctor_map_smul_right])),
    fun f g => TensorProduct.lift.tmul f g⟩

end Bilinear

section Central

variable {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  [BraidedCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  [BraidedCategory A₂]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [BraidedCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {P : CentralBimodule.{w, v, u} k A₁ B₁} {P' : CentralBimodule.{w, v, u} k A₂ B₂}
  {E : LinearMonoidalCat.{w, v, u} k} {U : P.carrier × P'.carrier ⥤ E} [U.Monoidal]
  (hU : IsDeligneProduct k U)

/-- The functor `((a, a'), (b, b')) ↦ φ_P (a, b) ⊠ φ_P' (a', b')` to the centre. -/
def pairCentral : (A₁ × A₂) × (B₁ × B₂) ⥤ DrinfeldCenter E :=
  exchange A₁ A₂ B₁ B₂ ⋙ P.functor.prod P'.functor ⋙ DrinfeldCenter.pairFunctor hU

/-- Its monoidal structure. -/
instance : (pairCentral hU).Monoidal :=
  inferInstanceAs
    (exchange A₁ A₂ B₁ B₂ ⋙ P.functor.prod P'.functor ⋙ DrinfeldCenter.pairFunctor hU).Monoidal

/-- It is braided for the reversed braidings of `A₁` and `A₂`. -/
theorem isProdBraided_pairCentral :
    @IsProdBraided (A₁ × A₂) _ _
      (@pairBraiding A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂)) (B₁ × B₂) _ _
      pairBraiding _ _ _ _ (pairCentral hU) _ :=
  @isProdBraided_exchange A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂) B₁ _ _ _ B₂ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ P.functor _ P'.functor _ (DrinfeldCenter.pairFunctor hU) _
    P.isProdBraided P'.isProdBraided (DrinfeldCenter.isProdBraided_pairFunctor hU)

/-- It is bilinear in `(a, a')`. -/
theorem isBilinear_left :
    IsBilinear k (Prod.sectL (A₁ × A₂) (𝟙_ (B₁ × B₂)) ⋙ pairCentral hU) := by
  have := P.additive_left (𝟙_ B₁)
  have := P.linear_left (𝟙_ B₁)
  have := P'.additive_left (𝟙_ B₂)
  have := P'.linear_left (𝟙_ B₂)
  exact isBilinear_prod_comp_pairFunctor hU (Prod.sectL A₁ (𝟙_ B₁) ⋙ P.functor)
    (Prod.sectL A₂ (𝟙_ B₂) ⋙ P'.functor)

/-- It is bilinear in `(b, b')`. -/
theorem isBilinear_right :
    IsBilinear k (Prod.sectR (𝟙_ (A₁ × A₂)) (B₁ × B₂) ⋙ pairCentral hU) := by
  have := P.additive_right (𝟙_ A₁)
  have := P.linear_right (𝟙_ A₁)
  have := P'.additive_right (𝟙_ A₂)
  have := P'.linear_right (𝟙_ A₂)
  exact isBilinear_prod_comp_pairFunctor hU (Prod.sectR (𝟙_ A₁) B₁ ⋙ P.functor)
    (Prod.sectR (𝟙_ A₂) B₂ ⋙ P'.functor)

section Extension

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u} [Category.{v} B] [Preadditive B]
  {S : A₁ × A₂ ⥤ A} {T : B₁ × B₂ ⥤ B}

section Exists

variable [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [IsLocallyFinite k A] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B] [IsLocallyFinite k B]
  [IsLocallyFinite k E] [S.Monoidal] [T.Monoidal]

/-- The restriction to the pairs `(a, a')` extends to a functor on `A` that is braided for the
reversed braiding. -/
theorem exists_left (hS : IsDeligneProduct k S) (bS : IsProdBraided S) :
    ∃ (L : A ⥤ DrinfeldCenter E) (_ : L.Monoidal) (_ : L.Additive) (_ : L.Linear k)
      (e : S ⋙ L ≅ Prod.sectL (A₁ × A₂) (𝟙_ (B₁ × B₂)) ⋙ pairCentral hU),
      NatTrans.IsMonoidal e.hom ∧ ∀ a a' : A,
        μ L a a' ≫ L.map (β_ a' a).inv = (β_ (L.obj a) (L.obj a')).hom ≫ μ L a' a := by
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := IsLocallyFinite.hasFiniteBiproducts k E
  have : HasFiniteBiproducts (DrinfeldCenter E) := CenterBiproduct.hasFiniteBiproducts
  let b : BraidedCategory (A₁ × A₂) :=
    @pairBraiding A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂)
  obtain ⟨L, hLb, hLa, hLl, e, he⟩ := @Generates.exists_braided_extension k _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ b (reverseBraiding A) _ S
    (@Functor.Braided.mk _ _ _ b _ _ _ (reverseBraiding A) S _
      (PrTensorLemmas.μ_comp_map_braiding_inv_of_isProdBraided bS)) hS.generates
    (Prod.sectL (A₁ × A₂) (𝟙_ (B₁ × B₂)) ⋙ pairCentral hU)
    (@Functor.Braided.mk _ _ _ b _ _ _ _ _ _
      (@PrTensorLemmas.braided_sectL _ _ _ b _ _ _ pairBraiding _ _ _ _ _ _
        (isProdBraided_pairCentral hU))) ((isBilinear_left hU).isLinearOver hS)
  exact ⟨L, hLb.toMonoidal, hLa, hLl, e, he, hLb.braided⟩

/-- The restriction to the pairs `(b, b')` extends to a braided functor on `B`. -/
theorem exists_right (hT : IsDeligneProduct k T) (bT : IsProdBraided T) :
    ∃ (R : B ⥤ DrinfeldCenter E) (_ : R.Braided) (_ : R.Additive) (_ : R.Linear k)
      (e : T ⋙ R ≅ Prod.sectR (𝟙_ (A₁ × A₂)) (B₁ × B₂) ⋙ pairCentral hU),
      NatTrans.IsMonoidal e.hom := by
  have := IsLocallyFinite.hasFiniteBiproducts k B
  have := IsLocallyFinite.hasFiniteBiproducts k E
  have : HasFiniteBiproducts (DrinfeldCenter E) := CenterBiproduct.hasFiniteBiproducts
  let _ : BraidedCategory (B₁ × B₂) := pairBraiding
  let _ : T.Braided := { braided := fun p q => bT p.1 q.1 p.2 q.2 }
  let _ : (Prod.sectR (𝟙_ (A₁ × A₂)) (B₁ × B₂) ⋙ pairCentral hU).Braided :=
    { braided := @PrTensorLemmas.braided_sectR (A₁ × A₂) _ _
        (@pairBraiding A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂)) (B₁ × B₂) _ _ _ _ _
        _ _ _ _ (isProdBraided_pairCentral hU) }
  exact hT.generates.exists_braided_extension ((isBilinear_right hU).isLinearOver hT)

end Exists

/-- The values of the two extensions centralize each other. -/
theorem centralize_extension [Linear k A] [Linear k B] (hS : IsDeligneProduct k S)
    (hT : IsDeligneProduct k T) {L : A ⥤ DrinfeldCenter E} [L.Additive] {R : B ⥤ DrinfeldCenter E}
    [R.Additive] (e : S ⋙ L ≅ Prod.sectL (A₁ × A₂) (𝟙_ (B₁ × B₂)) ⋙ pairCentral hU)
    (e' : T ⋙ R ≅ Prod.sectR (𝟙_ (A₁ × A₂)) (B₁ × B₂) ⋙ pairCentral hU) (a : A) (b : B) :
    Centralize (L.obj a) (R.obj b) := by
  obtain ⟨n, x, p, i, h⟩ := hS.generates.exists_sum a
  obtain ⟨m, y, q, j, h'⟩ := hT.generates.exists_sum b
  refine Centralize.of_sum_comp_eq_id (fun r => L.map (p r)) (fun r => L.map (i r)) ?_ fun r =>
    (Centralize.of_sum_comp_eq_id (fun t => R.map (q t)) (fun t => R.map (j t)) ?_ fun t =>
      ?_).symm
  · simp only [← L.map_comp, ← L.map_sum, h, L.map_id]
  · simp only [← R.map_comp, ← R.map_sum, h', R.map_id]
  · exact ((@PrTensorLemmas.centralize_sectL_sectR (A₁ × A₂) _ _
        (@pairBraiding A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂)) (B₁ × B₂) _ _
        pairBraiding _ _ _ _ _ _ (isProdBraided_pairCentral hU) (x r) (y t)).of_iso_left
      (e.app (x r)).symm |>.of_iso_right (e'.app (y t)).symm).symm

end Extension

section Product

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B] {S : A₁ × A₂ ⥤ A}
  {T : B₁ × B₂ ⥤ B} {L : A ⥤ DrinfeldCenter E} {R : B ⥤ DrinfeldCenter E}
  (e : S ⋙ L ≅ Prod.sectL (A₁ × A₂) (𝟙_ (B₁ × B₂)) ⋙ pairCentral hU)
  (e' : T ⋙ R ≅ Prod.sectR (𝟙_ (A₁ × A₂)) (B₁ × B₂) ⋙ pairCentral hU)

/-- The isomorphism `φ_P (a, b) ⊠ φ_P' (a', b') ≅ L (a ⊠ a') ⊗ R (b ⊠ b')` in the centre. -/
def centreProductIso (p : A₁ × B₁) (p' : A₂ × B₂) :
    (DrinfeldCenter.pairFunctor hU).obj (P.functor.obj p, P'.functor.obj p') ≅
      L.obj (S.obj (p.1, p'.1)) ⊗ R.obj (T.obj (p.2, p'.2)) :=
  (glueIso e e').app ((p.1, p'.1), (p.2, p'.2))

/-- The isomorphism of the underlying objects, natural in all variables. -/
def productIso :
    (P.functor ⋙ DrinfeldCenter.forget P.carrier).prod
        (P'.functor ⋙ DrinfeldCenter.forget P'.carrier) ⋙ U ≅
      ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S).prod'
          ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T) ⋙
        (L.prod R ⋙ tensor (DrinfeldCenter E)) ⋙ DrinfeldCenter.forget E :=
  NatIso.ofComponents
    (fun q => (DrinfeldCenter.forget E).mapIso (centreProductIso hU e e' q.1 q.2))
    (fun {q q'} f => congrArg (DrinfeldCenter.forget E).map
      ((glueIso e e').hom.naturality (X := ((q.1.1, q.2.1), (q.1.2, q.2.2)))
        (Y := ((q'.1.1, q'.2.1), (q'.1.2, q'.2.2)))
        (Prod.mkHom (Prod.mkHom f.1.1 f.2.1) (Prod.mkHom f.1.2 f.2.2))))

/-- The half-braiding of `L (a ⊠ a') ⊗ R (b ⊠ b')` at `x ⊠ x'` is the pair of half-braidings. -/
theorem productIso_halfBraiding (p : A₁ × B₁) (p' : A₂ × B₂) (x : P.carrier) (x' : P'.carrier) :
    (productIso hU e e').hom.app (p, p') ▷ U.obj (x, x') ≫
        (DrinfeldCenter.halfBraiding
          ((L.prod R ⋙ tensor (DrinfeldCenter E)).obj (S.obj (p.1, p'.1), T.obj (p.2, p'.2)))
          (U.obj (x, x'))).hom =
      μ U ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
          (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) (x, x') ≫
        U.map (Prod.mkHom (DrinfeldCenter.halfBraiding (P.functor.obj p) x).hom
          (DrinfeldCenter.halfBraiding (P'.functor.obj p') x').hom) ≫
          δ U (x, x') ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
            (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) ≫
            U.obj (x, x') ◁ (productIso hU e e').hom.app (p, p') := by
  refine (DrinfeldCenter.halfBraiding_comm (centreProductIso hU e e' p p').hom
    (U.obj (x, x'))).trans ?_
  rw [← Category.assoc, ← Category.assoc, Category.assoc (μ U _ _)]
  exact congrArg (· ≫ _) (halfBraiding_pairFunctor hU (P.functor.obj p) (P'.functor.obj p') rfl rfl)

section Monoidal

variable [MonoidalCategory A] [MonoidalCategory B] [S.Monoidal] [T.Monoidal] [L.Monoidal]
  [R.Monoidal] [NatTrans.IsMonoidal e.hom] [NatTrans.IsMonoidal e'.hom]

/-- The isomorphism is compatible with the units. -/
theorem ε_comp_productIso :
    ε U ≫ U.map (Prod.mkHom (ε (P.functor ⋙ DrinfeldCenter.forget P.carrier))
        (ε (P'.functor ⋙ DrinfeldCenter.forget P'.carrier))) ≫ (productIso hU e e').hom.app (𝟙_ _) =
      ε ((L.prod R ⋙ tensor (DrinfeldCenter E)) ⋙ DrinfeldCenter.forget E) ≫
        ((L.prod R ⋙ tensor (DrinfeldCenter E)) ⋙ DrinfeldCenter.forget E).map
          (Prod.mkHom (ε S) (ε T)) := by
  let _ : BraidedCategory (A₁ × A₂) :=
    @pairBraiding A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂)
  let _ : BraidedCategory (B₁ × B₂) := pairBraiding
  have h := congrArg (DrinfeldCenter.forget E).map
    (glueIso_unit e e' (isProdBraided_pairCentral hU))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (congrArg (fun t => (DrinfeldCenter.forget E).map
      (t ≫ (glueIso e e').hom.app (𝟙_ _)))
        (ε_exchange_comp P.functor P'.functor (DrinfeldCenter.pairFunctor hU))).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => (ε U ≫ U.map t) ≫ _)
      (Prod.ext (Category.id_comp _) (Category.id_comp _)))
  · exact congrArg (fun t => t ≫ _) (Category.id_comp _).symm

/-- The isomorphism is compatible with tensor products. -/
theorem μ_comp_productIso (p p' : A₁ × B₁) (q q' : A₂ × B₂) :
    μ U ((P.functor ⋙ DrinfeldCenter.forget P.carrier).obj p,
          (P'.functor ⋙ DrinfeldCenter.forget P'.carrier).obj q)
        ((P.functor ⋙ DrinfeldCenter.forget P.carrier).obj p',
          (P'.functor ⋙ DrinfeldCenter.forget P'.carrier).obj q') ≫
        U.map (Prod.mkHom (μ (P.functor ⋙ DrinfeldCenter.forget P.carrier) p p')
          (μ (P'.functor ⋙ DrinfeldCenter.forget P'.carrier) q q')) ≫
          (productIso hU e e').hom.app (p ⊗ p', q ⊗ q') =
      ((productIso hU e e').hom.app (p, q) ⊗ₘ (productIso hU e e').hom.app (p', q')) ≫
        μ ((L.prod R ⋙ tensor (DrinfeldCenter E)) ⋙ DrinfeldCenter.forget E)
            (S.obj (p.1, q.1), T.obj (p.2, q.2)) (S.obj (p'.1, q'.1), T.obj (p'.2, q'.2)) ≫
          ((L.prod R ⋙ tensor (DrinfeldCenter E)) ⋙ DrinfeldCenter.forget E).map
            (Prod.mkHom (μ S (p.1, q.1) (p'.1, q'.1)) (μ T (p.2, q.2) (p'.2, q'.2))) := by
  let _ : BraidedCategory (A₁ × A₂) :=
    @pairBraiding A₁ _ _ (reverseBraiding A₁) A₂ _ _ (reverseBraiding A₂)
  let _ : BraidedCategory (B₁ × B₂) := pairBraiding
  have h := congrArg (DrinfeldCenter.forget E).map
    (glueIso_tensor e e' (isProdBraided_pairCentral hU) ((p.1, q.1), (p.2, q.2))
      ((p'.1, q'.1), (p'.2, q'.2)))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (congrArg (fun t => (DrinfeldCenter.forget E).map
      (t ≫ (glueIso e e').hom.app (((p.1, q.1), (p.2, q.2)) ⊗ ((p'.1, q'.1), (p'.2, q'.2)))))
        (μ_exchange_comp P.functor P'.functor (DrinfeldCenter.pairFunctor hU)
          ((p.1, q.1), (p.2, q.2)) ((p'.1, q'.1), (p'.2, q'.2)))).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => (μ U _ _ ≫ U.map t) ≫ _)
      (Prod.ext (Category.id_comp _) (Category.id_comp _)))
  · exact congrArg (fun t => _ ≫ t ≫ _) (Category.id_comp _).symm

/-- The isomorphism is monoidal. -/
theorem isMonoidal_productIso : NatTrans.IsMonoidal (productIso hU e e').hom :=
  isMonoidal_of_pair _ (ε_comp_productIso hU e e') (μ_comp_productIso hU e e')

end Monoidal

end Product

end Central

section Bimodule

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B] {E : LinearMonoidalCat.{w, v, u} k}

/-- An additive functor from a semisimple category to the centre of a semisimple category preserves
finite colimits. -/
theorem preservesFiniteColimits_center [Preadditive A] [Linear k A] [IsLocallyFinite k A]
    [IsSemisimple A] [IsLocallyFinite k E] [IsSemisimple E] (F : A ⥤ DrinfeldCenter E)
    [F.Additive] : PreservesFiniteColimits F := by
  have : ∀ X : E, PreservesFiniteColimits (tensorRight X) := fun X =>
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have : PreservesFiniteColimits (F ⋙ DrinfeldCenter.forget E) :=
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  exact DrinfeldCenter.preservesFiniteColimits_of_comp_forget F

variable (L : A ⥤ DrinfeldCenter E) (R : B ⥤ DrinfeldCenter E)

/-- The functor `(a, b) ↦ L a ⊗ R b` is additive in `a`. -/
theorem additive_sectL_tensor [Preadditive A] [L.Additive] (b : B) :
    (Prod.sectL A b ⋙ L.prod R ⋙ tensor (DrinfeldCenter E)).Additive :=
  ⟨fun {_ _ f g} => by
    change L.map (f + g) ⊗ₘ R.map (𝟙 b) = _
    rw [L.map_add, MonoidalPreadditive.add_tensor]
    rfl⟩

/-- The functor `(a, b) ↦ L a ⊗ R b` is additive in `b`. -/
theorem additive_sectR_tensor [Preadditive B] [R.Additive] (a : A) :
    (Prod.sectR a B ⋙ L.prod R ⋙ tensor (DrinfeldCenter E)).Additive :=
  ⟨fun {_ _ f g} => by
    change L.map (𝟙 a) ⊗ₘ R.map (f + g) = _
    rw [R.map_add, MonoidalPreadditive.tensor_add]
    rfl⟩

/-- The bimodule with the functor `(a, b) ↦ L a ⊗ R b`. -/
def tensorBimodule [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
    [IsLocallyFinite k A] [IsSemisimple A] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [IsLocallyFinite k B] [IsSemisimple B] [IsLocallyFinite k E]
    [IsSemisimple E] [L.Monoidal] [L.Additive] [L.Linear k] [R.Braided] [R.Additive] [R.Linear k]
    (hL : ∀ a a' : A, μ L a a' ≫ L.map (β_ a' a).inv = (β_ (L.obj a) (L.obj a')).hom ≫ μ L a' a)
    (hLR : ∀ a b, Centralize (L.obj a) (R.obj b)) : CentralBimodule.{w, v, u} k A B where
  carrier := E
  functor := L.prod R ⋙ tensor (DrinfeldCenter E)
  preservesFiniteColimits_left b :=
    have := additive_sectL_tensor L R b
    preservesFiniteColimits_center (k := k) _
  preservesFiniteColimits_right a :=
    have := additive_sectR_tensor L R a
    preservesFiniteColimits_center (k := k) _
  additive_left := additive_sectL_tensor L R
  linear_left b := ⟨fun f r => by
    change L.map (r • f) ⊗ₘ R.map (𝟙 b) = r • (L.map f ⊗ₘ R.map (𝟙 b))
    rw [L.map_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, ← MonoidalCategory.tensorHom_def]⟩
  additive_right := additive_sectR_tensor L R
  linear_right a := ⟨fun f r => by
    change L.map (𝟙 a) ⊗ₘ R.map (r • f) = r • (L.map (𝟙 a) ⊗ₘ R.map f)
    rw [R.map_smul, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, ← MonoidalCategory.tensorHom_def]⟩
  isProdBraided :=
    @isProdBraided_prod_comp_tensor (DrinfeldCenter E) _ _ _ A _ _ (reverseBraiding A) B _ _ _ L R
      (@Functor.Braided.mk A _ _ (reverseBraiding A) _ _ _ _ L _ hL) _ hLR

end Bimodule

section Exists

variable {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁] [MonoidalCategory A₁]
  [BraidedCategory A₁]
  {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂] [MonoidalCategory A₂]
  [BraidedCategory A₂]
  {B₁ : Type u} [Category.{v} B₁] [Preadditive B₁] [Linear k B₁] [MonoidalCategory B₁]
  [BraidedCategory B₁]
  {B₂ : Type u} [Category.{v} B₂] [Preadditive B₂] [Linear k B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A] [IsLocallyFinite k A]
  [IsSemisimple A]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B] [IsLocallyFinite k B]
  [IsSemisimple B]

/-- **Products of monoidal bimodules exist.** A semisimple Deligne product of the carriers of `P`
and `P'` is the carrier of a bimodule with `φ_P (a, b) ⊠ φ_P' (a', b')` as the value at
`(a ⊠ a', b ⊠ b')`. -/
theorem exists_productBimodule {S : A₁ × A₂ ⥤ A} [S.Monoidal] (hS : IsDeligneProduct k S)
    (bS : IsProdBraided S) {T : B₁ × B₂ ⥤ B} [T.Monoidal] (hT : IsDeligneProduct k T)
    (bT : IsProdBraided T) (P : CentralBimodule.{w, v, u} k A₁ B₁)
    (P' : CentralBimodule.{w, v, u} k A₂ B₂) {E : LinearMonoidalCat.{w, v, u} k}
    [IsLocallyFinite k E] [IsSemisimple E] {U : P.carrier × P'.carrier ⥤ E} [m : U.Monoidal]
    (hU : IsDeligneProduct k U) :
    ∃ (Q : CentralBimodule.{w, v, u} k A B) (V : P.carrier × P'.carrier ⥤ Q.carrier)
      (_ : V.Monoidal) (_ : IsDeligneProduct k V)
      (θ : (P.functor ⋙ DrinfeldCenter.forget P.carrier).prod
          (P'.functor ⋙ DrinfeldCenter.forget P'.carrier) ⋙ V ≅
        ((CategoryTheory.Prod.fst A₁ B₁).prod (CategoryTheory.Prod.fst A₂ B₂) ⋙ S).prod'
            ((CategoryTheory.Prod.snd A₁ B₁).prod (CategoryTheory.Prod.snd A₂ B₂) ⋙ T) ⋙
          Q.functor ⋙ DrinfeldCenter.forget Q.carrier),
      NatTrans.IsMonoidal θ.hom ∧
        ∀ (p : A₁ × B₁) (p' : A₂ × B₂) (x : P.carrier) (x' : P'.carrier),
          θ.hom.app (p, p') ▷ V.obj (x, x') ≫
              (DrinfeldCenter.halfBraiding
                (Q.functor.obj (S.obj (p.1, p'.1), T.obj (p.2, p'.2))) (V.obj (x, x'))).hom =
            μ V ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
                (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) (x, x') ≫
              V.map (Prod.mkHom (DrinfeldCenter.halfBraiding (P.functor.obj p) x).hom
                (DrinfeldCenter.halfBraiding (P'.functor.obj p') x').hom) ≫
                δ V (x, x') ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj p),
                  (DrinfeldCenter.forget P'.carrier).obj (P'.functor.obj p')) ≫
                  V.obj (x, x') ◁ θ.hom.app (p, p') := by
  obtain ⟨L, _, _, _, e, _, hL⟩ := exists_left (P := P) (P' := P') hU hS bS
  obtain ⟨R, _, _, _, e', _⟩ := exists_right (P := P) (P' := P') hU hT bT
  exact ⟨tensorBimodule L R hL (centralize_extension hU hS hT e e'), U, m, hU,
    productIso hU e e', isMonoidal_productIso hU e e', productIso_halfBraiding hU e e'⟩

end Exists

end FurtherTheorems.SymmetricCentre
