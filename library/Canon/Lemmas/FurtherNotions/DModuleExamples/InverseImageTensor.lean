import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced
import Canon.Lemmas.FurtherNotions.DModuleExamples.TensorAssociator
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.PairTor

/-!
# Inverse images of derived tensor products of D-modules

On smooth schemes over a field of characteristic zero, a complex of D-modules bounded above with
terms flat over the functions computes the derived inverse image, and so does the tensor product of
two such complexes. So the derived tensor product commutes with inverse images.

## Main results

* `ClassicalLanglands.InverseImageTensor.nonempty_derivedInverseImage_derivedTensorProduct`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex LanglandsSatake SatakePackage.LanglandsSatake

/-- A functor commutes with functors of pairs at objects isomorphic to ones at which it does. -/
theorem CategoryTheory.Functor.nonempty_exchange_of_iso {D D' : Type*} [Category* D]
    [Category* D'] (T : D × D ⥤ D) (T' : D' × D' ⥤ D') (G : D ⥤ D') {M N K L KL : D}
    {K' L' A B : D'} (eK : M ≅ K) (eL : N ≅ L) (e₁ : T.obj (K, L) ≅ KL) (e₂ : G.obj KL ≅ A)
    (e₃ : T'.obj (K', L') ≅ B) (e₄ : G.obj K ≅ K') (e₅ : G.obj L ≅ L') (e : A ≅ B) :
    Nonempty (G.obj (T.obj (M, N)) ≅ T'.obj (G.obj M, G.obj N)) :=
  ⟨G.mapIso (T.mapIso (Iso.prod eK eL) ≪≫ e₁) ≪≫ e₂ ≪≫ e ≪≫ e₃.symm ≪≫
    (T'.mapIso (Iso.prod (G.mapIso eK ≪≫ e₄) (G.mapIso eL ≪≫ e₅))).symm⟩

namespace ClassicalLanglands.InverseImageTensor

open TensorAssociator

section Transport

variable {C : Type*} [Category* C]

private theorem iso_comp_id {A B T : C} (e : A ≅ B) {i : B ⟶ T} {r : T ⟶ B}
    (h : i ≫ r = 𝟙 B) : (e.hom ≫ i) ≫ r ≫ e.inv = 𝟙 A := by
  simp [reassoc_of% h]

private theorem iso_comp_cancel {A B T T' : C} (e : A ≅ B) (r : T ⟶ B) (i : B ⟶ T') :
    (r ≫ e.inv) ≫ e.hom ≫ i = r ≫ i := by
  simp

private theorem comp_comp_zero [Preadditive C] {A B T B' A' : C} (x : A ⟶ B) (y : B' ⟶ A')
    {i : B ⟶ T} {r : T ⟶ B'} (h : i ≫ r = 0) : (x ≫ i) ≫ r ≫ y = 0 := by
  simp [reassoc_of% h]

private theorem comp_differential [Preadditive C] {A A₁ A₂ B B₁ B₂ T T' : C} (x : A ⟶ B)
    (x₁ : A₁ ⟶ B₁) (x₂ : A₂ ⟶ B₂) {i : B ⟶ T} {d : T ⟶ T'} {i₁ : B₁ ⟶ T'} {i₂ : B₂ ⟶ T'}
    {a₁ : A ⟶ A₁} {a₂ : A ⟶ A₂} {b₁ : B ⟶ B₁} {b₂ : B ⟶ B₂} {s : ℤˣ}
    (h : i ≫ d = b₁ ≫ i₁ + s • (b₂ ≫ i₂)) (h₁ : a₁ ≫ x₁ = x ≫ b₁) (h₂ : a₂ ≫ x₂ = x ≫ b₂) :
    (x ≫ i) ≫ d = a₁ ≫ x₁ ≫ i₁ + s • (a₂ ≫ x₂ ≫ i₂) := by
  rw [Category.assoc, h, Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]
  first
    | rw [Linear.comp_units_smul]
    | simp [Units.smul_def]

private theorem inv_naturality {D : Type*} [Category* D] {T : C × C ⥤ C} {T' : D × D ⥤ D}
    {G : C ⥤ D} (e : T ⋙ G ≅ G.prod G ⋙ T') {P Q : C × C} (φ : P ⟶ Q)
    {t : T.obj P ⟶ T.obj Q} {t' : T'.obj ((G.prod G).obj P) ⟶ T'.obj ((G.prod G).obj Q)}
    (ht : T.map φ = t) (ht' : T'.map ((G.prod G).map φ) = t') :
    t' ≫ e.inv.app Q = e.inv.app P ≫ G.map t := by
  subst ht
  subst ht'
  exact e.inv.naturality φ

/-- A functor commuting with functors of two variables carries splittings to splittings. -/
private def exchangeSplitting [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
    {F : C ⥤ C ⥤ C} {F' : D ⥤ D ⥤ D} {K L T : CochainComplex C ℤ}
    (S₀ : CochainComplex.TotalSplitting F K L T) (G : C ⥤ D) [G.Additive]
    (i : ∀ M N : C, (F'.obj (G.obj M)).obj (G.obj N) ⟶ G.obj ((F.obj M).obj N))
    (r : ∀ M N : C, G.obj ((F.obj M).obj N) ⟶ (F'.obj (G.obj M)).obj (G.obj N))
    (hir : ∀ M N : C, i M N ≫ r M N = 𝟙 _) (hri : ∀ M N : C, r M N ≫ i M N = 𝟙 _)
    (hleft : ∀ {M M' : C} (f : M ⟶ M') (N : C),
      (F'.map (G.map f)).app (G.obj N) ≫ i M' N = i M N ≫ G.map ((F.map f).app N))
    (hright : ∀ (M : C) {N N' : C} (f : N ⟶ N'),
      (F'.obj (G.obj M)).map (G.map f) ≫ i M N' = i M N ≫ G.map ((F.obj M).map f)) :
    CochainComplex.TotalSplitting F' ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) :=
  let S := S₀.map G
  let E (p q : ℤ) : (F'.obj (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X p)).obj
      (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).X q) ≅
        G.obj ((F.obj (K.X p)).obj (L.X q)) :=
    ⟨i (K.X p) (L.X q), r (K.X p) (L.X q), hir (K.X p) (L.X q), hri (K.X p) (L.X q)⟩
  { ι := fun {p q _} h => (E p q).hom ≫ S.ι h
    π := fun {p q _} h => S.π h ≫ (E p q).inv
    ι_π := fun {p q _} h => iso_comp_id (E p q) (S.ι_π h)
    ι_π_of_ne := fun {p q p' q' _} h h' hp =>
      comp_comp_zero (E p q).hom (E p' q').inv (S.ι_π_of_ne h h' hp)
    support := S.support
    sum_π_ι := fun n => by
      refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (S.sum_π_ι n)
      exact iso_comp_cancel (E p _) _ _
    ι_d := fun {p q _} h =>
      comp_differential (E p q).hom (E (p + 1) q).hom (E p (q + 1)).hom (S.ι_d h)
        (hleft (K.d p (p + 1)) (L.X q))
        (hright (K.X p) (L.d q (q + 1))) }

end Transport

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (g : Z ⟶ X)

section Flat

variable (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- A module flat over the functions has no higher Tor with the transfer bimodule. -/
theorem isTorAcyclicAt_transferBimodule_of_flat (z : Z.left)
    (h : Module.Flat (X.left.presheaf.stalk (g.left z))
      ↑(TopCat.Presheaf.stalk M.val.presheaf (g.left z))) :
    (transferBimodule g).IsTorAcyclicAt z
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj (g.left z)).obj M.val) := by
  obtain ⟨V, hxV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := X) (g.left z)
  let _ := stalkPullbackModule g z
  exact (transferBimodule g).isTorAcyclicAt_of_isInducedRight
    (isInducedRight_transferStalk g hV c hxV) _ h

/-- The inverse image of a module flat over the functions is flat over the functions. -/
theorem flat_stalk_transferPullback (z : Z.left)
    (h : Module.Flat (X.left.presheaf.stalk (g.left z))
      ↑(TopCat.Presheaf.stalk M.val.presheaf (g.left z))) :
    Module.Flat (Z.left.presheaf.stalk z)
      ↑(TopCat.Presheaf.stalk (transferPullback g M).val.presheaf z) := by
  let := (g.left.stalkMap z).hom.toAlgebra
  obtain ⟨e, -⟩ := exists_transferStalkEquiv g z
  exact Module.Flat.of_linearEquiv (e M).symm

/-- The tensor product over the functions of flat modules is flat. -/
theorem flat_stalk_tensorOverFunctions (x : X.left)
    (hM : Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk M.val.presheaf x))
    (hN : Module.Flat (X.left.presheaf.stalk x) ↑(TopCat.Presheaf.stalk N.val.presheaf x)) :
    Module.Flat (X.left.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk (tensorOverFunctions M N).val.presheaf x) := by
  obtain ⟨e⟩ := exists_stalkTensorEquiv M N x
  exact Module.Flat.of_linearEquiv e.symm

end Flat

private theorem tensorModules_map_left
    {M M' N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ M') {i : N ⟶ N}
    (hi : i = 𝟙 N) :
    (tensorModules X).map (⟨f, i⟩ : (M, N) ⟶ (M', N)) = ((tensorFunctor X).map f).app N := by
  subst hi
  first
    | rfl
    | exact (congrArg (((tensorFunctor X).map f).app N ≫ ·)
        (((tensorFunctor X).obj M').map_id N)).trans (Category.comp_id _)
    | simp [tensorModules, tensorFunctor]

private theorem tensorModules_map_right
    {M N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : N ⟶ N') {i : M ⟶ M}
    (hi : i = 𝟙 M) :
    (tensorModules X).map (⟨i, f⟩ : (M, N) ⟶ (M, N')) = ((tensorFunctor X).obj M).map f := by
  subst hi
  first
    | rfl
    | exact (congrArg (· ≫ ((tensorFunctor X).obj M).map f)
        (congrArg (NatTrans.app · N) ((tensorFunctor X).map_id M))).trans (Category.id_comp _)
    | simp [tensorModules, tensorFunctor]

private theorem pullback_map_left [Smooth Z.hom]
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ M')
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor Z).map ((modulePullback g).map f)).app ((modulePullback g).obj N) ≫
        (tensorModulesPullbackIso g).inv.app (M', N) =
      (tensorModulesPullbackIso g).inv.app (M, N) ≫
        (modulePullback g).map (((tensorFunctor X).map f).app N) :=
  inv_naturality (tensorModulesPullbackIso g) (⟨f, 𝟙 N⟩ : (M, N) ⟶ (M', N))
    (tensorModules_map_left f rfl)
    (tensorModules_map_left ((modulePullback g).map f) ((modulePullback g).map_id N))

private theorem pullback_map_right [Smooth Z.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : N ⟶ N') :
    ((tensorFunctor Z).obj ((modulePullback g).obj M)).map ((modulePullback g).map f) ≫
        (tensorModulesPullbackIso g).inv.app (M, N') =
      (tensorModulesPullbackIso g).inv.app (M, N) ≫
        (modulePullback g).map (((tensorFunctor X).obj M).map f) :=
  inv_naturality (tensorModulesPullbackIso g) (⟨𝟙 M, f⟩ : (M, N) ⟶ (M, N'))
    (tensorModules_map_right f rfl)
    (tensorModules_map_right ((modulePullback g).map f) ((modulePullback g).map_id M))

variable (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

/-- The inverse image of a complex, in each degree. -/
abbrev pullbackComplex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ :=
  ((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The tensor product of two complexes over the functions. -/
abbrev tensorComplex : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  ((bidifferentialBimodule X).sheafTensorOnSheaves.mapHomologicalComplex
    (ComplexShape.up ℤ)).obj ((externalTensor X).obj (K, L))

variable {b b' : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) (hL : ∀ q, b' < q → IsZero (L.X q))

/-- The inverse image of the tensor product of two complexes is that of their inverse images. -/
def pullbackSplitting [Smooth Z.hom] : CochainComplex.TotalSplitting (tensorFunctor Z)
    (pullbackComplex g K) (pullbackComplex g L) (pullbackComplex g (tensorComplex K L)) :=
  exchangeSplitting (tensorSplitting K L hK hL) (modulePullback g)
    (fun M N => (tensorModulesPullbackIso g).inv.app (M, N))
    (fun M N => (tensorModulesPullbackIso g).hom.app (M, N))
    (fun M N => (tensorModulesPullbackIso g).inv_hom_id_app (M, N))
    (fun M N => (tensorModulesPullbackIso g).hom_inv_id_app (M, N))
    (fun f N => pullback_map_left g f N)
    (fun M _ _ f => pullback_map_right g M f)

variable {K L}

/-- The inverse image of a complex with flat terms, in each degree, has flat terms. -/
theorem hasFlatTerms_pullbackComplex (h : HasFlatTerms K) : HasFlatTerms (pullbackComplex g K) :=
  fun p z => flat_stalk_transferPullback g (K.X p) z (h p (g.left z))

include hK hL in
/-- The tensor product of two complexes with flat terms has no higher Tor with the transfer
bimodule. -/
theorem isTorAcyclicAt_tensorComplex (h : HasFlatTerms K) (h' : HasFlatTerms L) (n : ℤ)
    (z : Z.left) : (transferBimodule g).IsTorAcyclicAt z
      ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj (g.left z)).obj
        ((tensorComplex K L).X n).val) := fun i => by
  let G := SheafOfModules.forget (differentialOperatorSheaf X) ⋙
    DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj (g.left z) ⋙
      ((transferBimodule g).stalkTensor z).leftDerived (i + 1)
  have : G.Additive := inferInstanceAs (Functor.Additive (_ ⋙ _ ⋙ _))
  refine ((tensorSplitting K L hK hL).map G).isZero (n := n) fun p q _ => ?_
  exact isTorAcyclicAt_transferBimodule_of_flat g (tensorOverFunctions (K.X p) (L.X q)) z
    (flat_stalk_tensorOverFunctions _ _ _ (h p _) (h' q _)) i

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

include hK in
/-- A complex bounded above with flat terms computes the derived inverse image. -/
theorem nonempty_derivedInverseImage_Q_iso (h : HasFlatTerms K) :
    Nonempty ((derivedInverseImage g).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (pullbackComplex g K)) :=
  RelativeBimodule.nonempty_derivedTensor_Q_iso (constantsHom X) (transferBimodule g) K hK
    fun p z => isTorAcyclicAt_transferBimodule_of_flat g (K.X p) z (h p (g.left z))

/-- **The derived tensor product commutes with inverse images.** -/
theorem nonempty_derivedInverseImage_derivedTensorProduct [Smooth Z.hom]
    (M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) (a b : ℤ)
    [M.IsLE a] [N.IsLE b] :
    Nonempty ((derivedInverseImage g).obj ((derivedTensorProduct X).obj (M, N)) ≅
      (derivedTensorProduct Z).obj
        ((derivedInverseImage g).obj M, (derivedInverseImage g).obj N)) := by
  obtain ⟨K, hK, fK, ⟨eK⟩⟩ := exists_flat_complex M a
  obtain ⟨L, hL, fL, ⟨eL⟩⟩ := exists_flat_complex N b
  have hK' (p : ℤ) (hp : a < p) : IsZero ((pullbackComplex g K).X p) :=
    (modulePullback g).map_isZero (hK p hp)
  have hL' (p : ℤ) (hp : b < p) : IsZero ((pullbackComplex g L).X p) :=
    (modulePullback g).map_isZero (hL p hp)
  obtain ⟨e₁⟩ := nonempty_derivedTensorProduct_Q_iso K L hK hL (Or.inl fK)
  obtain ⟨e₂⟩ := RelativeBimodule.nonempty_derivedTensor_Q_iso (constantsHom X)
    (transferBimodule g) (tensorComplex K L)
    (fun n hn => (bidifferentialBimodule X).sheafTensorOnSheaves.map_isZero
      (isZero_externalTensor_X K L hK hL n hn)) (isTorAcyclicAt_tensorComplex g hK hL fK fL)
  obtain ⟨e₃⟩ := nonempty_derivedTensorProduct_Q_iso (pullbackComplex g K) (pullbackComplex g L)
    hK' hL' (Or.inl (hasFlatTerms_pullbackComplex g fK))
  obtain ⟨e₄⟩ := nonempty_derivedInverseImage_Q_iso g hK fK
  obtain ⟨e₅⟩ := nonempty_derivedInverseImage_Q_iso g hL fL
  exact CategoryTheory.Functor.nonempty_exchange_of_iso _ _ _ eK eL e₁ e₂ e₃ e₄ e₅
    (DerivedCategory.Q.mapIso ((pullbackSplitting g K L hK hL).iso.symm ≪≫
      (tensorSplitting (pullbackComplex g K) (pullbackComplex g L) hK' hL').iso))

end ClassicalLanglands.InverseImageTensor
