import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicModules
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.BoundaryRoots

/-!
# The cohomology of the functions that vanish over a closed subscheme

Let `R` be an algebra over a ring `V` and `R → R'` a surjective homomorphism. For a weakly étale
`V`-algebra `B` the cohomology over the spectrum of `B ⊗ R` of the locally constant functions with
values in the roots of unity that vanish over the spectrum of `B ⊗ R'` is the cohomology of the
mapping cone of `J[N](B ⊗ R) → J[N](B ⊗ R')`, where `J` is a flasque resolution of the functor of
units.

## Main definitions

* `tensorAlgebraMap`: the maps `B ⊗ R → B ⊗ R'`.

## Main results

* `exists_isClassMapAt_proEtBaseChange`: the cohomology as a presheaf on the pro-étale site of the
  spectrum of `V`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory TensorProduct DerivedCategory
  StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section BaseChange

variable {D : Type*} [Category* D] {V R R' : Type u} [CommRing V] [CommRing R] [CommRing R']
  [Algebra V R] [Algebra R R'] [Algebra V R'] [IsScalarTower V R R'] {Φ : D ⥤ CommAlgCat.{u} V}
  {Φ' : D ⥤ CommAlgCat.{u} R} (φ : Φ ⟶ Φ' ⋙ restrictScalars V R)

variable (V R R') in
/-- The maps `B ⊗ R → B ⊗ R'`. -/
def tensorAlgebraMap :
    tensorRight (CommAlgCat.of V R) ⟶ tensorRight (CommAlgCat.of V R') :=
  (tensoringRight _).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom V R R'))

/-- The map from the base change to an algebra over `R`. -/
def baseChangeDesc : Φ ⋙ tensorRight (CommAlgCat.of V R) ⟶ Φ' ⋙ restrictScalars V R where
  app E := tensorDesc (φ.app E) ((restrictScalarsIso V R).inv ≫
    (restrictScalars V R).map (CommAlgCat.ofHom (Algebra.ofId R (Φ'.obj E))))
  naturality E E' f := by
    refine (whiskerRight_tensorDesc _ _ _).trans (Eq.trans ?_ (tensorDesc_comp _ _ _).symm)
    refine congr_arg₂ tensorDesc (φ.naturality f) ?_
    exact CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ((Φ'.map f).hom.commutes r).symm)

/-- The map from the base change to the base change of an algebra over `R`. -/
def baseChangeDesc' : Φ ⋙ tensorRight (CommAlgCat.of V R') ⟶
    Φ' ⋙ tensorRight (CommAlgCat.of R R') ⋙ restrictScalars V R where
  app E := tensorDesc (φ.app E ≫ (restrictScalars V R).map
      ((FunctorComplex.toTensorRight (.of R R')).app (Φ'.obj E)))
    ((restrictScalarsIso R R').inv ≫ (restrictScalars V R).map
      (CommAlgCat.ofHom Algebra.TensorProduct.includeRight))
  naturality E E' f := by
    refine (whiskerRight_tensorDesc _ _ _).trans (Eq.trans ?_ (tensorDesc_comp _ _ _).symm)
    refine congr_arg₂ tensorDesc ?_ ?_
    · rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc]
      exact congr_arg (φ.app E ≫ ·) (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
        ConcreteCategory.congr_hom ((FunctorComplex.toTensorRight (.of R R')).naturality (Φ'.map f))
          (x : Φ'.obj E)))
    · refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
      exact congr_arg (· ⊗ₜ[R] r) (map_one (Φ'.map f).hom).symm

/-- The two maps are compatible. -/
lemma tensorAlgebraMap_comp_baseChangeDesc' (E : D) :
    (tensorAlgebraMap V R R').app (Φ.obj E) ≫ (baseChangeDesc' φ (R' := R')).app E =
      (baseChangeDesc φ).app E ≫ (restrictScalars V R).map
        ((FunctorComplex.toTensorRight (.of R R')).app (Φ'.obj E)) := by
  refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun x r ↦ ?_)
  let y : Φ'.obj E := φ.app E x
  have h : (y ⊗ₜ 1 * 1 ⊗ₜ algebraMap R R' r : Φ'.obj E ⊗[R] R') = (y * algebraMap R _ r) ⊗ₜ 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_comm y, ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  exact h

variable {φ} {E : D} (h : IsPushout (CommRingCat.ofHom (algebraMap V (Φ.obj E)))
  (CommRingCat.ofHom (algebraMap V R)) (CommRingCat.ofHom (φ.app E).hom.toRingHom)
  (CommRingCat.ofHom (algebraMap R (Φ'.obj E))))

include h

/-- The map from the base change is an isomorphism for cocartesian squares. -/
lemma isIso_baseChangeDesc : IsIso ((baseChangeDesc φ).app E) :=
  isIso_tensorDesc h

/-- The map from the base change to `R'` is an isomorphism for cocartesian squares. -/
lemma isIso_baseChangeDesc' : IsIso ((baseChangeDesc' φ (R' := R')).app E) := by
  refine isIso_tensorDesc ?_
  have h' := h.paste_vert (CommRingCat.isPushout_tensorProduct R (Φ'.obj E) R')
  rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq V R R'] at h'
  exact h'

omit h

variable (φ R') (G : FunctorComplex.{u} (CommAlgCat.{u} V))

/-- The map of the mapping cones for the base change. -/
def coneBaseChange (n : ℤ) : Φ ⋙ (G.cone (tensorAlgebraMap V R R')).X n ⟶
    Φ' ⋙ ((G.restrictScalars R).cone (FunctorComplex.toTensorRight (.of R R'))).X n where
  app E := AddCommGrpCat.ofHom ((G.map (n + 1) ((baseChangeDesc φ).app E)).prodMap
    (G.map n ((baseChangeDesc' φ (R' := R')).app E)))
  naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ Prod.ext
    (ConcreteCategory.congr_hom
      ((Functor.whiskerRight (baseChangeDesc φ) (G.X (n + 1))).naturality f) x.1)
    (ConcreteCategory.congr_hom
      ((Functor.whiskerRight (baseChangeDesc' φ (R' := R')) (G.X n)).naturality f) x.2)

/-- The map of the mapping cones commutes with the differentials. -/
lemma coneBaseChange_comp (n : ℤ) : coneBaseChange R' φ G n ≫ Functor.whiskerLeft Φ'
    (((G.restrictScalars R).cone (FunctorComplex.toTensorRight (.of R R'))).differential n) =
      Functor.whiskerLeft Φ ((G.cone (tensorAlgebraMap V R R')).differential n) ≫
        coneBaseChange R' φ G (n + 1) := by
  refine NatTrans.ext <| funext fun E ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    Prod.ext ?_ ?_
  · exact G.d_map (n + 1) ((baseChangeDesc φ).app E) x.1
  · refine Eq.trans ?_ (map_sub (G.map (n + 1) ((baseChangeDesc' φ (R' := R')).app E)) _ _).symm
    refine congr_arg₂ (· - ·) ?_ (G.d_map n ((baseChangeDesc' φ (R' := R')).app E) x.2)
    refine (G.map_comp (n + 1) ((baseChangeDesc φ).app E) _ x.1).symm.trans
      (Eq.trans ?_ (G.map_comp (n + 1) ((tensorAlgebraMap V R R').app (Φ.obj E)) _ x.1))
    exact congr_arg (fun f ↦ G.map (n + 1) f x.1) (tensorAlgebraMap_comp_baseChangeDesc' φ E).symm

variable {φ}

include h in
/-- For cocartesian squares the map of the mapping cones is bijective. -/
lemma bijective_coneBaseChange (n : ℤ) : Function.Bijective ((coneBaseChange R' φ G n).app E) := by
  have := isIso_baseChangeDesc h
  have := isIso_baseChangeDesc' h (R' := R')
  exact ((ConcreteCategory.isIso_iff_bijective ((G.X (n + 1)).map ((baseChangeDesc φ).app E))).1
    inferInstance).prodMap ((ConcreteCategory.isIso_iff_bijective
      ((G.X n).map ((baseChangeDesc' φ (R' := R')).app E))).1 inferInstance)

end BaseChange

attribute [local instance] HasDerivedCategory.standard

variable {V R R' : Type u} [CommRing V] [CommRing R] [CommRing R'] [Algebra V R] [Algebra R R']
  [Algebra V R'] [IsScalarTower V R R'] (J : UnitsResolution.{u, u} V) {N : ℕ} [NeZero N]
  {k : Type*} [Field k] (hk : (primitiveRoots N k).Nonempty) (κ : k →+* R) {M : Type}
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
  (l : Additive (rootsOfUnity N k) ≃+ M) (hR' : Function.Surjective (algebraMap R R'))
  (hN : IsUnit (N : R))

include hk κ l hR' hN in
/-- The cohomology of the functions that vanish over the spectrum of `R'`, as a presheaf on the
pro-étale site of the spectrum of `V`. -/
theorem exists_isClassMapAt_proEtBaseChange {n m : ℤ} (h : 1 + (n + 1) = m) :
    ∃ γ : specFunctions V ⋙ cocycles ((J.torsionComplex N).cone (tensorAlgebraMap V R R')) (n + 1) ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ (proEtBaseChange (specAlgebraMap R V)).op ⋙
        (abelianCohomology (Spec (.of R)) m).obj ((Plus.singleFunctor _ 0).obj
          (vanishingSheaf (Set.range (PrimeSpectrum.comap (algebraMap R R'))) M)),
      ∀ U : (Spec (.of V)).ProEt, IsAffine U.left → IsClassMapAt γ (op U) := by
  obtain ⟨γ, hγ⟩ := exists_isClassMapAt_boundaryComplex J (R' := .of R R') hk κ l hR' hN h
  refine ⟨Functor.whiskerRight (cocyclesMap (n + 1)
    (coneBaseChange_comp R' (functionsBaseChange R V) (J.torsionComplex N)))
      AddCommGrpCat.uliftFunctor.{u + 1, u} ≫
      Functor.whiskerLeft (proEtBaseChange (specAlgebraMap R V)).op γ, fun U hU ↦ ?_⟩
  have h := hγ _ (isAffine_proEtBaseChange (specAlgebraMap R V) hU)
  exact IsClassMapAt.cocyclesMap_comp _ ⟨h.surjective, h.eq_zero_iff⟩ fun n ↦
    bijective_coneBaseChange R' (isPushout_functionsBaseChange hU) _ n

end ComparisonTheorems.GeometricCanonicalBasis
