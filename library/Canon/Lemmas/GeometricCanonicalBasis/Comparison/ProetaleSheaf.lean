import Canon.Lemmas.GeometricCanonicalBasis.Comparison.FunctionPresheaf

/-!
# Functors on rings as sheaves on the pro-étale site

A functor `F` from commutative rings to abelian groups gives a sheaf on the pro-étale site of a
scheme. If `F` satisfies weakly étale descent, then the sections of this sheaf over an affine
object `U` are `F(Γ(U))`, and its Čech complexes for affine covers are exact. The same is true for
functors on algebras over a ring `k` if the functions on the scheme form a `k`-algebra.

## Main definitions

* `IsAdditive`: presheaves that take finite disjoint unions of affine objects to products.
* `algebraSheaf`, `functionSheaf`: the sheaf that a functor on algebras or on rings gives.

## Main results

* `bijective_app_of_isLocallySurjective`: an additive presheaf with exact Čech complexes agrees on
  affine objects with its sheaf.
* `bijective_toAlgebraSheaf_app`, `bijective_toFunctionSheaf_app`: the sections over affine objects.
* `isCechAcyclic_algebraSheaf`, `isCechAcyclic_functionSheaf`: the Čech complexes of affine covers
  are exact.
-/

universe w u v

open CategoryTheory Limits Opposite AlgebraicGeometry StatementNotions.EtaleCohomology.FunctorComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Lift

variable {D : Type*} [Category* D] {T : D ⥤ D} {η : 𝟭 D ⟶ T} {P : D ⥤ AddCommGrpCat.{v}} {E : D}

/-- The differentials of the Amitsur complex do not depend on the universe. -/
lemma down_amitsur (P : D ⥤ AddCommGrpCat.{v}) (q : ℕ)
    (x : (P ⋙ AddCommGrpCat.uliftFunctor.{w}).obj (power T E q)) :
    ULift.down (amitsur η q (P ⋙ AddCommGrpCat.uliftFunctor.{w}) E x) =
      amitsur η q P E (ULift.down x) := by
  induction q generalizing P with
  | zero => rfl
  | succ q ih =>
    exact congr_arg (P.map (toObj η (power T E (q + 1))) (ULift.down x) - ·) (ih (T ⋙ P) x)

/-- Exactness of the Amitsur complex does not depend on the universe. -/
lemma IsAmitsurExact.ulift (h : IsAmitsurExact η P E) :
    IsAmitsurExact η (P ⋙ AddCommGrpCat.uliftFunctor.{w}) E where
  injective _ _ hxy := ULift.down_injective (h.injective (congr_arg ULift.down hxy))
  exists_eq q y hy := by
    obtain ⟨x, hx⟩ := h.exists_eq q (ULift.down y)
      ((down_amitsur P (q + 1) y).symm.trans (congr_arg ULift.down hy))
    exact ⟨ULift.up x, ULift.down_injective ((down_amitsur P q _).trans hx)⟩

end Lift

section Products

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}}
  (hF : HasWeaklyEtaleDescent F)

include hF

/-- Weakly étale descent does not depend on the universe of the values. -/
theorem HasWeaklyEtaleDescent.ulift :
    HasWeaklyEtaleDescent (F ⋙ AddCommGrpCat.uliftFunctor.{w}) where
  bijective_prod R S _ _ _ _ :=
    ((Equiv.ulift.symm.bijective.prodMap Equiv.ulift.symm.bijective).comp
      (hF.bijective_prod R S)).comp Equiv.ulift.bijective
  isAmitsurExact A B _ _ _ _ _ _ := (hF.isAmitsurExact A B).ulift

/-- A functor with weakly étale descent takes the zero ring to the zero group. -/
theorem HasWeaklyEtaleDescent.subsingleton (R : CommAlgCat.{u} k) [Subsingleton R] :
    Subsingleton (F.obj R) := by
  refine ⟨fun x y ↦ ?_⟩
  let p : CommAlgCat.of k (R × R) ⟶ R := CommAlgCat.ofHom (AlgHom.fst k R R)
  let q : CommAlgCat.of k (R × R) ⟶ R := CommAlgCat.ofHom (AlgHom.snd k R R)
  have hpq : p = q := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := (hF.bijective_prod R R).2 (x, y)
  have hx : F.map p z = x := congr_arg Prod.fst hz
  have hy : F.map q z = y := congr_arg Prod.snd hz
  rw [← hx, ← hy, hpq]

/-- A functor with weakly étale descent takes finite products to products. -/
theorem HasWeaklyEtaleDescent.bijective_pi {n : ℕ} {R : CommAlgCat.{u} k}
    {A : Fin n → CommAlgCat.{u} k} {π : ∀ i, R ⟶ A i}
    (h : Function.Bijective fun (x : R) i ↦ π i x) :
    Function.Bijective fun (x : F.obj R) i ↦ F.map (π i) x := by
  induction n generalizing R with
  | zero =>
    have : Subsingleton R := h.1.subsingleton
    have := hF.subsingleton R
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let B : CommAlgCat.{u} k := .of k (∀ i : Fin n, A i.succ)
    let p (i : Fin n) : B ⟶ A i.succ := CommAlgCat.ofHom (Pi.evalAlgHom k _ i)
    have hB := ih (π := p) Function.bijective_id
    let f : R →ₐ[k] A 0 × B := (π 0).hom.prod (AlgHom.pi fun i ↦ (π i.succ).hom)
    have hf : Function.Bijective f := by
      have h1 : (Fin.consEquiv fun i ↦ (A i : Type u)) ∘ f = fun x i ↦ π i x := by
        ext x i
        cases i using Fin.cases <;> rfl
      rw [← h1] at h
      exact (Equiv.comp_bijective f _).1 h
    let e : R ≅ .of k (A 0 × B) := CommAlgCat.isoMk (AlgEquiv.ofBijective f hf)
    have he : Function.Bijective (F.map e.hom) :=
      (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
    have h1 := (Equiv.bijective (Fin.consEquiv fun i ↦ (F.obj (A i) : Type v))).comp
      ((Function.bijective_id.prodMap hB).comp ((hF.bijective_prod (A 0) B).comp he))
    have h2 : e.hom ≫ CommAlgCat.ofHom (AlgHom.fst k (A 0) B) = π 0 := rfl
    have h3 (i : Fin n) : e.hom ≫ CommAlgCat.ofHom (AlgHom.snd k (A 0) B) ≫ p i = π i.succ := rfl
    convert h1 using 1
    ext x i
    cases i using Fin.cases with
    | zero => exact ConcreteCategory.congr_hom ((congr_arg F.map h2.symm).trans (F.map_comp _ _)) x
    | succ i =>
      have h4 : F.map (π i.succ) = F.map e.hom ≫ F.map (CommAlgCat.ofHom (AlgHom.snd k (A 0) B)) ≫
          F.map (p i) := by
        rw [← F.map_comp, ← F.map_comp, h3]
      exact ConcreteCategory.congr_hom h4 x

end Products

/-- The functions on a finite disjoint union are the families of functions. -/
theorem bijective_appTop_sigmaι {n : ℕ} (V : Fin n → Scheme.{u}) :
    Function.Bijective fun (x : Γ(∐ V, ⊤)) i ↦ (Sigma.ι V i).appTop x := by
  have : PreservesColimitsOfSize.{0, 0} Scheme.Γ.rightOp.{u} :=
    (ΓSpec.adjunction.{u}).leftAdjoint_preservesColimits
  have h := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves (forget CommRingCat.{u})
    (isLimitConeLeftOpOfCocone _ (isColimitOfPreserves Scheme.Γ.rightOp (coproductIsCoproduct V)))⟩
  refine (Function.bijective_iff_existsUnique _).2 fun s ↦ ?_
  obtain ⟨x, hx, hx'⟩ := h (fun i ↦ s i.unop.as) fun {i j} f ↦ by
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain rfl : j = i := Discrete.eq_of_hom f.unop
    obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id
      ((Discrete.functor V ⋙ Scheme.Γ.rightOp).leftOp ⋙ forget CommRingCat) (op ⟨j⟩)) (s j)
  exact ⟨x, funext fun i ↦ hx (op ⟨i⟩), fun y hy ↦ hx' y fun i ↦ congr_fun hy i.unop.as⟩

variable {X : Scheme.{u}}

/-- A presheaf that takes finite disjoint unions of affine objects to products. -/
def IsAdditive (P : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : Prop :=
  ∀ ⦃n : ℕ⦄ (V : Fin n → X.ProEt), (∀ i, IsAffine (V i).left) →
    Function.Bijective fun (x : P.obj (op (disjointUnion V))) i ↦ P.map (disjointUnionι V i).op x

section Sheafification

variable {P G : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (α : P ⟶ G)
  [Presheaf.IsLocallyInjective (Scheme.ProEt.topology X) α] {U : X.ProEt}
  (hP : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X) P) (hP' : IsAdditive P)
  (hU : IsAffine U.left)

include hP hP' hU

/-- A locally injective map from an additive presheaf with exact Čech complexes is injective on
affine objects. -/
theorem injective_app_of_isLocallyInjective : Function.Injective (α.app (op U)) := by
  intro x y hxy
  obtain ⟨n, V, f, hV, hf, _⟩ := exists_affine_refinement hU
    (Presheaf.equalizerSieve_mem (Scheme.ProEt.topology X) α x y hxy)
  have h := generate_singleton_mem (disjointUnionDesc V f) hU (isAffine_disjointUnion hV)
  refine (hP _ hU (isAffine_disjointUnion hV) h).injective ?_
  rw [map_toObj_toFibreProduct, map_toObj_toFibreProduct]
  refine congr_arg (P.map _) ((hP' V hV).1 (funext fun i ↦ ?_))
  have h1 (x : P.obj (op U)) :
      P.map (disjointUnionι V i).op (P.map (disjointUnionDesc V f).op x) = P.map (f i).op x := by
    rw [← disjointUnionι_desc V f i]
    exact (ConcreteCategory.congr_hom (P.map_comp _ _) x).symm
  exact (h1 x).trans ((hf i).trans (h1 y).symm)

/-- A locally bijective map from an additive presheaf with exact Čech complexes to a sheaf is
bijective on affine objects. -/
theorem bijective_app_of_isLocallySurjective
    [Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) α]
    (hG : Presheaf.IsSheaf (Scheme.ProEt.topology X) G) : Function.Bijective (α.app (op U)) := by
  refine ⟨injective_app_of_isLocallyInjective α hP hP' hU, fun s ↦ ?_⟩
  obtain ⟨n, V, f, hV, hf, _⟩ := exists_affine_refinement hU
    (Presheaf.imageSieve_mem (Scheme.ProEt.topology X) α s)
  choose t ht using hf
  obtain ⟨t, rfl⟩ := (hP' V hV).2 t
  let p := disjointUnionDesc V f
  have hV' := isAffine_disjointUnion hV
  have h := generate_singleton_mem p hU hV'
  have h1 : α.app _ t = G.map p.op s := by
    refine (existsUnique_disjointUnion hG fun i ↦ G.map (f i).op s).unique (fun i ↦ ?_) fun i ↦ ?_
    · rw [← NatTrans.naturality_apply]
      exact ht i
    · rw [← disjointUnionι_desc V f i, op_comp, G.map_comp]
      rfl
  refine (hP p hU hV' h).exists_app_eq (α := Functor.whiskerLeft (Over.forget U).op α) ?_
    (injective_toFibreProduct hG h _) (t := P.map (pullback.snd (𝟙 U) p).op t) ?_
  · exact injective_app_of_isLocallyInjective α hP hP'
      (isAffine_pullback _ _ hU hV' (isAffine_pullback _ _ hU hV' hU))
  · refine Eq.trans ?_ (map_toObj_toFibreProduct G p s).symm
    rw [← h1]
    exact NatTrans.naturality_apply α _ t

end Sheafification

section Algebra

variable {k : Type u} [CommRing k] (Φ : X.ProEtᵒᵖ ⥤ CommAlgCat.{u} k)

/-- The sheaves on the pro-étale site that functors on algebras give. Here `Φ` is the functor of the
functions on the objects of the site, as algebras over `k`. -/
def algebraSheaf : (CommAlgCat.{u} k ⥤ AddCommGrpCat.{u + 1}) ⥤
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  (Functor.whiskeringLeft _ _ _).obj Φ ⋙ presheafToSheaf (Scheme.ProEt.topology X) _

/-- The map from the presheaf of a functor on algebras to its sheaf. -/
def toAlgebraSheaf (F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u + 1}) :
    Φ ⋙ F ⟶ ((algebraSheaf Φ).obj F).obj :=
  toSheafify (Scheme.ProEt.topology X) _

/-- The map from the presheaf to its sheaf is natural in the functor on algebras. -/
lemma toAlgebraSheaf_naturality {F F' : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u + 1}} (φ : F ⟶ F')
    (U : X.ProEtᵒᵖ) (x : (Φ ⋙ F).obj U) : (toAlgebraSheaf Φ F').app U (φ.app (Φ.obj U) x) =
      ((algebraSheaf Φ).map φ).hom.app U ((toAlgebraSheaf Φ F).app U x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality (Scheme.ProEt.topology X) (Functor.whiskerLeft Φ φ)) U) x

variable {Φ} {F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u + 1}} (hF : HasWeaklyEtaleDescent F)
  (e : Φ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ≅
    (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ)

include hF e

/-- A functor with weakly étale descent gives a presheaf that takes disjoint unions to products. -/
theorem isAdditive_comp : IsAdditive (Φ ⋙ F) := fun _ V _ ↦ by
  refine hF.bijective_pi (π := fun i ↦ Φ.map (disjointUnionι V i).op) ?_
  have he (U : X.ProEtᵒᵖ) : Function.Bijective (e.hom.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have h := (bijective_appTop_sigmaι fun i ↦ (V i).left).comp (he (op (disjointUnion V)))
  refine ((Function.Bijective.piMap fun i ↦ he (op (V i))).of_comp_iff' _).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun x ↦ funext fun i ↦ ?_)) h
  exact (ConcreteCategory.congr_hom (e.hom.naturality (disjointUnionι V i).op) x).symm

/-- The sections over affine objects `U` of the sheaf that `F` gives are `F(Γ(U))`. -/
theorem bijective_toAlgebraSheaf_app {U : X.ProEt} (hU : IsAffine U.left) :
    Function.Bijective ((toAlgebraSheaf Φ F).app (op U)) :=
  bijective_app_of_isLocallySurjective (toSheafify (Scheme.ProEt.topology X) _)
    (isCechAcyclic_comp e hF) (isAdditive_comp hF e) hU ((algebraSheaf Φ).obj F).property

/-- The Čech complexes of affine covers of the sheaf that `F` gives are exact. -/
theorem isCechAcyclic_algebraSheaf : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X)
    ((algebraSheaf Φ).obj F).obj := fun U V p hU hV hp ↦
  have h (q : ℕ) : IsAffine (power (fibreProduct p) (op (Over.mk (𝟙 U))) q).unop.left.left := by
    induction q with
    | zero => exact hU
    | succ q ih => exact isAffine_pullback _ _ hU hV ih
  (IsAmitsurExact.iff_of_bijective (α := Functor.whiskerLeft (Over.forget U).op
    (toAlgebraSheaf Φ F)) fun q ↦ bijective_toAlgebraSheaf_app hF e (h q)).1
      (isCechAcyclic_comp e hF p hU hV hp)

end Algebra

variable (X) in
/-- The functions on the objects of the pro-étale site, as algebras over the integers. -/
abbrev intFunctions : X.ProEtᵒᵖ ⥤ CommAlgCat.{u} (ULift.{u} ℤ) :=
  (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ intAlgebra

variable (X) in
/-- The sheaves on the pro-étale site that functors on rings give. -/
def functionSheaf : (CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}) ⥤
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  algebraSheaf (intFunctions X)

variable (X) in
/-- The map from the presheaf of a functor on rings to its sheaf. -/
def toFunctionSheaf (F : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}) :
    functionPresheaf X F ⟶ ((functionSheaf X).obj F).obj :=
  toAlgebraSheaf (intFunctions X) F

/-- The map from the presheaf to its sheaf is natural in the functor on rings. -/
lemma toFunctionSheaf_naturality {F F' : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}}
    (φ : F ⟶ F') (U : X.ProEtᵒᵖ) (x : (functionPresheaf X F).obj U) :
    (toFunctionSheaf X F').app U (φ.app (intAlgebra.obj Γ(U.unop.left, ⊤)) x) =
      ((functionSheaf X).map φ).hom.app U ((toFunctionSheaf X F).app U x) :=
  toAlgebraSheaf_naturality (intFunctions X) φ U x

variable {F : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}} (hF : HasWeaklyEtaleDescent F)

include hF

/-- The sections over an affine object `U` of the sheaf that `F` gives are `F(Γ(U))`. -/
theorem bijective_toFunctionSheaf_app {U : X.ProEt} (hU : IsAffine U.left) :
    Function.Bijective ((toFunctionSheaf X F).app (op U)) :=
  bijective_toAlgebraSheaf_app (Φ := intFunctions X) hF (Iso.refl _) hU

/-- The Čech complexes of affine covers of the sheaf that `F` gives are exact. -/
theorem isCechAcyclic_functionSheaf : IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X)
    ((functionSheaf X).obj F).obj :=
  isCechAcyclic_algebraSheaf (Φ := intFunctions X) hF (Iso.refl _)

end ComparisonTheorems.GeometricCanonicalBasis
