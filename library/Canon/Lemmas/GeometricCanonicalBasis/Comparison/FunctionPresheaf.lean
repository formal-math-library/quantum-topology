import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AffineCover
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Flasque
import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale

/-!
# Functors on rings as presheaves on the pro-étale site

A functor `F` from commutative rings to abelian groups gives a presheaf `U ↦ F(Γ(U))` on the
pro-étale site of a scheme. For a map of affine objects its Čech complex is the Amitsur complex of
`F` for the map of rings, because fibre products of affine schemes are tensor products. The same is
true for functors on algebras over a ring `k` if the functions on the scheme form a `k`-algebra.

## Main definitions

* `functionAlgebra`: the functions on the objects over `U`, as algebras over the functions on `U`.
* `functionPresheaf`: the presheaf that a functor on rings gives.

## Main results

* `isCechAcyclic_comp`: if `F` satisfies weakly étale descent, then the Čech complexes of affine
  covers are exact.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory TensorProduct
  StatementNotions.EtaleCohomology StatementNotions.EtaleCohomology.FunctorComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}} (U : X.ProEt)

/-- The functions on an object over `U` are an algebra over the functions on `U`. -/
@[implicit_reducible]
def algebraFunctions (E : Over U) : Algebra Γ(U.left, ⊤) Γ(E.left.left, ⊤) :=
  E.hom.left.appTop.hom.toAlgebra

attribute [local instance] algebraFunctions

variable {U} in
/-- The homomorphism of the algebras of functions for a map of objects over `U`. -/
def functionAlgHom {E E' : Over U} (f : E' ⟶ E) :
    Γ(E.left.left, ⊤) →ₐ[Γ(U.left, ⊤)] Γ(E'.left.left, ⊤) where
  toRingHom := f.left.left.appTop.hom
  commutes' r := by
    have h : f.left.left ≫ E.hom.left = E'.hom.left := congr_arg (fun f ↦ f.left) (Over.w f)
    exact ConcreteCategory.congr_hom ((Scheme.Hom.comp_appTop _ _).symm.trans
      (congr_arg Scheme.Hom.appTop h)) r

/-- The functions on the objects over `U`, as algebras over the functions on `U`. -/
def functionAlgebra : (Over U)ᵒᵖ ⥤ CommAlgCat.{u} Γ(U.left, ⊤) where
  obj E := .of _ Γ(E.unop.left.left, ⊤)
  map f := CommAlgCat.ofHom (functionAlgHom f.unop)
  map_id E := by
    ext x
    exact ConcreteCategory.congr_hom Scheme.Hom.id_appTop x
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop _ _) x

variable {U} {V : X.ProEt} (p : V ⟶ U)

/-- The projection of a fibre product to the second factor, over `U`. -/
def ofFibreProduct (E : (Over U)ᵒᵖ) : op (Over.mk p) ⟶ (fibreProduct p).obj E :=
  Quiver.Hom.op (Over.homMk (pullback.snd E.unop.hom p) :
    ((fibreProduct p).obj E).unop ⟶ Over.mk p)

/-- The second projection of a fibre product is natural. -/
lemma ofFibreProduct_naturality {E E' : (Over U)ᵒᵖ} (f : E ⟶ E') :
    ofFibreProduct p E ≫ (fibreProduct p).map f = ofFibreProduct p E' :=
  Quiver.Hom.unop_inj (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

section

variable {k : Type u} [CommRing k] {A A' B C C' : CommAlgCat.{u} k}

/-- The map from a tensor product that two maps give. -/
def tensorDesc (f : A ⟶ C) (g : B ⟶ C) : A ⊗ B ⟶ C :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift f.hom g.hom fun _ _ ↦ .all _ _)

/-- The composition of the map from a tensor product with a map of its target. -/
lemma tensorDesc_comp (f : A ⟶ C) (g : B ⟶ C) (h : C ⟶ C') :
    tensorDesc f g ≫ h = tensorDesc (f ≫ h) (g ≫ h) :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ map_mul h.hom _ _)

/-- The composition of the map from a tensor product with a map of the first factor. -/
lemma whiskerRight_tensorDesc (h : A' ⟶ A) (f : A ⟶ C) (g : B ⟶ C) :
    h ▷ B ≫ tensorDesc f g = tensorDesc (h ≫ f) g :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)

/-- The map from a tensor product restricts to the given map on the first factor. -/
lemma toObj_tensorDesc (f : A ⟶ C) (g : B ⟶ C) : toObj (toTensorRight B) A ≫ tensorDesc f g = f :=
  CommAlgCat.hom_ext (AlgHom.ext fun x ↦
    (congr_arg (f x * ·) (map_one g.hom)).trans (mul_one (f x)))

/-- The tensor product of two algebras is their pushout. -/
lemma isIso_tensorDesc {f : A ⟶ C} {g : B ⟶ C} (h : IsPushout (CommRingCat.ofHom (algebraMap k A))
    (CommRingCat.ofHom (algebraMap k B)) (CommRingCat.ofHom f.hom.toRingHom)
    (CommRingCat.ofHom g.hom.toRingHom)) : IsIso (tensorDesc f g) := by
  let e := (CommRingCat.isPushout_tensorProduct k A B).isoIsPushout _ _ h
  have he (x : A ⊗[k] B) : tensorDesc f g x = e.hom x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero (tensorDesc f g).hom).trans (map_zero e.hom.hom).symm
    | add x y hx hy =>
      exact (map_add (tensorDesc f g).hom x y).trans
        ((congr_arg₂ (· + ·) hx hy).trans (map_add e.hom.hom x y).symm)
    | tmul a b =>
      have h1 : e.hom (a ⊗ₜ 1) = f a := ConcreteCategory.congr_hom
        ((CommRingCat.isPushout_tensorProduct k A B).inl_isoIsPushout_hom _ _ h) a
      have h2 : e.hom (1 ⊗ₜ b) = g b := ConcreteCategory.congr_hom
        ((CommRingCat.isPushout_tensorProduct k A B).inr_isoIsPushout_hom _ _ h) b
      have h3 : (a ⊗ₜ b : A ⊗[k] B) = a ⊗ₜ 1 * 1 ⊗ₜ b := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      refine Eq.trans ?_ ((congr_arg e.hom h3).trans (map_mul e.hom.hom _ _)).symm
      exact (congr_arg₂ (· * ·) h1 h2).symm
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  have := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
  exact (funext he : ⇑(tensorDesc f g) = ⇑e.hom) ▸ this

end

/-- The map from the tensor product of the functions on `E` and `V` to the functions on the fibre
product. -/
def functionComparison :
    functionAlgebra U ⋙ tensorRight ((functionAlgebra U).obj (op (Over.mk p))) ⟶
      fibreProduct p ⋙ functionAlgebra U where
  app E := tensorDesc ((functionAlgebra U).map ((toFibreProduct p).app E))
    ((functionAlgebra U).map (ofFibreProduct p E))
  naturality E E' f := by
    refine (whiskerRight_tensorDesc _ _ _).trans (Eq.trans ?_ (tensorDesc_comp _ _ _).symm)
    refine congr_arg₂ tensorDesc ?_ ?_
    · refine ((functionAlgebra U).map_comp _ _).symm.trans
        (Eq.trans ?_ ((functionAlgebra U).map_comp _ _))
      exact congr_arg (functionAlgebra U).map ((toFibreProduct p).naturality f)
    · exact (congr_arg (functionAlgebra U).map (ofFibreProduct_naturality p f)).symm.trans
        ((functionAlgebra U).map_comp _ _)

/-- The functions on a fibre product of affine objects are the tensor product. -/
lemma isIso_functionComparison (hU : IsAffine U.left) (hV : IsAffine V.left) {E : (Over U)ᵒᵖ}
    (hE : IsAffine E.unop.left.left) : IsIso ((functionComparison p).app E) :=
  isIso_tensorDesc (by
    have h := isPushout_appTop_of_isPullback (isPullback_left E.unop.hom p)
    rw [← left_toObj_unop] at h
    exact h)

set_option backward.isDefEq.respectTransparency.types false in
/-- The map of the rings of functions for a map of affine objects is weakly étale. -/
theorem weaklyEtale_functions (hU : IsAffine U.left) (hV : IsAffine V.left) :
    Algebra.WeaklyEtale Γ(U.left, ⊤) ((functionAlgebra U).obj (op (Over.mk p))) :=
  (weaklyEtale_SpecMap_iff _ _).1
    ((MorphismProperty.arrow_mk_iso_iff _ (arrowIsoSpecΓOfIsAffine p.left)).1 (weaklyEtale_left p))

/-- A map that covers an affine object is surjective. -/
theorem surjective_of_generate_singleton_mem (hU : IsAffine U.left)
    (hp : Sieve.generate (Presieve.singleton p) ∈ Scheme.ProEt.topology X U) :
    Surjective p.left := by
  obtain ⟨n, W, f, -, hf, h⟩ := exists_affine_refinement hU hp
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := h.surj x
  obtain ⟨i, y, rfl⟩ := (sigmaOpenCover fun i ↦ (W i).left).exists_eq y
  obtain ⟨_, a, _, ⟨⟩, ha⟩ := hf i
  refine ⟨a.left y, ?_⟩
  have h1 := congr_arg (fun f ↦ f.left y) (ha.trans (disjointUnionι_desc W f i).symm)
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h1.trans (Scheme.Hom.comp_apply _ _ _))

section

variable {k : Type u} [CommRing k] {Φ : X.ProEtᵒᵖ ⥤ CommAlgCat.{u} k}
  (e : Φ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ≅
    (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ)
  {G : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u + 1}}

include e in
/-- The presheaf of a functor on algebras with weakly étale descent has exact Čech complexes for the
covers of affine objects. -/
theorem isCechAcyclic_comp (hG : HasWeaklyEtaleDescent G) :
    IsCechAcyclic (Scheme.ProEt.topology X) (affineObjects X) (Φ ⋙ G) := by
  intro U V p (hU : IsAffine U.left) (hV : IsAffine V.left) hp
  have := surjective_of_generate_singleton_mem p hU hp
  have := weaklyEtale_functions p hU hV
  have : Flat p.left := (weaklyEtale_left p).flat
  have : Module.FaithfullyFlat Γ(U.left, ⊤) ((functionAlgebra U).obj (op (Over.mk p))) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p.left).1 ⟨‹_›, ‹_›⟩
  let _ : Algebra k Γ(U.left, ⊤) :=
    ((e.hom.app (op U)).hom.comp (algebraMap k (Φ.obj (op U)))).toAlgebra
  have h := hG.isAmitsurExact Γ(U.left, ⊤) ((functionAlgebra U).obj (op (Over.mk p)))
  let i : CommAlgCat.of Γ(U.left, ⊤) Γ(U.left, ⊤) ≅ (functionAlgebra U).obj (op (Over.mk (𝟙 U))) :=
    CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) fun r ↦
      (ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := U.left)) r).symm)
  have hq (q : ℕ) : IsAffine (power (fibreProduct p) (op (Over.mk (𝟙 U))) q).unop.left.left := by
    induction q with
    | zero => exact hU
    | succ q ih => exact isAffine_pullback _ _ hU hV ih
  have he (E : (Over U)ᵒᵖ) (r : k) : e.hom.app (op E.unop.left) (algebraMap k (Φ.obj _) r) =
      algebraMap k ((restrictScalars k _).obj ((functionAlgebra U).obj E)) r := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (e.hom.naturality E.unop.hom.op)
      (algebraMap k (Φ.obj (op U)) r))
    exact congrArg (e.hom.app (op E.unop.left)) ((Φ.map E.unop.hom.op).hom.commutes r).symm
  let α : functionAlgebra U ⋙ restrictScalars k _ ≅ (Over.forget U).op ⋙ Φ :=
    NatIso.ofComponents (fun E ↦
      { hom := CommAlgCat.ofHom (X := (restrictScalars k _).obj ((functionAlgebra U).obj E))
          (Y := Φ.obj (op E.unop.left)) { (e.inv.app (op E.unop.left)).hom with
            commutes' r := (congrArg (e.inv.app _) (he E r).symm).trans
              (ConcreteCategory.congr_hom (e.hom_inv_id_app _) _) }
        inv := CommAlgCat.ofHom (Y := (restrictScalars k _).obj ((functionAlgebra U).obj E))
          (X := Φ.obj (op E.unop.left)) { (e.hom.app (op E.unop.left)).hom with commutes' := he E }
        hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun x ↦
          (ConcreteCategory.congr_hom (e.inv_hom_id_app (op E.unop.left)) x :))
        inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun x ↦
          (ConcreteCategory.congr_hom (e.hom_inv_id_app (op E.unop.left)) x :)) })
      fun f ↦ CommAlgCat.hom_ext (AlgHom.ext fun x ↦
        (ConcreteCategory.congr_hom (e.inv.naturality f.unop.left.op) x :))
  let α := Functor.isoWhiskerRight α G
  exact (IsAmitsurExact.iff_of_bijective (α := α.hom) fun q ↦
    (ConcreteCategory.isIso_iff_bijective (α.hom.app _)).1 inferInstance).1
      (.of_comparison (c := functionComparison p) _ (fun E ↦ toObj_tensorDesc _ _)
        (fun q ↦ isIso_functionComparison p hU hV (hq q)) (h.of_iso i))

end

attribute [local instance] ULift.algebra' in
/-- A commutative ring as an algebra over the integers. -/
def intAlgebra : CommRingCat.{u} ⥤ CommAlgCat.{u} (ULift.{u} ℤ) where
  obj R := .of _ R
  map f := CommAlgCat.ofHom { f.hom with commutes' n := map_intCast f.hom n.down }

variable {F : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}}

variable (F X) in
/-- The presheaf on the pro-étale site that a functor on rings gives. -/
def functionPresheaf : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ intAlgebra ⋙ F

end ComparisonTheorems.GeometricCanonicalBasis
