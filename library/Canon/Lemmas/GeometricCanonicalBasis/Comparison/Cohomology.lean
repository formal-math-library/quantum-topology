import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AbelianSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ResolvedMap
import Canon.Lemmas.GeometricCanonicalBasis.ConstantUnit
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Cohomology of the constant sheaf on affine schemes

On schemes over an algebraically closed field in which `ℓ` is invertible, the cohomology of the
constant sheaf `ℚ̄_ℓ` of an affine scheme depends only on the cohomology of the roots of unity of
order `ℓ` on its ring of functions. So a morphism of affine schemes induces an isomorphism of the
cohomology of the constant sheaves if its homomorphism of rings is an equivalence of torsion
cohomology.

## Main results

* `AdicComplex.isIso_sectionsMap_constantUnit`: the condition on Tate modules.
* `AdicComplex.isIso_sectionsMap_constantUnit_of_isTorsionEquiv`: the condition on roots of unity.
-/

universe v u

open CategoryTheory Opposite AlgebraicGeometry StatementNotions StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A map of complexes of abelian groups is a quasi-isomorphism if its mapping cone is exact. -/
theorem quasiIso_of_forall_exists {K L : CochainComplex AddCommGrpCat.{v} ℤ} (f : K ⟶ L)
    (h : ∀ (n : ℤ) (x : K.X (n + 1 + 1)) (y : L.X (n + 1)), K.d _ (n + 1 + 1 + 1) x = 0 →
      f.f _ x = L.d _ _ y → ∃ w v, K.d (n + 1) _ w = x ∧ f.f _ w - L.d n _ v = y) :
    QuasiIso f := by
  have hb (K : CochainComplex AddCommGrpCat.{v} ℤ) (n : ℤ) (z : K.cycles (n + 1)) :
      K.homologyπ _ z = 0 ↔ ∃ w, K.d n _ w = K.iCycles _ z := by
    have hex := (ShortComplex.ab_exact_iff _).1 ((ShortComplex.mk (K.toCycles n (n + 1))
      (K.homologyπ _) (K.toCycles_comp_homologyπ _ _)).exact_of_g_is_cokernel
        (K.homologyIsCokernel n (n + 1) (by simp)))
    refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := hex z h
      exact ⟨w, (ConcreteCategory.congr_hom (K.toCycles_i n (n + 1)) w).symm⟩
    · obtain rfl : K.toCycles n (n + 1) w = z :=
        (AddCommGrpCat.mono_iff_injective (K.iCycles (n + 1))).1 inferInstance
          ((ConcreteCategory.congr_hom (K.toCycles_i n (n + 1)) w).trans hw)
      exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ n (n + 1)) w
  have hc (n : ℤ) (x : K.X n) (hx : K.d n (n + 1) x = 0) : ∃ z, K.iCycles n z = x :=
    (ShortComplex.ab_exact_iff _).1 ((ShortComplex.mk (K.iCycles n) (K.d n (n + 1))
      (K.iCycles_d n _)).exact_of_f_is_kernel (K.cyclesIsKernel n _ (by simp))) x hx
  have hd (K : CochainComplex AddCommGrpCat.{v} ℤ) (n : ℤ) (z : K.cycles n) :
      K.d n (n + 1) (K.iCycles n z) = 0 := ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) z
  have hf (n : ℤ) (z : K.cycles n) : L.iCycles n (HomologicalComplex.cyclesMap f n z) =
      f.f n (K.iCycles n z) := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) z
  have hπ (n : ℤ) (z : K.cycles n) : HomologicalComplex.homologyMap f n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap f n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) z
  refine ⟨fun m ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2
    ((ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩)⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 := ⟨m - 1 - 1, by simp⟩
    refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap f _).hom).2 fun a ha ↦ ?_
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ _)).1 inferInstance a
    obtain ⟨y, hy⟩ := (hb L (n + 1) _).1 ((hπ _ z).symm.trans ha)
    obtain ⟨w, -, hw, -⟩ := h n (K.iCycles _ z) y (hd K _ z) ((hf _ z).symm.trans hy.symm)
    exact (hb K (n + 1) z).2 ⟨w, hw⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by simp⟩
    intro a
    obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (L.homologyπ _)).1 inferInstance a
    obtain ⟨w, v, hw, hv⟩ := h n 0 (L.iCycles _ z) (map_zero _)
      ((map_zero _).trans (hd L _ z).symm)
    obtain ⟨w, rfl⟩ := hc _ w hw
    refine ⟨K.homologyπ _ w, (hπ _ w).trans (sub_eq_zero.1 ?_)⟩
    refine (map_sub (L.homologyπ (n + 1)).hom _ _).symm.trans ((hb L n _).2 ⟨v, ?_⟩)
    refine Eq.trans ?_ (map_sub (L.iCycles (n + 1)).hom _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· - ·) (hf _ w) rfl).symm
    rw [← hv, sub_sub_cancel]

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {f : Y ⟶ X}
  {J : UnitsResolution.{u, u} (ULift.{u} ℤ)} {U : X.ProEt} {V : Y.ProEt}
  {v : V ⟶ (proEtBaseChange f).obj U} (hU : IsAffine U.left) (hV : IsAffine V.left)

section Sections

/-- The map from the values of the complex of Tate modules to the sections of its sheaves. -/
def toTateSections (U : X.ProEt) (n : ℤ)
    (x : (tateComplex ℓ J.toFlasqueComplex).obj n (intAlgebra.obj Γ(U.left, ⊤))) :
    ((tateSheafComplex ℓ J X).X n).obj.obj (op U) :=
  (toFunctionSheaf X (tateFunctor ℓ J n)).app (op U) (ULift.up x)

include hU in
/-- Over an affine object, the values of the complex are the sections of its sheaves. -/
lemma bijective_toTateSections (n : ℤ) :
    Function.Bijective (toTateSections (ℓ := ℓ) (J := J) U n) :=
  (bijective_toFunctionSheaf_app (hasWeaklyEtaleDescent_tateFunctor ℓ J n) hU).comp
    Equiv.ulift.symm.bijective

variable {n : ℤ} (x : (tateComplex ℓ J.toFlasqueComplex).obj n (intAlgebra.obj Γ(U.left, ⊤)))

/-- The differential of the sections is the differential of the complex of Tate modules. -/
lemma d_toTateSections :
    (((AbelianSheaf.sections U).mapHomologicalComplex _).obj (tateSheafComplex ℓ J X)).d n (n + 1)
      (toTateSections U n x) = toTateSections U (n + 1) (FunctorComplex.d _ _ _ x) := by
  refine Eq.trans ?_ (toFunctionSheaf_naturality (tateDifferential ℓ J n) (op U) (ULift.up x)).symm
  exact congrArg (fun g ↦ (AbelianSheaf.sections U).map g (toTateSections U n x))
    (tateSheafComplex_d ℓ J X n)

/-- The map of the sections for a morphism of schemes is the pullback of functions. -/
lemma map_toTateSections :
    (((AbelianSheaf.sections U).mapHomologicalComplex _).map (tateSheafComplexMap ℓ f J) ≫
      (NatTrans.mapHomologicalComplex (AbelianSheaf.restrict v) _).app (tateSheafComplex ℓ J Y)).f n
        (toTateSections U n x) = toTateSections V n (FunctorComplex.map _ n
          (intAlgebra.map (v.left ≫ proEtBaseChangeFst f U).appTop) x) := by
  have h₁ := functionSheafMap_app f (tateFunctor ℓ J n) U (ULift.up x)
  refine (congrArg (((functionSheaf Y).obj (tateFunctor ℓ J n)).obj.map v.op) h₁).trans ?_
  refine (NatTrans.naturality_apply (toFunctionSheaf Y (tateFunctor ℓ J n)) v.op _).symm.trans ?_
  refine congrArg ((toFunctionSheaf Y (tateFunctor ℓ J n)).app (op V)) ?_
  refine (ConcreteCategory.congr_hom ((tateFunctor ℓ J n).map_comp _ _) _).symm.trans ?_
  refine ConcreteCategory.congr_hom (congrArg (tateFunctor ℓ J n).map ?_) (ULift.up x)
  exact (intAlgebra.map_comp _ _).symm.trans
    (congrArg intAlgebra.map (Scheme.Hom.comp_appTop _ _).symm)

end Sections

include hU hV

/-- The map of the sections of the resolutions of the constant sheaves is a quasi-isomorphism if the
map of the Tate modules is. -/
theorem quasiIso_tateSheafComplexMap (h : ∀ n : ℤ, (tateComplex ℓ J.toFlasqueComplex).IsEquivAt n
      (intAlgebra.map (v.left ≫ proEtBaseChangeFst f U).appTop)) :
    QuasiIso (((AbelianSheaf.sections U).mapHomologicalComplex _).map (tateSheafComplexMap ℓ f J) ≫
      (NatTrans.mapHomologicalComplex (AbelianSheaf.restrict v) _).app
        (tateSheafComplex ℓ J Y)) := by
  refine quasiIso_of_forall_exists _ fun n x y hx hy ↦ ?_
  obtain ⟨x, rfl⟩ := (bijective_toTateSections hU _).2 x
  obtain ⟨y, rfl⟩ := (bijective_toTateSections hV _).2 y
  have h₀ (n : ℤ) : toTateSections (ℓ := ℓ) (J := J) U n 0 = 0 :=
    map_zero ((toFunctionSheaf X (tateFunctor ℓ J n)).app (op U)).hom
  obtain ⟨w, t, hw, ht⟩ := h n x y
    ((bijective_toTateSections hU _).1 ((d_toTateSections x).symm.trans (hx.trans (h₀ _).symm)))
    ((bijective_toTateSections hV _).1 ((map_toTateSections x).symm.trans
      (hy.trans (d_toTateSections y))))
  refine ⟨toTateSections U _ w, toTateSections V _ t,
    (d_toTateSections w).trans (congrArg _ hw), ?_⟩
  refine (congrArg₂ (· - ·) (map_toTateSections w) (d_toTateSections t)).trans ?_
  exact (map_sub ((toFunctionSheaf Y (tateFunctor ℓ J _)).app (op V)).hom _ _).symm.trans
    (congrArg (toTateSections V _) ht)

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] (p : X ⟶ Spec (.of k))

include p

namespace AdicComplex

/-- The map of the cohomology of the constant sheaves on affine schemes over an algebraically closed
field is an isomorphism if the map of the cohomology of Tate modules on the rings of functions is
one. -/
theorem isIso_sectionsMap_constantUnit (h : ∀ n : ℤ,
    (tateComplex ℓ J.toFlasqueComplex).IsEquivAt n
      (intAlgebra.map (v.left ≫ proEtBaseChangeFst f U).appTop)) :
    IsIso (sectionsMap (constantUnit ℓ f) v) := by
  obtain ⟨x, hx⟩ := exists_tateModule_addOrderOf (ℓ := ℓ) k
  let K (X : Scheme.{u}) : CochainComplex.Plus (AbelianSheaf X) :=
    ⟨tateSheafComplex ℓ J X, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun _ ↦
      isZero_tateSheafComplex_X ℓ J X⟩
  have h₁ {X : Scheme.{u}} {U : X.ProEt} (hU : IsAffine U.left) :
      IsIso ((AbelianSheaf.sections U).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj (K X))) :=
    (GeometricCanonicalBasis.isAcyclicClass_sections hasEnoughCovers_affineObjects
      hU).isIso_rightDerivedFunctorPlusUnit_app _ fun n ↦
        isCechAcyclic_functionSheaf (hasWeaklyEtaleDescent_tateFunctor ℓ J n)
  have h₂ := h₁ hU
  have h₃ := h₁ hV
  have h₄ := (isIso_derivedMap_single_iff (AdicSheaf.pushforwardToAbelian ℓ f)
    (ρ := AdicSheaf.restrict f v) (ρ' := AbelianSheaf.restrict v) (fun N ↦ by ext; rfl)
    (K := K X) (L := K Y) (AdicSheaf.constantUnit ℓ f) (quasiIso_constantToTate J p hx)
    (quasiIso_constantToTate J (f ≫ p) hx) (r := tateSheafComplexMap ℓ f J)
    ((constantToTate_comp_tateSheafComplexMap f hx p J).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm))).2 (quasiIso_tateSheafComplexMap hU hV h)
  have h₅ := (constantUnit_eq ℓ f).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (AdicSheaf.pushforward ℓ f).rightDerivedFunctorPlusUnit.app _)
      (DerivedCategory.Plus.Qh.map_comp
        ((HomotopyCategory.Plus.singleFunctor _ 0).map (AdicSheaf.constantUnit ℓ f))
          ((AdicSheaf.pushforward ℓ f).mapHomotopyCategoryPlusSingleFunctorIso.inv.app _)).symm))
  rw [h₅]
  exact h₄

end AdicComplex

section Algebra

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {φ : A →ₐ[R] B}

attribute [local instance] ULift.algebra' in
omit [Fact ℓ.Prime] hU hV p [IsAlgClosed k] [NeZero (ℓ : k)] in
/-- An equivalence of torsion cohomology for a homomorphism of algebras is one for the homomorphism
of rings. -/
theorem isTorsionEquiv_intAlgebra_map (h : (J.restrictScalars R).IsTorsionEquiv ℓ φ)
    {A' B' : CommRingCat.{u}} (e : A ≃+* A') (e' : B ≃+* B') {g : A' ⟶ B'}
    (he : ∀ a, e' (φ a) = g (e a)) : J.IsTorsionEquiv ℓ (intAlgebra.map g).hom := by
  have hA : IsScalarTower (ULift.{u} ℤ) R A := inferInstance
  have hB : IsScalarTower (ULift.{u} ℤ) R B := inferInstance
  let i : A ≃ₐ[ULift.{u} ℤ] intAlgebra.obj A' := .ofRingEquiv (f := e) fun n ↦ map_intCast e n.down
  let j : B ≃ₐ[ULift.{u} ℤ] intAlgebra.obj B' :=
    .ofRingEquiv (f := e') fun n ↦ map_intCast e' n.down
  exact (FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1 h).of_algEquiv i j
    (AlgHom.ext fun a ↦ (he a).symm)

/-- The map of the cohomology of the constant sheaves on affine schemes over an algebraically closed
field is an isomorphism if the homomorphism of the rings of functions is an equivalence of torsion
cohomology. -/
theorem AdicComplex.isIso_sectionsMap_constantUnit_of_isTorsionEquiv
    (h : ∀ J : UnitsResolution.{u, u} R, J.IsTorsionEquiv ℓ φ) (e : A ≃+* Γ(U.left, ⊤))
    (e' : B ≃+* Γ(V.left, ⊤))
    (he : ∀ a, e' (φ a) = (v.left ≫ proEtBaseChangeFst f U).appTop (e a)) :
    IsIso (sectionsMap (constantUnit ℓ f) v) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨J⟩ := exists_unitsResolution (ULift.{u} ℤ)
  let : Algebra (ULift.{u} ℤ) R := ULift.algebra' ℤ R
  exact isIso_sectionsMap_constantUnit (J := J) hU hV p (isEquivAt_tateComplex ℓ
    (fun _ A x ↦ J.exists_nsmul_eq (R := A) (Fact.out : ℓ.Prime).ne_zero x)
      (f := (intAlgebra.map (v.left ≫ proEtBaseChangeFst f U).appTop).hom)
        (isTorsionEquiv_intAlgebra_map (h _) e e' he))

end Algebra

end ComparisonTheorems.GeometricCanonicalBasis
