import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Internal
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Basic lemmas on the category of graded modules

* Morphisms as linear maps; isomorphisms as degree-preserving linear equivalences.
* The zero graded module, the product of two graded modules with the componentwise grading,
  and the resulting finite biproducts in `GradedModuleCatB 𝒜`.
* The property `GradedModuleCatB.isFGProjective 𝒜` is closed under isomorphisms, contains the
  zero module and is closed under products, so that its full subcategory has finite
  biproducts.
-/

universe u w

open CategoryTheory CategoryTheory.Limits

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Hom

variable {M N P : GradedModuleCatB 𝒜}

/-- A morphism of graded modules is determined by its underlying linear map. -/
theorem hom_ext {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- A morphism of graded modules is determined by its values. -/
theorem hom_ext_apply {f g : M ⟶ N} (h : ∀ x : M, f.1 x = g.1 x) : f = g :=
  Subtype.ext (LinearMap.ext h)

/-- The morphism of graded modules given by a degree-preserving linear map. -/
def ofLinearMap (f : M →ₗ[A] N) (hf : ∀ (n : ℤ) (x : M), x ∈ M.deg n → f x ∈ N.deg n) :
    M ⟶ N :=
  ⟨f, hf⟩

@[simp]
theorem ofLinearMap_val (f : M →ₗ[A] N)
    (hf : ∀ (n : ℤ) (x : M), x ∈ M.deg n → f x ∈ N.deg n) : (ofLinearMap f hf).1 = f :=
  rfl

/-- A morphism of graded modules preserves the degree. -/
theorem hom_mem_deg (f : M ⟶ N) {n : ℤ} {x : M} (hx : x ∈ M.deg n) : f.1 x ∈ N.deg n :=
  f.2 n x hx

@[simp]
theorem id_val (M : GradedModuleCatB 𝒜) : (𝟙 M : M ⟶ M).1 = LinearMap.id :=
  rfl

@[simp]
theorem comp_val (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).1 = g.1.comp f.1 :=
  rfl

theorem comp_apply (f : M ⟶ N) (g : N ⟶ P) (x : M) : (f ≫ g).1 x = g.1 (f.1 x) :=
  rfl

/-- The morphism induced by an equality of graded modules is the transport along that
equality on elements. -/
theorem eqToHom_val_apply (h : M = N) (x : M) :
    (eqToHom h).1 x = cast (congrArg carrier h) x := by
  subst h
  rfl

@[simp]
theorem zero_val : (0 : M ⟶ N).1 = 0 :=
  rfl

@[simp]
theorem add_val (f g : M ⟶ N) : (f + g).1 = f.1 + g.1 :=
  rfl

@[simp]
theorem neg_val (f : M ⟶ N) : (-f).1 = -f.1 :=
  rfl

@[simp]
theorem sub_val (f g : M ⟶ N) : (f - g).1 = f.1 - g.1 :=
  rfl

/-- A degree-preserving linear equivalence whose inverse also preserves the degree is an
isomorphism of graded modules. -/
def isoOfLinearEquiv (e : M ≃ₗ[A] N) (he : ∀ (n : ℤ) (x : M), x ∈ M.deg n ↔ e x ∈ N.deg n) :
    M ≅ N where
  hom := ⟨e.toLinearMap, fun n x hx => (he n x).1 hx⟩
  inv := ⟨e.symm.toLinearMap, fun n y hy => (he n (e.symm y)).2 (by simpa using hy)⟩
  hom_inv_id := hom_ext_apply fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext_apply fun y => e.apply_symm_apply y

/-- The linear equivalence underlying an isomorphism of graded modules. -/
def linearEquivOfIso (e : M ≅ N) : M ≃ₗ[A] N where
  toFun := e.hom.1
  map_add' := e.hom.1.map_add
  map_smul' := e.hom.1.map_smul
  invFun := e.inv.1
  left_inv x := congrArg (fun f : M ⟶ M => f.1 x) e.hom_inv_id
  right_inv y := congrArg (fun f : N ⟶ N => f.1 y) e.inv_hom_id

@[simp]
theorem linearEquivOfIso_apply (e : M ≅ N) (x : M) : linearEquivOfIso e x = e.hom.1 x :=
  rfl

/-- The linear equivalence underlying an isomorphism of graded modules matches the
homogeneous components. -/
theorem linearEquivOfIso_mem_deg (e : M ≅ N) (n : ℤ) (x : M) :
    x ∈ M.deg n ↔ linearEquivOfIso e x ∈ N.deg n := by
  refine ⟨fun hx => e.hom.2 n x hx, fun hx => ?_⟩
  have := e.inv.2 n _ hx
  rwa [show e.inv.1 (linearEquivOfIso e x) = x from (linearEquivOfIso e).symm_apply_apply x]
    at this

/-- Two graded modules are isomorphic exactly when there is a linear equivalence between them
that matches the homogeneous components. -/
theorem nonempty_iso_iff : Nonempty (M ≅ N) ↔
    ∃ e : M ≃ₗ[A] N, ∀ (n : ℤ) (x : M), x ∈ M.deg n ↔ e x ∈ N.deg n :=
  ⟨fun ⟨e⟩ => ⟨linearEquivOfIso e, linearEquivOfIso_mem_deg e⟩,
    fun ⟨e, he⟩ => ⟨isoOfLinearEquiv e he⟩⟩

end Hom

section Biproducts

/-- The zero graded module: the one-element module, with every homogeneous component zero. -/
def zeroObj (𝒜 : ℤ → σ) [GradedRing 𝒜] : GradedModuleCatB 𝒜 where
  carrier := PUnit.{u + 1}
  deg _ := ⊥
  isInternal := GradedModule.isInternal_bot_of_subsingleton
  smul_mem _ _ := Subsingleton.elim (α := PUnit) _ _

/-- The zero graded module is a zero object. -/
theorem isZero_zeroObj : IsZero (zeroObj 𝒜) := by
  refine ⟨fun N => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun N => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · refine hom_ext_apply fun x => ?_
    have : x = 0 := Subsingleton.elim (α := PUnit) _ _
    subst this
    simp
  · exact hom_ext_apply fun x => Subsingleton.elim (α := PUnit) _ _

instance instHasZeroObject : HasZeroObject (GradedModuleCatB 𝒜) :=
  ⟨⟨zeroObj 𝒜, isZero_zeroObj⟩⟩

/-- The product of two graded modules: the product module, whose component of degree `n` is
the product of the components of degree `n`. -/
def prod (M N : GradedModuleCatB 𝒜) : GradedModuleCatB 𝒜 where
  carrier := M × N
  deg n := (M.deg n).prod (N.deg n)
  isInternal := GradedModule.isInternal_prod M.isInternal N.isInternal
  smul_mem ha hm := ⟨M.smul_mem ha hm.1, N.smul_mem ha hm.2⟩

/-- The product of two graded modules, with its projections and inclusions. -/
def prodBicone (M N : GradedModuleCatB 𝒜) : BinaryBicone M N where
  pt := prod M N
  fst := ⟨LinearMap.fst A M N, fun _ _ hx => hx.1⟩
  snd := ⟨LinearMap.snd A M N, fun _ _ hx => hx.2⟩
  inl := ⟨LinearMap.inl A M N, fun n _ hx => ⟨hx, (N.deg n).zero_mem⟩⟩
  inr := ⟨LinearMap.inr A M N, fun n _ hx => ⟨(M.deg n).zero_mem, hx⟩⟩
  inl_fst := hom_ext_apply fun _ => rfl
  inl_snd := hom_ext_apply fun _ => rfl
  inr_fst := hom_ext_apply fun _ => rfl
  inr_snd := hom_ext_apply fun _ => rfl

/-- The product of two graded modules is their biproduct. -/
def prodBiconeIsBilimit (M N : GradedModuleCatB 𝒜) : (prodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext_apply fun x => by
    change ((x.1, (0 : N)) + ((0 : M), x.2) : M × N) = x
    ext <;> simp)

instance instHasBinaryBiproducts : HasBinaryBiproducts (GradedModuleCatB 𝒜) :=
  ⟨fun M N => HasBinaryBiproduct.mk ⟨prodBicone M N, prodBiconeIsBilimit M N⟩⟩

instance instHasFiniteBiproducts : HasFiniteBiproducts (GradedModuleCatB 𝒜) :=
  have : HasFiniteProducts (GradedModuleCatB 𝒜) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The biproduct of two graded modules is isomorphic to their product with the
componentwise grading. -/
noncomputable def biprodIsoProd (M N : GradedModuleCatB 𝒜) : M ⊞ N ≅ prod M N :=
  (biprod.uniqueUpToIso M N (prodBiconeIsBilimit M N)).symm

end Biproducts

section Projective

/-- A graded module isomorphic to a finitely generated projective one is finitely generated
projective. -/
theorem isFGProjective_of_iso {M N : GradedModuleCatB 𝒜} (e : M ≅ N)
    (hM : isFGProjective 𝒜 M) : isFGProjective 𝒜 N :=
  have := hM.1
  have := hM.2
  ⟨Module.Finite.equiv (linearEquivOfIso e), Module.Projective.of_equiv (linearEquivOfIso e)⟩

/-- The zero graded module is finitely generated projective. -/
theorem isFGProjective_zeroObj : isFGProjective 𝒜 (zeroObj 𝒜) :=
  ⟨(inferInstance : Module.Finite A PUnit), (inferInstance : Module.Projective A PUnit)⟩

/-- The product of two finitely generated projective graded modules is finitely generated
projective. -/
theorem isFGProjective_prod {M N : GradedModuleCatB 𝒜} (hM : isFGProjective 𝒜 M)
    (hN : isFGProjective 𝒜 N) : isFGProjective 𝒜 (prod M N) :=
  have := hM.1
  have := hM.2
  have := hN.1
  have := hN.2
  ⟨(inferInstance : Module.Finite A (M × N)), (inferInstance : Module.Projective A (M × N))⟩

/-- The product of two finitely generated projective graded modules, as an object of their
category. -/
def fgProd (P Q : (isFGProjective 𝒜).FullSubcategory) : (isFGProjective 𝒜).FullSubcategory :=
  ⟨P.obj.prod Q.obj, isFGProjective_prod P.property Q.property⟩

/-- The product of two finitely generated projective graded modules, as a biproduct bicone
in their category. -/
def fgProdBicone (P Q : (isFGProjective 𝒜).FullSubcategory) : BinaryBicone P Q where
  pt := fgProd P Q
  fst := ObjectProperty.homMk (prodBicone P.obj Q.obj).fst
  snd := ObjectProperty.homMk (prodBicone P.obj Q.obj).snd
  inl := ObjectProperty.homMk (prodBicone P.obj Q.obj).inl
  inr := ObjectProperty.homMk (prodBicone P.obj Q.obj).inr
  inl_fst := ObjectProperty.hom_ext _ (prodBicone P.obj Q.obj).inl_fst
  inl_snd := ObjectProperty.hom_ext _ (prodBicone P.obj Q.obj).inl_snd
  inr_fst := ObjectProperty.hom_ext _ (prodBicone P.obj Q.obj).inr_fst
  inr_snd := ObjectProperty.hom_ext _ (prodBicone P.obj Q.obj).inr_snd

/-- The product of two finitely generated projective graded modules is their biproduct. -/
def fgProdBiconeIsBilimit (P Q : (isFGProjective 𝒜).FullSubcategory) :
    (fgProdBicone P Q).IsBilimit :=
  isBinaryBilimitOfTotal _ (ObjectProperty.hom_ext _
    (IsBilimit.binary_total (prodBiconeIsBilimit P.obj Q.obj)))

instance instIsClosedUnderIsomorphisms : (isFGProjective 𝒜).IsClosedUnderIsomorphisms :=
  ⟨fun e hM => isFGProjective_of_iso e hM⟩

instance instContainsZero : (isFGProjective 𝒜).ContainsZero :=
  ⟨⟨zeroObj 𝒜, isZero_zeroObj, isFGProjective_zeroObj⟩⟩

instance instIsClosedUnderBinaryProducts : (isFGProjective 𝒜).IsClosedUnderBinaryProducts :=
  ⟨fun X ⟨h⟩ => by
    have e : X ≅ prod (h.diag.obj ⟨WalkingPair.left⟩) (h.diag.obj ⟨WalkingPair.right⟩) :=
      IsLimit.conePointsIsoOfNatIso h.isLimit (prodBiconeIsBilimit _ _).isLimit
        (diagramIsoPair h.diag)
    exact isFGProjective_of_iso e.symm
      (isFGProjective_prod (h.prop_diag_obj _) (h.prop_diag_obj _))⟩

instance instIsClosedUnderFiniteProducts : (isFGProjective 𝒜).IsClosedUnderFiniteProducts :=
  have : HasFiniteProducts (GradedModuleCatB 𝒜) := hasFiniteProducts_of_has_binary_and_terminal
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance instHasFiniteBiproductsFullSubcategory :
    HasFiniteBiproducts (isFGProjective 𝒜).FullSubcategory :=
  have : HasFiniteProducts (GradedModuleCatB 𝒜) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

end Projective

end GradedModuleCatB
