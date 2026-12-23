import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.LinearDisjoint
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Families of vector spaces with strictly associative tensor products

Segal's description of a symmetric monoidal category asks, for every finite pointed set `⟨m⟩`, for
a category of `m`-tuples of objects together with all their tensor products, depending
functorially on `⟨m⟩`. For vector spaces over a field `K` such a functor is obtained by realising
the tensor products inside a commutative `K`-algebra: an object over `⟨m⟩` is a commutative
algebra `R` with a subspace `V S` for every set `S` of labels such that `V S` is the product of
the subspaces `V {a}` for `a` in `S`, and such that these products are tensor products, which
is the linear disjointness of `V S` and `V T` for disjoint `S` and `T`. A morphism is a family
of linear maps compatible with the products. A map of pointed sets acts by taking preimages of
sets of labels, and this action is strictly functorial, because the multiplication of a
commutative algebra is strictly associative, commutative and unital.

## Main definitions

* `HigherCat.TensorFamily K m`: the category of `m`-tuples of vector spaces over `K` with their
  tensor products.
* `HigherCat.TensorFamily.push`: the functor induced by a map of pointed sets.

## Main statements

* `HigherCat.TensorFamily.Hom.ext_of_atoms`: a morphism is determined by its components at the
  single labels.
* `HigherCat.TensorFamily.exists_hom_app_atoms`: every family of linear maps between the
  factors is the family of components of a morphism.
* `HigherCat.TensorFamily.exists_iso_app_atoms`: every family of linear equivalences between
  the factors comes from an isomorphism.
-/

universe u

open CategoryTheory TensorProduct

namespace HigherCat

/-- An `m`-tuple of vector spaces over the field `K` together with all its tensor products,
realised inside a commutative algebra. The labels are the nonzero elements of
`⟨m⟩ = {0, …, m}`. The data are a nonzero commutative `K`-algebra `R` and a subspace `V S` of
`R` for every set `S` of elements of `⟨m⟩`, such that `V ∅` is the line spanned by `1`, the
subspace `V S` is zero when `S` contains the base point `0`, and for disjoint sets `S` and `T`
of labels `V (S ∪ T)` is the product `V S * V T` and the multiplication map from the tensor
product of `V S` and `V T` to this product is injective. So `V {a}` is the factor with label `a`
and `V S` is a tensor product of the factors with labels in `S`. -/
structure TensorFamily (K : Type u) [Field K] (m : ℕ) : Type (u + 1) where
  /-- The commutative algebra in which the tensor products are formed. -/
  R : Type u
  /-- The ring structure of the ambient algebra. -/
  [commRing : CommRing R]
  /-- The algebra structure of the ambient algebra. -/
  [algebra : Algebra K R]
  /-- The ambient algebra is not the zero ring. -/
  [nontrivial : Nontrivial R]
  /-- The tensor product of the factors with labels in a set, as a subspace of the ambient
  algebra. -/
  V : Set (Fin (m + 1)) → Submodule K R
  /-- The empty tensor product is the line spanned by `1`. -/
  V_empty : V ∅ = 1
  /-- A set containing the base point gives the zero subspace. -/
  V_of_zero_mem : ∀ S, (0 : Fin (m + 1)) ∈ S → V S = ⊥
  /-- The tensor product over a disjoint union is the product of the tensor products. -/
  V_union : ∀ S T, 0 ∉ S → 0 ∉ T → Disjoint S T → V (S ∪ T) = V S * V T
  /-- The product of the tensor products over disjoint sets is their tensor product. -/
  linearDisjoint : ∀ S T, 0 ∉ S → 0 ∉ T → Disjoint S T → (V S).LinearDisjoint (V T)

namespace TensorFamily

variable {K : Type u} [Field K] {m : ℕ}

/-- The ambient algebra of a tuple of vector spaces is a commutative ring. -/
instance instCommRing (X : TensorFamily K m) : CommRing X.R := X.commRing

/-- The ambient algebra of a tuple of vector spaces is an algebra over the field. -/
instance instAlgebra (X : TensorFamily K m) : Algebra K X.R := X.algebra

/-- The ambient algebra of a tuple of vector spaces is not the zero ring. -/
instance instNontrivial (X : TensorFamily K m) : Nontrivial X.R := X.nontrivial

/-- The unit of the ambient algebra lies in the empty tensor product. -/
theorem one_mem (X : TensorFamily K m) : (1 : X.R) ∈ X.V ∅ := by
  rw [X.V_empty]
  exact Submodule.one_le.mp le_rfl

/-- The product of a vector of the tensor product over `S` and a vector of the tensor product
over a disjoint set `T` lies in the tensor product over the union. -/
theorem mul_mem (X : TensorFamily K m) {S T : Set (Fin (m + 1))} (hS : 0 ∉ S) (hT : 0 ∉ T)
    (h : Disjoint S T) {x y : X.R} (hx : x ∈ X.V S) (hy : y ∈ X.V T) : x * y ∈ X.V (S ∪ T) := by
  rw [X.V_union S T hS hT h]
  exact Submodule.mul_mem_mul hx hy

/-- A morphism of `m`-tuples of vector spaces with their tensor products: a linear map between
the tensor products over every set of labels, preserving the unit of the empty tensor product
and compatible with the products over disjoint sets of labels. It is determined by its
components at the single labels, which are arbitrary linear maps between the factors, and its
component at a set of labels is their tensor product. -/
@[ext]
structure Hom (X Y : TensorFamily K m) where
  /-- The component of the morphism at a set of labels. -/
  app : ∀ S : Set (Fin (m + 1)), X.V S →ₗ[K] Y.V S
  /-- The component at the empty set preserves the unit. -/
  app_one : (app ∅ ⟨1, X.one_mem⟩ : Y.R) = 1
  /-- The components are compatible with the products over disjoint sets of labels. -/
  app_mul : ∀ (S T : Set (Fin (m + 1))) (hS : 0 ∉ S) (hT : 0 ∉ T) (h : Disjoint S T)
    (x : X.V S) (y : X.V T),
    (app (S ∪ T) ⟨x * y, X.mul_mem hS hT h x.2 y.2⟩ : Y.R) = app S x * app T y

/-- The category of `m`-tuples of vector spaces with their tensor products. -/
instance category : Category (TensorFamily K m) where
  Hom := Hom
  id X := { app := fun _ => LinearMap.id, app_one := rfl, app_mul := fun _ _ _ _ _ _ _ => rfl }
  comp {X Y Z} f g :=
    { app := fun S => g.app S ∘ₗ f.app S
      app_one := by
        have h : f.app ∅ ⟨1, X.one_mem⟩ = ⟨1, Y.one_mem⟩ := Subtype.ext f.app_one
        rw [LinearMap.comp_apply, h, g.app_one]
      app_mul := fun S T hS hT h x y => by
        have h' : f.app (S ∪ T) ⟨x * y, X.mul_mem hS hT h x.2 y.2⟩ =
            ⟨f.app S x * f.app T y, Y.mul_mem hS hT h (f.app S x).2 (f.app T y).2⟩ :=
          Subtype.ext (f.app_mul S T hS hT h x y)
        rw [LinearMap.comp_apply, h', g.app_mul S T hS hT h]
        rfl }

/-- The functor induced by a map `φ` of pointed sets from `⟨m⟩` to `⟨k⟩`: the tensor product
over a set `T` of labels of the image is the tensor product over the preimage of `T`. So the
factor with label `j` of the image is the tensor product of the factors with labels in the
fibre of `φ` over `j`, and the factors with labels sent to the base point are forgotten. -/
def push {k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (hφ : φ 0 = 0) :
    TensorFamily K m ⥤ TensorFamily K k where
  obj X :=
    { R := X.R
      V := fun T => X.V (φ ⁻¹' T)
      V_empty := X.V_empty
      V_of_zero_mem := fun T hT => X.V_of_zero_mem (φ ⁻¹' T) (by rwa [Set.mem_preimage, hφ])
      V_union := fun S T hS hT h =>
        X.V_union (φ ⁻¹' S) (φ ⁻¹' T) (by rwa [Set.mem_preimage, hφ])
          (by rwa [Set.mem_preimage, hφ]) (h.preimage φ)
      linearDisjoint := fun S T hS hT h =>
        X.linearDisjoint (φ ⁻¹' S) (φ ⁻¹' T) (by rwa [Set.mem_preimage, hφ])
          (by rwa [Set.mem_preimage, hφ]) (h.preimage φ) }
  map f :=
    { app := fun T => f.app (φ ⁻¹' T)
      app_one := f.app_one
      app_mul := fun S T hS hT h x y =>
        f.app_mul (φ ⁻¹' S) (φ ⁻¹' T) (by rwa [Set.mem_preimage, hφ])
          (by rwa [Set.mem_preimage, hφ]) (h.preimage φ) x y }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor induced by the identity map is the identity functor. -/
theorem push_id : push (K := K) (id : Fin (m + 1) → Fin (m + 1)) rfl = 𝟭 _ := rfl

/-- The functor induced by a composite of maps of pointed sets is the composite of the induced
functors, on the nose. -/
theorem push_comp {k l : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (hφ : φ 0 = 0)
    (ψ : Fin (k + 1) → Fin (l + 1)) (hψ : ψ 0 = 0) :
    push (K := K) (ψ ∘ φ) (by simp [hφ, hψ]) = push φ hφ ⋙ push ψ hψ := rfl

section Structure

variable (X : TensorFamily K m)

/-- Adding a label `a` to a set of labels multiplies the tensor product by the factor with
label `a`. -/
theorem V_insert {a : Fin (m + 1)} {S : Set (Fin (m + 1))} (ha : a ≠ 0) (hS : 0 ∉ S)
    (haS : a ∉ S) : X.V (insert a S) = X.V {a} * X.V S :=
  X.V_union {a} S (fun h => ha h.symm) hS (Set.disjoint_singleton_left.mpr haS)

/-- The tensor product over a disjoint union of sets of labels is the tensor product of the
tensor products over the two sets: the linear equivalence given by the multiplication of the
ambient algebra. -/
noncomputable def mulEquiv (S T : Set (Fin (m + 1))) (hS : 0 ∉ S) (hT : 0 ∉ T)
    (h : Disjoint S T) : X.V S ⊗[K] X.V T ≃ₗ[K] X.V (S ∪ T) :=
  (X.linearDisjoint S T hS hT h).mulMap.trans (LinearEquiv.ofEq _ _ (X.V_union S T hS hT h).symm)

/-- The equivalence `mulEquiv` sends a pure tensor to the product of its entries. -/
theorem coe_mulEquiv_tmul (S T : Set (Fin (m + 1))) (hS : 0 ∉ S) (hT : 0 ∉ T)
    (h : Disjoint S T) (x : X.V S) (y : X.V T) :
    (X.mulEquiv S T hS hT h (x ⊗ₜ y) : X.R) = x * y :=
  rfl

/-- The product of vectors of the factors with labels in `S` lies in the tensor product
over `S`. -/
theorem finprod_mem {S : Set (Fin (m + 1))} (hS : 0 ∉ S) (x : ∀ a, X.V {a}) :
    ∏ᶠ a ∈ S, (x a : X.R) ∈ X.V S := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [finprod_mem_empty]
    exact X.one_mem
  | @insert a S haS hfin ih =>
    have ha : a ≠ 0 := fun h => hS (h ▸ Set.mem_insert a S)
    have hS' : 0 ∉ S := fun h => hS (Set.mem_insert_of_mem a h)
    rw [finprod_mem_insert _ haS hfin, X.V_insert ha hS' haS]
    exact Submodule.mul_mem_mul (x a).2 (ih hS')

/-- The pure tensor over a set `S` of labels of a family of vectors, one in every factor: the
product of the vectors with labels in `S`, as an element of the tensor product over `S`. -/
noncomputable def prodOn (S : Set (Fin (m + 1))) (hS : 0 ∉ S) (x : ∀ a, X.V {a}) : X.V S :=
  ⟨∏ᶠ a ∈ S, (x a : X.R), X.finprod_mem hS x⟩

/-- The pure tensor of a family of vectors is their product in the ambient algebra. -/
theorem coe_prodOn (S : Set (Fin (m + 1))) (hS : 0 ∉ S) (x : ∀ a, X.V {a}) :
    (X.prodOn S hS x : X.R) = ∏ᶠ a ∈ S, (x a : X.R) :=
  rfl

/-- The tensor product over a set of labels is spanned by the products of vectors of the
factors. -/
theorem span_range_finprod {S : Set (Fin (m + 1))} (hS : 0 ∉ S) :
    Submodule.span K (Set.range fun x : ∀ a, X.V {a} => ∏ᶠ a ∈ S, (x a : X.R)) = X.V S := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    simp only [finprod_mem_empty, Set.range_const, X.V_empty, Submodule.one_eq_span]
  | @insert a S haS hfin ih =>
    have ha : a ≠ 0 := fun h => hS (h ▸ Set.mem_insert a S)
    have hS' : 0 ∉ S := fun h => hS (Set.mem_insert_of_mem a h)
    rw [X.V_insert ha hS' haS, ← ih hS']
    conv_rhs => rw [← Submodule.span_eq (X.V {a})]
    rw [Submodule.span_mul_span]
    congr 1
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x a, (x a).2, _, ⟨x, rfl⟩,
        (finprod_mem_insert (fun b => (x b : X.R)) haS hfin).symm⟩
    · rintro ⟨y, hy, _, ⟨x, rfl⟩, rfl⟩
      classical
      refine ⟨Function.update x a ⟨y, hy⟩, ?_⟩
      simp only
      rw [finprod_mem_insert _ haS hfin, Function.update_self]
      congr 1
      refine finprod_mem_congr rfl fun b hb => ?_
      rw [Function.update_of_ne (fun h : b = a => haS (h ▸ hb))]

/-- The pure tensors span the tensor product over a set of labels. -/
theorem span_range_prodOn (S : Set (Fin (m + 1))) (hS : 0 ∉ S) :
    Submodule.span K (Set.range (X.prodOn S hS)) = ⊤ := by
  apply Submodule.map_injective_of_injective (X.V S).injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  exact X.span_range_finprod hS

/-- The empty tensor product is a line: the linear equivalence from the field sending `1` to
the unit of the ambient algebra. -/
noncomputable def unitEquiv : K ≃ₗ[K] X.V ∅ :=
  (LinearEquiv.toSpanNonzeroSingleton K X.R 1 one_ne_zero).trans
    (LinearEquiv.ofEq _ _ (by rw [X.V_empty, Submodule.one_eq_span]))

/-- The equivalence `unitEquiv` sends `1` to the unit of the ambient algebra. -/
theorem coe_unitEquiv_one : (X.unitEquiv 1 : X.R) = 1 := by
  simp [unitEquiv]

end Structure

section Hom

variable {X Y : TensorFamily K m}

/-- A morphism sends a product of vectors of the factors to the product of their images. -/
theorem Hom.coe_app_finprod (f : X ⟶ Y) {S : Set (Fin (m + 1))} (hS : 0 ∉ S)
    (x : ∀ a, X.V {a}) :
    (f.app S (X.prodOn S hS x) : Y.R) = ∏ᶠ a ∈ S, (f.app {a} (x a) : Y.R) := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [finprod_mem_empty, ← f.app_one]
    congr 2
    exact Subtype.ext (finprod_mem_empty)
  | @insert a S haS hfin ih =>
    have ha : (0 : Fin (m + 1)) ∉ ({a} : Set (Fin (m + 1))) :=
      fun h => hS (h ▸ Set.mem_insert a S)
    have hS' : 0 ∉ S := fun h => hS (Set.mem_insert_of_mem a h)
    rw [finprod_mem_insert _ haS hfin, ← ih hS',
      ← f.app_mul {a} S ha hS' (Set.disjoint_singleton_left.mpr haS)]
    change (f.app ({a} ∪ S) _ : Y.R) = _
    congr 2
    exact Subtype.ext (finprod_mem_insert _ haS hfin)

/-- A morphism sends a pure tensor to the pure tensor of the images. -/
theorem Hom.app_prodOn (f : X ⟶ Y) (S : Set (Fin (m + 1))) (hS : 0 ∉ S) (x : ∀ a, X.V {a}) :
    f.app S (X.prodOn S hS x) = Y.prodOn S hS fun a => f.app {a} (x a) :=
  Subtype.ext (f.coe_app_finprod hS x)

/-- A morphism is determined by its components at the single labels. -/
theorem Hom.ext_of_singleton {f g : X ⟶ Y}
    (h : ∀ a : Fin (m + 1), a ≠ 0 → f.app {a} = g.app {a}) : f = g := by
  apply Hom.ext
  funext S
  by_cases hS : 0 ∈ S
  · ext x
    have hx : x = 0 := Subtype.ext (by simpa [X.V_of_zero_mem S hS] using x.2)
    rw [hx, map_zero, map_zero]
  · refine LinearMap.ext_on (X.span_range_prodOn S hS) ?_
    rintro _ ⟨x, rfl⟩
    rw [f.app_prodOn, g.app_prodOn]
    apply Subtype.ext
    refine finprod_mem_congr rfl fun a ha => ?_
    exact congrArg (fun φ : X.V {a} →ₗ[K] Y.V {a} => (φ (x a) : Y.R))
      (h a fun h0 => hS (h0 ▸ ha))

/-- Linear maps between the factors have a tensor product over every set of labels: a linear
map between the tensor products sending every pure tensor to the pure tensor of the images. -/
theorem exists_linearMap_prodOn (h : ∀ a : Fin (m + 1), X.V {a} →ₗ[K] Y.V {a})
    (S : Set (Fin (m + 1))) (hS : 0 ∉ S) :
    ∃ F : X.V S →ₗ[K] Y.V S, ∀ x : ∀ a, X.V {a},
      F (X.prodOn S hS x) = Y.prodOn S hS fun a => h a (x a) := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty =>
    refine ⟨Y.unitEquiv.toLinearMap ∘ₗ X.unitEquiv.symm.toLinearMap, fun x => ?_⟩
    have h1 : X.prodOn ∅ hS x = X.unitEquiv 1 :=
      Subtype.ext (by rw [coe_prodOn, finprod_mem_empty, coe_unitEquiv_one])
    rw [h1, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact Subtype.ext (by rw [coe_prodOn, finprod_mem_empty, coe_unitEquiv_one])
  | @insert a S haS hfin ih =>
    have ha : (0 : Fin (m + 1)) ∉ ({a} : Set (Fin (m + 1))) :=
      fun h => hS (h ▸ Set.mem_insert a S)
    have hS' : 0 ∉ S := fun h => hS (Set.mem_insert_of_mem a h)
    have hd : Disjoint ({a} : Set (Fin (m + 1))) S := Set.disjoint_singleton_left.mpr haS
    obtain ⟨F, hF⟩ := ih hS'
    have key : ∀ (Z : Set (Fin (m + 1))) (_ : Z = {a} ∪ S) (h0 : 0 ∉ Z),
        ∃ G : X.V Z →ₗ[K] Y.V Z, ∀ x : ∀ a, X.V {a},
          G (X.prodOn Z h0 x) = Y.prodOn Z h0 fun a => h a (x a) := by
      rintro _ rfl h0
      refine ⟨(Y.mulEquiv {a} S ha hS' hd).toLinearMap ∘ₗ TensorProduct.map (h a) F ∘ₗ
        (X.mulEquiv {a} S ha hS' hd).symm.toLinearMap, fun x => ?_⟩
      have h1 : X.prodOn ({a} ∪ S) h0 x =
          X.mulEquiv {a} S ha hS' hd (x a ⊗ₜ X.prodOn S hS' x) :=
        Subtype.ext (finprod_mem_insert _ haS hfin)
      rw [h1, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, hF]
      exact Subtype.ext
        (finprod_mem_insert (fun b => (h b (x b) : Y.R)) haS hfin).symm
    exact key _ (Set.insert_eq a S) hS

/-- Every family of linear maps between the factors is the family of the components at the
single labels of a morphism. -/
theorem exists_hom_app_singleton (h : ∀ a : Fin (m + 1), X.V {a} →ₗ[K] Y.V {a}) :
    ∃ f : X ⟶ Y, ∀ a : Fin (m + 1), a ≠ 0 → f.app {a} = h a := by
  classical
  choose F hF using fun S (hS : 0 ∉ S) => exists_linearMap_prodOn h S hS
  have key : ∀ (S T : Set (Fin (m + 1))) (hS : 0 ∉ S) (hT : 0 ∉ T) (hd : Disjoint S T)
      (x : X.V S) (y : X.V T),
      (F (S ∪ T) (by simp [hS, hT]) ⟨x * y, X.mul_mem hS hT hd x.2 y.2⟩ : Y.R) =
        F S hS x * F T hT y := by
    intro S T hS hT hd
    have hST : (0 : Fin (m + 1)) ∉ S ∪ T := by simp [hS, hT]
    let B₁ : X.V S →ₗ[K] X.V T →ₗ[K] Y.R :=
      (TensorProduct.mk K (X.V S) (X.V T)).compr₂
        ((Y.V (S ∪ T)).subtype ∘ₗ F (S ∪ T) hST ∘ₗ (X.mulEquiv S T hS hT hd).toLinearMap)
    let B₂ : X.V S →ₗ[K] X.V T →ₗ[K] Y.R :=
      (LinearMap.mul K Y.R).compl₁₂ ((Y.V S).subtype ∘ₗ F S hS) ((Y.V T).subtype ∘ₗ F T hT)
    suffices hB : B₁ = B₂ from fun x y => congrArg (fun B => B x y) hB
    refine LinearMap.ext_on (X.span_range_prodOn S hS) ?_
    rintro _ ⟨u, rfl⟩
    refine LinearMap.ext_on (X.span_range_prodOn T hT) ?_
    rintro _ ⟨v, rfl⟩
    change (F (S ∪ T) hST (X.mulEquiv S T hS hT hd (X.prodOn S hS u ⊗ₜ X.prodOn T hT v)) : Y.R) =
      F S hS (X.prodOn S hS u) * F T hT (X.prodOn T hT v)
    have hw : X.mulEquiv S T hS hT hd (X.prodOn S hS u ⊗ₜ X.prodOn T hT v) =
        X.prodOn (S ∪ T) hST fun a => if a ∈ S then u a else v a := by
      apply Subtype.ext
      rw [coe_mulEquiv_tmul, coe_prodOn, coe_prodOn, coe_prodOn,
        finprod_mem_union hd S.toFinite T.toFinite]
      congr 1
      · exact finprod_mem_congr rfl fun a ha => by rw [if_pos ha]
      · exact finprod_mem_congr rfl fun a ha => by
          rw [if_neg (Set.disjoint_right.mp hd ha)]
    rw [hw, hF, hF, hF, coe_prodOn, coe_prodOn, coe_prodOn,
      finprod_mem_union hd S.toFinite T.toFinite]
    congr 1
    · exact finprod_mem_congr rfl fun a ha => by rw [if_pos ha]
    · exact finprod_mem_congr rfl fun a ha => by
        rw [if_neg (Set.disjoint_right.mp hd ha)]
  refine ⟨
    { app := fun S => if hS : 0 ∈ S then 0 else F S hS
      app_one := ?_
      app_mul := ?_ }, ?_⟩
  · rw [dif_neg (Set.notMem_empty 0)]
    have h1 : (⟨1, X.one_mem⟩ : X.V ∅) = X.prodOn ∅ (Set.notMem_empty 0) fun _ => 0 :=
      Subtype.ext (by rw [coe_prodOn, finprod_mem_empty])
    rw [h1, hF, coe_prodOn, finprod_mem_empty]
  · intro S T hS hT hd x y
    have hST : (0 : Fin (m + 1)) ∉ S ∪ T := by simp [hS, hT]
    rw [dif_neg hS, dif_neg hT, dif_neg hST]
    exact key S T hS hT hd x y
  · intro a ha
    have ha' : (0 : Fin (m + 1)) ∉ ({a} : Set (Fin (m + 1))) := fun h0 => ha h0.symm
    refine (dif_neg ha').trans ?_
    ext x
    have h1 : x = X.prodOn {a} ha' (Function.update (fun _ => 0) a x) :=
      Subtype.ext (by rw [coe_prodOn, finprod_mem_singleton, Function.update_self])
    conv_lhs => rw [h1]
    rw [hF, coe_prodOn, finprod_mem_singleton, Function.update_self]

end Hom

section Atoms

variable {X Y : TensorFamily K m}

/-- The components of an isomorphism are linear equivalences. -/
def appEquiv (i : X ≅ Y) (S : Set (Fin (m + 1))) : X.V S ≃ₗ[K] Y.V S :=
  LinearEquiv.ofLinearMap (i.hom.app S) (i.inv.app S)
    (congrArg (fun f : Y ⟶ Y => f.app S) i.inv_hom_id)
    (congrArg (fun f : X ⟶ X => f.app S) i.hom_inv_id)

/-- A morphism is determined by its components at sets `A β` of labels, one for every index
`β` from `1` to `m`, when `A β` is the set with the one element `β`. The sets `A β` need not be
given in this form: they may be preimages of single labels under a map of pointed sets. -/
theorem Hom.ext_of_atoms (A : Fin m → Set (Fin (m + 1))) (hA : ∀ β, A β = {β.succ})
    {f g : X ⟶ Y} (h : ∀ β, f.app (A β) = g.app (A β)) : f = g := by
  obtain rfl : A = fun β => {β.succ} := funext hA
  refine Hom.ext_of_singleton fun a ha => ?_
  obtain ⟨β, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
  exact h β

/-- Every family of linear maps between the factors is the family of components of a morphism,
the factors being given as the tensor products over sets `A β` with the one element `β`. -/
theorem exists_hom_app_atoms (A : Fin m → Set (Fin (m + 1))) (hA : ∀ β, A β = {β.succ})
    (h : ∀ β, X.V (A β) →ₗ[K] Y.V (A β)) : ∃ f : X ⟶ Y, ∀ β, f.app (A β) = h β := by
  obtain rfl : A = fun β => {β.succ} := funext hA
  obtain ⟨f, hf⟩ := exists_hom_app_singleton (X := X) (Y := Y)
    (Fin.cases (motive := fun a => X.V {a} →ₗ[K] Y.V {a}) 0 h)
  exact ⟨f, fun β => (hf β.succ (Fin.succ_ne_zero β)).trans (Fin.cases_succ _)⟩

/-- Every family of linear equivalences between the factors is the family of components of an
isomorphism. -/
theorem exists_iso_app_atoms (A : Fin m → Set (Fin (m + 1))) (hA : ∀ β, A β = {β.succ})
    (e : ∀ β, X.V (A β) ≃ₗ[K] Y.V (A β)) :
    ∃ i : X ≅ Y, ∀ β, i.hom.app (A β) = (e β).toLinearMap := by
  obtain ⟨f, hf⟩ := exists_hom_app_atoms A hA fun β => (e β).toLinearMap
  obtain ⟨g, hg⟩ := exists_hom_app_atoms A hA fun β => (e β).symm.toLinearMap
  refine ⟨⟨f, g, Hom.ext_of_atoms A hA fun β => ?_, Hom.ext_of_atoms A hA fun β => ?_⟩, hf⟩
  · change g.app (A β) ∘ₗ f.app (A β) = LinearMap.id
    rw [hf, hg, LinearEquiv.symm_comp]
  · change f.app (A β) ∘ₗ g.app (A β) = LinearMap.id
    rw [hf, hg, LinearEquiv.comp_symm]

end Atoms

end TensorFamily

end HigherCat
