import Canon.Lemmas.HigherCat.TensorFamily
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Segal condition for tuples of vector spaces with their tensor products

For a field `K`, the category `HigherCat.TensorFamily K m` of `m`-tuples of vector spaces with
all their tensor products is equivalent to the `m`-fold power of the category
`HigherCat.TensorFamily K 1`, by the functor induced by the `m` Segal maps from `⟨m⟩` to `⟨1⟩`.
The functor is fully faithful because a morphism is determined by its components at the single
labels, which are arbitrary. It is essentially surjective because every `m`-tuple of vector
spaces is realised in a polynomial algebra: the free commutative algebra on the disjoint union
of bases of the spaces, in which the products of one basis vector from each space of a
subfamily are linearly independent monomials.

The same holds for the full subcategories of tuples of finite-dimensional spaces.

## Main definitions

* `HigherCat.TensorFamily.free K W`: the tuple of the vector spaces `W i`, realised in a
  polynomial algebra.
* `HigherCat.TensorFamily.segalFunctor K m`: the functor to the `m`-fold power induced by the
  Segal maps.
* `HigherCat.TensorFamily.finiteDimensional K m`: the tuples all of whose tensor products are
  finite-dimensional.

## Main statements

* `HigherCat.TensorFamily.isEquivalence_segalFunctor`: the Segal functor is an equivalence.
* `HigherCat.TensorFamily.isEquivalence_fdSegalFunctor`: so is its restriction to the tuples
  of finite-dimensional spaces.
-/

universe u

open CategoryTheory

namespace HigherCat

namespace TensorFamily

variable {K : Type u} [Field K] {m : ℕ}

section Free

variable (K)
variable (W : Fin m → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- The variables of the polynomial algebra realising a family of vector spaces: the pairs of
an index `i` and an element of a chosen basis of the space `W i`. -/
abbrev FreeVar : Type u :=
  Σ i : Fin m, Module.Free.ChooseBasisIndex K (W i)

/-- The exponents of the monomials all of whose variables belong to the spaces with index in
the set `A`. -/
def freeExponents (A : Set (Fin m)) : Set (FreeVar K W →₀ ℕ) :=
  {d | ∀ x ∈ d.support, x.1 ∈ A}

/-- The monomial with a given exponent whose variables belong to the spaces with index
in `A`. -/
noncomputable def freeMonomial (A : Set (Fin m)) (d : freeExponents K W A) :
    MvPolynomial (FreeVar K W) K :=
  MvPolynomial.monomial (d : FreeVar K W →₀ ℕ) 1

/-- The polynomials in the variables that belong to the spaces with index in `A`: the span of
the monomials in these variables. -/
noncomputable def freeBlock (A : Set (Fin m)) : Submodule K (MvPolynomial (FreeVar K W) K) :=
  Submodule.span K (Set.range (freeMonomial K W A))

/-- The monomials in the variables of the spaces with index in `A` are linearly
independent. -/
theorem linearIndependent_freeMonomial (A : Set (Fin m)) :
    LinearIndependent K (freeMonomial K W A) := by
  have h := (MvPolynomial.basisMonomials (FreeVar K W) K).linearIndependent.comp
    (Subtype.val : freeExponents K W A → _) Subtype.val_injective
  rwa [MvPolynomial.coe_basisMonomials] at h

/-- A monomial in the variables of two disjoint families of spaces determines its two
parts. -/
theorem add_injective_freeExponents {A B : Set (Fin m)} (h : Disjoint A B) :
    Function.Injective fun p : freeExponents K W A × freeExponents K W B =>
      (p.1 : FreeVar K W →₀ ℕ) + (p.2 : FreeVar K W →₀ ℕ) := by
  rintro ⟨⟨d, hd⟩, ⟨e, he⟩⟩ ⟨⟨d', hd'⟩, ⟨e', he'⟩⟩ hp
  have hp' : d + e = d' + e' := hp
  have key : d = d' := by
    ext x
    by_cases hx : x.1 ∈ A
    · have h1 : e x = 0 := by
        by_contra h0
        exact Set.disjoint_left.mp h hx (he x (Finsupp.mem_support_iff.mpr h0))
      have h2 : e' x = 0 := by
        by_contra h0
        exact Set.disjoint_left.mp h hx (he' x (Finsupp.mem_support_iff.mpr h0))
      have h3 := DFunLike.congr_fun hp' x
      simpa [h1, h2] using h3
    · have h1 : d x = 0 := by
        by_contra h0
        exact hx (hd x (Finsupp.mem_support_iff.mpr h0))
      have h2 : d' x = 0 := by
        by_contra h0
        exact hx (hd' x (Finsupp.mem_support_iff.mpr h0))
      rw [h1, h2]
  subst key
  have key' : e = e' := add_left_cancel hp'
  subst key'
  rfl

/-- The polynomials in the variables of two disjoint families of spaces are linearly disjoint:
their products are linearly independent, because the products of monomials are distinct
monomials. -/
theorem freeBlock_linearDisjoint {A B : Set (Fin m)} (h : Disjoint A B) :
    (freeBlock K W A).LinearDisjoint (freeBlock K W B) := by
  unfold freeBlock
  refine Submodule.LinearDisjoint.of_basis_mul _ _
    (Module.Basis.span (linearIndependent_freeMonomial K W A))
    (Module.Basis.span (linearIndependent_freeMonomial K W B)) ?_
  have h1 := (MvPolynomial.basisMonomials (FreeVar K W) K).linearIndependent.comp _
    (add_injective_freeExponents K W h)
  rw [MvPolynomial.coe_basisMonomials] at h1
  have h2 : (fun p : freeExponents K W A × freeExponents K W B =>
      ((Module.Basis.span (linearIndependent_freeMonomial K W A) p.1 :
          Submodule.span K (Set.range (freeMonomial K W A))) : MvPolynomial (FreeVar K W) K) *
        ((Module.Basis.span (linearIndependent_freeMonomial K W B) p.2 :
          Submodule.span K (Set.range (freeMonomial K W B))) : MvPolynomial (FreeVar K W) K)) =
      (fun s => MvPolynomial.monomial s (1 : K)) ∘
        fun p : freeExponents K W A × freeExponents K W B =>
          (p.1 : FreeVar K W →₀ ℕ) + (p.2 : FreeVar K W →₀ ℕ) := by
    funext p
    rw [Module.Basis.span_apply, Module.Basis.span_apply]
    simp [freeMonomial]
  rw [h2]
  exact h1

/-- The constants are polynomials in the variables of any family of spaces. -/
theorem one_le_freeBlock (A : Set (Fin m)) : 1 ≤ freeBlock K W A := by
  rw [Submodule.one_le]
  refine Submodule.subset_span ⟨⟨0, fun x hx => ?_⟩, rfl⟩
  simp at hx

/-- The polynomials in the variables of a family of spaces are closed under
multiplication. -/
theorem freeBlock_mul_le (A : Set (Fin m)) :
    freeBlock K W A * freeBlock K W A ≤ freeBlock K W A := by
  unfold freeBlock
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨⟨d.1 + e.1, fun x hx => ?_⟩, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
    · exact d.2 x h
    · exact e.2 x h
  · simp [freeMonomial]

/-- The span of the variables that belong to the space with index `i`: a copy of `W i`. -/
noncomputable def freeAtom (i : Fin m) : Submodule K (MvPolynomial (FreeVar K W) K) :=
  Submodule.span K (Set.range fun b : Module.Free.ChooseBasisIndex K (W i) =>
    (MvPolynomial.X ⟨i, b⟩ : MvPolynomial (FreeVar K W) K))

/-- The variables of the space with index `i` are polynomials in the variables of every family
containing `i`. -/
theorem freeAtom_le_freeBlock {i : Fin m} {A : Set (Fin m)} (hi : i ∈ A) :
    freeAtom K W i ≤ freeBlock K W A := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, rfl⟩
  refine Submodule.subset_span ⟨⟨Finsupp.single ⟨i, b⟩ 1, fun x hx => ?_⟩, rfl⟩
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hx
  rw [hx]
  exact hi

/-- The product of the copies of the spaces with index in `A` consists of polynomials in their
variables. -/
theorem finprod_freeAtom_le (A : Set (Fin m)) :
    ∏ᶠ i ∈ A, freeAtom K W i ≤ freeBlock K W A :=
  finprod_mem_induction (fun M => M ≤ freeBlock K W A) (one_le_freeBlock K W A)
    (fun _ _ hM hN => (mul_le_mul' hM hN).trans (freeBlock_mul_le K W A))
    fun _ hi => freeAtom_le_freeBlock K W hi

/-- The products of the copies of the spaces over two disjoint sets of indices are linearly
disjoint. -/
theorem finprod_freeAtom_linearDisjoint {A B : Set (Fin m)} (h : Disjoint A B) :
    (∏ᶠ i ∈ A, freeAtom K W i).LinearDisjoint (∏ᶠ i ∈ B, freeAtom K W i) :=
  (freeBlock_linearDisjoint K W h).of_le_of_flat_left (finprod_freeAtom_le K W A)
    (finprod_freeAtom_le K W B)

/-- The tuple of the vector spaces `W i` with their tensor products, realised in the polynomial
algebra on the disjoint union of chosen bases of the spaces: the factor with label `i + 1` is
the span of the variables of `W i`, and the tensor product over a set of labels is the product
of its factors, spanned by the monomials with one variable from each of them. -/
noncomputable abbrev free : TensorFamily K m where
  R := MvPolynomial (FreeVar K W) K
  V S := ⨆ _ : (0 : Fin (m + 1)) ∉ S, ∏ᶠ i ∈ Fin.succ ⁻¹' S, freeAtom K W i
  V_empty := by
    rw [iSup_pos (Set.notMem_empty 0), Set.preimage_empty, finprod_mem_empty]
  V_of_zero_mem S hS := by
    rw [iSup_neg (not_not.mpr hS)]
  V_union S T hS hT h := by
    have hST : (0 : Fin (m + 1)) ∉ S ∪ T := by simp [hS, hT]
    rw [iSup_pos hS, iSup_pos hT, iSup_pos hST, Set.preimage_union,
      finprod_mem_union (h.preimage _) (Set.toFinite _) (Set.toFinite _)]
  linearDisjoint S T hS hT h := by
    rw [iSup_pos hS, iSup_pos hT]
    exact finprod_freeAtom_linearDisjoint K W (h.preimage _)

/-- The factor with label `i + 1` of the tuple realised in the polynomial algebra is the span
of the variables of `W i`. -/
theorem free_V_singleton (i : Fin m) :
    ((free K W).V {i.succ} : Submodule K (MvPolynomial (FreeVar K W) K)) = freeAtom K W i := by
  have h0 : ((free K W).V {i.succ} : Submodule K (MvPolynomial (FreeVar K W) K)) =
      ⨆ _ : (0 : Fin (m + 1)) ∉ ({i.succ} : Set (Fin (m + 1))),
        ∏ᶠ j ∈ Fin.succ ⁻¹' ({i.succ} : Set (Fin (m + 1))), freeAtom K W j := rfl
  have h : Fin.succ ⁻¹' ({i.succ} : Set (Fin (m + 1))) = {i} := by
    ext j
    simp
  rw [h0, iSup_pos (fun h => Fin.succ_ne_zero i h.symm), h, finprod_mem_singleton]

/-- The variables of the space with index `i` are linearly independent. -/
theorem linearIndependent_freeVar (i : Fin m) :
    LinearIndependent K fun b : Module.Free.ChooseBasisIndex K (W i) =>
      (MvPolynomial.X ⟨i, b⟩ : MvPolynomial (FreeVar K W) K) := by
  have h := (MvPolynomial.basisMonomials (FreeVar K W) K).linearIndependent.comp
    (fun b : Module.Free.ChooseBasisIndex K (W i) =>
      (Finsupp.single (⟨i, b⟩ : FreeVar K W) 1 : FreeVar K W →₀ ℕ))
    (fun b b' hb => by
      have := Finsupp.single_left_injective one_ne_zero hb
      simpa using this)
  rwa [MvPolynomial.coe_basisMonomials] at h

/-- The span of the variables of the space with index `i` is linearly equivalent to `W i`: the
variables correspond to the chosen basis. -/
noncomputable def freeAtomEquiv (i : Fin m) : freeAtom K W i ≃ₗ[K] W i :=
  (Module.Basis.span (linearIndependent_freeVar K W i)).equiv
    (Module.Free.chooseBasis K (W i)) (Equiv.refl _)

/-- The factor with label `i + 1` of the tuple realised in the polynomial algebra is linearly
equivalent to the space `W i`. -/
noncomputable def freeEquiv (i : Fin m) : (free K W).V {i.succ} ≃ₗ[K] W i :=
  (LinearEquiv.ofEq ((free K W).V {i.succ}) (freeAtom K W i) (free_V_singleton K W i)).trans
    (freeAtomEquiv K W i)

end Free

/-- When the factors of a tuple are finite-dimensional, so are all its tensor products. -/
theorem finite_V (X : TensorFamily K m) (h : ∀ β : Fin m, Module.Finite K (X.V {β.succ}))
    (S : Set (Fin (m + 1))) : Module.Finite K (X.V S) := by
  by_cases hS : 0 ∈ S
  · rw [X.V_of_zero_mem S hS]
    infer_instance
  · rw [Module.Finite.iff_fg]
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty =>
      rw [X.V_empty, Submodule.one_eq_span]
      exact Submodule.fg_span_singleton 1
    | @insert a S haS hfin ih =>
      have ha : a ≠ 0 := fun h => hS (h ▸ Set.mem_insert a S)
      have hS' : 0 ∉ S := fun h => hS (Set.mem_insert_of_mem a h)
      rw [X.V_insert ha hS' haS]
      obtain ⟨β, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
      exact ((Module.Finite.iff_fg).mp (h β)).mul (ih hS')

section Segal

/-- The Segal map `γ_β` from `⟨m⟩` to `⟨1⟩` for `1 ≤ β ≤ m`: it sends `β` to `1` and every
other element to the base point. The index `β : Fin m` stands for the element `β + 1`. -/
def segalMap (m : ℕ) (β : Fin m) : Fin (m + 1) → Fin 2 :=
  fun j => if j.val = β.succ.val then 1 else 0

/-- The Segal maps preserve the base point. -/
theorem segalMap_zero (m : ℕ) (β : Fin m) : segalMap m β 0 = 0 :=
  if_neg (Nat.succ_ne_zero β.val).symm

/-- The fibre of the Segal map `γ_β` over `1` is the one label `β`. -/
theorem segalMap_preimage_one (m : ℕ) (β : Fin m) : segalMap m β ⁻¹' {1} = {β.succ} := by
  ext j
  simp [segalMap, Fin.ext_iff]

/-- The only label of `⟨1⟩`. -/
theorem singleton_one_eq (β : Fin 1) : ({1} : Set (Fin 2)) = {β.succ} := by
  obtain rfl : β = 0 := Subsingleton.elim _ _
  rfl

variable (K)

/-- The Segal functor from the `m`-tuples of vector spaces with their tensor products to the
`m`-fold power of the category of vector spaces, in the form of `1`-tuples: its components are
induced by the Segal maps, so that it sends a tuple to the family of its factors. -/
def segalFunctor (m : ℕ) : TensorFamily K m ⥤ ∀ _ : Fin m, TensorFamily K 1 :=
  Functor.pi' fun β => push (segalMap m β) (segalMap_zero m β)

/-- The Segal functor is faithful: a morphism is determined by its components at the single
labels. -/
instance faithful_segalFunctor (m : ℕ) : (segalFunctor K m).Faithful where
  map_injective {X Y} _ _ h :=
    Hom.ext_of_atoms (fun β => segalMap m β ⁻¹' {1}) (segalMap_preimage_one m) fun β =>
      congrArg (fun φ : (push (segalMap m β) (segalMap_zero m β)).obj X ⟶
        (push (segalMap m β) (segalMap_zero m β)).obj Y => φ.app {1}) (congrFun h β)

/-- The Segal functor is full: linear maps between the factors are the components of a
morphism. -/
instance full_segalFunctor (m : ℕ) : (segalFunctor K m).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := exists_hom_app_atoms (X := X) (Y := Y) (fun β => segalMap m β ⁻¹' {1})
      (segalMap_preimage_one m) fun β => (g β).app {1}
    refine ⟨f, funext fun β => ?_⟩
    exact Hom.ext_of_atoms (fun _ => {1}) singleton_one_eq fun _ => hf β

/-- The Segal functor is essentially surjective: every family of vector spaces is the family
of factors of a tuple realised in a polynomial algebra. -/
instance essSurj_segalFunctor (m : ℕ) : (segalFunctor K m).EssSurj where
  mem_essImage Z := by
    have h : ∀ β, ∃ i : (push (segalMap m β) (segalMap_zero m β)).obj
        (free K fun β => (Z β).V {1}) ≅ Z β, True := fun β => by
      obtain ⟨i, -⟩ := exists_iso_app_atoms
        (X := (push (segalMap m β) (segalMap_zero m β)).obj (free K fun β => (Z β).V {1}))
        (Y := Z β) (fun _ => {1}) singleton_one_eq fun _ =>
          (LinearEquiv.ofEq _ _ (congrArg (free K fun β => (Z β).V {1}).V
            (segalMap_preimage_one m β))).trans (freeEquiv K (fun β => (Z β).V {1}) β)
      exact ⟨i, trivial⟩
    exact ⟨free K fun β => (Z β).V {1}, ⟨Pi.isoMk fun β => (h β).choose⟩⟩

/-- The Segal condition for vector spaces: the category of `m`-tuples of vector spaces with
their tensor products is equivalent to the `m`-fold power of the category of `1`-tuples, by
the functor induced by the Segal maps. -/
theorem isEquivalence_segalFunctor (m : ℕ) : (segalFunctor K m).IsEquivalence where

end Segal

section FiniteDimensional

variable (K)

/-- The tuples of vector spaces all of whose tensor products are finite-dimensional;
equivalently, whose factors are finite-dimensional. -/
def finiteDimensional (m : ℕ) : ObjectProperty (TensorFamily K m) :=
  fun X => ∀ S, Module.Finite K (X.V S)

/-- The functor induced by a map of pointed sets between the categories of tuples of
finite-dimensional vector spaces. -/
def fdPush {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (hφ : φ 0 = 0) :
    (finiteDimensional K m).FullSubcategory ⥤ (finiteDimensional K k).FullSubcategory :=
  (finiteDimensional K k).lift ((finiteDimensional K m).ι ⋙ push φ hφ)
    fun X S => X.property (φ ⁻¹' S)

/-- On finite-dimensional spaces too, the functor induced by the identity map is the
identity. -/
theorem fdPush_id (m : ℕ) : fdPush K (id : Fin (m + 1) → Fin (m + 1)) rfl = 𝟭 _ := rfl

/-- On finite-dimensional spaces too, the functor induced by a composite is the composite of
the induced functors. -/
theorem fdPush_comp {m k l : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (hφ : φ 0 = 0)
    (ψ : Fin (k + 1) → Fin (l + 1)) (hψ : ψ 0 = 0) :
    fdPush K (ψ ∘ φ) (by simp [hφ, hψ]) = fdPush K φ hφ ⋙ fdPush K ψ hψ := rfl

/-- The Segal functor for tuples of finite-dimensional vector spaces. -/
def fdSegalFunctor (m : ℕ) :
    (finiteDimensional K m).FullSubcategory ⥤
      ∀ _ : Fin m, (finiteDimensional K 1).FullSubcategory :=
  Functor.pi' fun β => fdPush K (segalMap m β) (segalMap_zero m β)

/-- The Segal condition for finite-dimensional vector spaces: the Segal functor is an
equivalence, since a tuple whose factors are finite-dimensional has finite-dimensional tensor
products. -/
theorem isEquivalence_fdSegalFunctor (m : ℕ) : (fdSegalFunctor K m).IsEquivalence where
  faithful :=
    { map_injective := fun {X Y} f g h => by
        apply ObjectProperty.hom_ext
        apply (segalFunctor K m).map_injective
        funext β
        exact congrArg (fun φ => φ.hom) (congrFun h β) }
  full :=
    { map_surjective := fun {X Y} g => by
        obtain ⟨f, hf⟩ := (segalFunctor K m).map_surjective (X := X.obj) (Y := Y.obj)
          fun β => (g β).hom
        refine ⟨ObjectProperty.homMk f, funext fun β => ?_⟩
        apply ObjectProperty.hom_ext
        exact congrFun hf β }
  essSurj :=
    { mem_essImage := fun Z => by
        obtain ⟨X, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := segalFunctor K m)
          fun β => (Z β).obj
        have hX : finiteDimensional K m X := finite_V X fun β => by
          have e : X.V {β.succ} ≃ₗ[K] (Z β).obj.V {1} :=
            (LinearEquiv.ofEq _ _ (congrArg X.V (segalMap_preimage_one m β).symm)).trans
              (appEquiv (Pi.isoApp i β) {1})
          have := (Z β).property {1}
          exact Module.Finite.equiv e.symm
        exact ⟨⟨X, hX⟩, ⟨Pi.isoMk fun β => ObjectProperty.isoMk _ (Pi.isoApp i β)⟩⟩ }

end FiniteDimensional

end TensorFamily

end HigherCat
