/-
The set of classes of simple objects in the Grothendieck ring of a multifusion category, and the
Grothendieck ring of finite-dimensional vector spaces.
-/
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecExtension

/-!
# The simple classes as a distinguished basis

The set `simpleClasses C` of classes of simple objects in the Grothendieck ring of a monoidal
category `C` is the distinguished basis of the ring when `C` is a multifusion category. This file
states this for the set itself and transports it along a ring isomorphism.

* `Submodule.span_eq_top_of_ringEquiv_image`, `LinearIndependent.of_ringEquiv_image`: a set whose
  image under a ring isomorphism spans, or is linearly independent over `ℤ`, has the same
  property.
* `TensorCat.GrothendieckRing.span_simpleClasses_of_isLocallyFinite`,
  `TensorCat.GrothendieckRing.finite_simpleClasses`,
  `TensorCat.GrothendieckRing.linearIndependent_simpleClasses`: the simple classes span, are
  finite in number, and are linearly independent.
* `TensorCat.GrothendieckRing.isZPlusRing_of_range_eq`, `IsZPlusRing.of_map_ringEquiv`: a basis
  formed by the simple classes makes the Grothendieck ring a `ℤ₊`-ring, and this is transported
  along a ring isomorphism.
* `TensorCat.isMultifusion_of_finite_simpleClasses`: a semisimple multitensor category with
  finitely many simple classes is a multifusion category.
* `TensorCat.isMultifusion_fgModuleCat_of_finite`: vector spaces over a finite extension of `k`
  form a multifusion category over `k`.
* `TensorCat.GrothendieckRing.intEquivFGModuleCat k`: the Grothendieck ring of finite-dimensional
  vector spaces is `ℤ`, and its only simple class is `1`.
-/

section Transfer

variable {R A : Type*} [Ring R] [Ring A]

/-- A set of elements of a ring spans it as an abelian group as soon as its image under a ring
isomorphism spans the target. -/
theorem Submodule.span_eq_top_of_ringEquiv_image (e : R ≃+* A) {B : Set R}
    (h : Submodule.span ℤ (e '' B) = ⊤) : Submodule.span ℤ B = ⊤ := by
  have h1 : (Submodule.span ℤ B).map (e : R →+ A).toIntLinearMap = Submodule.span ℤ (e '' B) := by
    rw [Submodule.map_span]
    rfl
  rw [eq_top_iff]
  intro r _
  have h2 : e r ∈ (Submodule.span ℤ B).map (e : R →+ A).toIntLinearMap := by
    rw [h1, h]
    exact Submodule.mem_top
  obtain ⟨r', hr', hrr'⟩ := h2
  have h3 : r' = r := e.injective hrr'
  exact h3 ▸ hr'

/-- A set of elements of a ring is linearly independent over `ℤ` as soon as its image under a
ring isomorphism is. -/
theorem LinearIndependent.of_ringEquiv_image (e : R ≃+* A) {B : Set R}
    (h : LinearIndependent ℤ (fun x : (e '' B : Set A) => (x : A))) :
    LinearIndependent ℤ (fun b : B => (b : R)) := by
  have h1 : LinearIndependent ℤ (fun b : B => e (b : R)) :=
    h.comp (fun b : B => (⟨e b, Set.mem_image_of_mem e b.2⟩ : (e '' B : Set A)))
      fun b b' hbb' => Subtype.ext (e.injective (congrArg Subtype.val hbb'))
  exact LinearIndependent.of_comp (e : R →+ A).toIntLinearMap h1

/-- A basis of a ring makes it a `ℤ₊`-ring as soon as its image under a ring isomorphism
does. -/
theorem IsZPlusRing.of_map_ringEquiv {ι : Type*} (e : R ≃+* A) (b : Module.Basis ι ℤ R)
    (h : IsZPlusRing (b.map e.toAddEquiv.toIntLinearEquiv)) : IsZPlusRing b := by
  have hrepr : ∀ x : R, (b.map e.toAddEquiv.toIntLinearEquiv).repr (e x) = b.repr x := by
    intro x
    rw [Module.Basis.map_repr]
    simp
  refine ⟨fun i j l => ?_, fun i => ?_⟩
  · have := h.1 i j l
    rw [Module.Basis.map_apply, Module.Basis.map_apply] at this
    change 0 ≤ (b.map e.toAddEquiv.toIntLinearEquiv).repr (e (b i) * e (b j)) l at this
    rwa [← map_mul, hrepr] at this
  · have := h.2 i
    rwa [← map_one e, hrepr] at this

end Transfer

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace GrothendieckRing

section Generic

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a locally finite linear monoidal category the classes of the simple objects span the
Grothendieck ring as an abelian group. -/
theorem span_simpleClasses_of_isLocallyFinite [IsLocallyFinite k C] :
    Submodule.span ℤ (simpleClasses C) = ⊤ := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact span_simpleClasses hfl

/-- In a locally finite linear monoidal category, a basis of the Grothendieck ring formed by
the classes of the simple objects makes it a `ℤ₊`-ring: the structure constants and the
coordinates of the unit are non-negative. -/
theorem isZPlusRing_of_range_eq [IsLocallyFinite k C] {ι : Type*}
    (b : Basis ι ℤ (GrothendieckRing C)) (hb : Set.range b = simpleClasses C) :
    IsZPlusRing b := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  refine ⟨isZPlusBasis_of_range_eq b hb hfl, fun i => ?_⟩
  rw [← mk_unit]
  exact repr_mk_nonneg b hb hfl _ i

/-- A finite linear abelian monoidal category has finitely many classes of simple objects in
its Grothendieck ring. -/
theorem finite_simpleClasses [IsFiniteAbelian k C] : (simpleClasses C).Finite := by
  obtain ⟨n, S, -, hS⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  refine (Set.finite_range fun i => (mk (S i) : GrothendieckRing C)).subset ?_
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨i, ⟨e⟩⟩ := hS X hX
  exact ⟨i, (mk_eq_of_iso e).symm⟩

/-- In a semisimple multitensor category the classes of the simple objects are linearly
independent in the Grothendieck ring. -/
theorem linearIndependent_simpleClasses [IsMultitensor k C] [IsSemisimple C] :
    LinearIndependent ℤ (fun x : simpleClasses C => (x : GrothendieckRing C)) := by
  obtain ⟨b, hb⟩ := exists_basis_range_eq_simpleClasses k (C := C)
  exact LinearIndependent.linearIndepOn_id' b.linearIndependent hb

end Generic

end GrothendieckRing

section Multifusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A semisimple multitensor category whose Grothendieck ring has finitely many classes of
simple objects is a multifusion category. -/
theorem isMultifusion_of_finite_simpleClasses [IsMultitensor k C] [IsSemisimple C]
    (h : (GrothendieckRing.simpleClasses C).Finite) : IsMultifusion k C := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_range_eq_simpleClasses k (C := C)
  have hfin : Finite (SimpleClass C) := by
    have h1 : (Set.range b).Finite := hb ▸ h
    have := h1.to_subtype
    exact Finite.of_injective_finite_range b.injective
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
  have hproj : EnoughProjectives C := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    exact ⟨fun X => ⟨{ p := X
                       projective := CategoryTheory.Semisimple.projective_of_isSemisimple
                         (fun Y => IsSemisimple.isSemisimpleObject Y) X
                       f := 𝟙 X }⟩⟩
  exact
    { enoughProjectives := hproj
      finite_simples := ⟨n, fun i => (e.symm i).out, fun i => inferInstance, fun X hX =>
        ⟨e (SimpleClass.mk X), by
          change Nonempty (X ≅ (e.symm (e (SimpleClass.mk X))).out)
          rw [Equiv.symm_apply_apply]
          exact ⟨(SimpleClass.nonempty_out_mk_iso X).some.symm⟩⟩⟩
      isSemisimpleObject := IsSemisimple.isSemisimpleObject }

/-- For a finite field extension `K / k`, the finite-dimensional vector spaces over `K` form a
multifusion category over `k`. -/
theorem isMultifusion_fgModuleCat_of_finite (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] : IsMultifusion k (FGModuleCat.{u} K) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := fgModuleCat_finite_hom_of_finite k K
  hasFiniteLength :=
    fgModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step
  rigid := fgModuleCat_nonempty_rigidCategory
  monoidalPreadditiveB := inferInstance
  monoidalLinear := fgModuleCat_monoidalLinear_of_algebra k K
  enoughProjectives := fgModuleCat_enoughProjectives
  finite_simples := fgModuleCat_finite_simples
  isSemisimpleObject := fun V => .of_bicone (fgModuleCat_exists_bicone_simple V)

end Multifusion

namespace GrothendieckRing

section Vec

universe u'

variable (k : Type u') [Field k]

/-- The only class of a simple object in the Grothendieck ring of finite-dimensional vector
spaces is the identity, the class of the ground field. -/
theorem simpleClasses_fgModuleCat : simpleClasses (FGModuleCat.{u'} k) = {1} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨e⟩ := fgModuleCat_simple_iso X
    rw [mk_eq_of_iso e]
    exact mk_unit
  · rintro rfl
    exact ⟨FGModuleCat.of k k, fgModuleCat_simple_field, mk_unit.symm⟩

/-- The dimension homomorphism from the Grothendieck ring of finite-dimensional vector spaces
to the integers is bijective. -/
theorem dimHom_bijective : Function.Bijective (dimHom k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x ∈ Submodule.span ℤ ({1} : Set (GrothendieckRing (FGModuleCat.{u'} k))) := by
      rw [← simpleClasses_fgModuleCat, span_simpleClasses
        (fgModuleCat_induction_simple_extension HasFiniteLength.zero HasFiniteLength.step)]
      exact Submodule.mem_top
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    rw [map_zsmul, map_one, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]
  · intro n
    exact ⟨(n : GrothendieckRing (FGModuleCat.{u'} k)), map_intCast _ n⟩

/-- The ring isomorphism from the integers to the Grothendieck ring of finite-dimensional
vector spaces; its inverse is the dimension. -/
noncomputable def intEquivFGModuleCat : ℤ ≃+* GrothendieckRing (FGModuleCat.{u'} k) :=
  (RingEquiv.ofBijective (dimHom k) (dimHom_bijective k)).symm

/-- The inverse of the isomorphism from the integers sends the class of a vector space to its
dimension. -/
theorem intEquivFGModuleCat_symm_mk (V : FGModuleCat.{u'} k) :
    (intEquivFGModuleCat k).symm (mk V) = finrank k V :=
  dimHom_mk k V

/-- The isomorphism from the integers maps `{1}` onto the set of classes of simple objects. -/
theorem intEquivFGModuleCat_image :
    intEquivFGModuleCat k '' {1} = simpleClasses (FGModuleCat.{u'} k) := by
  rw [Set.image_singleton, map_one, simpleClasses_fgModuleCat]

/-- The Grothendieck ring of finite-dimensional vector spaces is infinite. -/
theorem infinite_fgModuleCat : Infinite (GrothendieckRing (FGModuleCat.{u'} k)) :=
  Infinite.of_injective _ (intEquivFGModuleCat k).injective

end Vec

end GrothendieckRing

end TensorCat
