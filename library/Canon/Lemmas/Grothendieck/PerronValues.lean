import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.TensorCat.LengthFunction
import Canon.Lemmas.TensorCat.Vec
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Finprod
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.SimpleClassSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex

section

/-!
# The dimension character of a Grothendieck ring

The dimension of a finite-dimensional vector space is multiplicative on tensor products and
additive on short exact sequences, so it induces a ring homomorphism from the Grothendieck ring
of finite-dimensional vector spaces to `ℤ`. Composing with the homomorphism of Grothendieck
rings induced by an exact monoidal functor `F` to vector spaces gives the character
`[X] ↦ dim F(X)` of the Grothendieck ring of the source.

When `F` is faithful this character is positive on simple objects, and therefore computes the
largest non-negative real eigenvalue of left multiplication by the class of any object: in a
category with a fibre functor, the Frobenius–Perron dimension of an object is the dimension of
the underlying vector space.

* `TensorCat.GrothendieckRing.dimHom k`: the dimension homomorphism on vector spaces.
* `TensorCat.GrothendieckRing.fibreDimHom F`: the character `[X] ↦ dim F(X)`.
* `TensorCat.GrothendieckRing.perronEigenvalue_mk_eq_finrank_obj`: the computation of the
  largest eigenvalue.
* `TensorCat.GrothendieckRing.perronEigenvalue_mk_fgModuleCat`: the case of vector spaces.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Vec

variable (k : Type w) [Field k]

/-- Isomorphic finite-dimensional vector spaces have the same dimension. -/
theorem fgModuleCat_finrank_eq_of_iso {V W : FGModuleCat.{w} k} (e : V ≅ W) :
    finrank k V = finrank k W :=
  LinearEquiv.finrank_eq ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mapIso e).toLinearEquiv

/-- The dimension of a tensor product of finite-dimensional vector spaces is the product of
the dimensions. -/
theorem fgModuleCat_finrank_tensor (V W : FGModuleCat.{w} k) :
    finrank k (V ⊗ W : FGModuleCat.{w} k) = finrank k V * finrank k W :=
  Module.finrank_tensorProduct

/-- The unit object of finite-dimensional vector spaces has dimension one. -/
theorem fgModuleCat_finrank_unit : finrank k (𝟙_ (FGModuleCat.{w} k)) = 1 :=
  Module.finrank_self k

/-- The dimension, as a multiplicative map from the monoid of isomorphism classes of
finite-dimensional vector spaces to the integers. -/
noncomputable def finrankMonoidHom : Skeleton (FGModuleCat.{w} k) →* ℤ where
  toFun g := (finrank k ((fromSkeleton (FGModuleCat.{w} k)).obj g) : ℤ)
  map_one' := by
    rw [Skeleton.one_eq, fgModuleCat_finrank_eq_of_iso k (fromSkeletonToSkeletonIso _),
      fgModuleCat_finrank_unit, Nat.cast_one]
  map_mul' X Y := by
    rw [Skeleton.mul_eq, fgModuleCat_finrank_eq_of_iso k (fromSkeletonToSkeletonIso _),
      fgModuleCat_finrank_tensor, Nat.cast_mul]
    rfl

/-- The value of the dimension map on the class of a vector space. -/
theorem finrankMonoidHom_toSkeleton (V : FGModuleCat.{w} k) :
    finrankMonoidHom k (toSkeleton V) = finrank k V :=
  congrArg Nat.cast (fgModuleCat_finrank_eq_of_iso k (fromSkeletonToSkeletonIso V))

/-- The dimension homomorphism from the Grothendieck ring of finite-dimensional vector spaces
to the integers. -/
noncomputable def dimHom : GrothendieckRing (FGModuleCat.{w} k) →+* ℤ :=
  liftRingHom (finrankMonoidHom k) fun S hS => by
    rw [finrankMonoidHom_toSkeleton, finrankMonoidHom_toSkeleton, finrankMonoidHom_toSkeleton,
      fgModuleCat_finrank_of_shortExact hS, Nat.cast_add]

/-- The dimension homomorphism sends the class of a vector space to its dimension. -/
theorem dimHom_mk (V : FGModuleCat.{w} k) : dimHom k (mk V) = finrank k V := by
  rw [dimHom, liftRingHom_mk, finrankMonoidHom_toSkeleton]

end Vec

section Fibre

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  (F : C ⥤ FGModuleCat.{w} k) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- The character `[X] ↦ dim F(X)` of the Grothendieck ring of a category with an exact
monoidal functor `F` to finite-dimensional vector spaces. -/
noncomputable def fibreDimHom : GrothendieckRing C →+* ℤ :=
  (dimHom k).comp (map F)

/-- The character of a fibre functor sends the class of `X` to the dimension of `F(X)`. -/
theorem fibreDimHom_mk (X : C) : fibreDimHom F (mk X) = finrank k (F.obj X) := by
  rw [fibreDimHom, RingHom.comp_apply, map_mk, dimHom_mk]

variable [F.Faithful]

omit [MonoidalCategory C] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- A faithful additive functor to vector spaces sends a simple object to a space of positive
dimension. -/
theorem finrank_obj_pos_of_simple (X : C) [Simple X] : 0 < finrank k (F.obj X) := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  exact Simple.not_isZero X (isZero_of_finrank_obj_eq_zero F X h)

/-- **Frobenius–Perron dimension from a fibre functor.** Let `C` be an abelian monoidal
category in which every simple object is isomorphic to a member of a finite family `S`, and
`F` a faithful exact monoidal functor from `C` to finite-dimensional vector spaces. Then for
every object `X`, the largest non-negative real eigenvalue of left multiplication by `[X]` on
`ℝ ⊗ Gr(C)` is the dimension of `F(X)`. -/
theorem perronEigenvalue_mk_eq_finrank_obj {n : ℕ} (S : Fin n → C) (hS : ∀ i, Simple (S i))
    (hS' : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (X : C) :
    ZPlusRingB.perronEigenvalue (mk X : GrothendieckRing C) = finrank k (F.obj X) := by
  have hfl : ∀ X : C, HasFiniteLength X :=
    induction_simple_extension_of_faithful_exact F HasFiniteLength.zero
      (fun i p w hi hp hX hZ => HasFiniteLength.step i p w hi hp hX hZ)
  have h := perronEigenvalue_mk_eq_of_ringHom_pos S hfl hS'
    ((Int.castRingHom ℝ).comp (fibreDimHom F)) (fun i => ?_) X
  · rw [h, RingHom.comp_apply, fibreDimHom_mk]
    simp
  · have := hS i
    rw [RingHom.comp_apply, fibreDimHom_mk]
    simpa using finrank_obj_pos_of_simple F (S i)

end Fibre

section VecValues

variable (k : Type w) [Field k]

/-- In the category of finite-dimensional vector spaces, the largest non-negative real
eigenvalue of left multiplication by the class of `V` on `ℝ ⊗ Gr` is the dimension of `V`. -/
theorem perronEigenvalue_mk_fgModuleCat (V : FGModuleCat.{w} k) :
    ZPlusRingB.perronEigenvalue (mk V : GrothendieckRing (FGModuleCat.{w} k)) = finrank k V := by
  obtain ⟨n, S, hS, hS'⟩ := fgModuleCat_finite_simples (k := k)
  exact perronEigenvalue_mk_eq_finrank_obj (𝟭 (FGModuleCat.{w} k)) S hS hS' V

end VecValues

end GrothendieckRing

end TensorCat


end

section

/-!
# Values of the largest eigenvalue of multiplication by a class

Elementary facts on `ZPlusRingB.perronEigenvalue`, the largest non-negative real eigenvalue of
left multiplication on `ℝ ⊗ A`, and on its values on classes in a Grothendieck ring. These are
the facts behind the basic properties of Frobenius–Perron dimensions of objects: non-negativity,
the value `1` on the unit of a ring with `ℝ ⊗ A ≠ 0`, invariance under isomorphism and the
value `0` on zero objects.

For the category of finite-dimensional vector spaces the sum of the squares over the
isomorphism classes of simple objects is `1`.
-/

open scoped TensorProduct

namespace ZPlusRingB

variable {A : Type*} [Ring A]

/-- The largest non-negative real eigenvalue of left multiplication is non-negative. -/
theorem perronEigenvalue_nonneg (x : A) : 0 ≤ perronEigenvalue x :=
  Real.sSup_nonneg fun _ hr => hr.1

/-- Left multiplication by `0` has no positive eigenvalue: its largest non-negative eigenvalue
is `0`. -/
theorem perronEigenvalue_zero : perronEigenvalue (0 : A) = 0 := by
  refine le_antisymm ?_ (perronEigenvalue_nonneg 0)
  refine Real.sSup_le (fun r hr => ?_) le_rfl
  obtain ⟨v, hv⟩ := hr.2.exists_hasEigenvector
  have h1 : (LinearMap.mul ℤ A 0).baseChange ℝ = 0 := by
    rw [map_zero, LinearMap.baseChange_zero]
  have h2 : (0 : ℝ ⊗[ℤ] A) = r • v := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    rwa [h1, LinearMap.zero_apply] at this
  rcases smul_eq_zero.mp h2.symm with h3 | h3
  · exact h3.le
  · exact absurd h3 hv.2

end ZPlusRingB

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Isomorphic objects have classes with the same largest eigenvalue. -/
theorem perronEigenvalue_mk_eq_of_iso {X Y : C} (e : X ≅ Y) :
    perronEigenvalue (mk X : GrothendieckRing C) = perronEigenvalue (mk Y) := by
  rw [mk_eq_of_iso e]

/-- The class of a zero object has largest eigenvalue `0`. -/
theorem perronEigenvalue_mk_of_isZero {X : C} (h : IsZero X) :
    perronEigenvalue (mk X : GrothendieckRing C) = 0 := by
  rw [mk_eq_zero_of_isZero h, perronEigenvalue_zero]

end ZeroMorphisms

section Vec

variable (k : Type w) [Field k]

/-- Any two simple finite-dimensional vector spaces are isomorphic, so there is at most one
isomorphism class of simple objects. -/
theorem subsingleton_simpleClass_fgModuleCat : Subsingleton (SimpleClass (FGModuleCat.{w} k)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ X =>
    induction b using Quotient.inductionOn with
    | _ Y =>
      have := X.2
      have := Y.2
      obtain ⟨e⟩ := fgModuleCat_simple_iso X.1
      obtain ⟨e'⟩ := fgModuleCat_simple_iso Y.1
      exact Quotient.sound ⟨e ≪≫ e'.symm⟩

/-- For finite-dimensional vector spaces, the sum over the isomorphism classes of simple
objects of the squares of the largest eigenvalues of their classes is `1`. -/
theorem finsum_simpleClass_fgModuleCat :
    ∑ᶠ a : SimpleClass (FGModuleCat.{w} k),
      perronEigenvalue (mk a.out : GrothendieckRing (FGModuleCat.{w} k)) ^ 2 = 1 := by
  have := subsingleton_simpleClass_fgModuleCat k
  have hk : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  rw [finsum_eq_single _ (SimpleClass.mk (FGModuleCat.of k k))
    (fun a ha => absurd (Subsingleton.elim _ _) ha), perronEigenvalue_mk_fgModuleCat,
    fgModuleCat_finrank_eq_one_of_simple]
  simp

end Vec

end GrothendieckRing

end TensorCat


end

section

/-!
# Largest eigenvalues in the Grothendieck ring of a representation category

For a finite group `G` whose order is invertible in the field `k`, the forgetful functor from
finite-dimensional representations to vector spaces is a faithful exact monoidal functor, and
there are finitely many simple representations up to isomorphism. Hence the largest
non-negative real eigenvalue of left multiplication by the class of a representation `V` on
`ℝ ⊗ Gr(Rep G)` is the dimension of `V`: the Frobenius–Perron dimension of a representation
is its dimension.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe u

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- For a representation `V` of a finite group whose order is invertible in `k`, the largest
non-negative real eigenvalue of left multiplication by `[V]` on `ℝ ⊗ Gr(Rep G)` is the
dimension of `V`. -/
theorem perronEigenvalue_mk_fdRep (V : FDRep k G) :
    perronEigenvalue (mk V : GrothendieckRing (FDRep k G)) = finrank k V := by
  obtain ⟨n, S, hS, hS'⟩ := fdRep_finite_simples (k := k) (G := G)
  exact perronEigenvalue_mk_eq_finrank_obj (Action.forget (FGModuleCat k) G) S hS hS' V

/-- In the category of representations of a finite group whose order is invertible in `k`,
the sum over the isomorphism classes of simple objects of a power of the largest eigenvalue of
the class is the sum of the same power of the dimensions. -/
theorem finsum_simpleClass_fdRep_pow (e : ℕ) :
    ∑ᶠ a : SimpleClass (FDRep k G),
        perronEigenvalue (mk a.out : GrothendieckRing (FDRep k G)) ^ e =
      ∑ᶠ a : SimpleClass (FDRep k G), (finrank k a.out : ℝ) ^ e :=
  finsum_congr fun a => by rw [perronEigenvalue_mk_fdRep]

end GrothendieckRing

end TensorCat


end

section

/-!
# A simple object of Frobenius–Perron dimension two

The group `μ₄` of fourth roots of unity in `ℂ` acts on `ℂ` by multiplication. Over the real
numbers this is a representation of dimension two, and it is simple: a non-zero invariant real
subspace contains some `w ≠ 0` and `i * w`, which span `ℂ` over `ℝ`.

So the fusion category over `ℝ` of finite-dimensional real representations of `μ₄` has a
simple object whose class has largest eigenvalue `2`.
-/

namespace TensorCat

namespace Witnesses

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB GrothendieckRing

/-- The group of fourth roots of unity in the complex numbers. -/
abbrev MuFour : Type :=
  ↥(rootsOfUnity 4 ℂ)

/-- The fourth root of unity `i`. -/
noncomputable def muFourI : MuFour :=
  ⟨Units.mk0 Complex.I Complex.I_ne_zero, by
    rw [mem_rootsOfUnity]
    ext
    simp [Complex.I_pow_four]⟩

/-- The order of `μ₄` is not zero in the real numbers. -/
theorem neZero_card_muFour : NeZero (Nat.card MuFour : ℝ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

/-- The complex numbers as a real representation of `μ₄`, acting by multiplication. -/
noncomputable abbrev complexLine : FDRep ℝ MuFour :=
  FDRep.of (Representation.ofDistribMulAction ℝ MuFour ℂ)

/-- The root of unity `i` acts on the complex line as multiplication by `i`. -/
theorem complexLine_ρ_muFourI (w : ℂ) : complexLine.ρ muFourI w = Complex.I * w :=
  rfl

/-- The complex line has real dimension two. -/
theorem finrank_complexLine : finrank ℝ complexLine = 2 :=
  Complex.finrank_real_complex

/-- A morphism of representations commutes with the action of each group element. -/
theorem fdRepLin_ρ {k G : Type} [Field k] [Group G] {V W : FDRep k G} (f : V ⟶ W) (g : G)
    (x : V) : fdRepLin f (V.ρ g x) = W.ρ g (fdRepLin f x) :=
  congrArg (fun φ : V.V ⟶ W.V => φ.hom.hom x) (f.comm g)

/-- The complex line is a simple real representation of `μ₄`. -/
theorem simple_complexLine : Simple complexLine := by
  refine ⟨fun {Y} f _ => ⟨fun hf habs => ?_, fun hf => ?_⟩⟩
  · rw [habs, isIsoZero_iff_source_target_isZero] at hf
    have h1 : 𝟙 complexLine = 0 := (IsZero.iff_id_eq_zero _).mp hf.2
    have h2 := congrArg (fun φ : complexLine ⟶ complexLine => fdRepLin φ (1 : ℂ)) h1
    exact one_ne_zero h2
  · have hne : fdRepLin f ≠ 0 := fun h0 =>
      hf (fdRepLin_injective (h0.trans (fdRepLin_zero _ _).symm))
    obtain ⟨y, hy⟩ : ∃ y, fdRepLin f y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (LinearMap.ext hcon)
    refine fdRep_isIso_of_bijective f ⟨fdRep_injective_of_mono f, fun z => ?_⟩
    set w : ℂ := fdRepLin f y with hw
    set c : ℂ := z / w with hc
    refine ⟨c.re • y + c.im • Y.ρ muFourI y, ?_⟩
    rw [map_add, map_smul, map_smul, fdRepLin_ρ, ← hw, complexLine_ρ_muFourI]
    have h1 : z = c * w := by rw [hc, div_mul_cancel₀ z hy]
    rw [h1]
    conv_rhs => rw [← Complex.re_add_im c]
    rw [Complex.real_smul, Complex.real_smul]
    ring

/-- The class of the complex line in the Grothendieck ring of real representations of `μ₄` has
largest eigenvalue `2`. -/
theorem perronEigenvalue_mk_complexLine :
    perronEigenvalue (mk complexLine : GrothendieckRing (FDRep ℝ MuFour)) = 2 := by
  have := neZero_card_muFour
  rw [perronEigenvalue_mk_fdRep, finrank_complexLine]
  norm_num

end Witnesses

end TensorCat


end

section

/-!
# The group of order two

Over a field in which `2 ≠ 0`, the group with two elements, taken as `ℤˣ`, has exactly two
simple representations up to isomorphism, the trivial character and the sign character on the
ground field.
-/

namespace TensorCat

namespace RepParity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

variable (k : Type) [Field k]

/-- The one-dimensional representation of the group of order two through the character
attached to `u` is simple. -/
theorem simple_scalarRep_self (u : ℤˣ) : Simple (scalarRep k (charOf k u) k) :=
  fdRep_simple_of_simple_forget _
    (fgModuleCat_simple_of_finrank_eq_one (V := (scalarRep k (charOf k u) k).V)
      (Module.finrank_self k))

/-- The one-dimensional representations of the group of order two have dimension one. -/
theorem finrank_scalarRep_self (u : ℤˣ) : finrank k (scalarRep k (charOf k u) k) = 1 :=
  Module.finrank_self k

variable {k}

/-- When `2 ≠ 0`, a simple representation of the group of order two is even or odd. -/
theorem exists_parity_of_simple (h2 : (2 : k) ≠ 0) (X : FDRep k ℤˣ) [Simple X] :
    ∃ u : ℤˣ, parity k u X := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ u : ℤˣ, partι X u = 0 := by
    intro u
    by_contra hne
    have hmono : Mono (partι X u) := (SplitMono.mk (partπ X u) (partι_partπ_self X h2 u)).mono
    have hiso : IsIso (partι X u) := (Simple.mono_isIso_iff_nonzero (partι X u)).2 hne
    exact hcon u (parity_of_iso (asIso (partι X u)) (parity_part X u))
  have hid : 𝟙 X = 0 := by
    rw [← partπ_partι_total X h2]
    exact Finset.sum_eq_zero fun u _ => by rw [hzero u, comp_zero]
  exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).2 hid)

/-- When `2 ≠ 0`, a simple representation of the group of order two of parity `u` is
isomorphic to the one-dimensional representation through the character attached to `u`. -/
theorem nonempty_iso_scalarRep_of_parity {u : ℤˣ} (X : FDRep k ℤˣ) [Simple X]
    (hX : parity k u X) : Nonempty (X ≅ scalarRep k (charOf k u) k) := by
  have := simple_scalarRep_self k u
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact Simple.not_isZero X (isZero_of_forall_eq_zero hcon)
  let f : scalarRep k (charOf k u) k ⟶ X :=
    homOfScalarRep (charOf k u) k X (LinearMap.toSpanSingleton k X x) (by
      intro g c
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [charOf_one_right, one_smul, ρ_one]
      · rw [charOf_neg_one_right, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
          map_smul, hX x, smul_smul, smul_eq_mul, mul_comm])
  have hf : f ≠ 0 := by
    intro h0
    apply hx
    have h1 : lin f (1 : k) = lin (0 : scalarRep k (charOf k u) k ⟶ X) (1 : k) := by rw [h0]
    have h2 : lin f (1 : k) = x := by
      show LinearMap.toSpanSingleton k X x 1 = x
      simp
    rw [← h2, h1]
    rfl
  have := isIso_of_hom_simple hf
  exact ⟨(asIso f).symm⟩

/-- When `2 ≠ 0`, the one-dimensional representations of the group of order two attached to
different signs are not isomorphic. -/
theorem eq_of_nonempty_iso_scalarRep (h2 : (2 : k) ≠ 0) {u u' : ℤˣ}
    (h : Nonempty (scalarRep k (charOf k u) k ≅ scalarRep k (charOf k u') k)) : u = u' := by
  by_contra hne
  obtain ⟨e⟩ := h
  have h0 : e.hom = 0 :=
    hom_eq_zero_of_parity_ne h2 hne (parity_scalarRep k u k) (parity_scalarRep k u' k) e.hom
  refine not_isZero_scalarRep k (charOf k u) k ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← e.hom_inv_id, h0, zero_comp]

/-- When `2 ≠ 0`, the isomorphism classes of simple representations of the group of order two
correspond to the two signs, and each class consists of one-dimensional representations. -/
theorem exists_equiv_simpleClass (h2 : (2 : k) ≠ 0) :
    ∃ e : ℤˣ ≃ SimpleClass (FDRep k ℤˣ), ∀ u, finrank k (e u).out = 1 := by
  have hs : ∀ u, Simple (scalarRep k (charOf k u) k) := simple_scalarRep_self k
  refine ⟨SimpleClass.equivOfComplete (fun u => scalarRep k (charOf k u) k)
    (fun u u' h => eq_of_nonempty_iso_scalarRep h2 h) (fun X hX => ?_), fun u => ?_⟩
  · obtain ⟨u, hu⟩ := exists_parity_of_simple h2 X
    exact ⟨u, nonempty_iso_scalarRep_of_parity X hu⟩
  · rw [SimpleClass.equivOfComplete_apply]
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso (scalarRep k (charOf k u) k)
    exact (LinearEquiv.finrank_eq (FDRep.isoToLinearEquiv i)).trans (finrank_scalarRep_self k u)

end RepParity

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

variable {k : Type} [Field k]

/-- When `2 ≠ 0`, the sum over the isomorphism classes of simple representations of the group
of order two of a power of the largest eigenvalue of the class is `2`. -/
theorem finsum_simpleClass_fdRep_units_int_pow (h2 : (2 : k) ≠ 0) (n : ℕ) :
    ∑ᶠ a : SimpleClass (FDRep k ℤˣ),
      perronEigenvalue (mk a.out : GrothendieckRing (FDRep k ℤˣ)) ^ n = 2 := by
  have : NeZero (Nat.card ℤˣ : k) := ⟨by simpa using h2⟩
  obtain ⟨e, he⟩ := RepParity.exists_equiv_simpleClass h2
  rw [finsum_simpleClass_fdRep_pow, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  simp [he]

end GrothendieckRing

end TensorCat

end
