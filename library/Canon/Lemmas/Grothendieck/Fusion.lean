import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.CategoryTheory.Preadditive.Schur
import Canon.Lemmas.Grothendieck.Dual

section

/-!
# The classes of the simple objects form a basis of the Grothendieck ring

For a semisimple multitensor category `C` over a field `k`, the classes of the simple objects,
one for each isomorphism class, form a basis of the Grothendieck ring of `C` as an abelian
group (`TensorCat.GrothendieckRing.exists_basis_simpleClass`).

They span because every object has finite length. They are linearly independent because, for
a simple object `S`, the function `X ↦ dim Hom(S, X)` induces an additive map on the
Grothendieck ring, and by Schur's lemma this map vanishes on the class of every simple object
not isomorphic to `S` and not on the class of `S`.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Range

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The set of the classes of chosen representatives of the isomorphism classes of simple
objects is the set of all classes of simple objects. -/
theorem range_mk_out_eq_simpleClasses :
    Set.range (fun a : SimpleClass C => (mk a.out : GrothendieckRing C)) = simpleClasses C := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.out, inferInstance, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    exact ⟨SimpleClass.mk X, mk_eq_of_iso e⟩

end Range

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

include k

/-- In a semisimple multitensor category, the classes of chosen representatives of the
isomorphism classes of simple objects are linearly independent in the Grothendieck ring. -/
theorem linearIndependent_mk_out :
    LinearIndependent ℤ fun a : SimpleClass C => (mk a.out : GrothendieckRing C) := by
  classical
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  have hker := IsLocallyFinite.hasKernels k C
  rw [linearIndependent_iff']
  intro s c hc a₀ ha₀
  obtain ⟨f, hf⟩ := exists_addMonoidHom_finrank_hom k a₀.out
  have h1 := congrArg f hc
  rw [map_sum, map_zero] at h1
  have h2 : ∀ a ∈ s, f (c a • mk a.out) =
      if a = a₀ then c a₀ * (finrank k (a₀.out ⟶ a₀.out) : ℤ) else 0 := by
    intro a _
    rw [map_zsmul, hf, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · have h0 : finrank k (a₀.out ⟶ a.out) = 0 := by
        rw [Module.finrank_zero_iff]
        refine ⟨fun g g' => ?_⟩
        have hz : ∀ g : a₀.out ⟶ a.out, g = 0 := fun g => by
          by_contra hg
          have := isIso_of_hom_simple hg
          exact h (SimpleClass.eq_of_nonempty_out_iso ⟨(asIso g).symm⟩)
        rw [hz g, hz g']
      rw [h0, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s a₀, if_pos ha₀] at h1
  have h3 : 0 < finrank k (a₀.out ⟶ a₀.out) := by
    have := hfin a₀.out a₀.out
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨𝟙 _, id_nonzero _⟩
  rcases mul_eq_zero.mp h1 with h4 | h4
  · exact h4
  · exact absurd (Nat.cast_eq_zero.mp h4) h3.ne'

/-- **The simple classes form a basis.** In a semisimple multitensor category, the classes of
chosen representatives of the isomorphism classes of simple objects form a basis of the
Grothendieck ring over `ℤ`. -/
theorem exists_basis_simpleClass :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), ∀ a, b a = mk a.out := by
  have hli := linearIndependent_mk_out k (C := C)
  have hrange := range_mk_out_eq_simpleClasses (C := C)
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hsp : ⊤ ≤ Submodule.span ℤ
      (Set.range fun a : SimpleClass C => (mk a.out : GrothendieckRing C)) := by
    rw [hrange, span_simpleClasses hfl]
  exact ⟨Basis.mk hli hsp, fun a => by rw [Basis.mk_apply]⟩

/-- In a semisimple multitensor category, the Grothendieck ring has a basis over `ℤ` whose set
of members is the set of classes of simple objects. -/
theorem exists_basis_range_eq_simpleClasses :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), Set.range b = simpleClasses C := by
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  refine ⟨b, ?_⟩
  rw [← range_mk_out_eq_simpleClasses (C := C)]
  exact congrArg Set.range (funext hb)

end GrothendieckRing

end TensorCat


end

section

/-!
# Frobenius–Perron dimensions in a fusion category

For a fusion category `C` over a field `k`, the classes of the simple objects form a basis of
the Grothendieck ring, which is then a transitive `ℤ₊`-ring of finite rank. This file states
the resulting properties of `perronEigenvalue [X]`, the largest non-negative real eigenvalue of
left multiplication by the class of an object `X`, that is the Frobenius–Perron dimension of
`X`, without reference to a basis:

* it is multiplicative on tensor products, additive on short exact sequences, `1` on the unit
  object and at least `1` on every non-zero object;
* it is the value at `[X]` of a ring homomorphism from the Grothendieck ring to the reals, the
  only one that is non-negative on the classes of the simple objects;
* it is an algebraic integer;
* an object and its duals have the same dimension;
* the sum of the squares of the dimensions of the simple objects is the Frobenius–Perron
  dimension of the Grothendieck ring with its basis of simple classes, and it is at least the
  number of isomorphism classes of simple objects.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- In a fusion category, the Grothendieck ring has a basis indexed by the isomorphism classes
of simple objects, formed by the classes of their representatives, which is a transitive
`ℤ₊`-basis. -/
theorem exists_basis_isTransitiveZPlusRing :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, b a = mk a.out) ∧ Set.range b = simpleClasses C ∧ IsZPlusBasis b ∧
        IsTransitiveZPlusRing b := by
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  have hr : Set.range b = simpleClasses C := by
    rw [← range_mk_out_eq_simpleClasses (C := C)]
    exact congrArg Set.range (funext hb)
  exact ⟨b, hb, hr, isZPlusBasis_of_isFusion k b hr, isTransitiveZPlusRing_of_isFusion k b hr⟩

/-- **Multiplicativity.** In a fusion category, `FPdim (X ⊗ Y) = FPdim X * FPdim Y`. -/
theorem perronEigenvalue_mk_tensor_of_isFusion (X Y : C) :
    perronEigenvalue (mk (X ⊗ Y) : GrothendieckRing C) =
      perronEigenvalue (mk X : GrothendieckRing C) * perronEigenvalue (mk Y) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_tensor k b hb X Y

/-- In a fusion category, `FPdim 𝟙 = 1`. -/
theorem perronEigenvalue_mk_unit_of_isFusion :
    perronEigenvalue (mk (𝟙_ C) : GrothendieckRing C) = 1 := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_unit k b hb

/-- **Additivity.** In a fusion category, `FPdim Y = FPdim X + FPdim Z` for every short exact
sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. -/
theorem perronEigenvalue_mk_shortExact_of_isFusion {T : ShortComplex C} (hT : T.ShortExact) :
    perronEigenvalue (mk T.X₂ : GrothendieckRing C) =
      perronEigenvalue (mk T.X₁ : GrothendieckRing C) + perronEigenvalue (mk T.X₃) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_shortExact k b hb hT

/-- In a fusion category, `FPdim X ≥ 1` for every non-zero object `X`. -/
theorem one_le_perronEigenvalue_mk_of_isFusion (X : C) (hX : ¬ IsZero X) :
    1 ≤ perronEigenvalue (mk X : GrothendieckRing C) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact one_le_perronEigenvalue_mk k b hb X hX

/-- **Duals.** In a fusion category, if `Y` is a dual of `X` then `FPdim Y = FPdim X`. -/
theorem perronEigenvalue_mk_eq_of_exactPairing_of_isFusion (X Y : C) [ExactPairing X Y] :
    perronEigenvalue (mk Y : GrothendieckRing C) = perronEigenvalue (mk X) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_eq_of_exactPairing k b hb X Y

/-- **The Frobenius–Perron dimension is a character.** In a fusion category there is a ring
homomorphism from the Grothendieck ring to the reals whose value on the class of each object
`X` is `FPdim X`. -/
theorem exists_ringHom_eq_perronEigenvalue_mk_of_isFusion :
    ∃ χ : GrothendieckRing C →+* ℝ,
      ∀ X : C, χ (mk X) = perronEigenvalue (mk X : GrothendieckRing C) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact exists_ringHom_eq_perronEigenvalue_mk k b hb

/-- **Uniqueness of the dimension character.** In a fusion category, a ring homomorphism from
the Grothendieck ring to the reals that is non-negative on the classes of the simple objects
sends the class of every object `X` to `FPdim X`. -/
theorem perronEigenvalue_mk_eq_of_ringHom_nonneg (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ X : C, Simple X → 0 ≤ χ (mk X)) (X : C) :
    perronEigenvalue (mk X : GrothendieckRing C) = χ (mk X) := by
  obtain ⟨b, hb', hb, hZ, hT⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have := finite_of_isFusion k b hb
  rw [perronEigenvalue_mk_eq_FPdim k b hb]
  exact FPdim_eq_of_ringHom_nonneg b hZ hT χ (fun a => by rw [hb']; exact hχ _ inferInstance) _

/-- **Integrality.** In a fusion category, `FPdim X` is an algebraic integer. -/
theorem isIntegral_perronEigenvalue_mk (X : C) :
    IsIntegral ℤ (perronEigenvalue (mk X : GrothendieckRing C)) := by
  obtain ⟨b, -, hb, hZ, hT⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have := finite_of_isFusion k b hb
  obtain ⟨i, -⟩ := exists_eq_one_of_isFusion k b hb
  have : Nonempty (SimpleClass C) := ⟨i⟩
  rw [perronEigenvalue_mk_eq_FPdim k b hb]
  exact isIntegral_FPdim b hZ hT _

/-- **The dimension of the category through its Grothendieck ring.** In a fusion category, the
sum over the isomorphism classes of simple objects of the squares of their Frobenius–Perron
dimensions is the Frobenius–Perron dimension of the Grothendieck ring with its basis of simple
classes. -/
theorem exists_basis_finsum_sq_eq_FPdimRing :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), (∀ a, b a = mk a.out) ∧
      ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 =
        FPdimRing b := by
  obtain ⟨b, hb', hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  refine ⟨b, hb', finsum_congr fun a => ?_⟩
  rw [perronEigenvalue_mk_eq_FPdim k b hb, hb']

/-- In a fusion category, the sum of the squares of the Frobenius–Perron dimensions of the
simple objects, one for each isomorphism class, is at least the number of these classes. -/
theorem natCard_simpleClass_le_finsum_sq :
    (Nat.card (SimpleClass C) : ℝ) ≤
      ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 := by
  have := (inferInstance : IsFusion k C).toIsMultifusion.toIsFiniteAbelian
  have := SimpleClass.finite_of_isFiniteAbelian k C
  cases nonempty_fintype (SimpleClass C)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := one_le_perronEigenvalue_mk_of_isFusion k a.out (Simple.not_isZero _)
  rw [Nat.cast_one]
  nlinarith

/-! ### Objects of dimension one

In a fusion category an object whose class has largest eigenvalue `1` is invertible: for
every dual, evaluation and coevaluation are isomorphisms; conversely an object with a tensor
inverse has this eigenvalue `1`. All simple objects have it exactly when the sum of the squares
over the simple classes is the number of classes. -/

section Invertible

/-- In a fusion category an object whose class has largest eigenvalue `0` is a zero object. -/
theorem isZero_of_perronEigenvalue_mk_eq_zero {W : C}
    (hW : perronEigenvalue (mk W : GrothendieckRing C) = 0) : IsZero W := by
  by_contra hW0
  have := one_le_perronEigenvalue_mk_of_isFusion k W hW0
  linarith

/-- In a fusion category, an object with a tensor inverse has largest eigenvalue `1`: if
`X ⊗ Y` is isomorphic to the unit object, the largest eigenvalue of the class of `X` is `1`. -/
theorem perronEigenvalue_mk_eq_one_of_tensor_iso_unit {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    perronEigenvalue (mk X : GrothendieckRing C) = 1 := by
  have h1 : perronEigenvalue (mk X : GrothendieckRing C) * perronEigenvalue (mk Y) = 1 := by
    rw [← perronEigenvalue_mk_tensor_of_isFusion k, perronEigenvalue_mk_eq_of_iso e,
      perronEigenvalue_mk_unit_of_isFusion k]
  have hX0 : ¬ IsZero X := fun h => by
    rw [perronEigenvalue_mk_of_isZero h, zero_mul] at h1
    exact zero_ne_one h1
  have hY0 : ¬ IsZero Y := fun h => by
    rw [perronEigenvalue_mk_of_isZero h, mul_zero] at h1
    exact zero_ne_one h1
  have hX := one_le_perronEigenvalue_mk_of_isFusion k X hX0
  have hY := one_le_perronEigenvalue_mk_of_isFusion k Y hY0
  nlinarith

/-- **Objects of dimension one are invertible.** In a fusion category, if the largest
eigenvalue of the class of `X` is `1` and `Y` is a dual of `X`, then the coevaluation
`𝟙 ⟶ X ⊗ Y` and the evaluation `Y ⊗ X ⟶ 𝟙` are isomorphisms. -/
theorem isIso_coevaluation_evaluation_of_perronEigenvalue_mk_eq_one (X Y : C) [ExactPairing X Y]
    (h : perronEigenvalue (mk X : GrothendieckRing C) = 1) :
    IsIso (η_ X Y) ∧ IsIso (ε_ X Y) := by
  have hX0 : ¬ IsZero X := fun h0 => by
    rw [perronEigenvalue_mk_of_isZero h0] at h
    exact zero_ne_one h
  have hunit := IsFusion.simple_unit k C
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hY : perronEigenvalue (mk Y : GrothendieckRing C) = 1 := by
    rw [perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k X Y, h]
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_perronEigenvalue_mk_of_isFusion k (C := C)
  have hzero : ∀ W : C, perronEigenvalue (mk W : GrothendieckRing C) = 0 → IsZero W :=
    fun W hW => isZero_of_perronEigenvalue_mk_eq_zero k hW
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hid : 𝟙 X ≠ 0 := fun h0 => hX0 ((IsZero.iff_id_eq_zero X).mpr h0)
  constructor
  · have hne : η_ X Y ≠ 0 := CategoryTheory.Semisimple.coevaluation_ne_zero X Y hid
    have hmono : Mono (η_ X Y) := mono_of_nonzero_from_simple hne
    have hW : (mk (X ⊗ Y) : GrothendieckRing C) = 1 + mk (cokernel (η_ X Y)) := by
      rw [mk_eq_add_of_mono_of_isColimit (η_ X Y) (cokernel.π _) (cokernel.condition _)
        (cokernelIsCokernel _), mk_unit]
    have h2 := congrArg χ hW
    rw [map_add, map_one, hχ, hχ, perronEigenvalue_mk_tensor_of_isFusion k, h, hY] at h2
    have hW0 : IsZero (cokernel (η_ X Y)) := hzero _ (by linarith)
    have hepi : Epi (η_ X Y) := Preadditive.epi_of_isZero_cokernel _ hW0
    exact isIso_of_mono_of_epi _
  · have hne : ε_ X Y ≠ 0 := CategoryTheory.Semisimple.evaluation_ne_zero X Y hid
    have hepi : Epi (ε_ X Y) := epi_of_nonzero_to_simple hne
    have hS : (ShortComplex.mk (kernel.ι (ε_ X Y)) (ε_ X Y) (kernel.condition _)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
        inferInstance hepi
    have hW : (mk (Y ⊗ X) : GrothendieckRing C) = mk (kernel (ε_ X Y)) + 1 := by
      rw [← mk_unit]
      exact mk_shortExact hS
    have h2 := congrArg χ hW
    rw [map_add, map_one, hχ, hχ, perronEigenvalue_mk_tensor_of_isFusion k, h, hY] at h2
    have hW0 : IsZero (kernel (ε_ X Y)) := hzero _ (by linarith)
    have hmono : Mono (ε_ X Y) := Preadditive.mono_of_isZero_kernel _ hW0
    exact isIso_of_mono_of_epi _

/-- In a fusion category, an object whose class has largest eigenvalue `1` has a dual for which
the evaluation and the coevaluation are isomorphisms. -/
theorem exists_exactPairing_isIso_of_perronEigenvalue_mk_eq_one (X : C)
    (h : perronEigenvalue (mk X : GrothendieckRing C) = 1) :
    ∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  have h1 := isIso_coevaluation_evaluation_of_perronEigenvalue_mk_eq_one k X (Xᘁ) h
  exact ⟨Xᘁ, inferInstance, h1.2, h1.1⟩

/-- In a fusion category, an object `X` with a dual `Y` whose coevaluation `𝟙 ⟶ X ⊗ Y` is an
isomorphism has class of largest eigenvalue `1`. -/
theorem perronEigenvalue_mk_eq_one_of_isIso_coevaluation (X Y : C) [ExactPairing X Y]
    [IsIso (η_ X Y)] : perronEigenvalue (mk X : GrothendieckRing C) = 1 :=
  perronEigenvalue_mk_eq_one_of_tensor_iso_unit k (asIso (η_ X Y)).symm

/-- In a fusion category the classes of all simple objects have largest eigenvalue `1` exactly
when the sum of the squares of these eigenvalues over the isomorphism classes of simple objects
is the number of these classes. -/
theorem forall_simple_perronEigenvalue_mk_eq_one_iff :
    (∀ X : C, Simple X → perronEigenvalue (mk X : GrothendieckRing C) = 1) ↔
      ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 =
        Nat.card (SimpleClass C) := by
  have := (inferInstance : IsFusion k C).toIsMultifusion.toIsFiniteAbelian
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  cases nonempty_fintype (SimpleClass C)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones,
    Nat.cast_sum]
  have hge : ∀ a : SimpleClass C,
      (1 : ℝ) ≤ perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 := fun a =>
    one_le_pow₀ (one_le_perronEigenvalue_mk_of_isFusion k a.out (Simple.not_isZero _))
  constructor
  · intro h
    exact Finset.sum_congr rfl fun a _ => by rw [h a.out inferInstance, one_pow, Nat.cast_one]
  · intro h X hX
    have hle : ∀ a ∈ (Finset.univ : Finset (SimpleClass C)),
        ((1 : ℕ) : ℝ) ≤ perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 := fun a _ => by
      rw [Nat.cast_one]
      exact hge a
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 h.symm (SimpleClass.mk X) (Finset.mem_univ _)
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [← perronEigenvalue_mk_eq_of_iso e]
    have h1 := one_le_perronEigenvalue_mk_of_isFusion k (SimpleClass.mk X).out
      (Simple.not_isZero _)
    rw [Nat.cast_one] at heq
    nlinarith

end Invertible

end GrothendieckRing

end TensorCat


end
