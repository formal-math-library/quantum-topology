import Canon.Lemmas.Grothendieck.PerronValues
import Canon.Lemmas.PerronFrobenius.ZPlusRing
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# The Grothendieck ring of a fusion category is a transitive `ℤ₊`-ring

Let `b` be a `ℤ`-basis of the Grothendieck ring of a monoidal category `C` whose set of members
is the set of classes of simple objects.

* If `C` is abelian and its objects have finite length, `b` is a `ℤ₊`-basis and the class of
  every object has non-negative coordinates (`isZPlusBasis_of_range_eq`, `repr_mk_nonneg`).
* If moreover the unit object is simple and every object has a left and a right dual, the ring
  is transitive (`isTransitiveZPlusRing_of_range_eq`): for simple `X`, `Z` the class of `Z`
  occurs in `[X] * [X* ⊗ Z]` because the unit object is a subobject of `X ⊗ X*`.

For a fusion category the basis is finite, and the theorems on transitive `ℤ₊`-rings of finite
rank apply. They give the basic properties of the largest eigenvalue `perronEigenvalue [X]` of
left multiplication by the class of an object, that is of its Frobenius–Perron dimension: it
is the value at `[X]` of a ring homomorphism, it is multiplicative on tensor products, additive
on short exact sequences, equal to `1` on the unit object and at least `1` on every non-zero
object.
-/

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {ι : Type*}
  (b : Basis ι ℤ (GrothendieckRing C))

/-- A sum of members of a basis has non-negative coordinates. -/
theorem repr_nonneg_of_mem_closure_range {x : GrothendieckRing C}
    (hx : x ∈ AddSubmonoid.closure (Set.range b)) (i : ι) : 0 ≤ b.repr x i := by
  classical
  refine AddSubmonoid.closure_induction (motive := fun x _ => 0 ≤ b.repr x i) ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [map_zero, Finsupp.zero_apply]
  · intro x y _ _ hx hy
    rw [map_add, Finsupp.add_apply]
    exact add_nonneg hx hy

variable (hb : Set.range b = simpleClasses C) (hC : ∀ X : C, HasFiniteLength X)

include hb hC

/-- The class of an object is a sum of members of a basis formed by the simple classes. -/
theorem mk_mem_closure_range (X : C) :
    (mk X : GrothendieckRing C) ∈ AddSubmonoid.closure (Set.range b) :=
  hb ▸ mk_mem_closure_simpleClasses (hC X)

/-- In a basis formed by the classes of the simple objects, the class of every object has
non-negative coordinates. -/
theorem repr_mk_nonneg (X : C) (i : ι) : 0 ≤ b.repr (mk X) i :=
  repr_nonneg_of_mem_closure_range b (mk_mem_closure_range b hb hC X) i

/-- A basis of the Grothendieck ring formed by the classes of the simple objects is a
`ℤ₊`-basis. -/
theorem isZPlusBasis_of_range_eq : IsZPlusBasis b := by
  intro i j l
  obtain ⟨X, -, hX⟩ : b i ∈ simpleClasses C := hb ▸ Set.mem_range_self i
  obtain ⟨Y, -, hY⟩ : b j ∈ simpleClasses C := hb ▸ Set.mem_range_self j
  rw [hX, hY, ← mk_tensor]
  exact repr_mk_nonneg b hb hC _ l

omit hb hC in
/-- If the unit object is simple and `X` is a non-zero object with a dual `Y`, the unit object
is a subobject of `X ⊗ Y`, so that `[X ⊗ Y] = 1 + [W]` for the quotient `W`. -/
theorem exists_mk_tensor_eq_one_add [MonoidalPreadditive C] [Simple (𝟙_ C)] (X Y : C)
    [ExactPairing X Y] (hX : ¬ IsZero X) :
    ∃ W : C, (mk (X ⊗ Y) : GrothendieckRing C) = 1 + mk W := by
  have hne : η_ X Y ≠ 0 :=
    CategoryTheory.Semisimple.coevaluation_ne_zero X Y fun h => hX ((IsZero.iff_id_eq_zero X).mpr h)
  have hmono : Mono (η_ X Y) := mono_of_nonzero_from_simple hne
  refine ⟨cokernel (η_ X Y), ?_⟩
  rw [mk_eq_add_of_mono_of_isColimit (η_ X Y) (cokernel.π _) (cokernel.condition _)
    (cokernelIsCokernel _), mk_unit]

/-- **Transitivity.** Let `C` be an abelian monoidal category with simple unit object, whose
objects have finite length and have left and right duals. A basis of its Grothendieck ring
formed by the classes of the simple objects is transitive: for basis elements `X`, `Z` there
are basis elements `Y₁`, `Y₂` such that `Z` occurs in `X * Y₁` and in `Y₂ * X`. -/
theorem isTransitiveZPlusRing_of_range_eq [MonoidalPreadditive C] [Simple (𝟙_ C)]
    (hr : ∀ X : C, ∃ Y : C, Nonempty (ExactPairing X Y))
    (hl : ∀ X : C, ∃ Y : C, Nonempty (ExactPairing Y X)) : IsTransitiveZPlusRing b := by
  intro x z
  obtain ⟨X, hXs, hX⟩ : b x ∈ simpleClasses C := hb ▸ Set.mem_range_self x
  obtain ⟨Z, -, hZ⟩ : b z ∈ simpleClasses C := hb ▸ Set.mem_range_self z
  have hX0 : ¬ IsZero X := Simple.not_isZero X
  have hzz : b.repr (b z) z = 1 := by rw [b.repr_self, Finsupp.single_eq_same]
  constructor
  · obtain ⟨Y, ⟨_⟩⟩ := hr X
    obtain ⟨W, hW⟩ := exists_mk_tensor_eq_one_add X Y hX0
    by_contra hcon
    push Not at hcon
    have hall : ∀ u ∈ AddSubmonoid.closure (Set.range b), b.repr (b x * u) z = 0 := by
      intro u hu
      refine AddSubmonoid.closure_induction (motive := fun u _ => b.repr (b x * u) z = 0)
        ?_ ?_ ?_ hu
      · rintro _ ⟨y, rfl⟩
        exact hcon y
      · rw [mul_zero, map_zero, Finsupp.zero_apply]
      · intro u v _ _ hu hv
        rw [mul_add, map_add, Finsupp.add_apply, hu, hv, add_zero]
    have h1 := hall _ (mk_mem_closure_range b hb hC (Y ⊗ Z))
    have h2 : b x * mk (Y ⊗ Z) = b z + mk (W ⊗ Z) := by
      rw [hX, ← mk_tensor, ← mk_eq_of_iso (α_ X Y Z), mk_tensor, hW, add_mul, one_mul, hZ,
        mk_tensor]
    rw [h2, map_add, Finsupp.add_apply, hzz] at h1
    have h3 := repr_mk_nonneg b hb hC (W ⊗ Z) z
    omega
  · obtain ⟨Y, ⟨_⟩⟩ := hl X
    have hY0 : ¬ IsZero Y := fun hY => by
      have h0 : η_ Y X = 0 := by
        have h1 : IsZero (Y ⊗ X) := by
          rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id, (IsZero.iff_id_eq_zero Y).mp hY,
            MonoidalPreadditive.zero_tensor]
        exact h1.eq_of_tgt _ _
      have h2 := ExactPairing.coevaluation_evaluation Y X
      rw [h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h2
      apply hX0
      rw [IsZero.iff_id_eq_zero]
      have h3 : (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom = 𝟙 X := by simp
      rw [← h3, ← h2]
      simp
    obtain ⟨W, hW⟩ := exists_mk_tensor_eq_one_add Y X hY0
    by_contra hcon
    push Not at hcon
    have hall : ∀ u ∈ AddSubmonoid.closure (Set.range b), b.repr (u * b x) z = 0 := by
      intro u hu
      refine AddSubmonoid.closure_induction (motive := fun u _ => b.repr (u * b x) z = 0)
        ?_ ?_ ?_ hu
      · rintro _ ⟨y, rfl⟩
        exact hcon y
      · rw [zero_mul, map_zero, Finsupp.zero_apply]
      · intro u v _ _ hu hv
        rw [add_mul, map_add, Finsupp.add_apply, hu, hv, add_zero]
    have h1 := hall _ (mk_mem_closure_range b hb hC (Z ⊗ Y))
    have h2 : mk (Z ⊗ Y) * b x = b z + mk (Z ⊗ W) := by
      rw [hX, ← mk_tensor, mk_eq_of_iso (α_ Z Y X), mk_tensor, hW, mul_add, mul_one, hZ,
        mk_tensor]
    rw [h2, map_add, Finsupp.add_apply, hzz] at h1
    have h3 := repr_mk_nonneg b hb hC (Z ⊗ W) z
    omega

end Abelian

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
  (hb : Set.range b = simpleClasses C)

include k hb

/-- In a fusion category, a basis of the Grothendieck ring formed by the classes of the simple
objects is a `ℤ₊`-basis. -/
theorem isZPlusBasis_of_isFusion : IsZPlusBasis b := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact isZPlusBasis_of_range_eq b hb hfl

/-- In a fusion category, the class of every object has non-negative coordinates in a basis of
the Grothendieck ring formed by the classes of the simple objects. -/
theorem repr_mk_nonneg_of_isFusion (X : C) (i : ι) : 0 ≤ b.repr (mk X) i := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact repr_mk_nonneg b hb hfl X i

/-- **The Grothendieck ring of a fusion category is transitive**, in a basis formed by the
classes of the simple objects. -/
theorem isTransitiveZPlusRing_of_isFusion : IsTransitiveZPlusRing b := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) (C := C)
  have hunit := IsFusion.simple_unit k C
  have hr := IsMultitensor.exists_rightDual k (C := C)
  have hl := IsMultitensor.exists_leftDual k (C := C)
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact isTransitiveZPlusRing_of_range_eq b hb hfl hr hl

/-- In a fusion category, a basis of the Grothendieck ring formed by the classes of the simple
objects is finite. -/
theorem finite_of_isFusion : Finite ι := by
  obtain ⟨n, S, -, hS⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  have hsub : Set.range b ⊆ Set.range fun i => (mk (S i) : GrothendieckRing C) := by
    rw [hb]
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hS X hX
    exact ⟨i, (mk_eq_of_iso e).symm⟩
  have hfin : (Set.range b).Finite := (Set.finite_range _).subset hsub
  have := hfin.to_subtype
  exact Finite.of_injective_finite_range b.injective

/-- In a fusion category, a basis of the Grothendieck ring formed by the classes of the simple
objects is not empty: the class of the unit object belongs to it. -/
theorem exists_eq_one_of_isFusion : ∃ i, b i = 1 := by
  have h1 : (1 : GrothendieckRing C) ∈ simpleClasses C :=
    ⟨𝟙_ C, IsFusion.simple_unit k C, mk_unit.symm⟩
  rw [← hb] at h1
  exact h1

/-- **The Frobenius–Perron dimension of an object through the ring.** In a fusion category, the
largest non-negative real eigenvalue of left multiplication by the class of an object is the
Frobenius–Perron dimension of that class in the Grothendieck ring with its basis of simple
classes. -/
theorem perronEigenvalue_mk_eq_FPdim (X : C) :
    perronEigenvalue (mk X : GrothendieckRing C) = FPdim b (mk X) := by
  have := finite_of_isFusion k b hb
  obtain ⟨i, -⟩ := exists_eq_one_of_isFusion k b hb
  have : Nonempty ι := ⟨i⟩
  exact (FPdim_eq_perronEigenvalue b (isZPlusBasis_of_isFusion k b hb)
    (isTransitiveZPlusRing_of_isFusion k b hb) (repr_mk_nonneg_of_isFusion k b hb X)).symm

/-- In a fusion category the largest eigenvalue of the class is multiplicative on tensor
products: `FPdim (X ⊗ Y) = FPdim X * FPdim Y`. -/
theorem perronEigenvalue_mk_tensor (X Y : C) :
    perronEigenvalue (mk (X ⊗ Y) : GrothendieckRing C) =
      perronEigenvalue (mk X : GrothendieckRing C) * perronEigenvalue (mk Y) := by
  have := finite_of_isFusion k b hb
  rw [perronEigenvalue_mk_eq_FPdim k b hb, perronEigenvalue_mk_eq_FPdim k b hb,
    perronEigenvalue_mk_eq_FPdim k b hb, mk_tensor,
    FPdim_mul b (isZPlusBasis_of_isFusion k b hb) (isTransitiveZPlusRing_of_isFusion k b hb)]

/-- In a fusion category the unit object has largest eigenvalue `1`: `FPdim 𝟙 = 1`. -/
theorem perronEigenvalue_mk_unit : perronEigenvalue (mk (𝟙_ C) : GrothendieckRing C) = 1 := by
  have := finite_of_isFusion k b hb
  obtain ⟨i, -⟩ := exists_eq_one_of_isFusion k b hb
  have : Nonempty ι := ⟨i⟩
  rw [perronEigenvalue_mk_eq_FPdim k b hb, mk_unit,
    FPdim_one b (isZPlusBasis_of_isFusion k b hb) (isTransitiveZPlusRing_of_isFusion k b hb)]

/-- In a fusion category the largest eigenvalue of the class is additive on short exact
sequences: `FPdim Y = FPdim X + FPdim Z` for `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. -/
theorem perronEigenvalue_mk_shortExact {T : ShortComplex C} (hT : T.ShortExact) :
    perronEigenvalue (mk T.X₂ : GrothendieckRing C) =
      perronEigenvalue (mk T.X₁ : GrothendieckRing C) + perronEigenvalue (mk T.X₃) := by
  rw [perronEigenvalue_mk_eq_FPdim k b hb, perronEigenvalue_mk_eq_FPdim k b hb,
    perronEigenvalue_mk_eq_FPdim k b hb, mk_shortExact hT, map_add]

/-- In a fusion category a simple object has largest eigenvalue at least `1`:
`FPdim X ≥ 1`. -/
theorem one_le_perronEigenvalue_mk_of_simple (X : C) [hX : Simple X] :
    1 ≤ perronEigenvalue (mk X : GrothendieckRing C) := by
  have := finite_of_isFusion k b hb
  obtain ⟨i, hi⟩ : (mk X : GrothendieckRing C) ∈ Set.range b := hb ▸ ⟨X, hX, rfl⟩
  rw [perronEigenvalue_mk_eq_FPdim k b hb, ← hi]
  exact one_le_FPdim_basis b (isZPlusBasis_of_isFusion k b hb)
    (isTransitiveZPlusRing_of_isFusion k b hb) i

/-- In a fusion category a non-zero object has largest eigenvalue at least `1`:
`FPdim X ≥ 1`. -/
theorem one_le_perronEigenvalue_mk (X : C) (hX : ¬ IsZero X) :
    1 ≤ perronEigenvalue (mk X : GrothendieckRing C) := by
  have hfl := IsLocallyFinite.hasFiniteLength (k := k) X
  cases hfl with
  | zero _ h => exact absurd h hX
  | step i p w hi hp _ hZ =>
    obtain ⟨hp⟩ := hp
    have hT : (ShortComplex.mk i p w).ShortExact := by
      obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
      subst ha
      have hepi : Epi p := epi_of_isColimit_cofork hp
      exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp) hi hepi
    rw [perronEigenvalue_mk_shortExact k b hb hT]
    have h1 := one_le_perronEigenvalue_mk_of_simple k b hb (ShortComplex.mk i p w).X₃
    have h2 := perronEigenvalue_nonneg (mk (ShortComplex.mk i p w).X₁ : GrothendieckRing C)
    linarith

/-- **The Frobenius–Perron dimension is a character.** In a fusion category whose Grothendieck
ring has a basis formed by the classes of the simple objects, there is a ring homomorphism from
the Grothendieck ring to the reals whose value on the class of each object `X` is the largest
non-negative real eigenvalue of left multiplication by `[X]`. -/
theorem exists_ringHom_eq_perronEigenvalue_mk :
    ∃ χ : GrothendieckRing C →+* ℝ,
      ∀ X : C, χ (mk X) = perronEigenvalue (mk X : GrothendieckRing C) := by
  have := finite_of_isFusion k b hb
  obtain ⟨i, -⟩ := exists_eq_one_of_isFusion k b hb
  have : Nonempty ι := ⟨i⟩
  exact ⟨FPdimHom b (isZPlusBasis_of_isFusion k b hb) (isTransitiveZPlusRing_of_isFusion k b hb),
    fun X => (perronEigenvalue_mk_eq_FPdim k b hb X).symm⟩

end Fusion

end GrothendieckRing

end TensorCat
