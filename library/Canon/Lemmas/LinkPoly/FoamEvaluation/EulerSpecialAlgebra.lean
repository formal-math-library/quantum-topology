/-
Euler characteristics of complexes with graded free modules, reduced modulo an augmentation.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations

/-!
# Euler characteristic of the specialised complex

A free module with a homogeneous basis, whose coordinates of homogeneous elements augment to zero
away from their degree, becomes at the augmentation a vector space in which each degree is spanned
by the basis elements of that degree.  A complex of finite dimensional parts has the alternating
sum of the dimensions of its homology equal to that of the parts.

* `GlFoam.finrank_map_mkQ_smul_top`: the dimension of a degree after augmentation.
* `GlFoam.finsum_negOnePow_mul_finrank_partQuotient`: the Euler–Poincaré formula.
* `GlFoam.gradedEulerChar_partQuotient`: the same for parts of given graded ranks.
-/

open TensorProduct

namespace GlFoam

section Augmentation

variable {k R M ι : Type*} [Field k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M]
  [Module k M] [IsScalarTower k R M] [Fintype ι]

/-- The map that takes an element to the augmented coordinates in a basis. -/
noncomputable def augmentedCoord (b : Module.Basis ι R M) (ε : R →ₐ[k] k) : M →ₗ[k] ι → k :=
  LinearMap.pi fun a => ε.toLinearMap ∘ₗ (b.coord a).restrictScalars k

omit [Fintype ι] in
/-- An augmented coordinate is the augmentation of the coordinate. -/
@[simp]
theorem augmentedCoord_apply (b : Module.Basis ι R M) (ε : R →ₐ[k] k) (x : M) (a : ι) :
    augmentedCoord b ε x a = ε (b.repr x a) :=
  rfl

/-- The elements with zero augmented coordinates are the multiples of the augmentation ideal. -/
theorem ker_augmentedCoord (b : Module.Basis ι R M) (ε : R →ₐ[k] k) :
    LinearMap.ker (augmentedCoord b ε) =
      (RingHom.ker ε.toRingHom • (⊤ : Submodule R M)).restrictScalars k := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [Submodule.restrictScalars_mem, ← b.sum_repr x]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
    exact congrFun (LinearMap.mem_ker.1 hx) a
  · rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on ((Submodule.restrictScalars_mem k _ _).1 hx)
      (fun r hr m _ => ?_) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
    ext a
    have h0 : ε r = 0 := hr
    simp [map_mul, h0]

/-- After augmentation a degree is as large as the part of the basis in that degree. -/
theorem finrank_map_mkQ_smul_top (b : Module.Basis ι R M) (ε : R →ₐ[k] k)
    (part : Submodule k M) (s : Finset ι) (hb : ∀ a ∈ s, b a ∈ part)
    (hrepr : ∀ x ∈ part, ∀ a ∉ s, ε (b.repr x a) = 0) :
    Module.finrank k
        (part.map ((Submodule.mkQ (RingHom.ker ε.toRingHom • (⊤ :
            Submodule R M))).restrictScalars k)) =
      s.card := by
  classical
  set I := RingHom.ker ε.toRingHom • (⊤ : Submodule R M)
  let Φ : (M ⧸ I) →ₗ[k] ι → k :=
    (I.restrictScalars k).liftQ (augmentedCoord b ε) (ker_augmentedCoord b ε).ge ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  have hΦ : ∀ x : M, Φ (Submodule.Quotient.mk x) = augmentedCoord b ε x := fun x => by
    simp [Φ]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [hΦ, ← LinearMap.mem_ker, ker_augmentedCoord] at hq
    exact (Submodule.Quotient.mk_eq_zero _).2 hq
  rw [(Submodule.equivMapOfInjective Φ hinj _).finrank_eq, ← Submodule.map_comp]
  have himage : part.map (Φ ∘ₗ I.mkQ.restrictScalars k) =
      Submodule.span k ((fun a => Pi.single a (1 : k)) '' (s : Set ι)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply, hΦ,
        pi_eq_sum_univ' (augmentedCoord b ε x)]
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : a ∈ s
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
      · simp [hrepr x hx a ha]
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨b a, hb a ha, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply, hΦ]
      ext i
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm, apply_ite ε]
  rw [himage]
  have hli : LinearIndependent k fun a : s => (Pi.single (a : ι) (1 : k) : ι → k) :=
    (Pi.linearIndependent_single_one ι k).comp _ Subtype.val_injective
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card hli).trans (Fintype.card_coe s)

/-- The augmentation of a module with a finite basis is finite dimensional. -/
theorem finiteDimensional_quotient_smul_top (b : Module.Basis ι R M) (ε : R →ₐ[k] k) :
    FiniteDimensional k (M ⧸ RingHom.ker ε.toRingHom • (⊤ : Submodule R M)) := by
  set I := RingHom.ker ε.toRingHom • (⊤ : Submodule R M)
  refine Module.Finite.of_injective
    ((I.restrictScalars k).liftQ (augmentedCoord b ε) (ker_augmentedCoord b ε).ge ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap) ?_
  rw [LinearMap.coe_comp]
  exact (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _
    (ker_augmentedCoord b ε).symm)).comp (LinearEquiv.injective _)

/-- Extending coefficients to the field itself keeps dimensions. -/
theorem finrank_baseChange_self {V : Type*} [AddCommGroup V] [Module k V] (P : Submodule k V) :
    Module.finrank k (P.baseChange k) = Module.finrank k P := by
  have h : (P.baseChange k).map (TensorProduct.lid k V).toLinearMap = P := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => Submodule.subset_span ⟨1 ⊗ₜ x, ?_, ?_⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · exact ⟨x, hx, rfl⟩
    · simp
  rw [← LinearEquiv.finrank_map_eq (TensorProduct.lid k V) (P.baseChange k), h]

end Augmentation

section EulerPoincare

variable {K : Type*} [Field K] {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [AddCommGroup C] [Module K C]

/-- The cycles in a finite dimensional part modulo boundaries: finite dimensional, and its
dimension is that of the part less the two ranks. -/
theorem finrank_partQuotient (f : A →ₗ[K] B) (g : B →ₗ[K] C) (Q : Submodule K A)
    (P : Submodule K B) [FiniteDimensional K P] (hfg : g.comp f = 0) (hQ : Q.map f ≤ P) :
    FiniteDimensional K
        (↥(P ⊓ LinearMap.ker g) ⧸ (Q.map f).comap (P ⊓ LinearMap.ker g).subtype) ∧
      (Module.finrank K
        (↥(P ⊓ LinearMap.ker g) ⧸ (Q.map f).comap (P ⊓ LinearMap.ker g).subtype) : ℤ) =
        Module.finrank K P - Module.finrank K (P.map g) - Module.finrank K (Q.map f) := by
  have hle : Q.map f ≤ P ⊓ LinearMap.ker g :=
    le_inf hQ (Submodule.map_le_iff_le_comap.2 fun x _ => LinearMap.congr_fun hfg x)
  have : FiniteDimensional K ↥(P ⊓ LinearMap.ker g) :=
    Submodule.finiteDimensional_of_le inf_le_left
  refine ⟨inferInstance, ?_⟩
  have h1 := (g.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have hc : Module.finrank K ((LinearMap.ker g).comap P.subtype) =
      Module.finrank K ↥(P ⊓ LinearMap.ker g) := by
    rw [(Submodule.equivSubtypeMap P ((LinearMap.ker g).comap P.subtype)).finrank_eq,
      Submodule.map_comap_subtype]
  have h2 := Submodule.finrank_quotient_add_finrank
    ((Q.map f).comap (P ⊓ LinearMap.ker g).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h2
  omega

/-- **Euler–Poincaré.**  For a complex with parts `P i`, each finite dimensional, zero outside
finitely many degrees and carried into each other by the differential, the alternating sum of the
dimensions of cycles modulo boundaries in the parts is that of the parts. -/
theorem finsum_negOnePow_mul_finrank_partQuotient {V : ℤ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (d : ∀ i i', V i →ₗ[K] V i') (P : ∀ i, Submodule K (V i))
    [∀ i, FiniteDimensional K (P i)] (hfin : {i | P i ≠ ⊥}.Finite)
    (hcomp : ∀ a b c, a + 1 = b → b + 1 = c → (d b c).comp (d a b) = 0)
    (hmap : ∀ a b, a + 1 = b → (P a).map (d a b) ≤ P b) :
    ∑ᶠ i : ℤ, ((i.negOnePow : ℤˣ) : ℤ) * (Module.finrank K
        (↥(P i ⊓ LinearMap.ker (d i (i + 1))) ⧸
          ((P (i - 1)).map (d (i - 1) i)).comap (P i ⊓ LinearMap.ker (d i (i + 1))).subtype) : ℤ) =
      ∑ᶠ i : ℤ, ((i.negOnePow : ℤˣ) : ℤ) * (Module.finrank K (P i) : ℤ) := by
  let rk : ℤ → ℤ := fun i => ((i.negOnePow : ℤˣ) : ℤ) * Module.finrank K ((P i).map (d i (i + 1)))
  have hrk : rk.support.Finite := hfin.subset fun i hi hP => hi <| by
    have h : (P i).map (d i (i + 1)) = ⊥ := by rw [hP, Submodule.map_bot]
    have h' : Module.finrank K ((P i).map (d i (i + 1))) = 0 := by rw [h, finrank_bot]
    show ((i.negOnePow : ℤˣ) : ℤ) * _ = 0
    rw [h', Nat.cast_zero, mul_zero]
  have hdim : (fun i : ℤ => ((i.negOnePow : ℤˣ) : ℤ) *
      (Module.finrank K (P i) : ℤ)).support.Finite := hfin.subset fun i hi hP => hi <| by
    have h' : Module.finrank K (P i) = 0 := by rw [hP, finrank_bot]
    simp [h']
  have hrk' : (fun i => rk (i - 1)).support.Finite :=
    (hrk.image (· + 1)).subset fun i hi => ⟨i - 1, hi, by simp⟩
  have hshift : ∑ᶠ i, rk (i - 1) = ∑ᶠ i, rk i :=
    finsum_comp_equiv (Equiv.subRight (1 : ℤ))
  have key : ∀ i : ℤ, ((i.negOnePow : ℤˣ) : ℤ) * (Module.finrank K
        (↥(P i ⊓ LinearMap.ker (d i (i + 1))) ⧸
          ((P (i - 1)).map (d (i - 1) i)).comap (P i ⊓ LinearMap.ker (d i (i + 1))).subtype) : ℤ) =
      (((i.negOnePow : ℤˣ) : ℤ) * (Module.finrank K (P i) : ℤ) - rk i) + rk (i - 1) := by
    intro i
    rw [(finrank_partQuotient _ _ _ _ (hcomp _ _ _ (sub_add_cancel i 1) rfl)
      (hmap _ _ (sub_add_cancel i 1))).2]
    have hs : ((i - 1).negOnePow : ℤˣ) = -i.negOnePow := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one]
    have hd : ∀ m, m = i → Module.finrank K ((P (i - 1)).map (d (i - 1) m)) =
        Module.finrank K ((P (i - 1)).map (d (i - 1) i)) := by rintro _ rfl; rfl
    simp only [rk, hs, Units.val_neg, hd _ (sub_add_cancel i 1)]
    ring
  simp only [key]
  rw [finsum_add_distrib ((hdim.union hrk).subset (Function.support_sub _ _)) hrk',
    finsum_sub_distrib hdim hrk, hshift]
  exact sub_add_cancel _ _

end EulerPoincare

section Graded

variable {K : Type*} [Field K]

open LaurentPolynomial in
/-- **Graded Euler characteristic.**  For a complex with parts `P i j` kept by the differential
and of dimensions given by finitely many degrees `deg i`, none outside a finite set `I` of `i`,
the cycles modulo boundaries are finite dimensional, non-zero in finitely many bidegrees, and
their graded alternating sum is that of the degrees. -/
theorem gradedEulerChar_partQuotient {V : ℤ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (d : ∀ i i', V i →ₗ[K] V i') (P : ∀ i, ℤ → Submodule K (V i))
    [∀ i j, FiniteDimensional K (P i j)] {n : ℤ → ℕ} (deg : ∀ i, Fin (n i) → ℤ) (I : Finset ℤ)
    (hI : ∀ i ∉ I, n i = 0)
    (hdim : ∀ i j, Module.finrank K (P i j) = (Finset.univ.filter fun a => deg i a = j).card)
    (hcomp : ∀ a b c, a + 1 = b → b + 1 = c → (d b c).comp (d a b) = 0)
    (hmap : ∀ j a b, a + 1 = b → (P a j).map (d a b) ≤ P b j) :
    (∀ i j, FiniteDimensional K (↥(P i j ⊓ LinearMap.ker (d i (i + 1))) ⧸
        ((P (i - 1) j).map (d (i - 1) i)).comap
          (P i j ⊓ LinearMap.ker (d i (i + 1))).subtype)) ∧
    {x : ℤ × ℤ | Nontrivial (↥(P x.1 x.2 ⊓ LinearMap.ker (d x.1 (x.1 + 1))) ⧸
        ((P (x.1 - 1) x.2).map (d (x.1 - 1) x.1)).comap
          (P x.1 x.2 ⊓ LinearMap.ker (d x.1 (x.1 + 1))).subtype)}.Finite ∧
    ∑ᶠ x : ℤ × ℤ, C (((x.1.negOnePow : ℤˣ) : ℤ) *
        (Module.finrank K (↥(P x.1 x.2 ⊓ LinearMap.ker (d x.1 (x.1 + 1))) ⧸
          ((P (x.1 - 1) x.2).map (d (x.1 - 1) x.1)).comap
            (P x.1 x.2 ⊓ LinearMap.ker (d x.1 (x.1 + 1))).subtype) : ℤ)) * T x.2 =
      ∑ i ∈ I, C ((i.negOnePow : ℤˣ) : ℤ) * ∑ a, (T (deg i a) : LaurentPolynomial ℤ) := by
  classical
  let H : ℤ → ℤ → ℕ := fun i j => Module.finrank K (↥(P i j ⊓ LinearMap.ker (d i (i + 1))) ⧸
    ((P (i - 1) j).map (d (i - 1) i)).comap (P i j ⊓ LinearMap.ker (d i (i + 1))).subtype)
  let J : Finset ℤ := I.biUnion fun i => Finset.univ.image (deg i)
  have hbot : ∀ i j, j ∉ J ∨ i ∉ I → P i j = ⊥ := fun i j hij => by
    rw [← Submodule.finrank_eq_zero (R := K), hdim, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro a _ ha
    by_cases hi : i ∈ I
    · refine hij.elim (fun hj => hj ?_) (· hi)
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩⟩
    · exact absurd a.isLt (by simp [hI i hi])
  have hzero : ∀ i j, j ∉ J ∨ i ∉ I → Subsingleton (↥(P i j ⊓ LinearMap.ker (d i (i + 1))) ⧸
      ((P (i - 1) j).map (d (i - 1) i)).comap (P i j ⊓ LinearMap.ker (d i (i + 1))).subtype) := by
    intro i j hij
    have : Subsingleton ↥(P i j ⊓ LinearMap.ker (d i (i + 1))) :=
      Submodule.subsingleton_iff_eq_bot.2 (by rw [hbot i j hij, bot_inf_eq])
    exact (Submodule.Quotient.mk_surjective _).subsingleton
  have hH : ∀ i j, j ∉ J ∨ i ∉ I → H i j = 0 := fun i j hij => by
    have := hzero i j hij
    exact Module.finrank_zero_of_subsingleton
  refine ⟨fun i j => (finrank_partQuotient _ _ _ _ (hcomp _ _ _ (sub_add_cancel i 1) rfl)
      (hmap j _ _ (sub_add_cancel i 1))).1,
    (Finset.finite_toSet (I ×ˢ J)).subset fun x hx => ?_, ?_⟩
  · by_contra hxn
    exact not_subsingleton_iff_nontrivial.2 hx (hzero x.1 x.2 (by simp at hxn; tauto))
  change ∑ᶠ x : ℤ × ℤ, C (((x.1.negOnePow : ℤˣ) : ℤ) * (H x.1 x.2 : ℤ)) * T x.2 = _
  rw [finsum_eq_sum_of_support_subset (s := I ×ˢ J) _ fun x hx => ?_, Finset.sum_product_right]
  swap
  · by_contra hxn
    exact hx (by simp [hH x.1 x.2 (by simp at hxn; tauto)])
  have hline : ∀ j, ∑ i ∈ I, ((i.negOnePow : ℤˣ) : ℤ) * (H i j : ℤ) =
      ∑ i ∈ I, ((i.negOnePow : ℤˣ) : ℤ) *
        ((Finset.univ.filter fun a => deg i a = j).card : ℤ) := by
    intro j
    have hsupp : ∀ (f : ℤ → ℕ), (∀ i ∉ I, f i = 0) →
        ∑ᶠ i : ℤ, ((i.negOnePow : ℤˣ) : ℤ) * (f i : ℤ) =
          ∑ i ∈ I, ((i.negOnePow : ℤˣ) : ℤ) * (f i : ℤ) := fun f hf =>
      finsum_eq_sum_of_support_subset _ fun i hi => by
        by_contra hI
        exact hi (by simp [hf i hI])
    rw [← hsupp _ fun i hi => hH i j (.inr hi),
      finsum_negOnePow_mul_finrank_partQuotient d (fun i => P i j)
        ((Finset.finite_toSet I).subset fun i hi => by
          by_contra hi'
          exact hi (hbot i j (.inr hi')))
        hcomp (hmap j),
      hsupp _ fun i hi => by rw [hbot i j (.inr hi), finrank_bot]]
    simp only [hdim]
  calc ∑ j ∈ J, ∑ i ∈ I, C (((i.negOnePow : ℤˣ) : ℤ) * (H i j : ℤ)) * T j
      = ∑ j ∈ J, C (∑ i ∈ I, ((i.negOnePow : ℤˣ) : ℤ) *
        ((Finset.univ.filter fun a => deg i a = j).card : ℤ)) * T j :=
        Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← map_sum, hline j]
    _ = _ := by
        simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := deg i) (t := J)
          fun a _ => Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [Finset.sum_congr rfl fun a ha => congrArg T (Finset.mem_filter.1 ha).2,
          Finset.sum_const, map_natCast, nsmul_eq_mul]

end Graded

end GlFoam
