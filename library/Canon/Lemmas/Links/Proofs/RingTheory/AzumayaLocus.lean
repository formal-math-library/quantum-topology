import Canon.Lemmas.ShortProofs.QuiverSheaf.AzumayaLocal
import Canon.Lemmas.Unicity.AzumayaLocus
import Canon.Other.Proofs.Algebra.AzumayaLocus
import Mathlib.Algebra.Quaternion

/-!
# The Azumaya locus in two versions

Let `A` be a ring with centre `Z`. The library defines the Azumaya locus of `A` twice, as a set of
maximal ideals `m` of `Z`. For `Canon.azumayaLocus` the localisation of `A` at `m` has to be an
Azumaya algebra over the local ring of `Z` at `m`. For `Algebra.azumayaLocus` the fibre of `A` over
the field `Z ⧸ m` has to be the algebra of `D × D` matrices, where `D` is the PI-degree of `A`.

The first version is defined for algebras over any commutative ring, which plays the part of the
centre. The second one has its meaning where the PI-degree has, for prime rings that are finite
over their centre. This file compares the two when `Z` is an integral domain over which `A` is a
finitely generated module.

## Main results

* `Published.Links.AzumayaLocus.azumayaLocus_eq`: the two sets are equal if the fields `Z ⧸ m` are
  algebraically closed.
* `Published.Links.AzumayaLocus.azumayaLocus_eq_of_isAffineAlmostAzumaya`: in particular they are
  equal for an algebra of finite type over an algebraically closed field that is prime and finite
  over its centre.
* `Published.Links.AzumayaLocus.mem_azumayaLocus_iff`: in general a point of the first set lies in
  the second one exactly when the fibre there is a matrix algebra of some size.
* `Published.Links.AzumayaLocus.mem_azumayaLocus_iff_of_ringEquiv_center`: the comparison for an
  algebra over a ring that is isomorphic to its centre.
* `Published.Links.AzumayaLocus.azumayaLocus_ne_quaternion`: the two sets differ for the real
  quaternions.
-/

open scoped TensorProduct

namespace Published.Links.AzumayaLocus

/-- The set `Canon.azumayaLocus` does not change when the ring of scalars is replaced by an
isomorphic one that acts in the same way. -/
theorem mem_azumayaLocus_iff_of_ringEquiv {B C A : Type*} [CommRing B] [CommRing C] [Ring A]
    [Algebra B A] [Algebra C A] (e : B ≃+* C) (he : ∀ b, algebraMap C A (e b) = algebraMap B A b)
    {m : MaximalSpectrum B} {m' : MaximalSpectrum C} (hm : m'.asIdeal.comap e = m.asIdeal) :
    m ∈ Canon.azumayaLocus B A ↔ m' ∈ Canon.azumayaLocus C A := by
  let _ : Algebra B C := e.toRingHom.toAlgebra
  have : IsScalarTower B C A := IsScalarTower.of_algebraMap_eq fun b => (he b).symm
  have hM : m.asIdeal.primeCompl.map e.toMonoidHom = m'.asIdeal.primeCompl := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩ h
      exact hb (hm ▸ h)
    · intro hc
      refine ⟨e.symm c, fun h => hc ?_, e.apply_symm_apply c⟩
      have h' : e (e.symm c) ∈ m'.asIdeal := Ideal.mem_comap.1 (hm ▸ h)
      rwa [e.apply_symm_apply] at h'
  let eL : Localization.AtPrime m.asIdeal ≃ₐ[B] Localization.AtPrime m'.asIdeal :=
    { IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime m.asIdeal)
        (Localization.AtPrime m'.asIdeal) e hM with
      commutes' := fun b =>
        (IsLocalization.ringEquivOfRingEquiv_eq hM b).trans
          (IsScalarTower.algebraMap_apply B C _ b).symm }
  have hs : TensorProduct.CompatibleSMul B C (Localization.AtPrime m'.asIdeal) A :=
    ⟨fun c x a => by
      obtain ⟨b, rfl⟩ := e.surjective c
      have h1 : e b • x = b • x := (algebraMap_smul C b x)
      have h2 : e b • a = b • a := (algebraMap_smul C b a)
      rw [h1, h2, TensorProduct.smul_tmul]⟩
  let eT : Localization.AtPrime m.asIdeal ⊗[B] A ≃+* Localization.AtPrime m'.asIdeal ⊗[C] A :=
    (Algebra.TensorProduct.congr eL AlgEquiv.refl).toRingEquiv.trans
      (Algebra.TensorProduct.equivOfCompatibleSMul B C (Localization.AtPrime m'.asIdeal)
        (Localization.AtPrime m'.asIdeal) A).symm.toRingEquiv
  have hT : ∀ x, eT (algebraMap (Localization.AtPrime m.asIdeal) _ x) =
      algebraMap (Localization.AtPrime m'.asIdeal) _ (eL x) := fun _ => rfl
  exact ⟨(ShortProofs.QuiverSheaf.finite_and_isAzumaya_of_ringEquiv eL.toRingEquiv eT hT).2,
    (ShortProofs.QuiverSheaf.finite_and_isAzumaya_of_ringEquiv eL.toRingEquiv.symm eT.symm
      fun x => by
        rw [RingEquiv.symm_apply_eq, hT]
        exact congrArg _ (eL.apply_symm_apply x).symm).2⟩

/-- Every algebra is an algebra over its centre, which acts by multiplication. -/
@[reducible] def centerAlgebra (k A : Type*) [CommSemiring k] [Ring A] [Algebra k A] :
    Algebra (Subalgebra.center k A) A where
  algebraMap := (Subalgebra.center k A).val
  commutes' z a := (Subalgebra.mem_center_iff.1 z.2 a).symm
  smul_def' _ _ := rfl

section

attribute [local instance] centerAlgebra

section Centre

variable (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
  [IsDomain (Subalgebra.center k A)] [Module.Finite (Subalgebra.center k A) A]

/-- Let `A` be an algebra that is a finitely generated module over its centre `Z`, an integral
domain. A maximal ideal `m` of `Z` lies in `Algebra.azumayaLocus k A` exactly when it lies in
`Canon.azumayaLocus Z A` and the fibre of `A` over the field `Z ⧸ m` is a matrix algebra of some
size. -/
theorem mem_azumayaLocus_iff (m : MaximalSpectrum (Subalgebra.center k A)) :
    m ∈ Algebra.azumayaLocus k A ↔ m ∈ Canon.azumayaLocus (Subalgebra.center k A) A ∧
      ∃ n : ℕ, Nonempty ((Subalgebra.center k A ⧸ m.asIdeal) ⊗[Subalgebra.center k A] A
        ≃ₐ[Subalgebra.center k A ⧸ m.asIdeal]
          Matrix (Fin n) (Fin n) (Subalgebra.center k A ⧸ m.asIdeal)) := by
  have key : ∀ h, ((Subalgebra.center k A).val : Subalgebra.center k A →+* A).toAlgebra' h =
      centerAlgebra k A :=
    fun h => Algebra.algebra_ext _ _ fun r => rfl
  have hD : Ring.piDegreeB A = Nat.sqrt (Module.finrank (FractionRing (Subalgebra.center k A))
      (FractionRing (Subalgebra.center k A) ⊗[Subalgebra.center k A] A)) := rfl
  constructor
  · rintro ⟨h, hA⟩
    rw [key h] at hA
    obtain ⟨e⟩ := (Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField m.asIdeal A _).mp hA
    have hpos : 0 < Module.finrank (FractionRing (Subalgebra.center k A))
        (FractionRing (Subalgebra.center k A) ⊗[Subalgebra.center k A] A) :=
      IsAzumaya.finrank_fractionRing_tensorProduct_pos A Subtype.val_injective
    have hne : NeZero (Ring.piDegreeB A) := ⟨by
      rw [hD]
      exact (Nat.sqrt_pos.2 hpos).ne'⟩
    refine ⟨IsAzumaya.atPrime_tensorProduct_of_algEquiv_matrix m.asIdeal A (Ring.piDegreeB A) ?_ e,
      _, hA⟩
    rw [hD]
    exact Nat.sqrt_le' _
  · rintro ⟨h, n, hn⟩
    have h0 : ∀ (b : Subalgebra.center k A) (a : A),
        Commute (((Subalgebra.center k A).val : Subalgebra.center k A →+* A) b) a :=
      fun b a => (Subalgebra.mem_center_iff.mp b.2 a).symm
    refine ⟨h0, ?_⟩
    rw [key h0]
    obtain ⟨e⟩ := (Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField m.asIdeal A _).mp hn
    have h1 : Module.finrank (FractionRing (Subalgebra.center k A))
        (FractionRing (Subalgebra.center k A) ⊗[Subalgebra.center k A] A) = n * n := by
      rw [IsAzumaya.finrank_fractionRing_tensorProduct_eq m.asIdeal A h,
        e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
        mul_one]
    rwa [hD, h1, Nat.sqrt_eq]

/-- **The Azumaya locus in two versions.** Let `A` be an algebra that is a finitely generated
module over its centre `Z`, an integral domain whose residue fields at the maximal ideals are
algebraically closed. Then `Canon.azumayaLocus Z A`, defined by the localisations of `A`, and
`Algebra.azumayaLocus k A`, defined by its fibres, are the same set of maximal ideals of `Z`. -/
theorem azumayaLocus_eq
    (h : ∀ m : MaximalSpectrum (Subalgebra.center k A), IsAlgClosed m.asIdeal.ResidueField) :
    Canon.azumayaLocus (Subalgebra.center k A) A = Algebra.azumayaLocus k A := by
  ext m
  refine ⟨fun hm => (mem_azumayaLocus_iff k m).2 ⟨hm, ?_⟩, fun hm =>
    ((mem_azumayaLocus_iff k m).1 hm).1⟩
  have := h m
  obtain ⟨n, -, e⟩ := IsAzumaya.exists_algEquiv_matrix_residueField_tensorProduct m.asIdeal A hm
  exact ⟨n, (Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField m.asIdeal A _).mpr e⟩

/-- The comparison of `Canon.azumayaLocus` and `Algebra.azumayaLocus` for an algebra `A` over a
commutative ring `B` that its structure map identifies with the centre `Z` of `A`: under the
hypotheses of `azumayaLocus_eq`, a maximal ideal of `B` lies in `Canon.azumayaLocus B A` exactly
when the corresponding one of `Z` lies in `Algebra.azumayaLocus k A`. -/
theorem mem_azumayaLocus_iff_of_ringEquiv_center {B : Type*} [CommRing B] [Algebra B A]
    (h : ∀ m : MaximalSpectrum (Subalgebra.center k A), IsAlgClosed m.asIdeal.ResidueField)
    (e : B ≃+* Subalgebra.center k A) (he : ∀ b, (e b : A) = algebraMap B A b)
    {m : MaximalSpectrum B} {m' : MaximalSpectrum (Subalgebra.center k A)}
    (hm : m'.asIdeal.comap e = m.asIdeal) :
    m ∈ Canon.azumayaLocus B A ↔ m' ∈ Algebra.azumayaLocus k A := by
  rw [mem_azumayaLocus_iff_of_ringEquiv e he hm, azumayaLocus_eq k h]

end Centre

/-- For an affine almost Azumaya algebra `A` over an algebraically closed field, with centre `Z`,
the sets `Canon.azumayaLocus Z A` and `Algebra.azumayaLocus k A` are equal. -/
theorem azumayaLocus_eq_of_isAffineAlmostAzumaya (k : Type*) [Field k] [IsAlgClosed k] {A : Type*}
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    Canon.azumayaLocus (Subalgebra.center k A) A = Algebra.azumayaLocus k A := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := hA
  have hft : Algebra.FiniteType k (Subalgebra.center k A) := by
    obtain ⟨s, hs⟩ := hfin
    exact Unicity.finiteType_center_of_span_eq_top k A s hs
  have hdom : IsDomain (Subalgebra.center k A) := Unicity.isDomain_subringCenter_of_prime hp
  exact azumayaLocus_eq k fun m =>
    have := m.isMaximal
    Unicity.isAlgClosed_residueField_of_finiteType k m.asIdeal

section DivisionRing

variable (k : Type*) (D : Type*) [CommSemiring k] [DivisionRing D] [Algebra k D]
  [Module.Finite (Subalgebra.center k D) D]

/-- For a division ring of finite dimension over its centre, the single maximal ideal of the
centre lies in `Canon.azumayaLocus`. -/
theorem azumayaLocus_eq_univ_of_divisionRing :
    Canon.azumayaLocus (Subalgebra.center k D) D = Set.univ := by
  have hfin : Module.Finite (Subring.center D) D := ‹Module.Finite (Subalgebra.center k D) D›
  obtain ⟨c, hc, h⟩ := Unicity.exists_isAzumaya_tensor_subringCenter (A := D) fun a b hab => by
    simpa using hab 1
  have key (m : MaximalSpectrum (Subring.center D)) :
      m ∈ Canon.azumayaLocus (Subring.center D) D :=
    (h (Localization.AtPrime m.asIdeal) ((isUnit_iff_ne_zero.2 hc).map _)).1
  exact Set.eq_univ_of_forall key

variable {D} in
/-- For a division ring of finite dimension over its centre that is not commutative, the set
`Algebra.azumayaLocus` is empty: the only fibre is the division ring itself, which is no matrix
algebra over its centre. -/
theorem azumayaLocus_eq_empty_of_divisionRing {a b : D} (hab : a * b ≠ b * a) :
    Algebra.azumayaLocus k D = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun m hm => ?_
  have hdom : IsDomain (Subalgebra.center k D) :=
    inferInstanceAs (IsDomain (Subring.center D))
  obtain ⟨hm, n, he⟩ := (mem_azumayaLocus_iff k m).1 hm
  have hn : Nonempty (Fin n) := by
    obtain ⟨e⟩ := (Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField m.asIdeal D _).mp he
    have := IsAzumaya.isSimpleRing_residueField_tensorProduct_of_atPrime m.asIdeal D hm
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact not_subsingleton _ (e.toEquiv.subsingleton)
  obtain ⟨e⟩ := he
  let φ : D →+* Matrix (Fin n) (Fin n) (Subalgebra.center k D ⧸ m.asIdeal) :=
    (e : _ →+* _).comp (Algebra.TensorProduct.includeRight : D →ₐ[Subalgebra.center k D]
      (Subalgebra.center k D ⧸ m.asIdeal) ⊗[Subalgebra.center k D] D).toRingHom
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨d, hd⟩ := TensorProduct.mk_surjective (Subalgebra.center k D) D
      (Subalgebra.center k D ⧸ m.asIdeal) Ideal.Quotient.mk_surjective (e.symm x)
    exact ⟨d, (congrArg e hd).trans (e.apply_symm_apply x)⟩
  have hinj : Function.Injective φ := φ.injective
  by_cases hs : Subsingleton (Fin n)
  · refine hab (hinj ?_)
    ext i j
    rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Subsingleton.elim l i, Subsingleton.elim j i, mul_comm]
  · obtain ⟨i, j, hij⟩ := not_subsingleton_iff_nontrivial.1 hs
    obtain ⟨d, hd⟩ := hφ (Matrix.single i j 1)
    have h0 : d * d = 0 := hinj (by
      rw [map_mul, hd, map_zero, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm])
    have h1 := congrFun₂ hd i j
    rw [mul_self_eq_zero.1 h0, map_zero, Matrix.single_apply_same] at h1
    exact zero_ne_one h1

end DivisionRing

/-- The two versions differ for the real quaternions, whose centre has a residue field that is not
algebraically closed: `Canon.azumayaLocus` contains the maximal ideal of the centre and
`Algebra.azumayaLocus` does not. -/
theorem azumayaLocus_ne_quaternion :
    Canon.azumayaLocus (Subalgebra.center ℝ (Quaternion ℝ)) (Quaternion ℝ) ≠
      Algebra.azumayaLocus ℝ (Quaternion ℝ) := by
  have hfin : Module.Finite (Subalgebra.center ℝ (Quaternion ℝ)) (Quaternion ℝ) :=
    Module.Finite.of_restrictScalars_finite ℝ _ _
  have hab : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
    intro h
    have := congrArg QuaternionAlgebra.imK h
    norm_num at this
  rw [azumayaLocus_eq_univ_of_divisionRing, azumayaLocus_eq_empty_of_divisionRing ℝ hab]
  exact Set.univ_nonempty.ne_empty

end

end Published.Links.AzumayaLocus
