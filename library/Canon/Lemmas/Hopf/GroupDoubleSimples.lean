/-
The simple modules of the double of a finite group, their dimensions and the sum of their squares.
-/
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.GroupDoubleFlux
import Canon.Lemmas.MatrixRep.Simple
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RepresentationTheory.Maschke

/-!
# The simple modules of the double of a finite group

Over an algebraically closed field of characteristic zero, the classes of irreducible
representations of the Drinfeld double of a finite group `G` correspond to the pairs `(K, π)` of a
conjugacy class `K` and a class `π` of irreducible representations of the centraliser of a chosen
element of `K`; the dimension of the one of `(K, π)` is `|K| dim π`, and the squares of the
dimensions add up to `|G| ^ 2`.

## Main results

* `Hopf.DrinfeldDouble.exists_equiv_irrep_groupDouble`: the bijection, with the dimensions.
* `Hopf.DrinfeldDouble.finsum_sq_card_mul_dim`: the sum of the squares over the pairs.
-/

open MatrixRep

namespace Hopf.DrinfeldDouble

variable {k G : Type*} [Field k] [Group G]

/-- The index of the centraliser of `x` is the number of conjugates of `x`. -/
theorem index_centralizer_singleton (x : G) :
    (Subgroup.centralizer ({x} : Set G)).index = Nat.card (ConjClasses.mk x).carrier := by
  let f : G ⧸ Subgroup.centralizer ({x} : Set G) → (ConjClasses.mk x).carrier := fun q =>
    ⟨q.out * x * q.out⁻¹, ConjClasses.mem_carrier_iff_mk_eq.2
      (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨q.out⁻¹, by group⟩))⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun p q h => ?_, fun y => ?_⟩)
  · rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq,
      Subgroup.mem_centralizer_singleton_iff]
    have h' : p.out * x * p.out⁻¹ = q.out * x * q.out⁻¹ := congrArg Subtype.val h
    calc p.out⁻¹ * q.out * x = p.out⁻¹ * (q.out * x * q.out⁻¹) * q.out := by group
      _ = p.out⁻¹ * (p.out * x * p.out⁻¹) * q.out := by rw [h']
      _ = x * (p.out⁻¹ * q.out) := by group
  · obtain ⟨g, hg⟩ := isConj_iff.1
      (ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 y.2)).symm
    refine ⟨QuotientGroup.mk g, Subtype.ext ?_⟩
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.centralizer ({x} : Set G)) g
    show (QuotientGroup.mk g : G ⧸ _).out * x * (QuotientGroup.mk g : G ⧸ _).out⁻¹ = _
    rw [hz, mul_assoc g, Subgroup.mem_centralizer_singleton_iff.1 z.2, ← hg]
    group

/-- The representation of a group on column vectors that is given by a matrix representation of its
group algebra. -/
noncomputable def columnRep {H : Type*} [Monoid H] {n : ℕ}
    (ρ : MonoidAlgebra k H →ₐ[k] Matrix (Fin n) (Fin n) k) : Representation k H (Fin n → k) :=
  ((Matrix.toLinAlgEquiv'.toAlgHom.comp ρ : MonoidAlgebra k H →ₐ[k] Module.End k (Fin n → k)) :
    MonoidAlgebra k H →* Module.End k (Fin n → k)).comp (MonoidAlgebra.of k H)

/-- The action of `columnRep` is multiplication by the matrix of the group element. -/
theorem columnRep_apply {H : Type*} [Monoid H] {n : ℕ}
    (ρ : MonoidAlgebra k H →ₐ[k] Matrix (Fin n) (Fin n) k) (z : H) (v : Fin n → k) :
    columnRep ρ z v = (ρ (MonoidAlgebra.single z 1)).mulVec v :=
  rfl

/-- A subspace stable under the group is stable under the group algebra. -/
theorem mulVec_mem_of_columnRep {H : Type*} [Monoid H] {n : ℕ}
    (ρ : MonoidAlgebra k H →ₐ[k] Matrix (Fin n) (Fin n) k) {U : Submodule k (Fin n → k)}
    (hU : ∀ z, ∀ v ∈ U, columnRep ρ z v ∈ U) (a : MonoidAlgebra k H) {v : Fin n → k}
    (hv : v ∈ U) : (ρ a).mulVec v ∈ U := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, Matrix.zero_mulVec]; exact U.zero_mem
  | add a b ha hb => rw [map_add, Matrix.add_mulVec]; exact U.add_mem ha hb
  | single z r =>
    rw [← mul_one r, ← MonoidAlgebra.smul_single', map_smul, Matrix.smul_mulVec, ← columnRep_apply]
    exact U.smul_mem r (hU z v hv)

variable [IsAlgClosed k] [CharZero k] [Finite G]

/-- The classes of irreducible representations of a finite group are finite in number, and the
squares of their dimensions add up to the order of the group. -/
theorem finite_irrep_monoidAlgebra_and_finsum_dim_sq :
    Finite (Irrep k (MonoidAlgebra k G)) ∧
      ∑ᶠ ρ : Irrep k (MonoidAlgebra k G), ρ.dim ^ 2 = Nat.card G := by
  have : Fintype G := Fintype.ofFinite G
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨n, f, hf⟩ := Irrep.exists_equiv_fin_sum_dim_sq k (MonoidAlgebra k G)
  have : Fintype (Irrep k (MonoidAlgebra k G)) := Fintype.ofEquiv _ f
  refine ⟨inferInstance, ?_⟩
  rw [finsum_eq_sum_of_fintype, ← f.sum_comp, hf,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), Nat.card_eq_fintype_card]

/-- The sum over the pairs `(K, π)` of a conjugacy class and a class of irreducible representations
of the centraliser of a chosen element of it, of the squares of `|K| dim π`, is `|G| ^ 2`. -/
theorem finsum_sq_card_mul_dim (c : ConjClasses G → G) (hc : ∀ K, ConjClasses.mk (c K) = K) :
    ∑ᶠ l : (K : ConjClasses G) × Irrep k (MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G))),
        (Nat.card l.1.carrier * l.2.dim) ^ 2 = Nat.card G ^ 2 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  have : Fintype (ConjClasses G) := Fintype.ofFinite _
  have hfin : ∀ K : ConjClasses G,
      Fintype (Irrep k (MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G)))) := fun K =>
    have := (finite_irrep_monoidAlgebra_and_finsum_dim_sq (k := k)
      (G := Subgroup.centralizer ({c K} : Set G))).1
    Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  have h : ∀ K : ConjClasses G,
      ∑ π : Irrep k (MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G))),
        (Nat.card K.carrier * π.dim) ^ 2 = Nat.card K.carrier * Nat.card G := by
    intro K
    have h1 := (finite_irrep_monoidAlgebra_and_finsum_dim_sq (k := k)
      (G := Subgroup.centralizer ({c K} : Set G))).2
    rw [finsum_eq_sum_of_fintype] at h1
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, h1, sq, mul_assoc]
    congr 1
    conv_lhs => rw [← hc K, ← index_centralizer_singleton, hc K]
    exact Subgroup.index_mul_card _
  rw [Finset.sum_congr rfl fun K _ => h K, ← Finset.sum_mul, sq]
  congr 1
  rw [← Nat.card_sigma]
  exact Nat.card_congr (((Equiv.sigmaCongrRight fun K => Equiv.setCongr
    (Set.ext fun g => ConjClasses.mem_carrier_iff_mk_eq)).trans
      (Equiv.sigmaFiberEquiv ConjClasses.mk)))

omit [IsAlgClosed k] [CharZero k] in
/-- An irreducible representation of the centraliser of `x` gives one of the double with dimension
the number of conjugates of `x` times its dimension, whose space is the module of that flux. -/
theorem exists_irrep_fluxModule [Fintype G] {x : G} {n : ℕ}
    (ρ : MonoidAlgebra k (Subgroup.centralizer ({x} : Set G)) →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : IsIrreducible ρ) :
    ∃ (m : ℕ) (σ : DrinfeldDouble k (MonoidAlgebra k G) →ₐ[k] Matrix (Fin m) (Fin m) k),
      IsIrreducible σ ∧ m = Nat.card (ConjClasses.mk x).carrier * n ∧
        Nonempty (FluxModule (columnRep ρ) ≃ₗ[DrinfeldDouble k (MonoidAlgebra k G)]
          asModule σ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hρ.1⟩⟩
  have := isSimpleModule_fluxModule (columnRep ρ) fun U hU =>
    hρ.2 U fun a v hv => mulVec_mem_of_columnRep ρ hU a hv
  obtain ⟨σ, hσ, e⟩ := exists_isIrreducible_linearEquiv (k := k)
    (R := DrinfeldDouble k (MonoidAlgebra k G)) (FluxModule (columnRep ρ))
  refine ⟨_, σ, hσ, ?_, e⟩
  rw [finrank_fluxModule, index_centralizer_singleton, Module.finrank_fin_fun]

/-- **The simple modules of the double of a finite group**: the classes of its irreducible
representations correspond to the pairs of a conjugacy class `K` and a class `π` of irreducible
representations of the centraliser of the chosen element of `K`, with dimension `|K| dim π`, and
the squares of all dimensions add up to `|G| ^ 2`. -/
theorem exists_equiv_irrep_groupDouble [Fintype G] (c : ConjClasses G → G)
    (hc : ∀ K, ConjClasses.mk (c K) = K) :
    (∃ f : ((K : ConjClasses G) ×
        Irrep k (MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G)))) ≃
          Irrep k (DrinfeldDouble k (MonoidAlgebra k G)),
        ∀ l, (f l).dim = Nat.card l.1.carrier * l.2.dim) ∧
      ∑ᶠ x : Irrep k (DrinfeldDouble k (MonoidAlgebra k G)), x.dim ^ 2 = Nat.card G ^ 2 := by
  classical
  choose n ρ hρ hmk using fun l : (K : ConjClasses G) ×
    Irrep k (MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G))) => Irrep.exists_mk_eq l.2
  choose m σ hσ hm he using fun l => exists_irrep_fluxModule (ρ l) (hρ l)
  let f := fun l => Irrep.mk (σ l) (hσ l)
  have hdim : ∀ l, (f l).dim = Nat.card l.1.carrier * l.2.dim := fun l => by
    conv_rhs => rw [← hmk l, Irrep.dim_mk, ← hc l.1]
    exact hm l
  have hinj : Function.Injective f := by
    intro l l' h
    obtain ⟨e⟩ := (Irrep.mk_eq_mk_iff_nonempty_linearEquiv (hσ l) (hσ l')).1 h
    obtain ⟨a⟩ := he l
    obtain ⟨b⟩ := he l'
    let d := (a.trans e).trans b.symm
    have : Nonempty (Fin (n l)) := ⟨⟨0, (hρ l).1⟩⟩
    have hK : l.1 = l'.1 := by
      rw [← hc l.1, ← hc l'.1, ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_of_fluxModule_linearEquiv _ _ d
    obtain ⟨K, π⟩ := l
    obtain ⟨K', π'⟩ := l'
    obtain rfl : K = K' := hK
    obtain ⟨T, hT⟩ := exists_equiv_of_fluxModule_linearEquiv _ _ d
    refine congrArg (Sigma.mk K) ?_
    rw [← show Irrep.mk _ (hρ ⟨K, π⟩) = π from hmk ⟨K, π⟩,
      ← show Irrep.mk _ (hρ ⟨K, π'⟩) = π' from hmk ⟨K, π'⟩, Irrep.mk_eq_mk_iff_nonempty_linearEquiv]
    refine ⟨{ T with map_smul' := ?_ }⟩
    show ∀ (r : MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G))) (v : Fin (n ⟨K, π⟩) → k),
      T ((ρ ⟨K, π⟩ r).mulVec v) = (ρ ⟨K, π'⟩ r).mulVec (T v)
    intro r v
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, Matrix.zero_mulVec, Matrix.zero_mulVec, map_zero]
    | add r s hr hs => rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, map_add, hr, hs]
    | single z r =>
      rw [← mul_one r, ← MonoidAlgebra.smul_single', map_smul, map_smul, Matrix.smul_mulVec,
        Matrix.smul_mulVec, map_smul, ← columnRep_apply, hT, columnRep_apply]
  -- both sides have the same sum of squares
  have hS : IsInvolutory k (MonoidAlgebra k G) := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g r => simp [MonoidAlgebra.antipode_single]
  have hcard : Module.finrank k (MonoidAlgebra k G) = Nat.card G := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), Nat.card_eq_fintype_card]
  have : IsSemisimpleRing (DrinfeldDouble k (MonoidAlgebra k G)) :=
    isSemisimpleRing_of_isInvolutory k _ hS (by rw [hcard]; exact Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨N, g, hg⟩ := Irrep.exists_equiv_fin_sum_dim_sq k (DrinfeldDouble k (MonoidAlgebra k G))
  have : Fintype (Irrep k (DrinfeldDouble k (MonoidAlgebra k G))) := Fintype.ofEquiv _ g
  have htotal : ∑ x : Irrep k (DrinfeldDouble k (MonoidAlgebra k G)), x.dim ^ 2 =
      Nat.card G ^ 2 := by
    rw [← g.sum_comp, hg, finrank_eq_sq, hcard]
  have : Fintype ((K : ConjClasses G) ×
      Irrep k (MonoidAlgebra k (Subgroup.centralizer ({c K} : Set G)))) :=
    Fintype.ofInjective f hinj
  have himage : ∑ x ∈ Finset.univ.image f, x.dim ^ 2 = Nat.card G ^ 2 := by
    rw [Finset.sum_image hinj.injOn, ← finsum_sq_card_mul_dim c hc (k := k),
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun l _ => by rw [hdim]
  have hsurj : Function.Surjective f := fun x => by
    by_contra hx
    have h1 : x ∉ Finset.univ.image f := by simpa using hx
    have h2 := Finset.sum_le_sum_of_subset
      (f := fun y : Irrep k (DrinfeldDouble k (MonoidAlgebra k G)) => y.dim ^ 2)
      (Finset.subset_univ (insert x (Finset.univ.image f)))
    rw [Finset.sum_insert h1, himage, htotal] at h2
    obtain ⟨j, τ, hτ, rfl⟩ := Irrep.exists_mk_eq x
    rw [Irrep.dim_mk] at h2
    nlinarith [hτ.1]
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hdim⟩, by rw [finsum_eq_sum_of_fintype, htotal]⟩

end Hopf.DrinfeldDouble
