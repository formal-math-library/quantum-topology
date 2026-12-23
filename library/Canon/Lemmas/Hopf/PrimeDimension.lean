/-
Hopf algebras whose dimension is a prime number: they are group algebras of cyclic groups.
-/
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.FactorizableDivisibility
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.RadfordFourth
import Canon.Lemmas.Hopf.RadfordOrder
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Hopf algebras of prime dimension

Let `k` be algebraically closed of characteristic zero and `H` a Hopf algebra over `k` of prime
dimension `p`.

* `Hopf.exists_isGroupLikeElem_ne_one_of_algHom`: a character other than the counit gives a
  group-like element other than `1`, by evaluation at a primitive root of unity.
* `Hopf.exists_algHom_ne_counit_of_isSemisimpleRing`: if `H` is semisimple, the simple modules of
  the double have dimension `1` or `p`, so it is commutative and `H` has such a character.
* `Hopf.exists_isGroupLikeElem_ne_one_of_finrank_eq_prime`: there is always such an element,
  for otherwise Radford's formula gives `S ^ 4 = id`, the trace of `S ^ 2` is not zero, and `H`
  is semisimple.
* `Hopf.nonempty_bialgEquiv_monoidAlgebra_of_finrank_eq_prime`: `H` is the group algebra of the
  cyclic group of order `p`.
* `Hopf.mul_comm_of_finrank_eq_prime`, `Hopf.comm_comul_of_finrank_eq_prime`,
  `Hopf.exists_forall_isGroupLikeElem_iff_of_finrank_eq_prime`: so `H` is commutative and
  cocommutative, and its group-like elements are the `p` powers of one of them.
-/

open Coalgebra HopfAlgebra Module TensorProduct WithConv

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A character of a finite-dimensional Hopf algebra of prime dimension `p` which is not the
counit gives `p` characters, hence coordinates, and so a group-like element other than `1`. -/
theorem exists_isGroupLikeElem_ne_one_of_algHom [IsAlgClosed k] [CharZero k] {p : ℕ}
    [hp : Fact p.Prime] (hd : finrank k H = p) {α : H →ₐ[k] k}
    (hα : α ≠ Bialgebra.counitAlgHom k H) : ∃ g : H, IsGroupLikeElem k g ∧ g ≠ 1 := by
  classical
  have hp0 : 0 < p := hp.out.pos
  have hpow : (toConv α : WithConv (H →ₐ[k] k)) ^ p = 1 := by
    have h : toConv ((toConv α : WithConv (H →ₐ[k] k)) ^ p).ofConv.toLinearMap =
        (1 : WithConv (H →ₗ[k] k)) := by
      rw [AlgHom.toLinearMap_convPow, ← hd]
      exact convPow_finrank_eq_one α
    refine WithConv.ofConv_injective (AlgHom.ext fun x => ?_)
    exact LinearMap.congr_fun (congrArg WithConv.ofConv h) x
  have hne : (toConv α : WithConv (H →ₐ[k] k)) ≠ 1 := fun h => hα (congrArg WithConv.ofConv h)
  have hord : orderOf (toConv α : WithConv (H →ₐ[k] k)) = p := orderOf_eq_prime hpow hne
  -- the powers of the character are coordinates
  let β : Fin p → (H →ₐ[k] k) := fun i => ((toConv α : WithConv (H →ₐ[k] k)) ^ (i : ℕ)).ofConv
  have hβ : Function.Injective β := fun i j h => Fin.ext <|
    pow_injOn_Iio_orderOf (hord.symm ▸ i.2) (hord.symm ▸ j.2) (WithConv.ofConv_injective h)
  have hli : LinearIndependent k fun i => (β i).toLinearMap :=
    (linearIndependent_toLinearMap k H k).comp β hβ
  have hspan : Submodule.span k (Set.range fun i => (β i).toLinearMap) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Subspace.dual_finrank_eq, hd])
  let Φ : H →ₗ[k] (Fin p → k) := LinearMap.pi fun i => (β i).toLinearMap
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun x hx => (Module.forall_dual_apply_eq_zero_iff k x).1
      fun φ => ?_
    have hle : Submodule.span k (Set.range fun i => (β i).toLinearMap) ≤
        LinearMap.ker (Module.Dual.eval k H x) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact congrFun hx i
    exact hle (hspan ▸ Submodule.mem_top)
  have hfin : finrank k H = finrank k (Fin p → k) := by rw [Module.finrank_fin_fun, hd]
  let b : Basis (Fin p) k H := Basis.ofEquivFun (LinearEquiv.ofBijective Φ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩)
  have hcoord : ∀ (x : H) (i : Fin p), b.repr x i = β i x := fun x i => rfl
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  let g : H := b.equivFun.symm fun i => ζ ^ (i : ℕ)
  have hg : ∀ i, β i g = ζ ^ (i : ℕ) := fun i => by
    rw [← hcoord, ← Basis.equivFun_apply]
    exact congrFun (b.equivFun.apply_symm_apply _) i
  refine ⟨g, ⟨?_, (b.tensorProduct b).ext_elem fun ij => ?_⟩, fun h => ?_⟩
  · have h0 := hg ⟨0, hp0⟩
    simpa [β] using h0
  · obtain ⟨i, j⟩ := ij
    have hpr : ∀ n : ℕ, ((toConv α : WithConv (H →ₐ[k] k)) ^ n).ofConv g = ζ ^ n := fun n => by
      have h1 := pow_mod_orderOf (toConv α : WithConv (H →ₐ[k] k)) n
      rw [hord] at h1
      have h2 := pow_mod_orderOf ζ n
      rw [← hζ.eq_orderOf] at h2
      rw [← h1, ← h2]
      exact hg ⟨n % p, Nat.mod_lt _ hp0⟩
    have hmul : ((toConv (β i) : WithConv (H →ₐ[k] k)) * toConv (β j)).ofConv g =
        ζ ^ ((i : ℕ) + j) := by
      rw [← hpr, pow_add]
    rw [AlgHom.convMul_apply] at hmul
    rw [Basis.tensorProduct_repr_tmul_apply, hcoord, hcoord, hg, hg, smul_eq_mul, mul_comm,
      ← pow_add, ← hmul, ← (ℛ k g).eq]
    simp [Finsupp.finsetSum_apply, Basis.tensorProduct_repr_tmul_apply, hcoord, mul_comm]
  · have h1 := hg ⟨1, hp.out.one_lt⟩
    rw [h, map_one] at h1
    exact hζ.ne_one hp.out.one_lt (by simpa using h1.symm)

/-- A matrix algebra of size at least two has no character. -/
theorem isEmpty_algHom_matrix {R : Type*} [Field R] {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] : IsEmpty (Matrix n n R →ₐ[R] R) := by
  refine ⟨fun φ => ?_⟩
  have hoff : ∀ a b : n, a ≠ b → φ (Matrix.single a b 1) = 0 := fun a b hab => by
    have h := map_mul φ (Matrix.single a b (1 : R)) (Matrix.single a b (1 : R))
    rw [Matrix.single_mul_single_of_ne (1 : R) a b a hab.symm (1 : R), map_zero] at h
    exact mul_self_eq_zero.1 h.symm
  have hdiag : ∀ a : n, φ (Matrix.single a a 1) = 0 := fun a => by
    obtain ⟨b, hb⟩ := exists_ne a
    have h := map_mul φ (Matrix.single a b (1 : R)) (Matrix.single b a (1 : R))
    rwa [Matrix.single_mul_single_same, one_mul, hoff a b hb.symm, zero_mul] at h
  have h := map_one φ
  rw [← Matrix.sum_single_one, map_sum, Finset.sum_eq_zero fun a _ => hdiag a] at h
  exact zero_ne_one h

/-- In a semisimple Hopf algebra of prime dimension some character is not the counit: the blocks
of the double have size `1`, since the square of the size divides `p ^ 2` and there is a counit,
and their restrictions separate the points. -/
theorem exists_algHom_ne_counit_of_isSemisimpleRing [IsAlgClosed k] [CharZero k]
    [IsSemisimpleRing H] {p : ℕ} [hp : Fact p.Prime] (hd : finrank k H = p) :
    ∃ α : H →ₐ[k] k, α ≠ Bialgebra.counitAlgHom k H := by
  classical
  have hS := isInvolutory_of_isSemisimpleRing k H
  have hn : (finrank k H : k) ≠ 0 := by rw [hd]; exact Nat.cast_ne_zero.2 hp.out.ne_zero
  have : IsSemisimpleRing (DrinfeldDouble k H) :=
    DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS hn
  obtain ⟨m, d, hd0, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k (DrinfeldDouble k H)
  obtain ⟨Λ, hΛ, hΛ', h1⟩ :=
    exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k (DrinfeldDouble k H))
  have hdiv : ∀ i, d i = 1 ∨ d i = p := fun i => by
    have h := dvd_of_isIntegral_div (k := k) (pow_ne_zero 2 (NeZero.ne (d i)))
      (isIntegral_finrank_div_sq_block e (DrinfeldDouble.isFactorizable_rMatrix k H)
        (DrinfeldDouble.isInvolutory k H hS) hΛ hΛ' h1 i)
    rw [DrinfeldDouble.finrank_eq_sq, hd] at h
    exact (Nat.dvd_prime hp.out).1 ((Nat.pow_dvd_pow_iff two_ne_zero).1 h)
  have hsum : ∑ i, d i * d i = p * p := by
    have h := e.toLinearEquiv.finrank_eq
    rw [DrinfeldDouble.finrank_eq_sq, hd, sq, Module.finrank_pi_fintype] at h
    simpa [Module.finrank_matrix] using h.symm
  have hone : ∀ i, d i = 1 := fun i => (hdiv i).resolve_right fun hi => by
    -- a block of size `p` is the whole double, which then has no counit
    have honly : ∀ j, j = i := fun j => by
      by_contra hj
      have h3 := Finset.single_le_sum (f := fun l => d l * d l) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      have h2 := Finset.add_sum_erase Finset.univ (fun l => d l * d l) (Finset.mem_univ i)
      have h4 := NeZero.ne (d j)
      have h5 : 0 < d j * d j := by positivity
      rw [hsum, hi] at h2
      omega
    have hbij : Function.Bijective
        (Pi.evalAlgHom k (fun j => Matrix (Fin (d j)) (Fin (d j)) k) i) :=
      ⟨fun u v h => funext fun j => by obtain rfl := honly j; exact h,
        fun M => ⟨Pi.single i M, by simp⟩⟩
    have : Nontrivial (Fin (d i)) := Fin.nontrivial_iff_two_le.2 (hi ▸ hp.out.two_le)
    exact isEmpty_algHom_matrix.false ((Bialgebra.counitAlgHom k (DrinfeldDouble k H)).comp
      (e.symm.toAlgHom.comp (AlgEquiv.ofBijective _ hbij).symm.toAlgHom))
  let z : ∀ i, Fin (d i) := fun i => ⟨0, (hone i).symm ▸ one_pos⟩
  let entry : ∀ i, Matrix (Fin (d i)) (Fin (d i)) k →ₐ[k] k := fun i =>
    { toFun := fun M => M (z i) (z i)
      map_one' := Matrix.one_apply_eq _
      map_mul' := fun M N => by
        have : Subsingleton (Fin (d i)) := Fin.subsingleton_iff_le_one.2 (hone i).le
        rw [Matrix.mul_apply, Fintype.sum_subsingleton _ (z i)]
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by simp [Matrix.algebraMap_matrix_apply] }
  let ι : H →ₐ[k] DrinfeldDouble k H :=
    AlgHom.ofLinearMap (DrinfeldDouble.inr k H) rfl fun x y =>
      (DrinfeldDouble.inr_mul_inr k H x y).symm
  have hinj : Function.Injective ι :=
    Function.LeftInverse.injective
      (g := TensorProduct.lid k H ∘ₗ (Dual.counit k H).rTensor H) fun x => by
        change TensorProduct.lid k H ((Dual.counit k H).rTensor H (1 ⊗ₜ[k] x)) = x
        simp
  by_contra hall
  simp only [not_exists, not_not] at hall
  have hsc : ∀ x : H, x = counit (R := k) x • (1 : H) := fun x => by
    refine hinj (e.injective (funext fun i => ?_))
    have : Subsingleton (Fin (d i)) := Fin.subsingleton_iff_le_one.2 (hone i).le
    have h := AlgHom.congr_fun
      (hall ((entry i).comp ((Pi.evalAlgHom k _ i).comp (e.toAlgHom.comp ι)))) x
    rw [map_smul, map_one, map_smul, map_one, Pi.smul_apply, Pi.one_apply]
    ext a b
    rw [Subsingleton.elim a (z i), Subsingleton.elim b (z i)]
    simpa [entry] using! h
  have hle : finrank k H ≤ 1 := finrank_le_one 1 fun x => ⟨_, (hsc x).symm⟩
  have := hp.out.two_le
  omega

/-- If a finite-dimensional Hopf algebra has no group-like element and no character but the
trivial ones, the fourth power of the antipode is the identity. -/
theorem antipode_four_eq_of_forall_trivial (hg : ∀ g : H, IsGroupLikeElem k g → g = 1)
    (hα : ∀ α : H →ₐ[k] k, α = Bialgebra.counitAlgHom k H) (x : H) :
    antipode k (antipode k (antipode k (antipode k x))) = x := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_leftIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨a, ha, hσa⟩ := exists_isGroupLikeElem_lid_rTensor_comul hσ0 hσ
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_leftIntegral_ne_zero (k := k) (H := H)
  obtain ⟨α, hΛα⟩ := exists_algHom_leftIntegral_mul hΛ0 hΛ
  rw [antipode_fourth_of_leftIntegralOn hσ0 hσ ha hσa hΛ0 hΛ hΛα, hg a ha, hα α, antipode_one,
    one_mul, mul_one]
  simp [Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul]

/-- A Hopf algebra of prime dimension over an algebraically closed field of characteristic zero
has a group-like element other than `1`. -/
theorem exists_isGroupLikeElem_ne_one_of_finrank_eq_prime [IsAlgClosed k] [CharZero k] {p : ℕ}
    [hp : Fact p.Prime] (hd : finrank k H = p) : ∃ g : H, IsGroupLikeElem k g ∧ g ≠ 1 := by
  by_contra hg
  have hg' : ∀ g : H, IsGroupLikeElem k g → g = 1 := fun g h =>
    by_contra fun hne => hg ⟨g, h, hne⟩
  have hα : ∀ α : H →ₐ[k] k, α = Bialgebra.counitAlgHom k H := fun α =>
    by_contra fun hne => hg (exists_isGroupLikeElem_ne_one_of_algHom hd hne)
  have htr : LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0 := by
    rcases hp.out.eq_two_or_odd' with rfl | hodd
    · -- in dimension two the algebra is commutative
      have : Nontrivial H := Module.nontrivial_of_finrank_pos (R := k) (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_pair_of_one_lt_finrank (by omega : 1 < finrank k H)
        (one_ne_zero (α := H))
      have htop : Submodule.span k (Set.range ![1, x]) = ⊤ :=
        hx.span_eq_top_of_card_eq_finrank (by simp [hd])
      have hcomm : ∀ u v : H, u * v = v * u := by
        intro u v
        obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
          (htop ▸ Submodule.mem_top : u ∈ Submodule.span k (Set.range ![1, x]))
        obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
          (htop ▸ Submodule.mem_top : v ∈ Submodule.span k (Set.range ![1, x]))
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_add, add_mul,
          smul_mul_smul_comm, one_mul, mul_one]
        rw [mul_comm (a 0), mul_comm (a 0), mul_comm (a 1), mul_comm (a 1)]
        abel
      let : CommRing H := { ‹Ring H› with mul_comm := hcomm }
      have hid : antipode k ∘ₗ antipode k = (LinearMap.id : H →ₗ[k] H) :=
        LinearMap.ext fun u => antipode_antipode_of_comm u
      rw [hid, LinearMap.trace_id, hd]
      exact two_ne_zero
    · -- an involution of an odd-dimensional space
      set θ : Module.End k H := antipode k ∘ₗ antipode k with hθ
      have hθθ : θ * θ = 1 :=
        LinearMap.ext fun y => antipode_four_eq_of_forall_trivial hg' hα y
      set Q : Module.End k H := (2 : k)⁻¹ • (1 + θ) with hQ
      have hQi : IsIdempotentElem Q := by
        rw [IsIdempotentElem, hQ, smul_mul_smul_comm]
        simp only [mul_add, add_mul, hθθ, one_mul, mul_one]
        rw [show 1 + θ + (θ + 1) = (2 : k) • (1 + θ) by rw [two_smul]; abel, smul_smul, mul_assoc,
          inv_mul_cancel₀ two_ne_zero, mul_one]
      have hθQ : θ = (2 : k) • Q - 1 := by
        rw [hQ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, add_sub_cancel_left]
      rw [hθQ, map_sub, map_smul, LinearMap.trace_one, hd,
        (LinearMap.IsIdempotentElem.isProj_range Q hQi).trace, smul_eq_mul, sub_ne_zero]
      intro h
      have h' : 2 * finrank k (LinearMap.range Q) = p := by exact_mod_cast h
      exact (Nat.not_even_iff_odd.2 hodd) ⟨finrank k (LinearMap.range Q), by omega⟩
  have : IsSemisimpleRing H := isSemisimpleRing_of_trace_antipode_sq_ne_zero htr
  obtain ⟨α, hne⟩ := exists_algHom_ne_counit_of_isSemisimpleRing hd
  exact hne (hα α)

/-- The group-like elements of a Hopf algebra of prime dimension `p` over an algebraically closed
field of characteristic zero form the powers of one of them, of order `p`, and these are a
basis. -/
theorem exists_groupLike_orderOf_eq_prime [IsAlgClosed k] [CharZero k] {p : ℕ} [hp : Fact p.Prime]
    (hd : finrank k H = p) :
    ∃ g : H, IsGroupLikeElem k g ∧ orderOf g = p ∧ Algebra.adjoin k {g} = ⊤ := by
  obtain ⟨g, hg, hne⟩ := exists_isGroupLikeElem_ne_one_of_finrank_eq_prime hd
  have ho : orderOf g = p :=
    orderOf_eq_prime (hd ▸ pow_finrank_eq_one_of_isGroupLikeElem hg) hne
  refine ⟨g, hg, ho, Subalgebra.toSubmodule_injective ?_⟩
  rw [Algebra.top_toSubmodule]
  apply Submodule.eq_top_of_finrank_eq
  rw [Subalgebra.finrank_toSubmodule,
    finrank_adjoin_singleton_eq_orderOf hg (ho ▸ hp.out.pos), ho, hd]

/-- The homomorphism of bialgebras from the algebra of the cyclic group of order `p` that takes
the generator to a group-like element `g` with `g ^ p = 1`. -/
noncomputable def cyclicGroupAlgebraHom {p : ℕ} [NeZero p] {g : H} (hg : IsGroupLikeElem k g)
    (hgp : g ^ p = 1) : MonoidAlgebra k (Multiplicative (ZMod p)) →ₐc[k] H :=
  let φ : Multiplicative (ZMod p) →* H :=
    { toFun := fun i => g ^ i.toAdd.val
      map_one' := by simp
      map_mul' := fun i j => by
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        exact (pow_eq_pow_mod _ hgp).symm }
  .ofAlgHom (MonoidAlgebra.lift k H (Multiplicative (ZMod p)) φ)
    (by ext i; simp [φ, hg.counit_eq_one])
    (by ext i; simp [φ, hg.pow.comul_eq_tmul_self])

/-- **Zhu's theorem.** A Hopf algebra of prime dimension `p` over an algebraically closed field
of characteristic zero is the group algebra of the cyclic group of order `p`. -/
theorem nonempty_bialgEquiv_monoidAlgebra_of_finrank_eq_prime [IsAlgClosed k] [CharZero k] {p : ℕ}
    [hp : Fact p.Prime] (hd : finrank k H = p) :
    Nonempty (H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod p))) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨g, hg, ho, htop⟩ := exists_groupLike_orderOf_eq_prime hd
  have hgp : g ^ p = 1 := ho ▸ pow_orderOf_eq_one g
  set F := cyclicGroupAlgebraHom hg hgp
  have hsurj : Function.Surjective F := fun y => by
    have hy : y ∈ (F : MonoidAlgebra k (Multiplicative (ZMod p)) →ₐ[k] H).range := by
      refine (Algebra.adjoin_le ?_ : Algebra.adjoin k {g} ≤ _) (htop ▸ Algebra.mem_top)
      rintro _ rfl
      refine ⟨MonoidAlgebra.single (Multiplicative.ofAdd 1) 1, ?_⟩
      simp [F, cyclicGroupAlgebraHom, ZMod.val_one]
    exact hy
  have hfin : finrank k (MonoidAlgebra k (Multiplicative (ZMod p))) = finrank k H := by
    rw [hd, finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod p)) k), Fintype.card_multiplicative,
      ZMod.card]
  have hbij : Function.Bijective F :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (F : MonoidAlgebra k (Multiplicative (ZMod p)) →ₗ[k] H)) hfin).2 hsurj, hsurj⟩
  exact ⟨(BialgEquiv.ofBijective F hbij).symm⟩

/-- A Hopf algebra of prime dimension over an algebraically closed field of characteristic zero
is commutative. -/
theorem mul_comm_of_finrank_eq_prime [IsAlgClosed k] [CharZero k] {p : ℕ} [hp : Fact p.Prime]
    (hd : finrank k H = p) (x y : H) : x * y = y * x := by
  obtain ⟨g, _, _, htop⟩ := exists_groupLike_orderOf_eq_prime hd
  have hcentral : ∀ u : H, Commute g u := fun u =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (htop ▸ Algebra.mem_top) (Commute.refl g)
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (htop ▸ Algebra.mem_top)
    (hcentral x).symm).eq

/-- A Hopf algebra of prime dimension over an algebraically closed field of characteristic zero
is cocommutative. -/
theorem comm_comul_of_finrank_eq_prime [IsAlgClosed k] [CharZero k] {p : ℕ} [hp : Fact p.Prime]
    (hd : finrank k H = p) :
    (TensorProduct.comm k H H).toLinearMap ∘ₗ (comul (R := k) (A := H)) = comul := by
  obtain ⟨g, hg, _, htop⟩ := exists_groupLike_orderOf_eq_prime hd
  have h : (Algebra.TensorProduct.comm k H H).toAlgHom.comp (Bialgebra.comulAlgHom k H) =
      Bialgebra.comulAlgHom k H :=
    AlgHom.ext_of_adjoin_eq_top htop (by rintro _ rfl; simp [hg.comul_eq_tmul_self])
  exact LinearMap.ext fun x => AlgHom.congr_fun h x

/-- The group-like elements of a Hopf algebra of prime dimension `p` over an algebraically closed
field of characteristic zero are the powers of one of them, of order `p`. -/
theorem exists_forall_isGroupLikeElem_iff_of_finrank_eq_prime [IsAlgClosed k] [CharZero k] {p : ℕ}
    [hp : Fact p.Prime] (hd : finrank k H = p) :
    ∃ g : H, orderOf g = p ∧ ∀ h : H, IsGroupLikeElem k h ↔ ∃ i < p, g ^ i = h := by
  obtain ⟨g, hg, ho, htop⟩ := exists_groupLike_orderOf_eq_prime hd
  refine ⟨g, ho, fun h => ⟨fun hh => ?_, fun ⟨i, _, hi⟩ => hi ▸ hg.pow⟩⟩
  by_contra hne
  have hspan : h ∈ Submodule.span k (Submonoid.closure {g} : Set H) := by
    rw [← Algebra.adjoin_eq_span, htop, Algebra.top_toSubmodule]
    exact Submodule.mem_top
  have hsub : insert h (Submonoid.closure {g} : Set H) ⊆ {a | IsGroupLikeElem k a} := by
    rintro a (rfl | ha)
    · exact hh
    · obtain ⟨i, rfl⟩ := Submonoid.mem_closure_singleton.1 ha
      exact hg.pow
  have hnot : h ∉ (Submonoid.closure {g} : Set H) := fun hm => by
    obtain ⟨i, hi⟩ := Submonoid.mem_closure_singleton.1 hm
    exact hne ⟨i % p, Nat.mod_lt _ hp.out.pos, by rw [← ho, pow_mod_orderOf, hi]⟩
  exact ((linearIndepOn_id_insert hnot).1 (linearIndepOn_isGroupLikeElem.mono hsub)).2 hspan

end Hopf
