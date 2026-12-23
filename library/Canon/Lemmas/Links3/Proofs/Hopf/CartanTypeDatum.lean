/-
Data of finite Cartan type with large roots of unity against the general ones.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.Linking
import Canon.Lemmas.Links3.Proofs.Hopf.DiagonalBraiding
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Published3.Hopf.SerreRelations

/-!
# Data of finite Cartan type

The proofs on pointed Hopf algebras take a braiding of finite Cartan type whose entries are roots of
unity of a large order, together with roots of its diagonal entries and a longest word.  For the
braiding of a datum of group elements and characters this is a `Published3.CartanTypeDatum`, and it
has the same Serre relations.

## Main results

* `Published3.Links.CartanTypeDatum.exists_iff`: the roots and the longest word exist for every
  datum of finite Cartan type with a large braiding.
* `Published3.Links.CartanTypeDatum.serreRelations_eq`: the Serre relations agree.
-/

namespace Published3.Links.CartanTypeDatum

open GarsideBaxter.FiniteGeneration Published3.Links.DiagonalBraiding
open _root_.QuantumGroup (CartanDatum)

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] {C : CartanDatum I}

/-- In finite type the Cartan integers off the diagonal have at most the absolute value three. -/
theorem natAbs_cartan_le (hC : C.IsFiniteType) {i j : I} (hij : i ≠ j) :
    (C.cartan i j).natAbs ≤ 3 := by
  by_cases h0 : C.cartan i j = 0
  · simp [h0]
  have h1 := C.cartan_nonpos i j hij
  have h2 : C.cartan j i ≤ -1 := by
    have := C.cartan_nonpos j i hij.symm
    have := Pointed.cartan_ne_zero_symm h0
    omega
  have h3 : -C.cartan i j ≤ 3 := by nlinarith [hC.cartan_mul_cartan_lt_four hij]
  omega

/-- The diagonal entries of a braiding of finite Cartan type have roots that are constant along the
edges, if their orders have no small prime factor. -/
theorem exists_roots (hC : C.IsFiniteType) (hp : ∀ i (p : ℕ), p.Prime → p ∣ C.d i → p ≤ 3) {e : ℕ}
    (he : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ e) {q : I → I → kˣ} (hqe : ∀ i, q i i ^ e = 1)
    (hq : CartanCondition q C.cartan) :
    ∃ ζ : I → kˣ, (∀ i, ζ i ^ (2 * C.d i) = q i i) ∧ (∀ i, orderOf (ζ i) = orderOf (q i i)) ∧
      ∀ i j, C.cartan i j ≠ 0 → ζ i = ζ j := by
  have hcop : ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 3) → n.Coprime e := fun n hn =>
    Nat.coprime_of_dvd fun p hpp h => he p hpp ((hn p hpp h).trans_lt (by norm_num))
  have htwo : ∀ i (p : ℕ), p.Prime → p ∣ 2 * C.d i → p ≤ 3 := fun i p hpp h =>
    (hpp.dvd_mul.1 h).elim (fun h => (Nat.le_of_dvd two_pos h).trans (by norm_num)) (hp i p hpp)
  choose m hm using fun i => exists_pow_eq_self_of_coprime
    ((hcop _ (htwo i)).coprime_dvd_right (orderOf_dvd_of_pow_eq_one (hqe i)))
  have hζ : ∀ i, (q i i ^ m i) ^ (2 * C.d i) = q i i := fun i => by rw [pow_right_comm, hm]
  refine ⟨fun i => q i i ^ m i, hζ, fun i => Nat.dvd_antisymm (orderOf_pow_dvd _)
    ((congrArg orderOf (hζ i)).symm.dvd.trans (orderOf_pow_dvd _)), fun i j hij => ?_⟩
  obtain rfl | hne := eq_or_ne i j
  · rfl
  have hn : ∀ p : ℕ, p.Prime → p ∣ 2 * C.d i * (C.cartan i j).natAbs → p ≤ 3 := fun p hpp h =>
    (hpp.dvd_mul.1 h).elim (htwo i p hpp) fun h =>
      (Nat.le_of_dvd (Int.natAbs_pos.2 hij) h).trans (natAbs_cartan_le hC hne)
  have h1 : (q i i ^ m i / q j j ^ m j) ^ (2 * C.d i * (C.cartan i j).natAbs) = 1 := by
    have hd : ((2 * C.d i : ℕ) : ℤ) * C.cartan i j = (2 * C.d j : ℕ) * C.cartan j i := by
      push_cast
      rw [mul_assoc, mul_assoc, C.symm]
    rw [pow_mul, pow_natAbs_eq_one, div_pow, div_zpow, hζ, ← zpow_natCast, ← zpow_mul, hd, zpow_mul,
      zpow_natCast, hζ, div_eq_one, ← hq, ← hq, mul_comm]
  have h2 : (q i i ^ m i / q j j ^ m j) ^ e = 1 := by
    rw [div_pow, pow_right_comm, hqe, pow_right_comm, hqe, one_pow, one_pow, div_one]
  have h := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rwa [(hcop _ hn).gcd_eq_one, pow_one, div_eq_one] at h

variable [DecidableEq I]

/-- The Cartan matrix of a large braiding is that of its strings. -/
theorem cartan_eq_stringMatrix (hC : C.IsFiniteType) {q : I → I → k}
    (hq : Pointed.IsCartanBraiding q C.cartan) (hl : Pointed.IsLargeBraiding q)
    (h1 : ∀ i, q i i ≠ 1) : C.cartan = Pointed.stringMatrix q := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp [Pointed.stringMatrix, hq.diag]
  · have h0 := hq.off_diag i j hij
    have hc : (C.cartan i j).natAbs < orderOf (q i i) := by
      have := natAbs_cartan_le hC hij
      have := (hl.orderOf_diag (h1 i)).1
      omega
    have hs : ((C.cartan i j).natAbs : ℤ) = -C.cartan i j := by omega
    have h := Pointed.stringLength_eq_of_edge (h1 i) (hl.ne_zero i i) (j := j) hc
      (by rw [hs, neg_neg, hq.edge])
    simp [Pointed.stringMatrix, hij, h, hs]

variable {D : Pointed.Datum k Γ I}

/-- The datum of group elements and characters whose braiding is of finite Cartan type. -/
def ofPointed (T : Pointed.CartanTypeDatum D.braiding) : CartanTypeDatum k Γ T.C where
  toDiagonalDatum := datumEquiv D
  isFiniteType := T.finite
  ne_one i h := T.diag_ne_one i (congrArg Units.val h)
  cartan := ((isCartanBraiding_iff _ _).1 T.isCartan).2

/-- **The roots and the longest word exist** for a datum of finite Cartan type whose braiding has
large roots of unity as its entries, if the symmetrizers have no prime factor above three. -/
theorem exists_iff (D : Pointed.Datum k Γ I) (C : CartanDatum I) :
    (∃ T : Pointed.CartanTypeDatum D.braiding, T.C = C) ↔
      Pointed.IsLargeBraiding D.braiding ∧ (∀ i (p : ℕ), p.Prime → p ∣ C.d i → p ≤ 3) ∧
        ∃ E : CartanTypeDatum k Γ C, E.toDiagonalDatum = datumEquiv D := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.large, T.prime_le, ofPointed T, rfl⟩
  · rintro ⟨hl, hp, ⟨_, hC, hne, hq⟩, rfl⟩
    have h1 : ∀ i, D.braiding i i ≠ 1 := fun i h => hne i (Units.ext h)
    have hc : Pointed.IsCartanBraiding D.braiding C.cartan :=
      (isCartanBraiding_iff _ _).2 ⟨⟨C.cartan_diag, C.cartan_nonpos, fun i j =>
        not_iff_not.1 ⟨Pointed.cartan_ne_zero_symm, Pointed.cartan_ne_zero_symm⟩⟩, hq⟩
    obtain ⟨e, -, he, hqe⟩ := id hl
    obtain ⟨ζ, hζ, hord, hζe⟩ := exists_roots hC hp he (fun i => Units.ext (hqe i i)) hq
    obtain ⟨w, hw⟩ := hC.exists_isLongestWord
    exact ⟨{
      C := C
      finite := hC
      cartan_eq := cartan_eq_stringMatrix hC hc hl h1
      large := hl
      diag_ne_one := h1
      isCartan := hc
      mul_le := fun i j h => Int.lt_add_one_iff.1 (hC.cartan_mul_cartan_lt_four h)
      prime_le := hp
      ζ := ζ
      diag := fun i => congrArg Units.val (hζ i).symm
      orderOf_ζ := fun i => by
        rw [orderOf_units, hord, ← orderOf_units]
        rfl
      ζ_eq := hζe
      w := w
      longest := hw }, rfl⟩

omit [DecidableEq I] in
/-- **The components** of a Cartan datum agree. -/
theorem component_eq_iff {i j : I} :
    Pointed.component C i = Pointed.component C j ↔ C.component i = C.component j :=
  Pointed.component_eq_iff.trans ⟨Quot.eqvGen_sound, Quot.eqvGen_exact⟩

omit [Fintype I] [DecidableEq I] in
/-- **The strings of the braided adjoint action** are the iterated q-commutators. -/
theorem adString_eq (q : I → I → k) (i j : I) (n : ℕ) :
    Pointed.adString q i j n = Published3.QuantumGroup.iteratedQCommutator (q i i) (q i j)
      (FreeAlgebra.ι k i) (FreeAlgebra.ι k j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Pointed.adString, Pointed.adL_apply, Pointed.scaleHom_adString, ih, smul_mul_assoc,
      mul_comm (q i i ^ n)]
    rfl

/-- **The Serre relations** agree. -/
theorem serreRelations_eq (T : Pointed.CartanTypeDatum D.braiding) :
    T.serreRelations = (ofPointed T).serreRelations := by
  ext u
  simp only [Pointed.CartanTypeDatum.serreRelations, CartanTypeDatum.serreRelations,
    component_eq_iff, adString_eq]
  rfl

end Published3.Links.CartanTypeDatum
