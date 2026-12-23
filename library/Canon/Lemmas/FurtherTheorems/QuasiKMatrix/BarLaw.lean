/-
The quasi-K-matrix and the bar involution of the coideal subalgebra.
-/
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.BarInvolution
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Factors

/-!
# The quasi-K-matrix intertwines two bar involutions

The coideal subalgebra `B = B_{c,s}` of a quantum symmetric pair has a bar involution of its own,
which fixes the generators `B_i`.  The quasi-K-matrix `𝔛` is the sum of elements of `U⁺` with
`x̄ᴮ 𝔛 = 𝔛 x̄` for all `x` in `B`, where `x̄` is the bar involution of the quantum group.

## Main definitions

* `FurtherTheorems.QuasiKMatrix.HasBarParameters`: parameters for which `B` has a bar involution.
* `FurtherTheorems.QuasiKMatrix.IsCoidealBar`: the bar involution of `B`.

## Main results

* `FurtherTheorems.QuasiKMatrix.existsUnique_isCoidealBar`: it exists and is unique.
* `FurtherTheorems.QuasiKMatrix.isQuasiKMatrix_iff_forall_bar`: the definition of the quasi-K-matrix.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] {X : Set I}
  {τ : Equiv.Perm I} {σ : {σ : I → k // C.IsTwistingCharacter X τ σ}} {c t : {i // i ∉ X} → k}
  {b : k →+* k} {ψ : Uq k q (RootDatum.rootLattice C) →+* Uq k q (RootDatum.rootLattice C)}

omit [DecidableEq I] hC hq in
variable (q σ c t b) in
/-- The conditions on the parameters under which `B_{c,s}` has a bar involution over the conjugation
`b` of the field: it fixes the `s_i` and the values of the twisting character, and `c_(τ i)` is
`q ^ (α_i, Θ α_i - 2 ρ_X)` times the conjugate of `c_i`. -/
structure HasBarParameters : Prop where
  /-- The conjugation fixes the values of the twisting character. -/
  map_character : ∀ i, b (σ.1 i) = σ.1 i
  /-- The conjugation fixes the parameters `s_i`. -/
  map_t : ∀ i, b (t i) = t i
  /-- `c_(τ i)` and the conjugate of `c_i` differ by a power of `q`. -/
  apply_perm : ∀ i : {i // i ∉ X}, c ⟨τ i, mt (σ.2.1.apply_mem_iff i).1 i.2⟩ =
    ((q ^ (RootDatum.rootLattice C).pairing i
      (C.satakeTheta X τ (single i 1) - rootSum C (C.longestWordOf X)) : kˣ) : k) * b (c i)

variable (b) in
/-- The **bar involution of `B_{c,s}`** over the conjugation `b` of the field: it fixes the `E_j`
and `F_j` for `j` in `X` and the `B_i` for `i` outside `X`, and inverts the `K_β` with `Θ β = β`. -/
structure IsCoidealBar (ψB : Uq.symmetricPairSubalgebra k q C X τ σ c t →+*
    Uq.symmetricPairSubalgebra k q C X τ σ c t) : Prop where
  /-- It is semilinear. -/
  map_smul : ∀ a x, ψB (a • x) = b a • ψB x
  /-- It fixes `E_j` for `j` in `X`. -/
  map_E : ∀ j ∈ X, ∀ x, x.1 = Uq.E k q (RootDatum.rootLattice C) j → ψB x = x
  /-- It fixes `F_j` for `j` in `X`. -/
  map_F : ∀ j ∈ X, ∀ x, x.1 = Uq.F k q (RootDatum.rootLattice C) j → ψB x = x
  /-- It inverts `K_β` for `Θ β = β`. -/
  map_K : ∀ β, C.satakeTheta X τ β = β → ∀ x, x.1 = Uq.K k q (RootDatum.rootLattice C) β →
    (ψB x).1 = Uq.K k q _ (-β)
  /-- It fixes the generators `B_i`. -/
  map_coidealElement : ∀ i x, ofUq C q x.1 = coidealElement q X τ σ c t i → ψB x = x

/-- A property of the elements of `B_{c,s}` that holds for the generators and scalars, for sums and
for products holds for all elements. -/
theorem coideal_induction (hd : ∀ i, C.d (τ i) = C.d i)
    {p : Uq.symmetricPairSubalgebra k q C X τ σ c t → Prop}
    (map_E : ∀ j ∈ X, ∀ x, x.1 = Uq.E k q (RootDatum.rootLattice C) j → p x)
    (map_F : ∀ j ∈ X, ∀ x, x.1 = Uq.F k q (RootDatum.rootLattice C) j → p x)
    (map_K : ∀ β, C.satakeTheta X τ β = β → ∀ x,
      x.1 = Uq.K k q (RootDatum.rootLattice C) β → p x)
    (map_coidealElement : ∀ i x, ofUq C q x.1 = coidealElement q X τ σ c t i → p x)
    (map_algebraMap : ∀ r, p (algebraMap k _ r)) (map_add : ∀ x y, p x → p y → p (x + y))
    (map_mul : ∀ x y, p x → p y → p (x * y)) (x) : p x := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain (⟨j, hj, hx | hx | hx | hx⟩ | ⟨β, hβ, hx⟩) | ⟨i, hx⟩ := hx
    · exact map_E j hj _ hx
    · exact map_F j hj _ hx
    · exact map_K _ (hF.thetaWord_single_of_mem hw hj) _ hx
    · refine map_K _ ?_ _ hx
      rw [single_neg]
      exact (_root_.map_neg _ _).trans (congrArg Neg.neg (hF.thetaWord_single_of_mem hw hj))
    · exact map_K β hβ _ hx
    · refine map_coidealElement i _ ?_
      rw [coidealElement_eq, Uq.coidealGen_of_notMem i.2]
      exact congrArg _ hx
  | algebraMap r => exact map_algebraMap r
  | add x y _ _ hx hy => exact map_add _ _ hx hy
  | mul x y _ _ hx hy => exact map_mul _ _ hx hy

variable [CharZero k] (htr : Transcendental ℚ (q : k)) (hd : ∀ i, C.d (τ i) = C.d i)
  (h : IsBar b ψ) (hb : HasBarParameters q σ c t b)
include htr hd h hb

/-- The generator `B_i` lies in `B_{c,s}`, and `B̄_i` is its image under the bar involution of the
quantum group. -/
theorem exists_coidealElement_eq (i : {i // i ∉ X}) :
    ∃ x : Uq.symmetricPairSubalgebra k q C X τ σ c t,
      x.1 = Uq.coidealGen k q C X τ (C.longestWordOf X) (fun i => -σ.1 (τ i) * c i) t i ∧
        ofUq C q x.1 = coidealElement q X τ σ c t i ∧
          ofUq C q (ψ x.1) = coidealElementBar q X τ σ c t i := by
  have hF : C.IsFormAdmissiblePair X τ := ⟨σ.2.1, hd⟩
  have hw := C.isLongestWordIn_longestWordOf σ.2.1.exists_isLongestWordIn
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  have hmem : Uq.coidealGen k q C X τ (C.longestWordOf X) (fun i => -σ.1 (τ i) * c i) t i ∈
      Uq.symmetricPairSubalgebra k q C X τ σ c t :=
    Algebra.subset_adjoin (Or.inr ⟨i, Uq.coidealGen_of_notMem i.2⟩)
  refine ⟨⟨_, hmem⟩, rfl, (coidealElement_eq i).symm, ?_⟩
  rw [h.map_coidealGen hσ' hC.out hF hw i.2 ?_ (hb.map_t i), coidealElementBar_eq]
  have hs : σ.1 i = (-1) ^ C.corootSum (C.longestWordOf X) i * σ.1 (τ i) := by
    by_cases hi : τ i = i
    · rw [σ.2.2.2.1 i (Or.inr hi), σ.2.2.2.1 (τ i) (Or.inr (congrArg τ hi)), mul_one,
        (σ.2.1.even_corootSum _ hw i i.2 hi).neg_one_zpow]
    · exact σ.2.2.2.2 i i.2 hi
  have hq1 : q ^ (-(RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (single i 1))) *
      q ^ (RootDatum.rootLattice C).pairing i
        (C.satakeTheta X τ (single i 1) - rootSum C (C.longestWordOf X)) =
      q ^ (-(RootDatum.rootLattice C).pairing i (rootSum C (C.longestWordOf X))) := by
    rw [map_sub, ← zpow_add, sub_eq_add_neg, neg_add_cancel_left]
  rw [Uq.coidealBarCoeff_of_notMem (mt (σ.2.1.apply_mem_iff i).1 i.2), hb.apply_perm,
    σ.2.1.involutive, map_mul, map_neg, hb.map_character, Units.val_mul, ← hq1, Units.val_mul, hs,
    Units.val_zpow_eq_zpow_val (-1), Units.val_neg, Units.val_one, CartanDatum.satakeTheta]
  ring

/-- **The definition of the quasi-K-matrix.**  Let `ψB` be the bar involution of `B_{c,s}` and `ψ`
that of the quantum group.  The quasi-K-matrix is the sum `𝔛` of elements `𝔛_μ` of `U⁺` of degree
`μ`, with `𝔛_0 = 1`, that satisfies `ψB x 𝔛 = 𝔛 ψ x` for all `x` in `B_{c,s}`. -/
theorem isQuasiKMatrix_iff_forall_bar {𝔛 : completion C q}
    {ψB : Uq.symmetricPairSubalgebra k q C X τ σ c t →+*
      Uq.symmetricPairSubalgebra k q C X τ σ c t} (hψ : IsCoidealBar b ψB) :
    IsQuasiKMatrix X τ σ c t 𝔛 ↔
      (∃ x : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C), x 0 = 1 ∧
        (∀ μ, x μ ∈ Uq.posPart k q _ ∧ x μ ∈ Uq.gradedPart k q _ μ) ∧
          ∀ (M : OIntRep C q) (v : M.V), {μ | M.ρ (x μ) v ≠ 0}.Finite ∧
            𝔛.1 M v = ∑ᶠ μ, M.ρ (x μ) v) ∧
      ∀ x : Uq.symmetricPairSubalgebra k q C X τ σ c t,
        ofUq C q (ψB x).1 * 𝔛 = 𝔛 * ofUq C q (ψ x.1) := by
  have hB := exists_coidealElement_eq htr hd h hb
  refine ⟨fun h𝔛 => ⟨h𝔛.exists_components, coideal_induction hd ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    fun ⟨h1, h2⟩ => ⟨h1, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj x hx
    rw [hψ.map_E j hj x hx, hx, h.map_E, h𝔛.E_mul j hj]
  · intro j hj x hx
    rw [hψ.map_F j hj x hx, hx, h.map_F, h𝔛.F_mul j hj]
  · intro β hβ x hx
    rw [hψ.map_K β hβ x hx, hx, h.map_K, h𝔛.K_mul]
    exact (map_neg _ _).trans (congrArg Neg.neg hβ)
  · intro i x hx
    obtain ⟨y, -, h1, h2⟩ := hB i
    obtain rfl : x = y := Subtype.ext (ofUq_injective two_ne_zero hC.out (hx.trans h1.symm))
    rw [hψ.map_coidealElement i x hx, hx, h2, h𝔛.coidealElement_mul]
  · intro r
    rw [Algebra.algebraMap_eq_smul_one, hψ.map_smul, Subalgebra.coe_smul, Subalgebra.coe_smul,
      h.map_smul, map_one, Subalgebra.coe_one, map_one, map_smul, map_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
  · intro x y hx hy
    rw [map_add, Subalgebra.coe_add, map_add, add_mul, hx, hy, Subalgebra.coe_add, map_add,
      map_add, mul_add]
  · intro x y hx hy
    rw [map_mul, Subalgebra.coe_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, Subalgebra.coe_mul,
      map_mul, map_mul, mul_assoc]
  · intro j hj
    have h3 := h2 ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, hj, Or.inl rfl⟩))⟩
    rwa [hψ.map_E j hj _ rfl, h.map_E] at h3
  · intro j hj
    have h3 := h2 ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, hj, Or.inr (Or.inl rfl)⟩))⟩
    rwa [hψ.map_F j hj _ rfl, h.map_F] at h3
  · intro β hβ
    have hβ' : C.satakeTheta X τ (-β) = -β := (map_neg _ _).trans (congrArg Neg.neg hβ)
    have h3 := h2 ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨-β, hβ', rfl⟩))⟩
    rwa [hψ.map_K _ hβ' _ rfl, h.map_K, neg_neg] at h3
  · intro i
    obtain ⟨x, -, h3, h4⟩ := hB i
    rw [← h3, ← h4, ← h2 x, hψ.map_coidealElement i x h3]

/-- For the quasi-K-matrix `𝔛` the map `x ↦ 𝔛 ψ(x) 𝔛⁻¹` carries `B_{c,s}` to itself. -/
theorem IsQuasiKMatrix.exists_mul_eq {𝔛 : completion C q} (h𝔛 : IsQuasiKMatrix X τ σ c t 𝔛) :
    ∀ x : Uq.symmetricPairSubalgebra k q C X τ σ c t,
      ∃ y : Uq.symmetricPairSubalgebra k q C X τ σ c t,
        ofUq C q y.1 * 𝔛 = 𝔛 * ofUq C q (ψ x.1) := by
  refine coideal_induction hd (fun j hj x hx => ⟨x, ?_⟩) (fun j hj x hx => ⟨x, ?_⟩)
    (fun β hβ x hx => ?_) (fun i x hx => ⟨x, ?_⟩) (fun r => ⟨algebraMap k _ (b r), ?_⟩)
    (fun x y ⟨a, ha⟩ ⟨d, hd⟩ => ⟨a + d, ?_⟩) fun x y ⟨a, ha⟩ ⟨d, hd⟩ => ⟨a * d, ?_⟩
  · rw [hx, h.map_E, h𝔛.E_mul j hj]
  · rw [hx, h.map_F, h𝔛.F_mul j hj]
  · have hβ' : C.satakeTheta X τ (-β) = -β := (map_neg _ _).trans (congrArg Neg.neg hβ)
    exact ⟨⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨-β, hβ', rfl⟩))⟩, by
      rw [hx, h.map_K, h𝔛.K_mul _ hβ']⟩
  · obtain ⟨y, -, h1, h2⟩ := exists_coidealElement_eq htr ‹_› h hb i
    obtain rfl : x = y := Subtype.ext (ofUq_injective two_ne_zero hC.out (hx.trans h1.symm))
    rw [hx, h2, h𝔛.coidealElement_mul]
  · rw [Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, h.map_smul, map_one, map_smul, map_one, smul_mul_assoc,
      one_mul, mul_smul_comm, mul_one]
  · rw [Subalgebra.coe_add, map_add, add_mul, ha, hd, Subalgebra.coe_add, map_add, map_add, mul_add]
  · rw [Subalgebra.coe_mul, map_mul, mul_assoc, hd, ← mul_assoc, ha, Subalgebra.coe_mul, map_mul,
      map_mul, mul_assoc]

/-- **The bar involution of the coideal subalgebra** exists and is unique. -/
theorem existsUnique_isCoidealBar
    (hct : C.IsAdmissibleParameters X τ (fun i => -σ.1 (τ i) * c i) t) :
    ∃! ψB : Uq.symmetricPairSubalgebra k q C X τ σ c t →+*
      Uq.symmetricPairSubalgebra k q C X τ σ c t, IsCoidealBar b ψB := by
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  obtain ⟨𝔛, h𝔛, -⟩ := existsUnique_isQuasiKMatrix hσ' hd hct
  obtain ⟨x, hx, hx𝔛⟩ := (isQuasiKMatrix_iff hσ' hd fun j hj => (hct.2.2 j hj).1).1 h𝔛
  have hU := isUnit_of_eq_finsum hx.mem_gradedPart hx.apply_of_not_nonneg hx.apply_zero hx𝔛
  choose f hf using h𝔛.exists_mul_eq htr hd h hb
  have hf' : ∀ {x y : Uq.symmetricPairSubalgebra k q C X τ σ c t},
      ofUq C q y.1 * 𝔛 = 𝔛 * ofUq C q (ψ x.1) → f x = y := fun {x y} hy =>
    Subtype.ext (ofUq_injective two_ne_zero hC.out (hU.mul_right_cancel ((hf x).trans hy.symm)))
  refine ⟨{ toFun := f, map_one' := hf' ?_, map_mul' := fun x y => hf' ?_, map_zero' := hf' ?_,
            map_add' := fun x y => hf' ?_ },
    ⟨fun a x => hf' ?_, fun j hj x hx => hf' ?_, fun j hj x hx => hf' ?_, fun β hβ x hx => ?_,
      fun i x hx => hf' ?_⟩,
    fun g hg => RingHom.ext fun x => (hf' (((isQuasiKMatrix_iff_forall_bar htr hd h hb hg).1
      h𝔛).2 x)).symm⟩
  · simp
  · rw [Subalgebra.coe_mul, map_mul, mul_assoc, hf, ← mul_assoc, hf, Subalgebra.coe_mul, map_mul,
      map_mul, mul_assoc]
  · simp
  · rw [Subalgebra.coe_add, map_add, add_mul, hf, hf, Subalgebra.coe_add, map_add, map_add, mul_add]
  · change ofUq C q (b a • (f x).1) * 𝔛 = 𝔛 * ofUq C q (ψ (a • x.1))
    rw [h.map_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, hf]
  · rw [hx, h.map_E, h𝔛.E_mul j hj]
  · rw [hx, h.map_F, h𝔛.F_mul j hj]
  · have hβ' : C.satakeTheta X τ (-β) = -β := (map_neg _ _).trans (congrArg Neg.neg hβ)
    exact congrArg Subtype.val (hf' (y := ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr
      ⟨-β, hβ', rfl⟩))⟩) (by rw [hx, h.map_K, h𝔛.K_mul _ hβ']))
  · obtain ⟨y, -, h1, h2⟩ := exists_coidealElement_eq htr hd h hb i
    obtain rfl : x = y := Subtype.ext (ofUq_injective two_ne_zero hC.out (hx.trans h1.symm))
    rw [hx, h2, h𝔛.coidealElement_mul]

end FurtherTheorems.QuasiKMatrix
