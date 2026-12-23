/-
The irreducible characters of SL(n) are those of the simple modules of its Lie algebra.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.Lemmas.Lie.SplitModels
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SimpleModule
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.WeylCharacter
import Canon.Other.Proofs.QuantumGroup.RepresentationRingSL.Basis

/-!
# The irreducible characters of SL(n)

The character `irreducibleCharacter n l` of the irreducible representation of `SL(n)` with highest
weight `l` is a solution of Weyl's character formula in the group ring of the weight lattice.  It
is the formal character of the simple module with that highest weight of any semisimple Lie
algebra of type `A`, once weights are read as forms on the Cartan subalgebra, and such a Lie
algebra is `sl(n)` with its diagonal matrices.

## Main results

* `Published2.Links.QuantumGroup.weylAlternant_cartanDatum`: the alternating sums over the Weyl
  group agree.
* `Published2.Links.QuantumGroup.weylCharacter_cartanDatum`: a solution of Weyl's character formula
  is the Weyl character.
* `Published2.Links.QuantumGroup.highestWeightCharacter_eq_mapDomain_irreducibleCharacter`:
  the irreducible characters are the formal characters of the simple modules in type `A`.
* `Published2.Links.QuantumGroup.exists_highestWeightCharacter_specialLinear_eq`: the same for
  `sl(k + 1)` with its diagonal matrices.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.IsKilling LieModule Module

namespace Published2.Links.QuantumGroup

section Datum

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The Weyl groups of the weight lattice agree. -/
theorem weylGroup_cartanDatum : (cartanDatum D).weylGroup = D.weightLattice.weylGroup := by
  unfold _root_.QuantumGroup.CartanDatum.weylGroup Canon.RootDatum.weylGroup
  congr 1
  ext s
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, LinearEquiv.ext fun x => (hi x).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, fun _ => rfl⟩

/-- The alternating sums over the Weyl group agree. -/
theorem weylAlternant_cartanDatum (x : I → ℤ) :
    (cartanDatum D).weylAlternant x = D.alternatingSum x :=
  finsum_eq_of_bijective
    (Equiv.setCongr (congrArg SetLike.coe (weylGroup_cartanDatum D))) (Equiv.bijective _)
    fun _ => rfl

variable {D}

/-- A solution of Weyl's character formula is the Weyl character. -/
theorem weylCharacter_cartanDatum [Fintype I] {l : I → ℤ} {χ : AddMonoidAlgebra ℤ (I → ℤ)}
    (h : D.IsWeylCharacter l χ) : (cartanDatum D).weylCharacter l = χ := by
  classical
  refine _root_.QuantumGroup.CartanDatum.weylCharacter_eq_of_weylAlternant_mul_eq _
    ((isFiniteType_cartanDatum_iff D).2 h.1).weylAlternant_rho_ne_zero ?_
  rw [mul_comm, weylAlternant_cartanDatum, weylAlternant_cartanDatum]
  exact h.2.2

end Datum

section Lie

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Let `b` be a base of the roots of a semisimple Lie algebra of type `A (n - 1)`, numbered by
`e`, and `ω` the map that sends the weight with coordinates `y` to the form with the values `y i`
at the simple coroots.  Then the character of the irreducible representation of `SL(n)` with
highest weight `l` is the formal character of the simple module with highest weight `ω l`. -/
theorem highestWeightCharacter_eq_mapDomain_irreducibleCharacter {n : ℕ}
    (b : (rootSystem H).Base) (e : Fin (n - 1) ≃ b.support)
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) =
      (CartanMatrix.A (n - 1) i j : K))
    {ω : (Fin (n - 1) → ℤ) →+ Dual K H}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (l : Canon.DominantWeightSL n) :
    highestWeightCharacter H b (ω l.1) =
      AddMonoidAlgebra.mapDomain ω (Canon.representationRingSL.irreducibleCharacter n l).1 := by
  rw [← weylCharacter_cartanDatum (Canon.representationRingSL.isWeylCharacter n l)]
  refine highestWeightCharacter_eq_mapDomain_weylCharacter b hω hA
    (isDominantWeight_of_forall_mem_support b fun α hα => ?_)
  obtain ⟨i, hi⟩ := e.surjective ⟨α, hα⟩
  have h := hω l.1 i
  rw [hi, ← Int.toNat_of_nonneg (show 0 ≤ l.1 i from l.2 i)] at h
  exact ⟨(l.1 i).toNat, h.trans (Int.cast_natCast _)⟩

/-- The same for a basis of the Lie algebra with the Cartan matrix of type `A k`: the coordinates
of a weight are the values of its form at the elements `h i` of the basis. -/
theorem exists_highestWeightCharacter_basis_eq {k : ℕ} (B : LieAlgebra.Basis (Fin k) H)
    (hA : B.A = CartanMatrix.A k) :
    ∃ ω : (Fin k → ℤ) →+ Dual K H, (∀ y i, ω y (B.h' i) = y i) ∧
      ∀ l : Canon.DominantWeightSL (k + 1), highestWeightCharacter H B.base (ω l.1) =
        AddMonoidAlgebra.mapDomain ω
          (Canon.representationRingSL.irreducibleCharacter (k + 1) l).1 := by
  obtain ⟨ω, hω⟩ := exists_weightHom H B.baseSupportEquiv
  have hC (i j : Fin k) : (rootSystem H).pairing (B.baseSupportEquiv j) (B.baseSupportEquiv i) =
      (CartanMatrix.A k i j : K) := by
    rw [← (CartanMatrix.A_isSymm k).apply, ← hA, ← B.baseSupp_apply_h', ← B.coroot_eq_h' i]
    rfl
  refine ⟨ω, fun y i => ?_, fun l =>
    highestWeightCharacter_eq_mapDomain_irreducibleCharacter (n := k + 1) B.base
      B.baseSupportEquiv hC hω l⟩
  rw [← B.coroot_eq_h' i]
  exact hω y i

end Lie

section SpecialLinear

variable (K : Type*) [Field K] [CharZero K] (k : ℕ)

/-- **The irreducible characters of `SL(k + 1)`.**  In `sl(k + 1)` take the Cartan subalgebra `H`
of the diagonal matrices, and read a weight with the coordinates `y` as the form on `H` with the
value `y i` at the difference of the diagonal matrix units `i` and `i + 1`.  For a base of the
roots the character of the irreducible representation of `SL(k + 1)` with highest weight `l` is
the formal character of the simple module over `sl(k + 1)` with that highest weight. -/
theorem exists_highestWeightCharacter_specialLinear_eq :
    ∃ (H : LieSubalgebra K (SpecialLinear.sl (Fin (k + 1)) K))
      (_ : FiniteDimensional K (SpecialLinear.sl (Fin (k + 1)) K))
      (_ : IsKilling K (SpecialLinear.sl (Fin (k + 1)) K)) (_ : H.IsCartanSubalgebra)
      (_ : IsTriangularizable K H (SpecialLinear.sl (Fin (k + 1)) K)) (b : (rootSystem H).Base)
      (ω : (Fin k → ℤ) →+ Dual K H),
      (∀ x ∈ H, ∀ i j, i ≠ j → x.1 i j = 0) ∧
      (∀ i : Fin k, ∃ h : H, h.1.1 = Matrix.single i.castSucc i.castSucc 1 -
        Matrix.single i.succ i.succ 1 ∧ ∀ y, ω y h = y i) ∧
      ∀ l : Canon.DominantWeightSL (k + 1), highestWeightCharacter H b (ω l.1) =
        AddMonoidAlgebra.mapDomain ω
          (Canon.representationRingSL.irreducibleCharacter (k + 1) l).1 := by
  obtain ⟨H, B, hA, hB⟩ := SpecialLinear.exists_basis_cartanMatrix_A_coe K k
  have hdiag : ∀ x ∈ H, ∀ i j, i ≠ j → x.1 i j = 0 := fun x hx i j hij => by
    rw [← LieSubalgebra.mem_toSubmodule, B.coe_cartan_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨m, rfl⟩ := hv
      rw [(hB m).1, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
        if_neg fun h => hij (h.1.symm.trans h.2), if_neg fun h => hij (h.1.symm.trans h.2),
        sub_zero]
    | zero => rfl
    | add v w _ _ hv hw =>
      change v.1 i j + w.1 i j = 0
      rw [hv, hw, add_zero]
    | smul r v _ hv =>
      change r • v.1 i j = 0
      rw [hv, smul_zero]
  have h1 : FiniteDimensional K (SpecialLinear.sl (Fin (k + 1)) K) :=
    FiniteDimensional.finiteDimensional_submodule (SpecialLinear.sl (Fin (k + 1)) K).toSubmodule
  have h2 : IsKilling K (SpecialLinear.sl (Fin (k + 1)) K) :=
    B.isKilling (cartanDatum (Canon.CartanDatum.typeA k))
      (fun i j => by rw [hA, ← (CartanMatrix.A_isSymm k).apply]; rfl)
      ((isFiniteType_cartanDatum_iff _).2
        (Canon.representationRingSL.isWeylCharacter (k + 1) ⟨0, fun _ => le_rfl⟩).1)
  have h3 : H.IsCartanSubalgebra := B.isCartanSubalgebra
  have h4 : IsTriangularizable K H (SpecialLinear.sl (Fin (k + 1)) K) :=
    LieSubalgebra.isTriangularizable_of_diag_of_le _ H hdiag
  obtain ⟨ω, hω, hl⟩ := exists_highestWeightCharacter_basis_eq B hA
  exact ⟨H, h1, h2, h3, h4, B.base, ω, hdiag, fun i => ⟨B.h' i, (hB i).1, fun y => hω y i⟩, hl⟩

end SpecialLinear

end Published2.Links.QuantumGroup
