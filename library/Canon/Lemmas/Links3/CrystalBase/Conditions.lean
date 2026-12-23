/-
The conditions of a crystal basis taken one by one.
-/
import Canon.Published3.CrystalBase.Conditions
import Canon.Crystal.CrystalBasis
import Canon.Lemmas.Crystal.CrystalBasisString
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces

/-!
# Crystal bases by their conditions

* `Published3.CrystalBase.isCrystalBasis_iff`: the crystal bases of a module over a quantum group by
  the conditions on Kashiwara's operators and on the weight spaces of the module.
-/

namespace Published3.CrystalBase

open QuantumGroup Crystal
open scoped Pointwise

section General

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] {L : Submodule regularAtZero V}

/-- The parts of `L` in independent subspaces are independent. -/
theorem iSupIndep_inf_restrictScalars {ω : Type*} {W : ω → Submodule (RatFunc ℚ) V}
    (hW : iSupIndep W) : iSupIndep fun ν => L ⊓ (W ν).restrictScalars regularAtZero := by
  intro ν
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : ⨆ (μ) (_ : μ ≠ ν), L ⊓ (W μ).restrictScalars regularAtZero ≤
      (⨆ (μ) (_ : μ ≠ ν), W μ).restrictScalars regularAtZero :=
    iSup₂_le fun μ hμ y hy => (le_iSup₂ (f := fun μ (_ : μ ≠ ν) => W μ) μ hμ) hy.2
  exact Submodule.disjoint_def.mp (hW ν) x hx.2 (hle hx')

end General

section CrystalBasis

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M] [Module ℚ M]
  [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
  [IsScalarTower (RatFunc ℚ)
    (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
variable (L : Submodule regularAtZero M)
variable (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))

/-- **Crystal bases by their conditions.**  A pair `(L, B)` is a crystal base of a module `M` over
the quantum group if and only if `L` is a lattice, `B` a basis of `L / q L`, the operators `ẽ_i` and
`f̃_i` on `M` satisfy the condition on operators, the weight spaces of `M` satisfy the condition on
weights, and `f̃_i b = b'` is equivalent to `ẽ_i b' = b` for `b` and `b'` in `B`. -/
theorem isCrystalBasis_iff :
    IsCrystalBasis R M L B ↔
      (IsLatticeOver regularAtZero (L : Set M) ∧
        (LinearIndependent ℚ
          fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) ∧
        Submodule.span ℚ B = ⊤) ∧
      (∀ i, InducesOnBase L B
          (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i) ∧
        InducesOnBase L B
          (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i)) ∧
      IsWeightCompatible L B
        (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M) ∧
      ∀ (i : I) (x y x' y' : L),
        (x' : M) = Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x →
        (y' : M) = Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i y →
        Submodule.Quotient.mk x ∈ B → Submodule.Quotient.mk y ∈ B →
        ((Submodule.Quotient.mk x' :
            ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
            Submodule.Quotient.mk y ↔
          (Submodule.Quotient.mk y' :
            ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) =
            Submodule.Quotient.mk x) := by
  constructor
  · intro h
    obtain ⟨S, h1, h2, h3⟩ := h.lattice
    refine ⟨⟨⟨S, h1, h2, congrArg _ h3⟩, h.basis_indep, h.basis_span⟩,
      fun i => ⟨⟨h.stable_e i, ?_⟩, ⟨h.stable_f i, ?_⟩⟩, ⟨iSupIndep_inf_restrictScalars
        (iSupIndep_weightSpace fun n hn hq => ?_), h.weight_sum.symm, h.basis_mem⟩, ?_⟩
    · rintro x ⟨_, hy⟩ rfl hx
      exact (h.e_basis i x hx).symm
    · rintro x ⟨_, hy⟩ rfl hx
      exact (h.f_basis i x hx).symm
    · exact mk0_X_zpow_ne_one n (by exact_mod_cast hn) (by rw [zpow_natCast, hq])
    · rintro i x y ⟨_, hx'⟩ ⟨_, hy'⟩ rfl rfl hx hy
      exact h.f_eq_iff i x y hx hy
  · rintro ⟨⟨⟨S, h1, h2, h3⟩, h4, h5⟩, h6, h7, h8⟩
    exact ⟨⟨S, h1, h2, SetLike.coe_injective h3⟩, h4, h5, h7.base, h7.iSup_eq.symm,
      fun i => (h6 i).1.mapsTo, fun i => (h6 i).2.mapsTo,
      fun i x hx => ((h6 i).1.maps_base x _ rfl hx).symm,
      fun i x hx => ((h6 i).2.maps_base x _ rfl hx).symm,
      fun i x y hx hy => h8 i x y _ _ rfl rfl hx hy⟩

end CrystalBasis

end Published3.CrystalBase
