/-
Families indexed by bounded weights as modules with bounded weights.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.BoundedFaithful
import Canon.Lemmas.FoamCategories.SkewHowe.Weights
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Families over the bounded weights

Spaces `X ν` with maps along the simple roots that vanish at unbounded weights and satisfy the
commutator relations give a module with bounded weights on the families over the `n`-bounded
weights.

* `FoamCat.familyAt`, `FoamCat.familyOp`, `FoamCat.familyTorus`: the embeddings and operators.
* `FoamCat.isBoundedModule_family`: the module.
* `FoamCat.letterEval_ι_familyAt`: a letter on a family at one weight.
-/

open QuantumGroup QuantumGroup.Triangular QuantumGroup.Words

noncomputable section

namespace FoamCat

variable {m : ℕ} {k : Type*} [Field k] {q : kˣ} {n : ℕ} {X : (Fin m → ℤ) → Type*}
  [∀ ν, AddCommGroup (X ν)] [∀ ν, Module k (X ν)]

variable (n) in
/-- The families over the bounded weights. -/
abbrev BoundedFamily (X : (Fin m → ℤ) → Type*) : Type _ :=
  ∀ ν : {ν : Fin m → ℤ // IsBounded n ν}, X ν

/-- There are finitely many `n`-bounded weights. -/
instance : Finite {ν : Fin m → ℤ // IsBounded n ν} :=
  ((Set.Finite.pi fun _ : Fin m => Set.finite_Icc (0 : ℤ) n).subset
    fun _ hν a _ => ⟨(hν a).1, (hν a).2⟩).to_subtype

variable (k n X) in
open scoped Classical in
/-- The family concentrated at a weight, zero if it is not bounded. -/
def familyAt (ν : Fin m → ℤ) : X ν →ₗ[k] BoundedFamily n X :=
  if hν : IsBounded n ν then
    LinearMap.single k (fun μ : {μ : Fin m → ℤ // IsBounded n μ} => X μ) ⟨ν, hν⟩
  else 0

variable (n) in
/-- A letter sends the component at `μ - e α_i` to the component at `μ`. -/
def familyOp (L : ∀ (e : ℤˣ) (i : Fin (m - 1)) (ν μ : Fin m → ℤ), ν + signedRoot e i = μ →
    X ν →ₗ[k] X μ) (e : ℤˣ) (i : Fin (m - 1)) : Module.End k (BoundedFamily n X) :=
  LinearMap.pi fun μ =>
    if hb : IsBounded n (μ.1 - signedRoot e i) then
      (L e i (μ.1 - signedRoot e i) μ.1 (sub_add_cancel _ _)).comp
        (LinearMap.proj (φ := fun ν : {ν : Fin m → ℤ // IsBounded n ν} => X ν)
        ⟨μ.1 - signedRoot e i, hb⟩)
    else 0

variable (k n X) in
/-- The torus acts on each component by its weight. -/
def familyTorus (q : kˣ) (μ : (Fin m → ℤ) →+ ℤ) : Module.End k (BoundedFamily n X) :=
  LinearMap.pi fun ν => ((q ^ μ ν.1 : kˣ) : k) • LinearMap.proj ν

variable (k n X) in
/-- The weight spaces of the families. -/
def familyWeight (ν : Fin m → ℤ) : Submodule k (BoundedFamily n X) :=
  LinearMap.range (familyAt k n X ν)

/-- The component of a family at its weight. -/
theorem familyAt_same {ν : Fin m → ℤ} (hν : IsBounded n ν) (x : X ν) :
    familyAt k n X ν x ⟨ν, hν⟩ = x := by
  classical
  simp [familyAt, hν]

/-- The other components of a family at a weight. -/
theorem familyAt_of_ne {ν : Fin m → ℤ} {μ : {μ : Fin m → ℤ // IsBounded n μ}} (hne : μ.1 ≠ ν)
    (x : X ν) : familyAt k n X ν x μ = 0 := by
  classical
  by_cases hν : IsBounded n ν
  · simp [familyAt, hν, Subtype.ext_iff, hne]
  · simp [familyAt, hν]

/-- Linear maps out of the families agree when they agree at each weight. -/
theorem family_ext {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : BoundedFamily n X →ₗ[k] M}
    (h : ∀ ν, IsBounded n ν → ∀ x : X ν, φ (familyAt k n X ν x) = ψ (familyAt k n X ν x)) :
    φ = ψ := by
  classical
  refine LinearMap.pi_ext fun ν x => ?_
  have h1 := h ν.1 ν.2 x
  rw [familyAt, dif_pos ν.2] at h1
  exact h1

variable {L : ∀ (e : ℤˣ) (i : Fin (m - 1)) (ν μ : Fin m → ℤ), ν + signedRoot e i = μ →
  X ν →ₗ[k] X μ}
  (hL : ∀ e i ν μ h, ¬ (IsBounded n ν ∧ IsBounded n μ) → L e i ν μ h = 0)

include hL

/-- A letter on a family at one weight. -/
theorem familyOp_familyAt (e : ℤˣ) (i : Fin (m - 1)) {ν μ : Fin m → ℤ}
    (h : ν + signedRoot e i = μ) (x : X ν) :
    familyOp n L e i (familyAt k n X ν x) = familyAt k n X μ (L e i ν μ h x) := by
  funext ξ
  simp only [familyOp, LinearMap.pi_apply]
  by_cases hξ : ξ.1 = μ
  · obtain ⟨ξ, hb⟩ := ξ
    obtain rfl : ξ = μ := hξ
    obtain rfl : ν = ξ - signedRoot e i := by rw [← h, add_sub_cancel_right]
    rw [familyAt_same hb]
    split_ifs with hν
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, familyAt_same hν]
    · rw [hL e i _ ξ h fun h' => hν h'.1]
      simp
  · rw [familyAt_of_ne hξ]
    split_ifs with hν
    · rw [LinearMap.comp_apply, LinearMap.proj_apply,
        familyAt_of_ne (fun he => hξ (by rw [← h, ← he, sub_add_cancel]) : _ ≠ ν), map_zero]
    · rfl

/-- A letter of a combination on a family at one weight. -/
theorem letterEval_ι_familyAt (s : ℤˣ × Fin (m - 1)) {ν μ : Fin m → ℤ}
    (h : ν + signedRoot s.1 s.2 = μ) (x : X ν) :
    letterEval (familyOp n L 1) (familyOp n L (-1)) (FreeAlgebra.ι k s)
      (familyAt k n X ν x) = familyAt k n X μ (L s.1 s.2 ν μ h x) := by
  obtain ⟨e, i⟩ := s
  simp only [letterEval, FreeAlgebra.lift_ι_apply]
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [if_pos rfl]
    exact familyOp_familyAt hL 1 i h x
  · rw [if_neg (by decide)]
    exact familyOp_familyAt hL (-1) i h x

omit hL in
/-- The torus on a family at one weight. -/
theorem familyTorus_familyAt (μ : (Fin m → ℤ) →+ ℤ) (ν : Fin m → ℤ) (x : X ν) :
    familyTorus k n X q μ (familyAt k n X ν x) =
      ((q ^ μ ν : kˣ) : k) • familyAt k n X ν x := by
  funext ξ
  simp only [familyTorus, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.smul_apply]
  by_cases hξ : ξ.1 = ν
  · obtain ⟨ξ, hb⟩ := ξ
    obtain rfl : ξ = ν := hξ
    rfl
  · rw [familyAt_of_ne hξ, smul_zero, smul_zero]

/-- The families form a module with bounded weights when the commutator relations hold. -/
theorem isBoundedModule_family (hq : ∀ j : ℕ, j ≠ 0 → q ^ j ≠ 1)
    (hEF : ∀ i ν μ μ' (h₁ : ν + signedRoot (-1) i = μ) (h₁' : μ + signedRoot 1 i = ν)
      (h₂ : ν + signedRoot 1 i = μ') (h₂' : μ' + signedRoot (-1) i = ν) (x : X ν),
      IsBounded n ν → L 1 i μ ν h₁' (L (-1) i ν μ h₁ x) - L (-1) i μ' ν h₂' (L 1 i ν μ' h₂ x) =
        qInt q ((ReductiveDatum.gl m).coroot i ν) • x)
    (hne : ∀ i j, i ≠ j → ∀ ν μ μ' ξ (h₁ : ν + signedRoot (-1) j = μ)
      (h₁' : μ + signedRoot 1 i = ξ) (h₂ : ν + signedRoot 1 i = μ')
      (h₂' : μ' + signedRoot (-1) j = ξ) (x : X ν),
      IsBounded n ν → L 1 i μ ξ h₁' (L (-1) j ν μ h₁ x) = L (-1) j μ' ξ h₂' (L 1 i ν μ' h₂ x)) :
    IsBoundedModule n q (familyOp n L 1) (familyOp n L (-1)) (familyTorus k n X q)
      (familyWeight k n X) where
  preRep :=
    { g_zero := family_ext fun ν _ x => by
        rw [familyTorus_familyAt, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul,
          Module.End.one_apply]
      g_add := fun a b => family_ext fun ν _ x => by
        rw [Module.End.mul_apply, familyTorus_familyAt, familyTorus_familyAt, map_smul,
          familyTorus_familyAt, smul_smul, AddMonoidHom.add_apply, zpow_add, Units.val_mul,
          mul_comm]
      g_e := fun a i => family_ext fun ν _ x => by
        rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
          familyTorus_familyAt, map_smul, familyOp_familyAt hL 1 i rfl, familyTorus_familyAt,
          smul_smul]
        congr 1
        show _ = ((q ^ a _ : kˣ) : k) * _
        rw [← Units.val_mul, ← zpow_add, map_add]
        simp [signedRoot, add_comm]
      g_f := fun a i => family_ext fun ν _ x => by
        rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
          familyTorus_familyAt, map_smul, familyOp_familyAt hL (-1) i rfl, familyTorus_familyAt,
          smul_smul]
        congr 1
        show _ = ((q ^ (-a) _ : kˣ) : k) * _
        rw [← Units.val_mul, ← zpow_add, map_add, AddMonoidHom.neg_apply]
        simp [signedRoot, add_comm]
      e_f := fun i => family_ext fun ν hν x => by
        rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
          LinearMap.sub_apply, familyTorus_familyAt, familyTorus_familyAt,
          familyOp_familyAt hL (-1) i rfl,
          familyOp_familyAt hL 1 i (ν := ν + signedRoot (-1) i) (μ := ν) (by simp [signedRoot]),
          familyOp_familyAt hL 1 i rfl,
          familyOp_familyAt hL (-1) i (ν := ν + signedRoot 1 i) (μ := ν) (by simp [signedRoot]),
          ← sub_eq_iff_eq_add',
          ← map_sub, hEF i ν _ _ _ _ _ _ x hν, map_smul, ← sub_smul, smul_smul]
        congr 1
        have hd : (q : k) - (q : k)⁻¹ ≠ 0 := by
          have h1 := cst_ne_zero (C := (ReductiveDatum.gl m).cartan) hq i
          rw [cst, glCartan_d, pow_one, Units.val_inv_eq_inv_val] at h1
          exact fun h0 => h1 (by rw [h0, inv_zero])
        show _ = cst q (ReductiveDatum.gl m).cartan i *
          (((q ^ (glLattice m).root i ν : kˣ) : k) - ((q ^ (-(glLattice m).root i) ν : kˣ) : k))
        rw [qInt_eq_div q hd, cst, glCartan_d, pow_one, AddMonoidHom.neg_apply,
          ReductiveDatum.latticeDatum_root, glCartan_d, Nat.cast_one, one_smul, div_eq_inv_mul,
          Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
      e_f_ne := fun i j hij => family_ext fun ν hν x => by
        rw [Module.End.mul_apply, Module.End.mul_apply, familyOp_familyAt hL (-1) j rfl,
          familyOp_familyAt hL 1 i rfl, familyOp_familyAt hL 1 i rfl,
          familyOp_familyAt hL (-1) j (μ := ν + signedRoot (-1) j + signedRoot 1 i)
            (add_right_comm _ _ _), hne i j hij ν _ _ _ _ _ _ _ x hν] }
  g_apply μ ν v hv := by
    obtain ⟨x, rfl⟩ := hv
    exact familyTorus_familyAt μ ν x
  e_mem i ν v hv := by
    obtain ⟨x, rfl⟩ := hv
    exact ⟨_, (familyOp_familyAt hL 1 i (by simp [signedRoot]) x).symm⟩
  f_mem i ν v hv := by
    obtain ⟨x, rfl⟩ := hv
    exact ⟨_, (familyOp_familyAt hL (-1) i (by simp [signedRoot, sub_eq_add_neg]) x).symm⟩
  eq_bot ν hν := by
    rw [familyWeight, familyAt, dif_neg hν, LinearMap.range_zero]
  iSup_eq_top := by
    classical
    have := Fintype.ofFinite {ν : Fin m → ℤ // IsBounded n ν}
    refine eq_top_iff.2 fun v _ => ?_
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun ν _ => Submodule.mem_iSup_of_mem ν.1 ⟨v ν, ?_⟩
    rw [familyAt, dif_pos ν.2]
    rfl

end FoamCat
