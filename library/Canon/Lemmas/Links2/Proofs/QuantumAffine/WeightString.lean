/-
Strings of weight spaces and integrable modules over quantum `𝔰𝔩₂`.
-/
import Canon.Lemmas.QuantumAffine.WeightStrings
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Published2.QuantumWeight.Integrable
import Canon.QuantumGroup.CartanSlTwo

/-!
# Strings of weight spaces

The proofs on quantum affine algebras use operators `E` and `F` that move independent weight spaces
by a root and have the commutator of quantum `𝔰𝔩₂`, `QuantumAffine.WeightString`. Officially this is
an integrable module over quantum `𝔰𝔩₂`, `Published2.QuantumWeight.IsIntegrable`: the sum of the
weight spaces, on which `E` and `F` are the generators.

## Main results

* `Published2.Links.QuantumAffine.weightString_iff`: the two agree when `v² ≠ 1`.
-/

open Module QuantumGroup _root_.QuantumAffine

noncomputable section

namespace Published2.Links.QuantumAffine

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The sum of the weight spaces. -/
abbrev total (W : P → Submodule K V) : Submodule K V := ⨆ μ, W μ

variable {W : P → Submodule K V}

/-- Maps on the sum of the weight spaces are determined by their values on the weight spaces. -/
theorem hom_ext_total {N : Type*} [AddCommGroup N] [Module K N] {f g : total W →ₗ[K] N}
    (h : ∀ μ (x : total W), (x : V) ∈ W μ → f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.iSup_induction' with
  | mem μ x hx => exact h μ ⟨x, _⟩ hx
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add x y hx hy h1 h2 =>
    exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).trans
      ((congrArg₂ _ h1 h2).trans (map_add g ⟨x, hx⟩ ⟨y, hy⟩).symm)

/-- On the sum of independent subspaces there is an operator that multiplies by `c μ` on `W μ`. -/
theorem exists_scale (hW : iSupIndep W) (c : P → K) :
    ∃ T : End K (total W), ∀ μ (x : total W), (x : V) ∈ W μ → T x = c μ • x := by
  classical
  let e : (Π₀ μ, W μ) ≃ₗ[K] total W := (LinearEquiv.ofInjective _ hW.dfinsupp_lsum_injective).trans
    (.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum W).symm)
  refine ⟨e.conj (DFinsupp.mapRange.linearMap fun μ => c μ • .id), fun μ x hx => ?_⟩
  have h : e (DFinsupp.single μ ⟨x, hx⟩) = x := Subtype.ext (by simp [e])
  rw [LinearEquiv.conj_apply_apply, ← h, e.symm_apply_apply, ← map_smul, ← DFinsupp.single_smul]
  exact congrArg e (DFinsupp.mapRange_single (hf := fun _ => map_zero _))

/-- An operator that maps weight spaces to weight spaces maps their sum to itself. -/
theorem mapsTo_total {f : P → P} {G : End K V} (hG : ∀ μ, ∀ x ∈ W μ, G x ∈ W (f μ)) :
    ∀ x ∈ total W, G x ∈ total W := fun x hx => by
  refine Submodule.iSup_induction W (motive := fun x => G x ∈ total W) hx (fun μ x hx =>
    Submodule.mem_iSup_of_mem _ (hG μ x hx)) (by simp) fun x y h1 h2 => by
      rw [map_add]; exact add_mem h1 h2

/-- An operator that is locally nilpotent on the weight spaces is so on their sum. -/
theorem exists_pow_total {G : End K V} (hG : ∀ μ, ∀ x ∈ W μ, ∃ n : ℕ, (G ^ n) x = 0) :
    ∀ x ∈ total W, ∃ n : ℕ, (G ^ n) x = 0 := fun x hx => by
  refine Submodule.iSup_induction W (motive := fun x => ∃ n : ℕ, (G ^ n) x = 0) hx hG
    ⟨0, map_zero _⟩ fun x y ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, ?_⟩
  rw [map_add, End.pow_map_zero_of_le (Nat.le_add_right m n) hm,
    End.pow_map_zero_of_le (Nat.le_add_left n m) hn, add_zero]

/-- Powers of a restriction to the sum of the weight spaces. -/
theorem coe_pow_apply {f : End K (total W)} {G : End K V} (h : ∀ x, (f x : V) = G x) (n : ℕ)
    (x : total W) : ((f ^ n) x : V) = (G ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, h, ih]

variable [AddCommGroup P] {v : Kˣ} {α : P} {ev : P →+ ℤ} {E F : End K V}

open QuantumGroup.CartanDatum RootDatum

/-- The weight of quantum `𝔰𝔩₂` with the value `m` at the coroot. -/
abbrev slWeight (m : ℤ) : (Fin 1 →₀ ℤ) →+ ℤ := slTwo.weight fun _ => m

/-- The value of such a weight at the simple root is its value at the coroot. -/
theorem slWeight_root (m : ℤ) : slWeight m ((rootLattice slTwo).root 0) = m := by
  have hd : slTwo.d 0 = 1 := rfl
  simp [rootLattice, weight, hd]

/-- Adding the simple root to a weight raises its value at the coroot by `2`. -/
theorem slWeight_add_two (m : ℤ) :
    slWeight (m + 2) = slWeight m + (rootLattice slTwo).pairing 0 := by
  refine Finsupp.addHom_ext fun i n => ?_
  have hc : slTwo.cartan 0 0 = 2 := rfl
  obtain rfl := Subsingleton.elim i 0
  simp [rootLattice, weight, hc]
  ring

/-- The operators of a weight string and the scalars on the weight spaces satisfy the relations of
quantum `𝔰𝔩₂`. -/
theorem exists_rep (hv : (v : K) - (v : K)⁻¹ ≠ 0) (S : WeightString v W α ev E F) :
    ∃ ρ : Uq K v (rootLattice slTwo) →ₐ[K] End K (total W),
      ρ (Uq.E K v _ 0) = E.restrict (mapsTo_total S.raise_mem) ∧
      ρ (Uq.F K v _ 0) = F.restrict (mapsTo_total S.lower_mem) ∧
      ∀ ν μ (x : total W), (x : V) ∈ W μ →
        ρ (Uq.K K v _ ν) x = ((v ^ slWeight (ev μ) ν : Kˣ) : K) • x := by
  choose T hT using exists_scale S.indep
  let κ (ν : Fin 1 →₀ ℤ) : End K (total W) := T fun μ => (v ^ slWeight (ev μ) ν : Kˣ)
  have hκ (ν μ) (x : total W) (hx : (x : V) ∈ W μ) :
      κ ν x = ((v ^ slWeight (ev μ) ν : Kˣ) : K) • x := hT _ μ x hx
  have h0 : κ 0 = 1 := hom_ext_total fun μ x hx => by
    rw [hκ _ μ x hx, map_zero, zpow_zero, Units.val_one, one_smul, End.one_apply]
  have hKK (a b) : κ a * κ b = κ (a + b) := hom_ext_total fun μ x hx => by
    rw [End.mul_apply, hκ b μ x hx, map_smul, hκ a μ x hx, hκ _ μ x hx, map_add, zpow_add,
      Units.val_mul, smul_smul, mul_comm]
  have hKE (ν) : κ ν * E.restrict (mapsTo_total S.raise_mem) =
      ((v ^ (rootLattice slTwo).pairing 0 ν : Kˣ) : K) •
        (E.restrict (mapsTo_total S.raise_mem) * κ ν) := hom_ext_total fun μ x hx => by
    rw [End.mul_apply, LinearMap.smul_apply, End.mul_apply, hκ ν μ x hx, map_smul, smul_smul,
      hκ ν (μ + α) (E.restrict _ x) (S.raise_mem μ x hx), map_add, S.ev_root, slWeight_add_two,
      AddMonoidHom.add_apply, zpow_add, Units.val_mul, mul_comm]
  have hKF (ν) : κ ν * F.restrict (mapsTo_total S.lower_mem) =
      ((v ^ (-(rootLattice slTwo).pairing 0 ν) : Kˣ) : K) •
        (F.restrict (mapsTo_total S.lower_mem) * κ ν) := hom_ext_total fun μ x hx => by
    have h := slWeight_add_two (ev μ - 2)
    rw [sub_add_cancel, ← sub_eq_iff_eq_add] at h
    rw [End.mul_apply, LinearMap.smul_apply, End.mul_apply, hκ ν μ x hx, map_smul, smul_smul,
      hκ ν (μ - α) (F.restrict _ x) (S.lower_mem μ x hx), map_sub, S.ev_root, ← h,
      AddMonoidHom.sub_apply, sub_eq_neg_add, zpow_add, Units.val_mul]
  have hEF : E.restrict (mapsTo_total S.raise_mem) * F.restrict (mapsTo_total S.lower_mem) -
      F.restrict (mapsTo_total S.lower_mem) * E.restrict (mapsTo_total S.raise_mem) =
      (((v ^ slTwo.d 0 : Kˣ) : K) - ((v ^ slTwo.d 0)⁻¹ : Kˣ))⁻¹ •
        (κ ((rootLattice slTwo).root 0) - κ (-(rootLattice slTwo).root 0)) :=
    hom_ext_total fun μ x hx => Subtype.ext <| by
      have hd : slTwo.d 0 = 1 := rfl
      rw [← Units.val_inv_eq_inv_val] at hv
      rw [LinearMap.smul_apply, LinearMap.sub_apply (κ _), hκ _ μ x hx, hκ _ μ x hx, map_neg,
        slWeight_root, ← sub_smul, smul_smul, hd, pow_one, ← sub_inv_mul_qInt,
        inv_mul_cancel_left₀ hv]
      exact S.comm μ x hx
  refine ⟨Uq.lift (fun _ => E.restrict (mapsTo_total S.raise_mem))
    (fun _ => F.restrict (mapsTo_total S.lower_mem)) κ h0 hKK (fun ν i => ?_) (fun ν i => ?_)
    (fun i => ?_) (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h), Uq.lift_E .., Uq.lift_F .., fun ν => ?_⟩
  · exact Subsingleton.elim 0 i ▸ hKE ν
  · exact Subsingleton.elim 0 i ▸ hKF ν
  · exact Subsingleton.elim 0 i ▸ hEF
  · rw [Uq.lift_K]
    exact hκ ν

open Published2.QuantumWeight in
/-- **Weight strings are integrable modules over quantum `𝔰𝔩₂`.** Let `E` and `F` move the
independent weight spaces `W μ` by `±α`, where `α` is a root. They form a weight string exactly when
the sum of the weight spaces is an integrable module over quantum `𝔰𝔩₂` on which the generators `E`
and `F` are these operators and every vector of `W μ` has the weight `⟨μ, α^∨⟩`. -/
theorem weightString_iff (hv : (v : K) - (v : K)⁻¹ ≠ 0) (hW : iSupIndep W) (hα : ev α = 2)
    (hE : ∀ μ, ∀ x ∈ W μ, E x ∈ W (μ + α)) (hF : ∀ μ, ∀ x ∈ W μ, F x ∈ W (μ - α)) :
    WeightString v W α ev E F ↔ ∃ ρ : Uq K v (rootLattice slTwo) →ₐ[K] End K (total W),
      (∀ x, (ρ (Uq.E K v _ 0) x : V) = E x) ∧ (∀ x, (ρ (Uq.F K v _ 0) x : V) = F x) ∧
      (∀ μ (x : total W), (x : V) ∈ W μ →
        RepModule.of ρ x ∈ weightSpace v (rootLattice slTwo) (RepModule ρ) (slWeight (ev μ))) ∧
      IsIntegrable v (rootLattice slTwo) (RepModule ρ) := by
  constructor
  · intro S
    obtain ⟨ρ, hρE, hρF, hρK⟩ := exists_rep hv S
    have hw (μ) (x : total W) (hx : (x : V) ∈ W μ) :
        RepModule.of ρ x ∈ weightSpace v (rootLattice slTwo) (RepModule ρ) (slWeight (ev μ)) :=
      fun ν => hρK ν μ x hx
    have hρE (x) : (ρ (Uq.E K v _ 0) x : V) = E x := by rw [hρE]; rfl
    have hρF (x) : (ρ (Uq.F K v _ 0) x : V) = F x := by rw [hρF]; rfl
    refine ⟨ρ, hρE, hρF, hw, ?_, fun i x => ?_, fun i x => ?_⟩
    · refine Submodule.eq_top_iff'.2 fun x => ?_
      obtain ⟨⟨x, hx⟩, rfl⟩ := (RepModule.of ρ).surjective x
      induction hx using Submodule.iSup_induction' with
      | mem μ x hx =>
        exact Submodule.subset_span ⟨_, fun i => Subsingleton.elim 0 i ▸ one_dvd _, hw μ ⟨x, _⟩ hx⟩
      | zero => exact zero_mem _
      | add x y hx hy h1 h2 => exact add_mem h1 h2
    · obtain rfl := Subsingleton.elim i 0
      obtain ⟨x, rfl⟩ := (RepModule.of ρ).surjective x
      obtain ⟨n, hn⟩ := exists_pow_total S.raise_nilpotent x.1 x.2
      refine ⟨n, ?_⟩
      rw [RepModule.smul_of, map_pow, LinearEquiv.map_eq_zero_iff]
      exact Subtype.ext ((coe_pow_apply hρE n x).trans hn)
    · obtain rfl := Subsingleton.elim i 0
      obtain ⟨x, rfl⟩ := (RepModule.of ρ).surjective x
      obtain ⟨n, hn⟩ := exists_pow_total S.lower_nilpotent x.1 x.2
      refine ⟨n, ?_⟩
      rw [RepModule.smul_of, map_pow, LinearEquiv.map_eq_zero_iff]
      exact Subtype.ext ((coe_pow_apply hρF n x).trans hn)
  · rintro ⟨ρ, hρE, hρF, hρW, hI⟩
    refine ⟨hW, hα, hE, hF, fun μ x hx => ?_, fun μ x hx => ?_, fun μ x hx => ?_⟩
    · have hx' : x ∈ total W := Submodule.mem_iSup_of_mem μ hx
      have h := congrArg (fun f => ((ρ f) ⟨x, hx'⟩ : V))
        (Uq.E_mul_F_sub (k := K) (q := v) (R := rootLattice slTwo) 0)
      have hK (ν) : ρ (Uq.K K v _ ν) ⟨x, hx'⟩ = ((v ^ slWeight (ev μ) ν : Kˣ) : K) • ⟨x, hx'⟩ :=
        hρW μ ⟨x, hx'⟩ hx ν
      have hd : slTwo.d 0 = 1 := rfl
      rw [← Units.val_inv_eq_inv_val] at hv
      simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, End.mul_apply,
        LinearMap.smul_apply, Submodule.coe_sub, hρE, hρF, hK] at h
      rw [h, map_neg, slWeight_root, ← sub_smul, smul_smul, hd, pow_one, ← sub_inv_mul_qInt,
        inv_mul_cancel_left₀ hv]
      rfl
    · obtain ⟨n, hn⟩ := hI.exists_E_pow_smul 0 (RepModule.of ρ ⟨x, Submodule.mem_iSup_of_mem μ hx⟩)
      rw [RepModule.smul_of, map_pow, LinearEquiv.map_eq_zero_iff] at hn
      exact ⟨n, (coe_pow_apply hρE n _).symm.trans (congrArg Subtype.val hn)⟩
    · obtain ⟨n, hn⟩ := hI.exists_F_pow_smul 0 (RepModule.of ρ ⟨x, Submodule.mem_iSup_of_mem μ hx⟩)
      rw [RepModule.smul_of, map_pow, LinearEquiv.map_eq_zero_iff] at hn
      exact ⟨n, (coe_pow_apply hρF n _).symm.trans (congrArg Subtype.val hn)⟩

end Published2.Links.QuantumAffine
