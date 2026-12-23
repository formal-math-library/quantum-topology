/-
The diagrams of a box in all places among other strands.
-/
import Canon.Lemmas.FurtherNotions.WebsterBox.Loop

/-!
# A box in all places among other strands

A box stands after some of the other black strands. What lies above it acts on its diagrams, and
dots and crossings of the other strands pass its height. From the box after all strands the ones in
the other places follow, as strands pass it.

## Main definitions

* `FurtherNotions.Webster.IsBoxFamily`: the diagrams of a box for all labels of the other strands.

## Main results

* `FurtherNotions.Webster.IsBoxFamily.of_pass`: the place before.
-/

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster

variable {I k N : Type*} [Field k] [AddCommGroup N] [Module k N]
  {Q : I → I → MvPolynomial (Fin 2) k} {ν g : Multiset I}

/-- The diagrams of a box after the first `q` of the other strands, for all labels of these, as
vectors on which the diagrams above the box act by `σ`: dots and crossings pass the height of the
box. -/
structure IsBoxFamily (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N)
    (σ : KLRAlgebra Q ν →ₐ[k] Module.End k N) (q : ℕ) (φ : Seq ν → KLRAlgebra Q g →ₗ[k] N) :
    Prop where
  map : ∀ i, IsBoxMap ρ i q (φ i)
  idem : ∀ i d, σ (KLRAlgebra.idem Q i) (φ i d) = φ i d
  dot : ∀ i, ∀ b < Multiset.card ν, ∀ d, σ (dotAt Q ν b) (φ i d) =
    ρ (dotAt Q (ν + g) (if b < q then b else b + Multiset.card g)) (φ i d)
  tau : ∀ i b (hb : b < Multiset.card ν - 1), b + 1 ≠ q → ∀ d, σ (KLRAlgebra.tau Q ν b) (φ i d) =
    ρ (KLRAlgebra.tau Q (ν + g) (if b < q then b else b + Multiset.card g)) (φ (i.swap ⟨b, hb⟩) d)

namespace IsBoxFamily

variable {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N} {σ : KLRAlgebra Q ν →ₐ[k] Module.End k N}
  {q : ℕ} {φ ψ χ : Seq ν → KLRAlgebra Q g →ₗ[k] N} {J : Set (KLRAlgebra Q g)} {μ μ' : I → ℕ}
  {c : I → k}

/-- Several dots on a strand pass the height of the box. -/
theorem dotAt_pow (hφ : IsBoxFamily ρ σ q φ) (hρσ : ∀ x y, Commute (ρ x) (σ y)) (i : Seq ν) {b : ℕ}
    (hb : b < Multiset.card ν) (n : ℕ) (d : KLRAlgebra Q g) : σ (dotAt Q ν b ^ n) (φ i d) =
      ρ (dotAt Q (ν + g) (if b < q then b else b + Multiset.card g) ^ n) (φ i d) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one, map_one]
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, hφ.dot i b hb, ← Module.End.mul_apply,
      ← (hρσ _ _).eq, Module.End.mul_apply, ih, pow_succ', map_mul, Module.End.mul_apply]

/-- Two strands that pass the box one after the other may cross before or after it. -/
theorem tau_pass_pass (hχ : IsBoxFamily ρ σ (q + 2) χ) (hJ : IsBoxIdeal J μ μ')
    (hχJ : ∀ i, ∀ d ∈ J, χ i d = 0) (hq : q + 1 < Multiset.card ν) {i : Seq ν} {a b : I}
    (ha : label i q = some a) (hb : label i (q + 1) = some b) (d : KLRAlgebra Q g) :
    ρ (KLRAlgebra.tau Q (ν + g) (q + Multiset.card g))
        (Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a)
          (Webster.pass (rowOps ρ (q + 1)) (Multiset.card g) (μ' b) (χ i d))) =
      Webster.pass (rowOps ρ q) (Multiset.card g) (μ' b)
        (Webster.pass (rowOps ρ (q + 1)) (Multiset.card g) (μ' a)
          (ρ (KLRAlgebra.tau Q (ν + g) q) (χ i d))) := by
  have hsum : d = ∑ s : Seq g, KLRAlgebra.idem Q s * d := by
    rw [← Finset.sum_mul, sum_idem, one_mul]
  rw [hsum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hK : (rowOps ρ q).IsKLR Q 0 (Multiset.card g + 1) :=
    isKLR_rowOps (by rw [Multiset.card_add]; omega)
  obtain ⟨L, h1, h2, h3, h4⟩ := (hχ.map i).exists_state_leaves hJ (hχJ i) two_pos (by omega) ha
    (n := Multiset.card g + 1) (by omega) s d
  have h5 : L 1 = b := Option.some_injective _ ((h3 1 one_lt_two).symm.trans hb)
  have h6 := T_pass_pass hK h1 (p := μ' a) (q := μ' b) (fun h => by rw [← h2, h, h5]) h4
  have hT : (rowOps ρ (q + 1)).T = fun a => (rowOps ρ q).T (1 + a) :=
    funext fun a => congrArg (fun b => ρ (KLRAlgebra.tau Q (ν + g) b)) (Nat.add_assoc q 1 a)
  have h7 : ∀ p v, Webster.pass (rowOps ρ (q + 1)) (Multiset.card g) p v =
      (rowOps ρ q).ev (MvPolynomial.X (Multiset.card g + 1) ^ p)
        (nilCyc (fun a => (rowOps ρ q).T (1 + a)) (Multiset.card g) v) := fun p v => by
    rw [Webster.pass, Module.End.mul_apply, map_pow, map_pow, rowOps_ev_X, rowOps_ev_X, hT,
      show q + 1 + Multiset.card g = q + (Multiset.card g + 1) by omega]
  rw [h7, h7]
  exact h6

/-- **The box one place earlier**: the strand before it passes. -/
theorem of_pass (hρσ : ∀ x y, Commute (ρ x) (σ y)) (hφ : IsBoxFamily ρ σ (q + 1) φ)
    (hJ : IsBoxIdeal J μ μ') (hφJ : ∀ i, ∀ d ∈ J, φ i d = 0) (hq : q < Multiset.card ν)
    (hψ : ∀ i a, label i q = some a →
      ψ i = (c a)⁻¹ • (Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a) ∘ₗ φ i))
    (hχ : q + 1 < Multiset.card ν → IsBoxFamily ρ σ (q + 2) χ ∧ (∀ i, ∀ d ∈ J, χ i d = 0) ∧
      ∀ i a, label i (q + 1) = some a →
        φ i = (c a)⁻¹ • (Webster.pass (rowOps ρ (q + 1)) (Multiset.card g) (μ' a) ∘ₗ χ i)) :
    IsBoxFamily ρ σ q ψ := by
  have hσ : ∀ y r p v, σ y (Webster.pass (rowOps ρ r) (Multiset.card g) p v) =
      Webster.pass (rowOps ρ r) (Multiset.card g) p (σ y v) := fun y r p v => by
    rw [pass_rowOps]
    exact LinearMap.congr_fun (hρσ _ y).eq.symm v
  have hψ' : ∀ i, ∃ a, label i q = some a ∧
      ψ i = (c a)⁻¹ • (Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a) ∘ₗ φ i) :=
    fun i => ⟨_, label_of_lt i hq, hψ i _ (label_of_lt i hq)⟩
  refine ⟨fun i => ?_, fun i d => ?_, fun i b hb d => ?_, fun i b hb hbq d => ?_⟩
  · obtain ⟨a, ha, h1⟩ := hψ' i
    rw [h1]
    exact ((hφ.map i).pass hJ (hφJ i) hq ha).smul _
  · obtain ⟨a, ha, h1⟩ := hψ' i
    rw [h1, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, hσ, hφ.idem]
  · obtain ⟨a, ha, h1⟩ := hψ' i
    rw [h1, LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, hσ, hφ.dot i b hb]
    congr 1
    rcases lt_trichotomy b q with h2 | rfl | h2
    · rw [if_pos (by omega), if_pos h2, pass_rowOps, ← Module.End.mul_apply, ← Module.End.mul_apply,
        ← map_mul, ← map_mul]
      refine LinearMap.congr_fun (congrArg ρ ?_) _
      exact ((Commute.pow_left (dotAt_comm Q _ _ _) _).mul_left
        (nilCyc_mul_comm _ fun a _ => (commute_tau_dotAt (by omega) (by omega)).eq)).eq
    · rw [if_pos (by omega), if_neg (by omega), (hφ.map i).dotAt_pass hJ (hφJ i) hq ha, dragLabels,
        if_neg (lt_irrefl _), if_pos rfl, id, add_zero]
    · rw [if_neg (by omega), if_neg (by omega), show b + Multiset.card g =
        q + (b + Multiset.card g - q) by omega, (hφ.map i).dotAt_pass hJ (hφJ i) hq ha, dragLabels,
        if_neg (by omega), if_neg (by omega), id]
  · rcases eq_or_ne b q with rfl | h2
    · obtain ⟨hχ1, hχ2, hχ3⟩ := hχ (by omega)
      have ha := label_of_lt i hq
      have hb' := label_of_lt i (by omega : b + 1 < Multiset.card ν)
      have ha2 : label (i.swap ⟨b, hb⟩) b = some (i ⟨b + 1, by omega⟩) := by
        rw [label_swap, Equiv.swap_apply_left, hb']
      have hb2 : label (i.swap ⟨b, hb⟩) (b + 1) = some (i ⟨b, hq⟩) := by
        rw [label_swap]
        exact (congrArg (label i) (Equiv.swap_apply_right _ _)).trans ha
      rw [hψ i _ ha, hψ _ _ ha2, hχ3 i _ hb', hχ3 _ _ hb2]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, hσ]
      rw [if_neg (lt_irrefl _), tau_pass_pass hχ1 hJ hχ2 (by omega) ha2 hb2,
        hχ1.tau i b hb (by omega), if_pos (by omega), smul_comm]
    · obtain ⟨a, ha, h1⟩ := hψ' i
      have ha' : label (i.swap ⟨b, hb⟩) q = some a := by
        rw [label_swap, Equiv.swap_apply_of_ne_of_ne h2.symm (by
          show q ≠ b + 1
          omega), ha]
      rw [h1, hψ _ _ ha', LinearMap.smul_apply, LinearMap.comp_apply, map_smul, hσ,
        hφ.tau i b hb (by omega), LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
      congr 1
      have h3 : (if b < q + 1 then b else b + Multiset.card g) =
          if b < q then b else b + Multiset.card g := by
        split_ifs <;> omega
      rw [h3, pass_rowOps, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      refine LinearMap.congr_fun (congrArg ρ ?_) _
      refine (((commute_tau_dotAt ?_ ?_).symm.pow_left _).mul_left
        (nilCyc_mul_comm _ fun a ha => ?_)).eq
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs
        · exact (tau_comm_far Q (by omega)).symm
        · exact tau_comm_far Q (by omega)

/-- **A box in all places**, from the box after all the other strands. -/
theorem exists_forall (hρσ : ∀ x y, Commute (ρ x) (σ y)) (hJ : IsBoxIdeal J μ μ')
    (hφ : IsBoxFamily ρ σ (Multiset.card ν) φ) (hφJ : ∀ i, ∀ d ∈ J, φ i d = 0) (c : I → k) :
    ∃ Φ : ℕ → Seq ν → KLRAlgebra Q g →ₗ[k] N, Φ (Multiset.card ν) = φ ∧
      ∀ q ≤ Multiset.card ν, IsBoxFamily ρ σ q (Φ q) ∧ (∀ i, ∀ d ∈ J, Φ q i d = 0) ∧
        ∀ i a, label i q = some a → Φ q i =
          (c a)⁻¹ • (Webster.pass (rowOps ρ q) (Multiset.card g) (μ' a) ∘ₗ Φ (q + 1) i) := by
  let F : ℕ → Seq ν → KLRAlgebra Q g →ₗ[k] N := fun r => Nat.rec φ (fun r ψ i =>
    (label i (Multiset.card ν - (r + 1))).elim 0 fun a => (c a)⁻¹ • (Webster.pass
      (rowOps ρ (Multiset.card ν - (r + 1))) (Multiset.card g) (μ' a) ∘ₗ ψ i)) r
  have hF : ∀ r i a, label i (Multiset.card ν - (r + 1)) = some a → F (r + 1) i =
      (c a)⁻¹ • (Webster.pass (rowOps ρ (Multiset.card ν - (r + 1))) (Multiset.card g) (μ' a) ∘ₗ
        F r i) := fun r i a ha => by
    show Option.elim _ _ _ = _
    rw [ha]
    rfl
  have hJF : ∀ r, ∀ i, ∀ d ∈ J, F r i d = 0 := fun r => by
    induction r with
    | zero => exact hφJ
    | succ r ih =>
      intro i d hd
      rcases h : label i (Multiset.card ν - (r + 1)) with _ | a
      · have h1 : F (r + 1) i = 0 := by
          show Option.elim _ _ _ = _
          rw [h]
          rfl
        rw [h1, LinearMap.zero_apply]
      · rw [hF r i a h, LinearMap.smul_apply, LinearMap.comp_apply, ih i d hd, map_zero, smul_zero]
  have key : ∀ r ≤ Multiset.card ν, IsBoxFamily ρ σ (Multiset.card ν - r) (F r) := fun r => by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      rcases r with _ | r
      · exact hφ
      · have h1 := ih r r.lt_succ_self (by omega)
        rw [show Multiset.card ν - r = Multiset.card ν - (r + 1) + 1 by omega] at h1
        refine h1.of_pass (χ := F (r - 1)) hρσ hJ (hJF r) (by omega) (hF r) fun h2 => ?_
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have h3 := ih r (by omega) (by omega)
        rw [show Multiset.card ν - r = Multiset.card ν - (r + 1 + 1) + 2 by omega] at h3
        refine ⟨h3, hJF r, fun i a ha => ?_⟩
        rw [show Multiset.card ν - (r + 1 + 1) + 1 = Multiset.card ν - (r + 1) by omega] at ha ⊢
        exact hF r i a ha
  refine ⟨fun q => F (Multiset.card ν - q), by simp only [Nat.sub_self]; rfl,
    fun q hq => ⟨?_, hJF _, fun i a ha => ?_⟩⟩
  · have h1 := key (Multiset.card ν - q) (by omega)
    rwa [show Multiset.card ν - (Multiset.card ν - q) = q by omega] at h1
  · have hq' : q < Multiset.card ν := by
      by_contra h
      rw [label_of_le i (by omega)] at ha
      exact absurd ha (by simp)
    have h1 := hF (Multiset.card ν - (q + 1)) i a
    rw [show Multiset.card ν - (Multiset.card ν - (q + 1) + 1) = q by omega,
      show Multiset.card ν - (q + 1) + 1 = Multiset.card ν - q by omega] at h1
    exact h1 ha

end IsBoxFamily

end FurtherNotions.Webster
