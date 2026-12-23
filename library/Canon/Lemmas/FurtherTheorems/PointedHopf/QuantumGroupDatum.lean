import Canon.Lemmas.FurtherTheorems.PointedHopf.LinkedHopf
import Canon.Lemmas.QuantumGroup.HadicWeightRepInverse
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.Relabel
import Canon.QuantumGroup.RootLattice

/-!
# The datum of a quantum group

The datum of a quantum group consists of two copies of its Cartan matrix, with the same group
elements and inverse characters, and the two copies of a vertex are linked.  An algebra with the
relations of the quantum group, in which the torus elements `K_i` come from the group, receives a
map from `U(D, λ)`.

## Main definitions

* `FurtherTheorems.PointedHopf.IsQuantumDatum`: the data of quantum groups.
* `FurtherTheorems.PointedHopf.IsQuantumLinking`: their linking parameters.

## Main statements

* `FurtherTheorems.PointedHopf.IsQuantumDatum.exists_hom`: the map from `U(D, λ)`.
* `FurtherTheorems.PointedHopf.IsQuantumDatum.hasOddOrders`: the assumptions on the orders.
* `FurtherTheorems.PointedHopf.exists_characters`: the characters for the group `(ℤ/l)^n`.
-/

noncomputable section

open QuantumGroup

namespace FurtherTheorems.PointedHopf

open LinkedHopfAlgebra

/-- Iterated braided commutators of elements on which the group acts by characters are iterated
twisted commutators. -/
theorem iterate_ad_eq_twAd {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]
    (D : FiniteCartanDatum θ Γ k) {A : Type*} [Ring A] [Algebra k A] {y : Fin θ → A} {K : Γ →* A}
    (h : ∀ a i, K a * y i * K a⁻¹ = (D.χ i a : k) • y i) (i j : Fin θ) (n : ℕ) :
    (D.ad y K i)^[n] (y j) =
      twAd (y i) (serreTwists (D.χ j (D.g i) : k) (D.χ i (D.g i) : k) n) (y j) := by
  have key : (D.ad y K i)^[n] (y j) =
      twAd (y i) (serreTwists (D.χ j (D.g i) : k) (D.χ i (D.g i) : k) n) (y j) ∧
    K (D.g i) * (D.ad y K i)^[n] (y j) * K (D.g i)⁻¹ =
      ((D.χ j (D.g i) : k) * (D.χ i (D.g i) : k) ^ n) • (D.ad y K i)^[n] (y j) := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have hc (a b : A) : K (D.g i) * (a * b) * K (D.g i)⁻¹ =
          K (D.g i) * a * K (D.g i)⁻¹ * (K (D.g i) * b * K (D.g i)⁻¹) := by
        simp only [mul_assoc]
        rw [← mul_assoc (K (D.g i)⁻¹) (K (D.g i)), ← map_mul, inv_mul_cancel, map_one, one_mul]
      rw [Function.iterate_succ_apply', FiniteCartanDatum.ad, ih.2, serreTwists_succ, twAd_cons,
        ← ih.1, smul_mul_assoc]
      refine ⟨rfl, ?_⟩
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hc, hc, ih.2, h]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      congr 2 <;> ring
  exact key.1

/-- Iterated braided commutators of elements on which the group acts by characters are quantum Serre
elements if `χ_i(g_i) = v ^ 2` and `χ_j(g_i) = v ^ a_ij`. -/
theorem iterate_ad_eq_qSerre {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]
    (D : FiniteCartanDatum θ Γ k) {A : Type*} [Ring A] [Algebra k A] {y : Fin θ → A} {K : Γ →* A}
    (h : ∀ a i, K a * y i * K a⁻¹ = (D.χ i a : k) • y i) {i j : Fin θ} (hij : i ≠ j) {v : kˣ}
    (hi : D.χ i (D.g i) = v ^ 2) (hj : D.χ j (D.g i) = v ^ D.cartan i j) :
    (D.ad y K i)^[D.serreExp i j] (y j) = qSerre k v (D.serreExp i j) (y i) (y j) := by
  have h1 : 1 - (D.serreExp i j : ℤ) = D.cartan i j := by
    have := D.cartan_nonpos i j hij
    rw [CartanDatum.serreExp, Int.toNat_of_nonneg (by omega), sub_sub_cancel]
  rw [iterate_ad_eq_twAd D h, qSerre_eq_twAd, h1, hi, hj]
  rfl

/-- A group acts on an element by a character when its generators do. -/
theorem mul_eq_smul_of_closure {Γ k A : Type*} [Group Γ] [Field k] [Ring A] [Algebra k A]
    {s : Set Γ} (hs : Subgroup.closure s = ⊤) {K : Γ →* A} {χ : Γ →* kˣ} {e : A}
    (h : ∀ a ∈ s, K a * e = (χ a : k) • (e * K a)) (a : Γ) : K a * e = (χ a : k) • (e * K a) := by
  have ha : a ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top a
  induction ha using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha, smul_mul_assoc, smul_smul,
      mul_assoc, map_mul, Units.val_mul, mul_comm (χ b : k)]
  | inv a _ ha =>
    have h1 : e = (χ a : k) • (K a⁻¹ * e * K a) := by
      rw [mul_assoc, ← mul_smul_comm, ← ha, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        one_mul]
    conv_rhs => rw [h1]
    rw [smul_mul_assoc, mul_assoc _ (K a), ← map_mul, mul_inv_cancel, map_one, mul_one, smul_smul,
      ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul]

variable {n : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

/-- The datum `D` is that of the quantum group of `C` at `q`: the Cartan matrix consists of two
copies of that of `C`, with the same group elements `g_i` and with inverse characters `χ_i`, and
`χ_j(g_i) = q ^ (d_i a_ij)`. -/
structure IsQuantumDatum (C : CartanDatum (Fin n)) (q : kˣ) (g : Fin n → Γ) (χ : Fin n → Γ →* kˣ)
    (D : FiniteCartanDatum (n + n) Γ k) : Prop where
  /-- The Cartan matrix. -/
  isRelabelled : CartanDatum.IsRelabelled (CartanDatum.FiniteTypes.sum C C) D.toCartanDatum
    finSumFinEquiv.symm
  /-- The group elements. -/
  g_eq : ∀ i, D.g (finSumFinEquiv i) = Sum.elim g g i
  /-- The characters. -/
  χ_eq : ∀ i, D.χ (finSumFinEquiv i) = Sum.elim χ χ⁻¹ i
  /-- The values of the characters. -/
  χ_g : ∀ i j, χ j (g i) = q ^ C.pairing i j

/-- The linking parameters of the quantum group at `q`: the vertices `i` of the two copies are
linked, with the scalar `(q_i⁻¹ - q_i)⁻¹`, where `q_i = q ^ d_i`. -/
def IsQuantumLinking (C : CartanDatum (Fin n)) (q : kˣ) {D : FiniteCartanDatum (n + n) Γ k}
    (lam : D.LinkingParameters) : Prop :=
  ∀ i j, lam.scalar (finSumFinEquiv i) (finSumFinEquiv j) =
    Matrix.fromBlocks 0 (Matrix.diagonal fun i =>
      (((q ^ C.d i)⁻¹ : kˣ) - (q ^ C.d i : kˣ) : k)⁻¹) 0 0 i j

namespace IsQuantumDatum

variable {C : CartanDatum (Fin n)} {q : kˣ} {g : Fin n → Γ} {χ : Fin n → Γ →* kˣ}
  {D : FiniteCartanDatum (n + n) Γ k} (hD : IsQuantumDatum C q g χ D)
include hD

/-- The Cartan matrix. -/
theorem cartan_eq (i j : Fin n ⊕ Fin n) : D.cartan (finSumFinEquiv i) (finSumFinEquiv j) =
    Matrix.fromBlocks C.cartan 0 0 C.cartan i j := by
  rw [hD.isRelabelled.cartan, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The two copies of the Cartan matrix have no common component. -/
theorem isLeft_eq {i j : Fin n ⊕ Fin n}
    (h : D.component (finSumFinEquiv i) = D.component (finSumFinEquiv j)) :
    i.isLeft = j.isLeft := by
  have h1 := congrArg (Quot.lift (fun a => (finSumFinEquiv.symm a).isLeft) fun a b hab => by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    change D.cartan _ _ ≠ 0 at hab
    rw [hD.cartan_eq] at hab
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases a <;> cases b <;> simp_all) h
  change (finSumFinEquiv.symm (finSumFinEquiv i)).isLeft =
    (finSumFinEquiv.symm (finSumFinEquiv j)).isLeft at h1
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1

/-- **Algebras with the relations of the quantum group** in which the torus elements form the group
receive a map from `U(D, λ)`. -/
theorem exists_hom {lam : D.LinkingParameters} (hlam : IsQuantumLinking C q lam)
    (hΓ : Subgroup.closure (Set.range g) = ⊤) {A : Type*} [Ring A] [Algebra k A]
    (σ : Uq k q (RootDatum.rootLattice C) →ₐ[k] A) {K : Γ →* A}
    (hK : ∀ i, K (g i) = σ (Uq.K k q _ (Finsupp.single i 1))) :
    ∃ f : LinkedHopfAlgebra lam →ₐ[k] A, (∀ a, f (group lam a) = K a) ∧
      ∀ i, f (x lam (finSumFinEquiv (Sum.inl i))) = σ (Uq.E k q _ i) ∧
        f (x lam (finSumFinEquiv (Sum.inr i))) = σ (Uq.F k q _ i) * K (g i) := by
  have hpair (i j : Fin n) : (RootDatum.rootLattice C).pairing j (Finsupp.single i 1) =
      C.pairing i j := by simp [RootDatum.rootLattice, CartanDatum.pairing]
  have hpow (i j : Fin n) : χ j (g i) = (q ^ C.d i) ^ C.cartan i j := by
    rw [hD.χ_g, CartanDatum.pairing, zpow_mul, zpow_natCast]
  have hsymm (i j : Fin n) : χ i (g j) = χ j (g i) := by
    rw [hD.χ_g, hD.χ_g, CartanDatum.pairing, C.symm, CartanDatum.pairing]
  have hE (a : Γ) (j : Fin n) :
      K a * σ (Uq.E k q _ j) = (χ j a : k) • (σ (Uq.E k q _ j) * K a) := by
    refine mul_eq_smul_of_closure hΓ ?_ a
    rintro _ ⟨i, rfl⟩
    rw [hK, ← map_mul, Uq.K_mul_E, map_smul, map_mul, hpair, hD.χ_g]
  have hF (a : Γ) (j : Fin n) :
      K a * σ (Uq.F k q _ j) = ((χ j)⁻¹ a : kˣ) • (σ (Uq.F k q _ j) * K a) := by
    refine mul_eq_smul_of_closure hΓ ?_ a
    rintro _ ⟨i, rfl⟩
    rw [hK, ← map_mul, Uq.K_mul_F, map_smul, map_mul, hpair, MonoidHom.inv_apply, hD.χ_g, zpow_neg]
  set y : Fin (n + n) → A := fun j => Sum.elim (fun i => σ (Uq.E k q _ i))
    (fun i => σ (Uq.F k q _ i) * K (g i)) (finSumFinEquiv.symm j) with hy
  have hyE (i : Fin n) : y (finSumFinEquiv (Sum.inl i)) = σ (Uq.E k q _ i) := by
    rw [hy]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
  have hyF (i : Fin n) : y (finSumFinEquiv (Sum.inr i)) = σ (Uq.F k q _ i) * K (g i) := by
    rw [hy]
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
  have hact (a : Γ) (i : Fin (n + n)) : K a * y i * K a⁻¹ = (D.χ i a : k) • y i := by
    refine conj_eq_smul K ?_
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · rw [hyE, hD.χ_eq, hE, Sum.elim_inl]
    · rw [hyF, hD.χ_eq, ← mul_assoc, hF, Sum.elim_inr, smul_mul_assoc, mul_assoc, mul_assoc,
        ← map_mul, ← map_mul, mul_comm a]
      rfl
  have hserre {i j : Fin n ⊕ Fin n} (hij : i ≠ j) (h : i.isLeft = j.isLeft) :
      (D.ad y K (finSumFinEquiv i))^[D.serreExp (finSumFinEquiv i) (finSumFinEquiv j)]
        (y (finSumFinEquiv j)) = 0 := by
    have hij' := finSumFinEquiv.injective.ne hij
    rcases i with i | i <;> rcases j with j | j
    · have hne : i ≠ j := fun e => hij (congrArg _ e)
      rw [iterate_ad_eq_qSerre D hact hij' (v := q ^ C.d i)
        (by rw [hD.χ_eq, hD.g_eq]; exact (hpow i i).trans (by rw [C.cartan_diag]; rfl))
        (by rw [hD.χ_eq, hD.g_eq, hD.cartan_eq]; exact hpow i j), hyE, hyE,
        CartanDatum.serreExp, hD.cartan_eq, ← map_qSerre]
      exact (congrArg σ (Uq.qSerre_E hne)).trans (map_zero σ)
    · exact (Bool.noConfusion h)
    · exact (Bool.noConfusion h)
    · have hne : i ≠ j := fun e => hij (congrArg _ e)
      rw [iterate_ad_eq_qSerre D hact hij' (v := (q ^ C.d i)⁻¹)
        (by
          rw [hD.χ_eq, hD.g_eq, inv_pow]
          exact congrArg (·⁻¹) ((hpow i i).trans (by rw [C.cartan_diag]; rfl)))
        (by
          rw [hD.χ_eq, hD.g_eq, hD.cartan_eq, inv_zpow]
          exact congrArg (·⁻¹) (hpow i j)),
        hyF, hyF, CartanDatum.serreExp, hD.cartan_eq, qSerre_inv]
      refine qSerre_mul_right_eq_zero _ _ (hF (g i) i) (hF (g i) j) ?_ ?_ ?_
      · rw [hF, MonoidHom.inv_apply, MonoidHom.inv_apply, hsymm]
        rfl
      · rw [← map_mul, ← map_mul, mul_comm]
      · rw [← map_qSerre]
        exact (congrArg σ (Uq.qSerre_F hne)).trans (map_zero σ)
  have hlink {i j : Fin n ⊕ Fin n} (hij : finSumFinEquiv i < finSumFinEquiv j)
      (h : D.component (finSumFinEquiv i) ≠ D.component (finSumFinEquiv j)) :
      D.ad y K (finSumFinEquiv i) (y (finSumFinEquiv j)) =
        lam.scalar (finSumFinEquiv i) (finSumFinEquiv j) •
          (1 - K (D.g (finSumFinEquiv i) * D.g (finSumFinEquiv j))) := by
    have h1 : i.isLeft = j.isLeft → D.ad y K (finSumFinEquiv i) (y (finSumFinEquiv j)) = 0 :=
      fun hl => by
        have h2 := hserre (fun e => hij.ne (congrArg _ e)) hl
        rw [CartanDatum.serreExp, CartanDatum.cartan_eq_zero_of_component_ne h] at h2
        exact h2
    rw [hlam]
    rcases i with i | i <;> rcases j with j | j
    · rw [h1 rfl]
      exact (zero_smul k _).symm
    · have h2 : D.ad y K (finSumFinEquiv (Sum.inl i)) (y (finSumFinEquiv (Sum.inr j))) =
          (σ (Uq.E k q _ i) * σ (Uq.F k q _ j) - σ (Uq.F k q _ j) * σ (Uq.E k q _ i)) *
            K (g j) := by
        rw [FiniteCartanDatum.ad, hact, hyE, hyF, hD.χ_eq, hD.g_eq, Sum.elim_inl, Sum.elim_inr,
          sub_mul, mul_assoc, smul_mul_assoc, mul_assoc (σ (Uq.F k q _ j)), hE, mul_smul_comm,
          smul_smul, hsymm, ← Units.val_mul, Pi.inv_apply, MonoidHom.inv_apply, inv_mul_cancel,
          Units.val_one, one_smul, mul_assoc]
      have h3 : σ (Uq.K k q _ (-Finsupp.single j 1)) * K (g j) = 1 := by
        rw [hK, ← map_mul, Uq.K_neg_mul_K, map_one]
      rw [Matrix.fromBlocks_apply₁₂, hD.g_eq, hD.g_eq, h2, ← map_mul, ← map_mul, ← map_sub]
      obtain rfl | hne := eq_or_ne i j
      · rw [Matrix.diagonal_apply_eq, Uq.E_mul_F_sub, map_smul, map_sub, smul_mul_assoc, sub_mul,
          Sum.elim_inl, Sum.elim_inr, ← neg_sub (K (g i * g i)), ← neg_sub ((q ^ C.d i : kˣ) : k),
          inv_neg, neg_smul_neg, map_mul K]
        exact congrArg (_ • ·) (congrArg₂ (· - ·) (congrArg (· * _) (hK i).symm) h3)
      · rw [Matrix.diagonal_apply_ne _ hne, zero_smul, Uq.E_mul_F_comm hne, sub_self, map_zero,
          zero_mul]
    · exact absurd hij (by
        change ¬ (n + i : ℕ) < j
        omega)
    · rw [h1 rfl]
      exact (zero_smul k _).symm
  refine ⟨lift y K hact (fun i j hij h => ?_) fun i j hij h => ?_, fun a => lift_group .., fun i =>
    ⟨(lift_x ..).trans (hyE i), (lift_x ..).trans (hyF i)⟩⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    exact hserre (fun e => hij (congrArg _ e)) (hD.isLeft_eq h)
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    exact hlink hij h

/-- The scalars `χ_i(g_i)` at the vertices of the two copies. -/
theorem χ_g_self (i : Fin n ⊕ Fin n) : D.χ (finSumFinEquiv i) (D.g (finSumFinEquiv i)) =
    Sum.elim (fun i => q ^ (2 * C.d i)) (fun i => (q ^ (2 * C.d i))⁻¹) i := by
  have h (i : Fin n) : χ i (g i) = q ^ (2 * C.d i) := by
    rw [hD.χ_g, CartanDatum.pairing, C.cartan_diag, mul_comm]
    rfl
  rw [hD.χ_eq, hD.g_eq]
  cases i
  · exact h _
  · exact congrArg (·⁻¹) (h _)

/-- The orders of the scalars `χ_i(g_i)` for a quantum group at a root of unity of odd order, prime
to three in type `G₂`. -/
theorem orderOf_χ_g_self {l : ℕ} (hC : C.IsSemisimple) (hodd : Odd l) (hq : orderOf q = l)
    (hG : C.HasFactorG2 → ¬3 ∣ l) (i : Fin (n + n)) : orderOf (D.χ i (D.g i)) = l := by
  have h (i : Fin n) : orderOf (q ^ (2 * C.d i)) = l := by
    rw [Nat.Coprime.orderOf_pow, hq]
    rw [hq]
    exact hodd.coprime_two_right.mul_right (hC.coprime_d hodd hG i)
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [hD.χ_g_self]
  cases i
  · exact h _
  · exact (orderOf_inv _).trans (h _)

/-- **The assumptions on the orders** for a quantum group at a root of unity of odd order, prime to
three in type `G₂`. -/
theorem hasOddOrders {l : ℕ} (hC : C.IsSemisimple) (hodd : Odd l) (hq : orderOf q = l)
    (hG : C.HasFactorG2 → ¬3 ∣ l) : D.HasOddOrders := by
  have ho := hD.orderOf_χ_g_self hC hodd hq hG
  have hc := hD.cartan_eq
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · rwa [ho]
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have h3 (a b : Fin n) (h : C.cartan a b * C.cartan b a = 3) : l.Coprime 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
        (hG (hasFactorG2_of_mul_eq_three hC.1 h))).symm
    rw [ho]
    rw [hc, hc] at h
    cases i <;> cases j <;> first | exact h3 _ _ h | simp at h

end IsQuantumDatum

/-- Maps from the root lattice that are trivial on its multiples of `l` are maps from `(ℤ/l)^n`. -/
theorem exists_torusHom {l : ℕ} [NeZero l] {A : Type*} [Monoid A] {K : (Fin n →₀ ℤ) → A}
    (h0 : K 0 = 1) (hadd : ∀ μ ν, K (μ + ν) = K μ * K ν) (hl : ∀ μ, K ((l : ℤ) • μ) = 1) :
    ∃ κ : Multiplicative (Fin n → ZMod l) →* A, Set.range κ = Set.range K ∧
      ∀ i, κ (.ofAdd (Pi.single i 1)) = K (Finsupp.single i 1) := by
  let m : (Fin n → ZMod l) → (Fin n →₀ ℤ) := fun a =>
    Finsupp.equivFunOnFinite.symm fun i => ((a i).val : ℤ)
  have hm : ∀ a i, ((m a i : ℤ) : ZMod l) = a i := fun a i => by simp [m]
  have hK : ∀ μ ν : Fin n →₀ ℤ, (∀ i, (μ i : ZMod l) = ν i) → K μ = K ν := fun μ ν h => by
    choose ρ hρ using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h i)
    have e : ν = μ + (l : ℤ) • Finsupp.equivFunOnFinite.symm ρ := Finsupp.ext fun i => by
      simp [← hρ]
    rw [e, hadd, hl, mul_one]
  refine ⟨⟨⟨fun a => K (m a.toAdd), ?_⟩, fun a b => ?_⟩, Set.Subset.antisymm ?_ ?_, fun i => ?_⟩
  · rw [← h0]
    exact hK _ _ fun i => by rw [hm]; simp
  · rw [← hadd]
    exact hK _ _ fun i => by rw [hm]; simp [hm]
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨μ, rfl⟩
    exact ⟨.ofAdd fun i => (μ i : ZMod l), hK _ _ fun i => hm _ i⟩
  · exact hK _ _ fun j => by simp [hm, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- **The characters of the datum of a quantum group** at a root of unity, for the group
`(ℤ/l)^n`. -/
theorem exists_characters {l : ℕ} [NeZero l] (C : CartanDatum (Fin n)) {q : kˣ} (hq : q ^ l = 1) :
    ∃ χ : Fin n → Multiplicative (Fin n → ZMod l) →* kˣ,
      ∀ i j, χ j (.ofAdd (Pi.single i 1)) = q ^ C.pairing i j := by
  choose κ _ hκ using fun j => exists_torusHom (l := l)
    (K := fun μ => q ^ (RootDatum.rootLattice C).pairing j μ) (by simp)
    (fun μ ν => by rw [map_add, zpow_add]) fun μ => by
      rw [map_zsmul, smul_eq_mul, zpow_mul, zpow_natCast, hq, one_zpow]
  exact ⟨κ, fun i j => (hκ j i).trans (by simp [RootDatum.rootLattice, CartanDatum.pairing])⟩

end FurtherTheorems.PointedHopf

end
