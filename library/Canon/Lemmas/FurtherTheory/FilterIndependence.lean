/-
The Kubo response of commuting projections does not depend on the filter.
-/
import Canon.Lemmas.FurtherTheory.StateInequalities
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Quantum.Lattice.KuboHall

/-!
# Independence of the filter

For commuting projections an element of a finite volume is a finite sum of parts of definite
integer energy.  Two filters of equal weight at gaps of a state change only the parts inside the
gaps other than those of energy zero, which the state does not see.

* `FurtherTheory.exists_energyParts`: the parts.
* `FurtherTheory.exists_isNegligible_sub`: two averages differ negligibly up to a scalar.
* `FurtherTheory.kuboSummand_eq_of_hasBulkGap`: of a degenerate one, for filters of equal weight.
-/

open Filter Topology MeasureTheory ComplexOrder
open CStarAlgebra (IsState)
open Quantum.Lattice

namespace FurtherTheory

section Algebra

variable {A : Type*} [CStarAlgebra A]

/-- An element is the sum of parts of definite energy for a sum of commuting projections, which lie
in every subalgebra holding it and the projections. -/
theorem exists_energyParts {κ : Type*} (s : Finset κ) (P : κ → A)
    (hP : ∀ i ∈ s, P i * P i = P i) (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (P i) (P j)) (a : A) :
    ∃ (m : ℕ) (ν : Fin m → ℤ) (x : Fin m → A), a = ∑ k, x k ∧
      (∀ k, (∑ i ∈ s, P i) * x k - x k * (∑ i ∈ s, P i) = (ν k : ℂ) • x k) ∧
      ∀ S : Subalgebra ℂ A, a ∈ S → (∀ i ∈ s, P i ∈ S) → ∀ k, x k ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, fun _ => a, by simp, by simp, fun S ha _ _ => ha⟩
  | @insert p s hp ih =>
    obtain ⟨m, ν, x, hsum, hν, hS⟩ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      fun i hi j hj => hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    set h := ∑ i ∈ s, P i with hh
    set Q := P p with hQ
    have hQQ : Q * Q = Q := hP p (Finset.mem_insert_self p s)
    have hQh : Commute Q h := Commute.sum_right _ _ _ fun i hi =>
      hc p (Finset.mem_insert_self p s) i (Finset.mem_insert_of_mem hi)
    let up : A → A := fun y => Q * y * (1 - Q)
    let down : A → A := fun y => (1 - Q) * y * Q
    have hQ1 : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQQ, sub_self]
    have h1Q : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQQ, sub_self]
    have hside : ∀ {L R : A}, Commute L h → Commute R h → ∀ k,
        h * (L * x k * R) - L * x k * R * h = (ν k : ℂ) • (L * x k * R) := fun {L R} hL hR k => by
      rw [← mul_assoc h, ← mul_assoc h, ← hL.eq, mul_assoc (L * x k) R h, hR.eq, ← mul_assoc,
        mul_assoc L h, mul_assoc L (x k) h, ← sub_mul, ← mul_sub, hν, mul_smul_comm, smul_mul_assoc]
    let parts : Fin m ⊕ Fin m ⊕ Fin m → A
      | .inl k => up (x k)
      | .inr (.inl k) => down (x k)
      | .inr (.inr k) => x k - up (x k) - down (x k)
    let energy : Fin m ⊕ Fin m ⊕ Fin m → ℤ
      | .inl k => ν k + 1
      | .inr (.inl k) => ν k - 1
      | .inr (.inr k) => ν k
    let e := (Fintype.equivFin (Fin m ⊕ Fin m ⊕ Fin m)).symm
    refine ⟨_, fun k => energy (e k), fun k => parts (e k), ?_, fun k => ?_, fun S ha hPS k => ?_⟩
    · rw [Equiv.sum_comp e parts, Fintype.sum_sum_type, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hsum]
      exact Finset.sum_congr rfl fun k _ => by simp [parts]
    · rw [Finset.sum_insert hp, ← hh, ← hQ, add_mul, mul_add, add_sub_add_comm]
      have hup : ∀ j, h * up (x j) - up (x j) * h = (ν j : ℂ) • up (x j) := fun j =>
        hside hQh ((Commute.one_left h).sub_left hQh) j
      have hdown : ∀ j, h * down (x j) - down (x j) * h = (ν j : ℂ) • down (x j) := fun j =>
        hside ((Commute.one_left h).sub_left hQh) hQh j
      have qu : ∀ y, Q * up y - up y * Q = up y := fun y => by
        simp only [up]
        rw [mul_assoc (Q * y), h1Q, mul_zero, sub_zero, ← mul_assoc, ← mul_assoc, hQQ]
      have qd : ∀ y, Q * down y - down y * Q = -down y := fun y => by
        simp only [down]
        rw [mul_assoc _ Q Q, hQQ, ← mul_assoc, ← mul_assoc, hQ1, zero_mul, zero_mul, zero_sub]
      rcases hk : e k with j | j | j
      · simp only [hk, parts, energy, qu, hup]
        push_cast
        module
      · simp only [hk, parts, energy, qd, hdown]
        push_cast
        module
      · simp only [hk, parts, energy]
        have q0 : Q * (x j - up (x j) - down (x j)) - (x j - up (x j) - down (x j)) * Q = 0 := by
          have hsplit : Q * x j - x j * Q = up (x j) - down (x j) := by
            simp only [up, down, mul_sub, sub_mul, mul_one, one_mul]
            abel
          calc _ = Q * x j - x j * Q - (Q * up (x j) - up (x j) * Q) -
              (Q * down (x j) - down (x j) * Q) := by simp only [mul_sub, sub_mul]; abel
            _ = 0 := by rw [hsplit, qu, qd]; abel
        have h0' : h * (x j - up (x j) - down (x j)) - (x j - up (x j) - down (x j)) * h =
            (ν j : ℂ) • (x j - up (x j) - down (x j)) := by
          calc _ = h * x j - x j * h - (h * up (x j) - up (x j) * h) -
              (h * down (x j) - down (x j) * h) := by simp only [mul_sub, sub_mul]; abel
            _ = _ := by rw [hν, hup, hdown, smul_sub, smul_sub]
        rw [q0, h0', zero_add]
    · have hxS := hS S ha fun i hi => hPS i (Finset.mem_insert_of_mem hi)
      have hQS : Q ∈ S := hPS p (Finset.mem_insert_self p s)
      have hu : ∀ j, up (x j) ∈ S := fun j =>
        S.mul_mem (S.mul_mem hQS (hxS j)) (S.sub_mem S.one_mem hQS)
      have hd : ∀ j, down (x j) ∈ S := fun j =>
        S.mul_mem (S.mul_mem (S.sub_mem S.one_mem hQS) (hxS j)) hQS
      rcases hk : e k with j | j | j
      · simpa [parts, hk] using hu j
      · simpa [parts, hk] using hd j
      · simpa [parts, hk] using S.sub_mem (S.sub_mem (hxS j) (hu j)) (hd j)

/-- A part of energy `ν` turns with the phase `exp (i ν t)`. -/
theorem conj_exp_of_commutator {h x : A} {ν : ℂ} (hx : h * x - x * h = ν • x) (z : ℂ) :
    NormedSpace.exp (z • h) * x * NormedSpace.exp (-(z • h)) = Complex.exp (z * ν) • x := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hsc : SemiconjBy x (z • h + (z * ν) • (1 : A)) (z • h) := by
    show x * _ = _ * x
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul, ← smul_add, ← hx,
      add_sub_cancel]
  have := hsc.exp_right
  rw [SemiconjBy, NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _),
    show (z * ν) • (1 : A) = algebraMap ℂ A (z * ν) from (Algebra.algebraMap_eq_smul_one _).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, mul_smul_comm] at this
  rw [← this, smul_mul_assoc, mul_assoc,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, mul_one]

/-- An element that the state does not see in any product. -/
def IsNegligible (ψ : A →ₗ[ℂ] ℂ) (z : A) : Prop := ∀ y, ψ (y * z) = 0 ∧ ψ (z * y) = 0

/-- Zero is negligible. -/
theorem isNegligible_zero {ψ : A →ₗ[ℂ] ℂ} : IsNegligible ψ 0 := fun y => by simp

/-- Sums of negligible elements are negligible. -/
theorem IsNegligible.add {ψ : A →ₗ[ℂ] ℂ} {z w : A} (hz : IsNegligible ψ z)
    (hw : IsNegligible ψ w) : IsNegligible ψ (z + w) := fun y => by
  simp [mul_add, add_mul, (hz y).1, (hz y).2, (hw y).1, (hw y).2]

/-- Multiples of negligible elements are negligible. -/
theorem IsNegligible.smul {ψ : A →ₗ[ℂ] ℂ} {z : A} (hz : IsNegligible ψ z) (c : ℂ) :
    IsNegligible ψ (c • z) := fun y => by
  simp [(hz y).1, (hz y).2]

/-- An element whose two second moments vanish is negligible. -/
theorem isNegligible_of_apply_eq_zero {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {z : A}
    (h1 : ψ (star z * z) = 0) (h2 : ψ (z * star z) = 0) : IsNegligible ψ z := fun y => by
  let φ : StrongDual ℂ A := ψ.mkContinuous 1 fun x => by rw [one_mul]; exact hψ.norm_apply_le x
  refine ⟨CStarAlgebra.IsState.mul_eq_zero (φ := φ) hψ h1 y, ?_⟩
  have h := CStarAlgebra.IsState.mul_eq_zero (φ := φ) hψ (z := star z)
    (show φ (star (star z) * star z) = 0 by rw [star_star]; exact h2) (star y)
  rw [← star_mul] at h
  rw [← star_star (z * y), apply_star hψ, show ψ (star (z * y)) = 0 from h, star_zero]

/-- Commutators do not see a scalar and a negligible element. -/
theorem apply_commutator_eq_of_isNegligible {ψ : A →ₗ[ℂ] ℂ} {K L K' L' : A} {c e : ℂ}
    (hK : IsNegligible ψ (K - K' - c • 1)) (hL : IsNegligible ψ (L - L' - e • 1)) :
    ψ (K * L - L * K) = ψ (K' * L' - L' * K') := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, IsNegligible ψ u ∧ K = K' + c • 1 + u :=
    ⟨_, hK, by abel⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, IsNegligible ψ v ∧ L = L' + e • 1 + v :=
    ⟨_, hL, by abel⟩
  simp only [map_sub, map_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_smul, (hu _).1, (hu _).2, (hv _).1, (hv _).2, smul_eq_mul]
  have h1 : ψ u = 0 := by simpa using (hu 1).1
  have h2 : ψ v = 0 := by simpa using (hv 1).1
  rw [h1, h2]
  ring

end Algebra

section Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}

/-- The Liouville derivation of a local element along the volumes. -/
def HasCommutator (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) (Φ : ∀ X : Finset V, VolumeOp d X)
    (x b : A) : Prop :=
  Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * x - x * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 b)

variable (hι : IsQuasiLocalAlgebra d ι) (hP : ∀ Z, IsStarProjection (Φ Z))
  (hc : ∀ X Y, Commute (ι X (Φ X)) (ι Y (Φ Y)))
  (hrange : ∀ X : Finset V, ∃ N, ∀ Y : Finset V, ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0)
include hι hP hc hrange

/-- An element of a finite volume is a sum of local elements of definite energy, turned by every
dynamics with their phases. -/
theorem exists_localParts (X : Finset V) (a : VolumeOp d X) :
    ∃ (N : Finset V) (m : ℕ) (ν : Fin m → ℝ) (y : Fin m → VolumeOp d N),
      (∀ k, HasCommutator ι Φ (ι N (y k)) ((ν k : ℂ) • ι N (y k))) ∧
      (∀ k, HasCommutator ι Φ (ι N (star (y k))) (((-ν k : ℝ) : ℂ) • ι N (star (y k)))) ∧
      ∀ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ → ∀ t,
        τ t (ι X a) = ∑ k, Complex.exp (Complex.I * ν k * t) • ι N (y k) := by
  obtain ⟨N₁, hN₁⟩ := hrange X
  set N := X ∪ N₁ with hN
  obtain ⟨m, ν, x, hsum, hν, hS⟩ := exists_energyParts N.powerset (fun Y => ι Y (Φ Y))
    (fun Y _ => ((hP Y).map (ι Y)).isIdempotentElem.eq) (fun i _ j _ => hc i j) (ι X a)
  have hmem : ∀ k, ∃ y : VolumeOp d N, ι N y = x k := fun k => by
    have := hS (localRange ι N).toSubalgebra
      (hι.monotone_localRange Finset.subset_union_left (apply_mem_localRange X a))
      (fun Y hY => hι.monotone_localRange (Finset.mem_powerset.1 hY)
        (apply_mem_localRange Y (Φ Y))) k
    obtain ⟨y, hy⟩ := this
    exact ⟨y, hy⟩
  choose y hy using hmem
  -- terms outside `N` commute with every part
  have hout : ∀ k, ∀ Y : Finset V, ¬ Y ⊆ N → Commute (ι Y (Φ Y)) (x k) := fun k Y hY => by
    have hX : Commute (ι Y (Φ Y)) (ι X a) := by
      by_cases hd : Disjoint Y X
      · exact hι.commute_apply hd _ _
      · rw [hN₁ Y hd fun h => hY (h.trans Finset.subset_union_right), map_zero]
        exact Commute.zero_left _
    have := hS (Subalgebra.centralizer ℂ {ι Y (Φ Y)})
      ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => by
        rw [Set.mem_singleton_iff.1 hg]; exact hX)
      (fun Z _ => (Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => by
        rw [Set.mem_singleton_iff.1 hg]; exact hc Y Z) k
    exact (Subalgebra.mem_centralizer_iff ℂ).1 this _ rfl
  have hcomm : ∀ k, ∀ Λ : Finset V, N ⊆ Λ →
      ι Λ (volumeHamiltonian Φ Λ) * x k - x k * ι Λ (volumeHamiltonian Φ Λ) = (ν k : ℂ) • x k :=
    fun k Λ hΛ => by
    rw [hι.apply_volumeHamiltonian, ← hν k, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.powerset_mono.2 hΛ) fun Y _ hY =>
      sub_eq_zero.2 (hout k Y fun h => hY (Finset.mem_powerset.2 h)).eq).symm
  refine ⟨N, m, fun k => (ν k : ℝ), y, fun k => ?_, fun k => ?_, fun τ hτ t => ?_⟩
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun Λ hΛ => ?_)
    beta_reduce
    rw [hy k, hcomm k Λ hΛ, Complex.ofReal_intCast]
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun Λ hΛ => ?_)
    beta_reduce
    have h := congrArg star (hcomm k Λ hΛ)
    have hsa : star (ι Λ (volumeHamiltonian Φ Λ)) = ι Λ (volumeHamiltonian Φ Λ) := by
      rw [hι.apply_volumeHamiltonian, star_sum]
      exact Finset.sum_congr rfl fun Y _ => ((hP Y).map (ι Y)).isSelfAdjoint.star_eq
    rw [star_sub, star_mul, star_mul, hsa, star_smul, star_intCast] at h
    rw [map_star, hy k, Complex.ofReal_neg, neg_smul, Complex.ofReal_intCast, ← h, neg_sub]
  · refine tendsto_nhds_unique (hτ.tendsto t X a) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop N).mono fun Λ hΛ => ?_))
    beta_reduce
    conv_rhs => rw [hsum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conj_exp_of_commutator (hcomm k Λ hΛ), hy k]
    congr 2
    push_cast
    ring

/-- Two filters at gaps of a state give averages of a local element that differ by a negligible
element, if the filters have the same weight. -/
theorem exists_isNegligible_sub {ψ : A →ₗ[ℂ] ℂ} {γ γ' : ℝ} {W W' : ℝ → ℝ}
    (hψ : HasBulkGap ι Φ ψ γ) (hψ' : HasBulkGap ι Φ ψ γ') (hW : IsGapFilter γ W)
    (hW' : IsGapFilter γ' W') {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
    (hτ' : IsDynamics ι Φ τ')
    (hw : ∫ t, W t = ∫ t, W' t)
    (X : Finset V) (a : VolumeOp d X) :
    ∃ c : ℂ, IsNegligible ψ
      (filteredEvolution τ W (ι X a) - filteredEvolution τ' W' (ι X a) - c • 1) := by
  obtain ⟨N, m, ν, y, hy, hy', hev⟩ := exists_localParts hι hP hc hrange X a
  have hi : ∀ {f : ℝ → ℝ}, Integrable f → ∀ ω : ℝ,
      Integrable fun t : ℝ => (f t : ℂ) * Complex.exp (Complex.I * ω * t) := fun hf ω =>
    hf.ofReal.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun t => le_of_eq (by simp [Complex.norm_exp]))
  set F : ℝ → ℂ := fun ω => ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) with hF
  set F' : ℝ → ℂ := fun ω => ∫ t, (W' t : ℂ) * Complex.exp (Complex.I * ω * t) with hF'
  have hJ : filteredEvolution τ W (ι X a) - filteredEvolution τ' W' (ι X a) =
      ∑ k, (F (ν k) - F' (ν k)) • ι N (y k) := by
    simp only [filteredEvolution, hev τ hτ, hev τ' hτ', Finset.smul_sum, smul_smul]
    rw [integral_finsetSum _ fun k _ => (hi hW.integrable _).smul_const _,
      integral_finsetSum _ fun k _ => (hi hW'.integrable _).smul_const _,
      ← Finset.sum_sub_distrib]
    simp only [integral_smul_const, sub_smul, hF, hF']
  have hs := hψ.isGroundState.isState
  -- a part with energy strictly inside a gap, other than zero, is invisible
  have hnull : ∀ {g : ℝ}, HasBulkGap ι Φ ψ g → ∀ (z : VolumeOp d N) {e : ℝ},
      HasCommutator ι Φ (ι N z) ((e : ℂ) • ι N z) → e ≠ 0 → e < g →
      ψ (star (ι N z) * ι N z) = 0 := fun {g} hg z {e} hz he heg => by
    have hnn := hs.apply_star_mul_self_nonneg (ι N z)
    have h1 := hg.mul_re_le N z _ hz
    obtain ⟨b, hb, hb0⟩ := hg.isGroundState.nonneg N z
    rw [tendsto_nhds_unique hb hz, mul_smul_comm, map_smul, smul_eq_mul] at hb0
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.re_ofReal_mul] at h1
    have h0 := (Complex.nonneg_iff.1 hb0).1
    rw [Complex.re_ofReal_mul] at h0
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hnn
    refine Complex.ext ?_ him.symm
    by_contra hne
    have hpos : 0 < (ψ (star (ι N z) * ι N z)).re := lt_of_le_of_ne hre (Ne.symm hne)
    have he0 : 0 < e := lt_of_le_of_ne (nonneg_of_mul_nonneg_left h0 hpos) (Ne.symm he)
    have := mul_lt_mul_of_pos_right heg (mul_pos he0 hpos)
    linarith
  have hneg : ∀ k, ν k ≠ 0 → F (ν k) ≠ F' (ν k) → IsNegligible ψ (ι N (y k)) := fun k hk hne => by
    obtain ⟨g, hg, hlt⟩ : ∃ g, HasBulkGap ι Φ ψ g ∧ |ν k| < g := by
      rcases lt_or_ge |ν k| γ with h | h
      · exact ⟨γ, hψ, h⟩
      · rcases lt_or_ge |ν k| γ' with h' | h'
        · exact ⟨γ', hψ', h'⟩
        · exact absurd ((hW.transform _ h).trans (hW'.transform _ h').symm) hne
    refine isNegligible_of_apply_eq_zero hs
      (hnull hg (y k) (hy k) hk (lt_of_le_of_lt (le_abs_self _) hlt)) ?_
    have := hnull hg (star (y k)) (hy' k) (neg_ne_zero.2 hk)
      (lt_of_le_of_lt (neg_le_abs _) hlt)
    rwa [map_star, star_star] at this
  -- the parts of energy zero have equal factors
  have hterm : ∀ k, IsNegligible ψ ((F (ν k) - F' (ν k)) • ι N (y k)) := fun k => by
    by_cases hne : F (ν k) = F' (ν k)
    · simpa [hne] using isNegligible_zero
    by_cases hk : ν k = 0
    · refine absurd ?_ hne
      simp only [hk, hF, hF', Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [integral_complex_ofReal, integral_complex_ofReal, hw]
    · exact (hneg k hk hne).smul _
  refine ⟨0, ?_⟩
  rw [hJ, zero_smul, sub_zero]
  exact Finset.sum_induction _ (IsNegligible ψ) (fun _ _ => IsNegligible.add) isNegligible_zero
    fun k _ => hterm k

omit hP hc hrange in
open scoped Classical in
/-- A current lies in the algebra of the set of its term. -/
theorem exists_apply_eq_boundaryCurrent (Q : ∀ j : V, VolumeOp d {j}) (S : Set V) (Z : Finset V) :
    ∃ a : VolumeOp d Z, boundaryCurrent hι Φ Q S Z = ι Z a := by
  have hq : regionCharge hι Q (Z.filter fun x => x ∈ S) ∈ localRange ι Z :=
    sum_mem fun j hj => hι.monotone_localRange
      (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hj).1) (apply_mem_localRange _ (Q j))
  obtain ⟨q, hq⟩ := hq
  refine ⟨Complex.I • (Φ Z * q - q * Φ Z), ?_⟩
  rw [boundaryCurrent, map_smul, map_sub, map_mul, map_mul, ← show ι Z q = _ from hq]

/-- With a degenerate ground space the response is the same for filters of equal weight, such as
odd ones. -/
theorem kuboSummand_eq_of_hasBulkGap {ψ : A →ₗ[ℂ] ℂ} {γ γ' : ℝ} {W W' : ℝ → ℝ}
    {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (hτ' : IsDynamics ι Φ τ')
    (hψ : HasBulkGap ι Φ ψ γ) (hψ' : HasBulkGap ι Φ ψ γ')
    (hW : IsGapFilter γ W) (hW' : IsGapFilter γ' W') (hw : ∫ t, W t = ∫ t, W' t)
    (Q : ∀ j : V, VolumeOp d {j}) (S₁ S₂ : Set V) (p : Finset V × Finset V) :
    kuboSummand hτ ψ W Q S₁ S₂ p =
      kuboSummand hτ' ψ W' Q S₁ S₂ p := by
  obtain ⟨a, ha⟩ := exists_apply_eq_boundaryCurrent hι (Φ := Φ) Q S₁ p.1
  obtain ⟨b, hb⟩ := exists_apply_eq_boundaryCurrent hι (Φ := Φ) Q S₂ p.2
  obtain ⟨c, hca⟩ := exists_isNegligible_sub hι hP hc hrange hψ hψ' hW hW' hτ hτ' hw p.1 a
  obtain ⟨e, heb⟩ := exists_isNegligible_sub hι hP hc hrange hψ hψ' hW hW' hτ hτ' hw p.2 b
  simp only [kuboSummand, ha, hb, apply_commutator_eq_of_isNegligible hca heb]

end Lattice

end FurtherTheory
