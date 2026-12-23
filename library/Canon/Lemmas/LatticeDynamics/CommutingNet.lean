/-
Nets of commuting local algebras and restrictions of evolutions to sets of terms.
-/
import Canon.Lemmas.LatticeDynamics.DecayingInteraction
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.LatticeDynamics.LiebRobinson

/-!
# Nets of commuting local algebras

The even observables of a system of lattice fermions form a monotone family of closed star
subalgebras, commuting for disjoint sets of sites, with no averages that remove a site.  On such a
family evolutions are still localised by restricting the Hamiltonian to a set of its terms.

* `LatticeDynamics.IsCommutingNet`: the axioms.
* `LatticeDynamics.IsCommutingNet.exp_mem`: exponentials stay in a local algebra.
* `LatticeDynamics.norm_heisenberg_sub_le`: two evolutions and the commutator of their difference.
* `LatticeDynamics.IsCommutingNet.norm_heisenberg_sub_restrict_le`: the restriction of a sum of
  decaying terms to the terms near the support of the observable.
-/

open Finset Real
open scoped Topology

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- The derivative of the Heisenberg evolution of a differentiable family. -/
theorem hasDerivAt_heisenberg {H : A} (hH : IsSelfAdjoint H) {a : ℝ → A} {a' : A} {t : ℝ}
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun r => heisenberg H r (a r))
      (heisenberg H t (Complex.I • (H * a t - a t * H) + a')) t := by
  simp only [heisenberg_eq_conj hH]
  exact hasDerivAt_conj (fun _ => hH) (hasDerivAt_expPropagator H t) ha

/-- The evolution by time zero is the identity. -/
@[simp]
theorem heisenberg_zero_time (H a : A) : heisenberg H 0 a = a := by simp [heisenberg]

/-- Two evolutions of an element differ by at most the time times the commutator of the difference
of the Hamiltonians with the second evolution. -/
theorem norm_heisenberg_sub_le {X Y : A} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (a : A)
    (t : ℝ) {c : ℝ} (h : ∀ s, |s| ≤ |t| →
      ‖(X - Y) * heisenberg Y s a - heisenberg Y s a * (X - Y)‖ ≤ c) :
    ‖heisenberg X t a - heisenberg Y t a‖ ≤ |t| * c := by
  set f : ℝ → A := fun s => heisenberg X s (heisenberg Y (t - s) a) with hf
  set f' : ℝ → A := fun s => heisenberg X s
    (Complex.I • ((X - Y) * heisenberg Y (t - s) a - heisenberg Y (t - s) a * (X - Y))) with hf'
  have hd : ∀ s, HasDerivAt f (f' s) s := fun s => by
    have hY' : HasDerivAt (fun r : ℝ => heisenberg Y (t - r) a)
        (-(heisenberg Y (t - s) (Complex.I • (Y * a - a * Y)))) s := by
      have h1 := (hasDerivAt_heisenberg hY (hasDerivAt_const (t - s) a))
      simp only [add_zero] at h1
      exact (h1.scomp s ((hasDerivAt_id' s).const_sub t)).congr_deriv (by simp)
    refine (hasDerivAt_heisenberg hX hY').congr_deriv ?_
    simp only [hf']
    congr 1
    have hcomm : ∀ r : ℝ, Commute Y (NormedSpace.exp ((Complex.I * (r : ℂ)) • Y)) ∧
        Commute Y (NormedSpace.exp (-((Complex.I * (r : ℂ)) • Y))) := fun r =>
      ⟨((Commute.refl Y).smul_right _).exp_right,
        (((Commute.refl Y).smul_right _).neg_right).exp_right⟩
    have hout : heisenberg Y (t - s) (Complex.I • (Y * a - a * Y)) =
        Complex.I • (Y * heisenberg Y (t - s) a - heisenberg Y (t - s) a * Y) := by
      simp only [heisenberg, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
      simp only [← mul_assoc]
      rw [(hcomm _).1.eq]
      simp only [mul_assoc]
      rw [(hcomm _).2.eq]
    rw [hout]
    simp only [sub_mul, mul_sub, smul_sub]
    abel
  have hft : f t = heisenberg X t a := by simp [hf]
  have hf0 : f 0 = heisenberg Y t a := by simp [hf]
  rw [← hft, ← hf0]
  have hb : ∀ s ∈ Set.uIcc 0 t, ‖f' s‖ ≤ c := fun s hs => by
    refine (norm_heisenberg_le hX _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    refine h _ ?_
    rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (h1.trans h2)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (h1.trans h2)]
      linarith
  have := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, mul_comm c] using this

variable {V : Type*}

/-- Local star subalgebras of the finite sets of sites: monotone, closed and commuting for
disjoint sets. -/
structure IsCommutingNet (P : Finset V → StarSubalgebra ℂ A) : Prop where
  mono : Monotone P
  commute : ∀ ⦃S T : Finset V⦄, Disjoint S T → ∀ a ∈ P S, ∀ b ∈ P T, Commute a b
  isClosed : ∀ S, IsClosed (P S : Set A)

namespace IsCommutingNet

variable {P : Finset V → StarSubalgebra ℂ A} (hP : IsCommutingNet P)

include hP

/-- The exponential of an element of a local algebra is in it. -/
theorem exp_mem {S : Finset V} {x : A} (hx : x ∈ P S) : NormedSpace.exp x ∈ P S := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  exact (hP.isClosed S).mem_of_tendsto (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).hasSum
    (.of_forall fun s => sum_mem fun n _ => SMulMemClass.smul_mem _ (pow_mem hx n))

/-- A finite sum of local elements is in the algebra of the union. -/
theorem sum_mem' [DecidableEq V] {κ : Type*} {s : Finset κ} {S : κ → Finset V} {a : κ → A}
    {T : Finset V} (ha : ∀ i ∈ s, a i ∈ P (S i)) (hT : ∀ i ∈ s, S i ⊆ T) :
    ∑ i ∈ s, a i ∈ P T :=
  sum_mem fun i hi => hP.mono (hT i hi) (ha i hi)

variable [DecidableEq V] (G : SiteGeometry V) {ι : Type*} [Fintype ι] {S : ι → Finset V}
  {h : ι → A} (hmem : ∀ i, h i ∈ P (S i)) (hsa : ∀ i, IsSelfAdjoint (h i)) {b : ι → ℝ}
  (hb : ∀ i, ‖h i‖ ≤ b i) {α : ℝ} (hα : 0 ≤ α) {p : ℕ} (hp : G.dim + 2 ≤ p) {K : ℝ} (hK : 0 ≤ K)
  (hpair : ∀ x y, ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b i
    ≤ K * decayWeight G α p x y)

include hmem hsa hb hα hp hK hpair

/-- The evolution by a set of decaying terms of an element at distance at least `D > 0` from an
observable almost commutes with it. -/
theorem norm_commutator_heisenberg_le (I : Finset ι) {X Y : Finset V} {a B : A} (ha : a ∈ P X)
    (hB : B ∈ P Y) {D : ℕ} (hD0 : 0 < D) (hD : ∀ x ∈ X, ∀ y ∈ Y, D ≤ G.dist x y) (t : ℝ) :
    ‖heisenberg (∑ i ∈ I, h i) t a * B - B * heisenberg (∑ i ∈ I, h i) t a‖ ≤
      2 * ‖a‖ * ‖B‖ * (exp (2 * K * convConst G.growth p * |t|) / convConst G.growth p) *
        (X.card * Y.card * (exp (-(α * D)) / (1 + D : ℝ) ^ p)) := by
  classical
  have hC := convConst_pos G.growth_nonneg p
  have hH : IsSelfAdjoint (∑ i ∈ I, h i) := by simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hXY : Disjoint X Y := disjoint_left.2 fun z hzX hzY => by
    have := hD z hzX z hzY
    rw [G.dist_self] at this
    omega
  have hb0 : ∀ i, 0 ≤ b i := fun i => (norm_nonneg _).trans (hb i)
  have hsum : ∀ s : Finset ι, ∑ i : {i // i ∈ I}, (if (i : ι) ∈ s then b i else 0) ≤
      ∑ i ∈ s, b i := fun s => by
    rw [Finset.sum_coe_sort I (fun i => if i ∈ s then b i else 0), sum_ite_mem]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => hb0 i
  have hlr := norm_commutator_evolution_le hP.commute (ι := {i // i ∈ I}) (S := fun i => S i)
    (Φ := fun i _ => h i) (fun i _ => hmem i) (fun i _ => hsa i) (fun i => continuous_const)
    (b := fun i => b i) (fun i _ => hb i)
    (U := expPropagator (∑ i ∈ I, h i)) (s := 0) (expPropagator_zero _)
    (fun r => expPropagator_mem_unitary hH r)
    (fun r => by simpa [Finset.sum_attach I h] using hasDerivAt_expPropagator (∑ i ∈ I, h i) r)
    (fun x y => decayWeight_nonneg G α p x y) hC (sum_decayWeight_mul_le G hα hp) hK
    (fun x y => by
      rw [sum_filter]
      refine le_trans ?_ ((hsum (univ.filter fun i => x ∈ S i ∧ y ∈ S i)).trans (hpair x y))
      simp)
    hXY ha hB t
  rw [← heisenberg_eq_conj hH, sub_zero] at hlr
  refine hlr.trans ?_
  rw [mul_assoc (2 * ‖a‖ * ‖B‖)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hC.le) ?_
    (sum_nonneg fun x _ => sum_nonneg fun y _ => decayWeight_nonneg G α p x y) (by positivity))
    (by positivity)
  calc ∑ x ∈ X, ∑ y ∈ Y, decayWeight G α p x y
      ≤ ∑ _x ∈ X, ∑ _y ∈ Y, exp (-(α * D)) / (1 + D : ℝ) ^ p := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        have h1 : (D : ℝ) ≤ G.dist x y := by exact_mod_cast hD x hx y hy
        unfold decayWeight
        gcongr
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- **Restriction of an evolution.**  Dropping terms at distance at least `D > 0` from an
observable changes its evolution by the time times their bounds and a decaying factor. -/
theorem norm_heisenberg_sub_restrict_le [DecidableEq ι] {I I' : Finset ι} (hII' : I ⊆ I') {X : Finset V} {a : A}
    (ha : a ∈ P X) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ i ∈ I', i ∉ I → ∀ x ∈ X, ∀ y ∈ S i, D ≤ G.dist x y) (t : ℝ) :
    ‖heisenberg (∑ i ∈ I', h i) t a - heisenberg (∑ i ∈ I, h i) t a‖ ≤
      |t| * (2 * ‖a‖ * (exp (2 * K * convConst G.growth p * |t|) / convConst G.growth p) *
        (X.card * (exp (-(α * D)) / (1 + D : ℝ) ^ p)) *
          ∑ i ∈ I' \ I, b i * (S i).card) := by
  classical
  have hC := convConst_pos G.growth_nonneg p
  have hsum : ∀ J : Finset ι, IsSelfAdjoint (∑ i ∈ J, h i) := fun J => by
    simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  refine norm_heisenberg_sub_le (hsum I') (hsum I) a t fun s hs => ?_
  rw [show ∑ i ∈ I', h i - ∑ i ∈ I, h i = ∑ i ∈ I' \ I, h i by
    rw [sub_eq_iff_eq_add, sum_sdiff hII'], sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [Finset.mem_sdiff] at hi
  rw [norm_sub_rev]
  refine (hP.norm_commutator_heisenberg_le G hmem hsa hb hα hp hK hpair I ha (hmem i) hD0
    (hD i hi.1 hi.2) s).trans ?_
  have he : exp (2 * K * convConst G.growth p * |s|) ≤ exp (2 * K * convConst G.growth p * |t|) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hs (by positivity))
  have hb0 : 0 ≤ b i := (norm_nonneg _).trans (hb i)
  calc 2 * ‖a‖ * ‖h i‖ * (exp (2 * K * convConst G.growth p * |s|) / convConst G.growth p) *
        (X.card * (S i).card * (exp (-(α * D)) / (1 + D : ℝ) ^ p))
      ≤ 2 * ‖a‖ * b i * (exp (2 * K * convConst G.growth p * |t|) / convConst G.growth p) *
        (X.card * (S i).card * (exp (-(α * D)) / (1 + D : ℝ) ^ p)) := by
          gcongr
          exact hb i
    _ = _ := by ring

end IsCommutingNet

end LatticeDynamics
