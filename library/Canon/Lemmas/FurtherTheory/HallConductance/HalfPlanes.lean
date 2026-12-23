/-
The Hall response of a gapped ground state of the plane does not depend on the cuts.
-/
import Canon.Lemmas.FurtherTheory.HallConductance.CutIndependence
import Canon.Lemmas.FurtherTheory.HallConductance.Strips
import Canon.Lemmas.LatticeDynamics.LimitPieces
import Canon.Lemmas.Quantum.Lattice.Weights

/-!
# The Hall response of two crossing cuts

Let `ψ` be a ground state with the gap inequality of bounded, charge-conserving terms of finite
range on the square lattice.  The double series of the Kubo formula converges absolutely for any
vertical and any horizontal cut, and its sum is the same for all of them: moving a cut adds the
response of a strip, which is that of its charge and vanishes, as the charges commute.

* `FurtherTheory.IsCut`: the regions at bounded distance from a half plane.
* `FurtherTheory.summable_kuboSummand_of_isCut`: convergence.
* `FurtherTheory.tsum_kuboSummand_eq_of_isCut`: independence of the cuts.
-/

open Filter Topology MeasureTheory
open Quantum.Lattice LatticeDynamics

namespace FurtherTheory

/-- The region `S` agrees with the half plane `0 ≤ x k` at the sites further than `w` from its
boundary line. -/
def IsCut (w : ℕ) (k : Fin 2) (S : Set (Fin 2 → ℤ)) : Prop :=
  ∀ x : Fin 2 → ℤ, w < (x k).natAbs → (x ∈ S ↔ 0 ≤ x k)

/-- A shifted half plane. -/
theorem isCut_halfPlane {a : ℤ} {w : ℕ} (ha : a.natAbs ≤ w) (k : Fin 2) :
    IsCut w k {x | a ≤ x k} := fun x hx => by
  show a ≤ x k ↔ 0 ≤ x k
  omega

/-- The intersection of two cuts. -/
theorem IsCut.inter {w : ℕ} {k : Fin 2} {S S' : Set (Fin 2 → ℤ)} (h : IsCut w k S)
    (h' : IsCut w k S') : IsCut w k (S ∩ S') := fun x hx => by
  rw [Set.mem_inter_iff, h x hx, h' x hx, and_self]

/-- The sup distance is at most a bound of all coordinates. -/
theorem supGeometry_dist_le {x y : Fin 2 → ℤ} {R : ℕ} (h : ∀ i, (x i - y i).natAbs ≤ R) :
    (supGeometry (Fin 2)).dist x y ≤ R := by
  simpa only [supGeometry, Finset.sup_le_iff] using fun i _ => h i

/-- A filter at a gap with stretched exponential decay. -/
theorem exists_isGapFilter_abs_le_exp {γ : ℝ} (hγ : 0 < γ) : ∃ (W : ℝ → ℝ) (K η : ℝ),
    IsGapFilter γ W ∧ 0 < η ∧ ∀ t, |W t| ≤ K * Real.exp (-(η * logDampedExponent |t|)) := by
  obtain ⟨W, -, hint, hfour, C, hC, c, hc, hdec⟩ :=
    Quantum.SpectralFlow.exists_inverting_weight_decay hγ
  have hexp : ∀ t, |W t| ≤ C * Real.exp (-(c * logDampedExponent |t|)) := fun t =>
    (hdec t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      rw [neg_mul, neg_div, mul_div_assoc]
      gcongr
      exact logDampedExponent_le_div_log_two_add (abs_nonneg t))) hC.le)
  refine ⟨fun t => -W t, C, c, ⟨hint.neg, fun n => ?_, fun ω hω => ?_⟩, hc, fun t => by
    rw [abs_neg]; exact hexp t⟩
  · obtain ⟨K, -, hK⟩ := exists_one_add_pow_mul_exp_neg_le n hc
    refine Asymptotics.IsBigO.of_bound (C * K) ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_ge_atTop 1)]
      with t ht
    rw [Real.norm_eq_abs] at ht
    have ht0 : 0 < |t| := one_pos.trans_le ht
    rw [norm_neg, Real.norm_eq_abs, norm_inv, norm_pow, Real.norm_eq_abs, abs_abs,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc |W t| * |t| ^ n ≤ C * Real.exp (-(c * logDampedExponent |t|)) * (1 + |t|) ^ n :=
          mul_le_mul (hexp t) (pow_le_pow_left₀ (abs_nonneg t)
            (le_add_of_nonneg_left zero_le_one) n) (by positivity) (by positivity)
      _ = C * ((1 + |t|) ^ n * Real.exp (-(c * logDampedExponent |t|))) := by ring
      _ ≤ C * K := by gcongr; exact hK _ (abs_nonneg t)
  · simp only [Complex.ofReal_neg, neg_mul, integral_neg, hfour ω hω, neg_div, neg_neg]

variable {d : (Fin 2 → ℤ) → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {R : ℕ}
  (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ R)
include hR

/-- The conserving terms with a current through a cut are near its boundary line. -/
theorem IsCut.natAbs_le {w : ℕ} {k : Fin 2} {S : Set (Fin 2 → ℤ)} (hS : IsCut w k S)
    (hι : IsQuasiLocalAlgebra d ι) {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}} {Z : Finset (Fin 2 → ℤ)}
    (hc : Commute (regionCharge hι Q Z) (ι Z (Φ Z))) (hne : boundaryCurrent hι Φ Q S Z ≠ 0)
    {x : Fin 2 → ℤ} (hx : x ∈ Z) : (x k).natAbs ≤ w + R := by
  have hΦ : Φ Z ≠ 0 := fun h => hne (by simp [boundaryCurrent, h])
  by_contra hlt
  have hside : ∀ y ∈ Z, (y ∈ S ↔ 0 ≤ x k) := fun y hy => by
    have h1 := hR Z hΦ x hx y hy k
    rw [hS y (by omega)]
    omega
  by_cases h0 : 0 ≤ x k
  · exact hne (boundaryCurrent_of_subset hι Φ Q (fun y hy => (hside y hy).2 h0) hc)
  · exact hne (boundaryCurrent_of_disjoint hι Φ Q fun y hy hyS => h0 ((hside y hy).1 hyS))

variable {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
  {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}} {q : ℝ} (hq : ∀ j, ‖Q j‖ ≤ q)
  {ψ : A →ₗ[ℂ] ℂ} (hψ : IsGroundState ι Φ ψ) {γ : ℝ} (hγ : 0 < γ)
  (hgap : ∀ (X : Finset (Fin 2 → ℤ)) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
    γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
  {W : ℝ → ℝ} (hW : IsGapFilter γ W)
include hM hq hψ hγ hgap hW

/-- The response of two terms decays with the fourth power of their distance, for every filter at
the gap. -/
theorem exists_norm_kuboSummand_le_inv_pow : ∃ C, 0 < C ∧ ∀ (S₁ S₂ : Set (Fin 2 → ℤ))
    (Z Z' : Finset (Fin 2 → ℤ)), ∀ x ∈ Z, ∀ y ∈ Z', ‖kuboSummand hτ ψ W Q S₁ S₂ (Z, Z')‖ ≤
      C * ((1 + (supGeometry (Fin 2)).dist x y : ℝ) ^ 4)⁻¹ := by
  have hR' := fun X hX x hx y hy => supGeometry_dist_le (hR X hX x hx y hy)
  obtain ⟨W₀, K, η, hW₀, hη, hdec⟩ := exists_isGapFilter_abs_le_exp hγ
  obtain ⟨C, hC, h⟩ := exists_norm_kuboSummand_le (G := supGeometry (Fin 2)) hR' hM hτ
    ((norm_nonneg _).trans (hq 0)) hq hψ.isState hW₀.integrable hη hdec 4
  refine ⟨C, hC, fun S₁ S₂ Z Z' x hx y hy => ?_⟩
  rw [kuboSummand_eq_of_gap (supGeometry (Fin 2)) 0 R hM hR' hψ hγ hgap hgap hW hW₀ hτ hτ]
  exact h S₁ S₂ Z Z' x hx y hy

variable (hQ : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z)))
  {k l : Fin 2} (hkl : k ≠ l) {w : ℕ} {S₁ S₂ : Set (Fin 2 → ℤ)}
include hQ hkl

/-- **Convergence.** The double series of the Kubo formula converges absolutely for a vertical and
a horizontal cut. -/
theorem summable_kuboSummand_of_isCut (h₁ : IsCut w k S₁) (h₂ : IsCut w l S₂) :
    Summable (kuboSummand hτ ψ W Q S₁ S₂) := by
  have hR' := fun X hX x hx y hy => supGeometry_dist_le (hR X hX x hx y hy)
  obtain ⟨C, hC, h⟩ := exists_norm_kuboSummand_le_inv_pow hR hM hτ hq hψ hγ hgap hW
  exact summable_kuboSummand hR' hτ Q (fun p => by positivity) h
    (summable_indicator_strips hkl (w + R) C) fun Z Z' hZ hZ' x hx y hy =>
      ⟨h₁.natAbs_le hR _ (hQ Z) hZ hx, h₂.natAbs_le hR _ (hQ Z') hZ' hy⟩

/-- A strip along one direction does not respond to a cut along the other. -/
theorem hasSum_kuboSummand_strip {T : Set (Fin 2 → ℤ)} (hT : ∀ x ∈ T, (x k).natAbs ≤ w)
    (h₂ : IsCut w l S₂) : HasSum (kuboSummand hτ ψ W Q T S₂) 0 := by
  have hR' := fun X hX x hx y hy => supGeometry_dist_le (hR X hX x hx y hy)
  obtain ⟨C, hC, h⟩ := exists_norm_kuboSummand_le_inv_pow hR hM hτ hq hψ hγ hgap hW
  refine hasSum_kuboSummand_zero hR' hM hτ Q hψ hγ hgap hW (fun p => by positivity) (fun x => ?_) h
    (summable_indicator_strips hkl (w + R) C) fun Z Z' hZ hZ' x hx y hy => ⟨?_, ?_⟩
  · exact ((isSummableWeight_inv_one_add_dist_pow (supGeometry (Fin 2)) (p := 4)
      le_rfl).summable x).mul_left C
  · obtain ⟨hΦ, z, hz, hzT⟩ := hZ
    have h1 := hR Z hΦ x hx z hz k
    have h2 := hT z hzT
    show (x k).natAbs ≤ w + R
    omega
  · exact h₂.natAbs_le hR _ (hQ Z') hZ' hy

/-- Cutting off a strip does not change the response. -/
theorem tsum_kuboSummand_inter {S₁' : Set (Fin 2 → ℤ)} (h₁ : IsCut w k S₁) (h₁' : IsCut w k S₁')
    (h₂ : IsCut w l S₂) :
    ∑' p, kuboSummand hτ ψ W Q S₁ S₂ p = ∑' p, kuboSummand hτ ψ W Q (S₁ ∩ S₁') S₂ p := by
  have hT := hasSum_kuboSummand_strip hR hM hτ hq hψ hγ hgap hW hQ hkl (T := S₁ \ S₁') (w := w)
    (fun x hx => by
      by_contra h
      exact hx.2 ((h₁' x (not_le.1 h)).2 ((h₁ x (not_le.1 h)).1 hx.1))) h₂
  have hI := (summable_kuboSummand_of_isCut hR hM hτ hq hψ hγ hgap hW hQ hkl (h₁.inter h₁')
    h₂).hasSum
  have h := (hI.add hT).tsum_eq
  rw [add_zero] at h
  rw [← h]
  refine tsum_congr fun p => ?_
  rw [← kuboSummand_union hτ Q hW.integrable Set.disjoint_sdiff_inter.symm, Set.inter_union_sdiff]

/-- **The response does not depend on the cuts.** All vertical and all horizontal cuts give the
same value. -/
theorem tsum_kuboSummand_eq_of_isCut {S₁' S₂' : Set (Fin 2 → ℤ)} (h₁ : IsCut w k S₁)
    (h₁' : IsCut w k S₁') (h₂ : IsCut w l S₂) (h₂' : IsCut w l S₂') :
    ∑' p, kuboSummand hτ ψ W Q S₁ S₂ p = ∑' p, kuboSummand hτ ψ W Q S₁' S₂' p := by
  have key : ∀ {k l : Fin 2}, k ≠ l → ∀ {S S' T : Set (Fin 2 → ℤ)}, IsCut w k S → IsCut w k S' →
      IsCut w l T → ∑' p, kuboSummand hτ ψ W Q S T p = ∑' p, kuboSummand hτ ψ W Q S' T p :=
    fun hkl S S' T h h' hT => by
      rw [tsum_kuboSummand_inter hR hM hτ hq hψ hγ hgap hW hQ hkl h h' hT, Set.inter_comm,
        tsum_kuboSummand_inter hR hM hτ hq hψ hγ hgap hW hQ hkl h' h hT]
  have hswap : ∀ S T : Set (Fin 2 → ℤ), ∑' p, kuboSummand hτ ψ W Q S T p =
      -∑' p, kuboSummand hτ ψ W Q T S p := fun S T => by
    rw [← tsum_neg, ← (Equiv.prodComm _ _).tsum_eq]
    exact tsum_congr fun p => by simp [kuboSummand, ← mul_neg]
  rw [key hkl h₁ h₁' h₂, hswap, key hkl.symm h₂ h₂' h₁', ← hswap]

omit hγ hgap hkl hψ in
/-- **Shifted half planes.** In a unique gapped ground state of bounded, charge-conserving terms of
finite range the series of the Kubo formula converges absolutely for the half planes `a ≤ x 0` and
`b ≤ x 1`, and its value does not depend on `a` and `b`. -/
theorem hasSum_kuboSummand_halfPlane (hψ : IsGappedGroundState ι Φ ψ γ) (a b : ℤ) :
    HasSum (kuboSummand hτ ψ W Q {x | a ≤ x 0} {x | b ≤ x 1})
      (∑' p, kuboSummand hτ ψ W Q {x | 0 ≤ x 0} {x | 0 ≤ x 1} p) := by
  have ha := isCut_halfPlane (le_max_left a.natAbs b.natAbs) 0
  have hb := isCut_halfPlane (le_max_right a.natAbs b.natAbs) 1
  have h0 := fun k => isCut_halfPlane (a := 0) (w := max a.natAbs b.natAbs) (Nat.zero_le _) k
  rw [tsum_kuboSummand_eq_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hψ.le_apply hW hQ
    zero_ne_one (h0 0) ha (h0 1) hb]
  exact (summable_kuboSummand_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hψ.le_apply hW hQ
    zero_ne_one ha hb).hasSum

end FurtherTheory
