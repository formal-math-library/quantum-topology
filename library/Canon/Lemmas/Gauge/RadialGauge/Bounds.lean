/-
Connections with bounded covariant derivatives of curvature have bounded derivatives in a radial
gauge, and so have the changes of gauge between two such forms.
-/
import Canon.Lemmas.Gauge.RadialGauge.Conjugation
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# All derivatives in the radial gauge

Let a connection form with skew-adjoint values be given on a ball about the origin, and bounds for
the iterated covariant derivatives of its curvature, level by level.  In the radial gauge all
derivatives of the form are bounded, by constants that depend only on these bounds and on the
radius.  A unitary valued function that carries one form with bounded derivatives to another has
bounded derivatives.  These are the uniform bounds behind the smooth convergence in Uhlenbeck's
compactness theorem.

## Main results

* `Gauge.RadialGauge.exists_gauge_bounded`: the radial gauge with its bounds.
* `Gauge.RadialGauge.exists_bound_gaugeChange`: the bounds on changes of gauge.
-/

open Set Metric Filter Topology Module
open scoped ContDiff

noncomputable section

universe u

namespace Gauge.RadialGauge

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {κ : Type*} [Fintype κ] (b : Basis κ ℝ E)

/-- A function that is smooth on an open set agrees near each compact ball in it with a smooth
function on the space. -/
theorem contDiff_bump_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : E}
    (χ : ContDiffBump c) {U : Set E} (hU : IsOpen U) (hχ : closedBall c χ.rOut ⊆ U) {g : E → V}
    (hg : ContDiffOn ℝ ∞ g U) : ContDiff ℝ ∞ fun y => χ y • g y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact χ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hy))
  · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hy (hχ h)] with z hz
    rw [image_eq_zero_of_notMem_tsupport (f := (χ : E → ℝ)) (by rwa [χ.tsupport_eq]), zero_smul]

/-- The bump function is one near the points inside its inner ball. -/
theorem bump_smul_eventuallyEq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c x : E}
    (χ : ContDiffBump c) (g : E → V) (hx : x ∈ ball c χ.rIn) :
    (fun y => χ y • g y) =ᶠ[𝓝 x] g := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

variable {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [StarRing 𝔸]
  [StarModule ℝ 𝔸] [CStarRing 𝔸]

/-- **The radial gauge with bounds.**  The family `T` holds the curvature on the level zero and
its covariant derivatives on the higher levels. -/
theorem exists_gauge_bounded (M : ℕ → ℝ) (R : ℝ) (ι : Type*) :
    ∃ C : ℕ → ℝ, ∀ (r : ℝ) (A : κ → E → 𝔸) (T : ι → E → 𝔸) (lev : ι → ℕ) (succ : ι → κ → ι)
      (root : κ → κ → ι), r ≤ R → (∀ e, ContDiffOn ℝ ∞ (A e) (ball 0 r)) →
      (∀ i, ContDiffOn ℝ ∞ (T i) (ball 0 r)) →
      (∀ e, ∀ x ∈ ball (0 : E) r, star (A e x) = -A e x) →
      (∀ i e, lev (succ i e) = lev i + 1) → (∀ p e, lev (root p e) = 0) →
      (∀ i e, ∀ x ∈ ball (0 : E) r,
        fderiv ℝ (T i) x (b e) + (A e x * T i x - T i x * A e x) = T (succ i e) x) →
      (∀ p e, ∀ x ∈ ball (0 : E) r, fderiv ℝ (A e) x (b p) - fderiv ℝ (A p) x (b e) +
        (A p x * A e x - A e x * A p x) = T (root p e) x) →
      (∀ i, ∀ x ∈ ball (0 : E) r, ‖T i x‖ ≤ M (lev i)) →
      ∃ u : E → 𝔸, ContDiffOn ℝ ∞ u (ball 0 r) ∧ (∀ x ∈ ball (0 : E) r, u x ∈ unitary 𝔸) ∧
        ∀ x ∈ ball (0 : E) r, u 0 = 1 ∧
          ∑ p, coordL b p x • transformed u (A p) (b p) x = 0 ∧
          ∀ e, ContDiffAt ℝ ∞ (transformed u (A e) (b e)) x ∧
            ∀ k, ‖iteratedFDeriv ℝ k (transformed u (A e) (b e)) x‖ ≤ C k := by
  set br : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
    ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip with hbr
  choose C hC using fun k => exists_bound_of_radial b (-br) M R ι k
  refine ⟨C, fun r A T lev succ root hr hA hT hskew hlev hroot heq hcurv hM => ?_⟩
  have hcomplete : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  set A' : E → E →L[ℝ] 𝔸 := fun x => ∑ e, (coordL b e).smulRight (A e x) with hA'
  have hA's : ContDiffOn ℝ ∞ A' (ball 0 r) := ContDiffOn.sum fun e _ =>
    (ContinuousLinearMap.smulRightL ℝ E 𝔸 (coordL b e)).contDiff.comp_contDiffOn (hA e)
  have hA'v : ∀ x v, A' x v = ∑ e, coordL b e v • A e x := fun x v => by simp [hA']
  obtain ⟨u, hu, huu, hrad⟩ := exists_unitary_radial hA's fun x hx v => by
    simp only [hA'v, star_sum, star_smul, star_trivial, hskew _ x hx, smul_neg,
      Finset.sum_neg_distrib]
  refine ⟨u, hu, huu, ?_⟩
  set a : κ → E → 𝔸 := fun e => transformed u (A e) (b e) with ha_def
  set T' : ι → E → 𝔸 := fun i => conj u (T i) with hT'_def
  have hus : ContDiffOn ℝ ∞ (fun y => star (u y)) (ball 0 r) :=
    (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp_contDiffOn hu
  have ha : ∀ e, ContDiffOn ℝ ∞ (a e) (ball 0 r) := fun e => ((hus.mul (hA e)).mul hu).add
    (hus.mul ((hu.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const))
  have hT' : ∀ i, ContDiffOn ℝ ∞ (T' i) (ball 0 r) := fun i => (hus.mul (hT i)).mul hu
  have hd : ∀ (g : E → 𝔸), ContDiffOn ℝ ∞ g (ball 0 r) → ∀ y ∈ ball (0 : E) r,
      DifferentiableAt ℝ g y := fun g hg y hy =>
    (hg.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have heq' : ∀ i e, ∀ y ∈ ball (0 : E) r,
      fderiv ℝ (T' i) y (b e) = T' (succ i e) y + (-br) (a e y) (T' i y) := fun i e y hy => by
    have h := fderiv_conj_add_bracket (A := A e) isOpen_ball (hd u hu y hy) (hd _ (hT i) y hy)
      huu hy (b e)
    rw [show conj u (fun z => fderiv ℝ (T i) z (b e) + (A e z * T i z - T i z * A e z)) y =
      T' (succ i e) y by simp only [hT'_def, conj, heq i e y hy]] at h
    rw [← h]
    simp [hbr, hT'_def, ha_def]
    abel
  have hcurv' : ∀ p e, ∀ y ∈ ball (0 : E) r,
      T' (root p e) y = fderiv ℝ (a e) y (b p) - fderiv ℝ (a p) y (b e) + br (a p y) (a e y) :=
    fun p e y hy => by
      have h := curvature_transformed (A := A p) (B := A e) isOpen_ball
        (hu.of_le (WithTop.coe_le_coe.2 le_top)) (hd _ (hA p) y hy) (hd _ (hA e) y hy) huu hy
        (b p) (b e)
      simp only [conj, hcurv p e y hy] at h
      simp only [hbr, hT'_def, ha_def, conj, ← h]
      simp
  have hrad' : ∀ y ∈ ball (0 : E) r, ∑ p, coordL b p y • a p y = 0 := fun y hy => by
    have h1 : fderiv ℝ u y y = ∑ p, coordL b p y • fderiv ℝ u y (b p) := by
      conv_lhs => rw [show y = ∑ p, coordL b p y • b p from (b.sum_repr y).symm, map_sum]
      simp [coordL]
    have h2 := (hrad y hy).2
    rw [hA'v, h1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib] at h2
    simpa [ha_def, transformed, smul_add, mul_smul_comm, smul_mul_assoc] using h2
  have hM' : ∀ i, ∀ y ∈ ball (0 : E) r, ‖T' i y‖ ≤ M (lev i) := fun i y hy => by
    refine le_of_eq_of_le ?_ (hM i y hy)
    rw [hT'_def]
    simp only [conj, CStarRing.norm_mul_mem_unitary _ (huu y hy),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (huu y hy))]
  intro x hx
  refine ⟨(hrad x hx).1, hrad' x hx,
    fun e => ⟨(ha e).contDiffAt (isOpen_ball.mem_nhds hx), fun k => ?_⟩⟩
  have hxr := mem_ball_zero_iff.1 hx
  set r' := (‖x‖ + r) / 2 with hr'
  have hx' : x ∈ ball (0 : E) r' := mem_ball_zero_iff.2 (by rw [hr']; linarith)
  let χ : ContDiffBump (0 : E) := ⟨r', (r' + r) / 2, by
    rw [hr']; linarith [norm_nonneg x], by rw [hr']; linarith⟩
  have hχ : closedBall (0 : E) χ.rOut ⊆ ball 0 r :=
    closedBall_subset_ball (show (r' + r) / 2 < r by rw [hr']; linarith)
  have hsub : ball (0 : E) r' ⊆ ball 0 r := ball_subset_ball (by rw [hr']; linarith)
  have hcut : ∀ (g : E → 𝔸), ∀ y ∈ ball (0 : E) r', (fun z => χ z • g z) =ᶠ[𝓝 y] g :=
    fun g y hy => bump_smul_eventuallyEq χ g hy
  rw [show transformed u (A e) (b e) = a e from rfl,
    ← ((hcut (a e) x hx').iteratedFDeriv ℝ k).eq_of_nhds]
  refine hC k r' (fun i y => χ y • T' i y) (fun e y => χ y • a e y) lev succ root
    (by rw [hr']; linarith) (fun i => contDiff_bump_smul χ isOpen_ball hχ (hT' i))
    (fun e => contDiff_bump_smul χ isOpen_ball hχ (ha e)) hlev hroot
    (fun i e y hy => ?_) (fun e y hy => ?_) (fun i y hy => ?_) e k le_rfl x hx'
  · simp only [(hcut _ y hy).fderiv_eq, (hcut _ y hy).eq_of_nhds, heq' i e y (hsub hy)]
  · simp only [(hcut _ y hy).eq_of_nhds]
    refine (eq_radialIntegral_of_radial b br (R := r')
      (fun e => (ha e).mono hsub) (fun z hz => hrad' z (hsub hz))
      (F := fun p e => T' (root p e)) (fun p e => ((hT' _).mono hsub).continuousOn)
      (fun p e z hz => hcurv' p e z (hsub hz)) e hy).trans ?_
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [(hcut _ (t • y) (smul_mem_ball hy ht)).eq_of_nhds]
  · simp only [(hcut _ y hy).eq_of_nhds]
    exact hM' i y (hsub hy)

omit [FiniteDimensional ℝ 𝔸] [StarModule ℝ 𝔸] in
/-- **Changes of gauge have bounded derivatives.**  If `∂ₑ g = g a'ₑ - aₑ g` for a unitary valued
`g`, bounds on the derivatives of order less than `k` of the two forms bound those of `g` up to
order `k`. -/
theorem exists_bound_gaugeChange [Nontrivial 𝔸] (B : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ (U : Set E) (g : E → 𝔸) (a a' : κ → E → 𝔸), IsOpen U → ContDiffOn ℝ ∞ g U →
      (∀ e, ContDiffOn ℝ ∞ (a e) U) → (∀ e, ContDiffOn ℝ ∞ (a' e) U) →
      (∀ x ∈ U, g x ∈ unitary 𝔸) →
      (∀ e, ∀ x ∈ U, fderiv ℝ g x (b e) = g x * a' e x - a e x * g x) →
      (∀ e, ∀ l < k, ∀ x ∈ U, ‖iteratedFDeriv ℝ l (a e) x‖ ≤ B ∧
        ‖iteratedFDeriv ℝ l (a' e) x‖ ≤ B) →
      ∀ l ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ l g x‖ ≤ C := by
  set β : 𝔸 × 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
    (ContinuousLinearMap.mul ℝ 𝔸).flip.comp (ContinuousLinearMap.snd ℝ 𝔸 𝔸) -
      (ContinuousLinearMap.mul ℝ 𝔸).comp (ContinuousLinearMap.fst ℝ 𝔸 𝔸) with hβ
  obtain ⟨C, hC⟩ := exists_bound_of_fderiv_eq b β (fun _ => 1) B ℕ k 0
  refine ⟨C, fun U g a a' hU hg ha ha' hgu heq hB l hl x hx => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  let χ : ContDiffBump x := ⟨ε / 2, ε, by linarith, by linarith⟩
  have hsub : ball x (ε / 2) ⊆ U := fun y hy => hball (mem_closedBall.2 (by
    rw [mem_ball] at hy; linarith))
  have hcut : ∀ (f : E → 𝔸), ∀ y ∈ ball x (ε / 2), (fun z => χ z • f z) =ᶠ[𝓝 y] f :=
    fun f y hy => bump_smul_eventuallyEq χ f hy
  have hxb : x ∈ ball x (ε / 2) := mem_ball_self (by linarith)
  rw [← ((hcut g x hxb).iteratedFDeriv ℝ l).eq_of_nhds]
  refine hC (ball x (ε / 2)) (fun i y => if i = 0 then χ y • g y else 0)
    (fun e y => (χ y • a e y, χ y • a' e y)) id (fun i _ => i + 1) isOpen_ball (fun i => ?_)
    (fun e => (contDiff_bump_smul χ hU hball (ha e)).prodMk (contDiff_bump_smul χ hU hball (ha' e)))
    (fun _ _ => rfl) (fun i e y hy => ?_) (fun i y hy => ?_) (fun e m hm y hy => ?_) 0 rfl l hl x hxb
  · rcases eq_or_ne i 0 with rfl | hi
    · simpa using contDiff_bump_smul χ hU hball hg
    · simpa [hi] using contDiff_const
  · rcases eq_or_ne i 0 with rfl | hi
    · simp only [↓reduceIte, zero_add, one_ne_zero, (hcut _ y hy).fderiv_eq,
        (hcut _ y hy).eq_of_nhds, heq e y (hsub hy)]
      simp [hβ]
    · simp [hi]
  · rcases eq_or_ne i 0 with rfl | hi
    · simp only [↓reduceIte, (hcut _ y hy).eq_of_nhds]
      exact (CStarRing.norm_of_mem_unitary (hgu y (hsub hy))).le
    · simp [hi]
  · obtain ⟨h1, h2⟩ := hB e m hm y (hsub hy)
    rw [← ((hcut _ y hy).iteratedFDeriv ℝ m).eq_of_nhds] at h1 h2
    rw [iteratedFDeriv_prodMk (contDiff_bump_smul χ hU hball (ha e)).contDiffAt
      (contDiff_bump_smul χ hU hball (ha' e)).contDiffAt (by exact_mod_cast le_top)]
    rw [ContinuousMultilinearMap.opNorm_prod]
    exact max_le h1 h2

end Gauge.RadialGauge
