/-
A connection form with bounded covariant derivatives of curvature extends over a puncture.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic
import Canon.Lemmas.Gauge.RemovableSingularity.AxialGauge
import Canon.Lemmas.Gauge.RemovableSingularity.LineExtension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The extension of a connection form over a puncture

Let a connection form on a punctured ball of `ℝ⁴` have bounded covariant derivatives of curvature
of every order.  On a cube without the half axis `x₀ = x₁ = x₂ = 0 ≤ x₃` the axial gauge from a
slice below the origin has all derivatives bounded, so the form extends smoothly over the axis.
The change of gauge then has bounded derivatives about every other point of the axis, so it
extends over the axis away from the origin.

## Main results

* `Gauge.RemovableSingularity.exists_gauge_extends`: the gauge and the extended form.
-/

open Set Metric Filter Topology Module
open Gauge.RadialGauge Gauge.CurvatureEstimates
open scoped ContDiff

noncomputable section

namespace Gauge.RemovableSingularity

/-- The vectors on the last axis of `ℝ⁴`. -/
theorem mem_span_basisVec_three {x : Space 4} :
    x ∈ Submodule.span ℝ {basisVec (3 : Fin 4)} ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  refine Submodule.mem_span_singleton.trans ⟨?_, fun h => ⟨x 3, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    simp
  · ext i
    fin_cases i <;> simp [h.1, h.2.1, h.2.2]

/-- An axis with a further vector does not span `ℝ⁴`. -/
theorem span_basisVec_sup_span_ne_top (i : Fin 4) (x : Space 4) :
    Submodule.span ℝ {basisVec i} ⊔ Submodule.span ℝ {x} ≠ ⊤ := by
  classical
  intro h
  rw [← Submodule.span_union, singleton_union,
    show ({basisVec i, x} : Set (Space 4)) = (({basisVec i, x} : Finset (Space 4)) : Set (Space 4))
      by simp] at h
  have h1 := finrank_span_finset_le_card (R := ℝ) ({basisVec i, x} : Finset (Space 4))
  rw [Set.finrank, h, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h1
  linarith [Finset.card_le_two (a := basisVec i) (b := x)]

/-- **The extension over a puncture.**  The family `T` holds the curvature of the skew-adjoint
form `A` on the level zero and its covariant derivatives on the higher levels, all bounded level
by level.  In a suitable gauge the form extends smoothly over the puncture; the gauge is unitary
and keeps the value of a function that the form annihilates. -/
theorem exists_gauge_extends {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [StarRing 𝔸] [StarModule ℝ 𝔸] [CStarRing 𝔸] [Nontrivial 𝔸] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : 𝔸 → F} (hφ : Differentiable ℝ φ) {r : ℝ}
    (hr : 0 < r) {A : Fin 4 → Space 4 → 𝔸} {ι : Type*} {T : ι → Space 4 → 𝔸} {lev : ι → ℕ}
    {succ : ι → Fin 4 → ι} {root : Fin 4 → Fin 4 → ι} {M : ℕ → ℝ}
    (hA : ∀ e, ContDiffOn ℝ ∞ (A e) (ball 0 r \ {0}))
    (hskew : ∀ e, ∀ x ∈ ball (0 : Space 4) r \ {0}, star (A e x) = -A e x)
    (hinv : ∀ e, ∀ x ∈ ball (0 : Space 4) r \ {0}, ∀ g, fderiv ℝ φ g (A e x * g) = 0)
    (hT : ∀ i, ContDiffOn ℝ ∞ (T i) (ball 0 r \ {0}))
    (hlev : ∀ i e, lev (succ i e) = lev i + 1) (hroot : ∀ p e, lev (root p e) = 0)
    (heq : ∀ i e, ∀ x ∈ ball (0 : Space 4) r \ {0}, fderiv ℝ (T i) x (basisVec e) +
      (A e x * T i x - T i x * A e x) = T (succ i e) x)
    (hcurv : ∀ p e, ∀ x ∈ ball (0 : Space 4) r \ {0},
      fderiv ℝ (A e) x (basisVec p) - fderiv ℝ (A p) x (basisVec e) +
        (A p x * A e x - A e x * A p x) = T (root p e) x)
    (hM : ∀ i, ∀ x ∈ ball (0 : Space 4) r \ {0}, ‖T i x‖ ≤ M (lev i)) :
    ∃ δ > 0, δ < r ∧ ∃ (u : Space 4 → 𝔸) (a' : Fin 4 → Space 4 → 𝔸),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧
      (∀ x ∈ ball (0 : Space 4) δ \ {0}, u x ∈ unitary 𝔸 ∧ φ (u x) = φ 1) ∧
      (∀ e, ContDiffOn ℝ ∞ (a' e) (ball 0 δ)) ∧
      ∀ e, ∀ x ∈ ball (0 : Space 4) δ \ {0}, transformed u (A e) (basisVec e) x = a' e x := by
  classical
  have hcomplete : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  set b : Basis (Fin 4) ℝ (Space 4) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis with hbdef
  have hb : ∀ p, b p = basisVec p := fun p => by simp [hbdef]
  set c : ℝ := r / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set s : ℝ := 3 * c / 4 with hs
  set e₃ : Space 4 := basisVec 3 with he₃
  set Q : ℝ → Set (Space 4) := fun t => {x | ∀ i, |x i| < t} with hQ
  set H : Set (Space 4) := {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ 0 ≤ x 3} with hH
  set W : Set (Space 4) := ball 0 r \ {0} with hW
  set axis : Submodule ℝ (Space 4) := Submodule.span ℝ {e₃} with haxis
  have hQo : ∀ t, IsOpen (Q t) := fun t => by
    simp only [hQ, ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const
  have hHc : IsClosed H :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
        ((isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const).inter
          (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 3))))
  have hQr : ∀ x : Space 4, (∀ i, |x i| ≤ c) → ‖x‖ < r := fun x hx => by
    have h1 : ‖x‖ ^ 2 ≤ (2 * c) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (b := ∑ _i : Fin 4, c ^ 2) (by simp; ring)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    have h2 := pow_le_pow_iff_left₀ (norm_nonneg x) (by linarith) two_ne_zero |>.1 h1
    rw [hc] at h2
    linarith
  set D : ℝ → Set (Space 4) := fun t => Q t \ H with hD
  have hDo : ∀ t, IsOpen (D t) := fun t => (hQo t).sdiff hHc
  have hDW : ∀ t ≤ c, D t ⊆ W := fun t ht x hx =>
    ⟨mem_ball_zero_iff.2 (hQr x fun i => (hx.1 i).le.trans ht),
      fun h => hx.2 (by simp [hH, mem_singleton_iff.1 h])⟩
  have hDsub : D s ⊆ D c := fun x hx => ⟨fun i => (hx.1 i).trans (by rw [hs]; linarith), hx.2⟩
  set ℓ : Space 4 →L[ℝ] ℝ := EuclideanSpace.proj 3 with hℓdef
  have hℓ : ℓ e₃ = 1 := by simp [hℓdef, he₃]
  have hseg : ∀ t, c / 2 < t → ∀ x ∈ D t, ∀ τ ∈ uIcc (-(c / 2)) (ℓ x),
      x + (τ - ℓ x) • e₃ ∈ D t := by
    intro t ht x hx τ hτ
    have hyi : ∀ i, (x + (τ - ℓ x) • e₃) i = if i = 3 then τ else x i := fun i => by
      rcases eq_or_ne i 3 with rfl | hi <;> simp [*]
    refine ⟨fun i => ?_, fun hy => hx.2 ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hyi]
      split_ifs
      · have h3 : |x 3| < t := hx.1 3
        rw [abs_lt] at h3 ⊢
        rcases mem_uIcc.1 hτ with h | h <;> simp only [hℓdef, EuclideanSpace.coe_proj] at h <;>
          constructor <;> linarith
      · exact hx.1 i
    · simpa [hyi] using hy.1
    · simpa [hyi] using hy.2.1
    · simpa [hyi] using hy.2.2.1
    · have h3 : 0 ≤ τ := by simpa [hyi] using hy.2.2.2
      rcases mem_uIcc.1 hτ with h | h <;> simp only [hℓdef, EuclideanSpace.coe_proj] at h <;>
        linarith
  have hcs : c / 2 < s := by rw [hs]; linarith
  obtain ⟨u, hu, hud, hu1⟩ := exists_verticalTransport (hDo c) hℓ (hseg c (by linarith))
    ((hA 3).mono (hDW c le_rfl))
  have hdiff : ∀ {g : Space 4 → 𝔸} {U : Set (Space 4)}, IsOpen U → ContDiffOn ℝ ∞ g U →
      ∀ y ∈ U, DifferentiableAt ℝ g y := fun hU hg y hy =>
    (hg.differentiableOn (by simp) y hy).differentiableAt (hU.mem_nhds hy)
  have hudiff := hdiff (hDo c) hu
  -- the invariants
  have hstar : ∀ y ∈ D c, star (u y) * u y = 1 := fun y hy => by
    have hφd : ∀ g v : 𝔸,
        fderiv ℝ (fun g : 𝔸 => star g * g) g v = star g * v + star v * g := fun g v => by
      rw [fderiv_mul_apply differentiableAt_id.star differentiableAt_id, fderiv_star]
      simp
    simpa using apply_eq_of_invariant (φ := fun g : 𝔸 => star g * g) hℓ (hseg c (by linarith))
      hudiff hud hu1 (differentiable_id.star.mul differentiable_id)
      (fun z hz => by
        rw [hφd, star_mul, hskew 3 z (hDW c le_rfl hz)]
        noncomm_ring) hy
  have hunit : ∀ y ∈ D c, u y ∈ unitary 𝔸 := fun y hy => by
    refine Unitary.mem_iff.2 ⟨hstar y hy, ?_⟩
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := LinearMap.mulLeft ℝ (u y))
      (fun p q hpq => by simpa [← mul_assoc, hstar y hy] using congrArg (star (u y) * ·) hpq) 1
    simp only [LinearMap.mulLeft_apply] at hz
    rwa [show star (u y) = z by
      rw [← mul_one (star (u y)), ← hz, ← mul_assoc, hstar y hy, one_mul]]
  have hφu : ∀ y ∈ D c, φ (u y) = φ 1 := fun y hy =>
    apply_eq_of_invariant hℓ (hseg c (by linarith)) hudiff hud hu1 hφ
      (fun z hz => hinv 3 z (hDW c le_rfl hz) _) hy
  -- the form in the axial gauge
  set a : Fin 4 → Space 4 → 𝔸 := fun e => transformed u (A e) (basisVec e) with ha_def
  set T' : ι → Space 4 → 𝔸 := fun i => conj u (T i) with hT'_def
  have hus : ContDiffOn ℝ ∞ (fun y => star (u y)) (D c) :=
    (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp_contDiffOn hu
  have ha : ∀ e, ContDiffOn ℝ ∞ (a e) (D c) := fun e =>
    ((hus.mul ((hA e).mono (hDW c le_rfl))).mul hu).add
      (hus.mul ((hu.fderiv_of_isOpen (hDo c) (by simp)).clm_apply contDiffOn_const))
  have hT' : ∀ i, ContDiffOn ℝ ∞ (T' i) (D c) := fun i =>
    (hus.mul ((hT i).mono (hDW c le_rfl))).mul hu
  have hWo : IsOpen W := isOpen_ball.sdiff isClosed_singleton
  have ha3 : ∀ y ∈ D c, a 3 y = 0 := fun y hy => by
    simp only [ha_def, transformed, ← he₃, hud y hy]
    noncomm_ring
  set br : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
    ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip with hbr
  have heq' : ∀ i e, ∀ y ∈ D s,
      fderiv ℝ (T' i) y (b e) = T' (succ i e) y + (-br) (a e y) (T' i y) := fun i e y hy => by
    have hy' := hDsub hy
    have h := fderiv_conj_add_bracket (A := A e) (hDo c) (hudiff y hy')
      (hdiff hWo (hT i) y (hDW c le_rfl hy')) hunit hy' (basisVec e)
    rw [show conj u (fun z => fderiv ℝ (T i) z (basisVec e) + (A e z * T i z - T i z * A e z)) y =
      T' (succ i e) y by simp only [hT'_def, conj, heq i e y (hDW c le_rfl hy')]] at h
    rw [hb, ← h]
    simp [hbr, hT'_def, ha_def]
    abel
  have hvert : ∀ p, ∀ y ∈ D s, fderiv ℝ (a p) y e₃ = T' (root 3 p) y := fun p y hy => by
    have hy' := hDsub hy
    have hyW := hDW c le_rfl hy'
    have h := curvature_transformed (A := A 3) (B := A p) (hDo c)
      (hu.of_le (WithTop.coe_le_coe.2 le_top)) (hdiff hWo (hA 3) y hyW) (hdiff hWo (hA p) y hyW)
      hunit hy' e₃ (basisVec p)
    simp only [conj, he₃, hcurv 3 p y hyW] at h
    have h0 : fderiv ℝ (a 3) y = 0 := by
      rw [(eventuallyEq_of_mem ((hDo c).mem_nhds hy') ha3).fderiv_eq, fderiv_const_apply]
    simp only [ha_def] at h0 ha3
    simp only [ha_def, hT'_def, conj, he₃, ← h, h0, ha3 y hy']
    simp
  have hM' : ∀ i, ∀ y ∈ D s, ‖T' i y‖ ≤ M (lev i) := fun i y hy => by
    have hy' := hDsub hy
    refine le_of_eq_of_le ?_ (hM i y (hDW c le_rfl hy'))
    simp only [hT'_def, conj, CStarRing.norm_mul_mem_unitary _ (hunit y hy'),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hunit y hy'))]
  set K : Set (Space 4) := {x | (∀ i, |x i| ≤ s) ∧ x 3 = -(c / 2)} with hKdef
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Space 4) r).of_isClosed_subset ?_ fun x hx =>
      mem_closedBall_zero_iff.2 (hQr x fun i => (hx.1 i).trans (by rw [hs]; linarith)).le
    simp only [hKdef, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i =>
      isClosed_le (PiLp.continuous_apply 2 _ i).abs continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 _ 3) continuous_const)
  have hKD : K ⊆ D c := fun x hx => ⟨fun i => (hx.1 i).trans_lt (by rw [hs]; linarith),
    fun h => by have := h.2.2.2; rw [hx.2] at this; linarith⟩
  have hstart : ∀ x ∈ D s, x + (-(c / 2) - ℓ x) • e₃ ∈ K := fun x hx => by
    refine ⟨fun i => ((hseg s hcs x hx _ left_mem_uIcc).1 i).le, ?_⟩
    simp [hℓdef, he₃]
  have hlen : ∀ x ∈ D s, |ℓ x - -(c / 2)| ≤ 2 * c := fun x hx => by
    have := abs_lt.1 (hx.1 3)
    simp only [hℓdef, EuclideanSpace.coe_proj]
    rw [abs_le]
    constructor <;> linarith
  have hbound : ∀ k, ∃ C, ∀ p, ∀ m < k, ∀ x ∈ D s, ‖iteratedFDeriv ℝ m (a p) x‖ ≤ C :=
    exists_bound_of_vertical b (-br) (hDo c) (hDo s) hDsub hK hKD (hseg s hcs) hstart hlen ha hT'
      hlev (fun p => hroot 3 p) heq' hvert hM'
  -- the extension of the form
  have hax : IsClosed (axis : Set (Space 4)) := Submodule.closed_of_finiteDimensional _
  have hnt := fun x : Space 4 => span_basisVec_sup_span_ne_top 3 x
  have hQconv : Convex ℝ (Q s) := by
    simp only [hQ, ofPred_forall]
    exact convex_iInter fun i => by
      have hset : {z : Space 4 | |z i| < s} =
          (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).toLinearMap ⁻¹' Ioo (-s) s := by
        ext z
        simp [abs_lt]
      rw [hset]
      exact (convex_Ioo (-s) s).linear_preimage _
  set U : Set (Space 4) := Q s \ (axis : Set (Space 4)) with hU
  have hUD : U ⊆ D s := fun x hx =>
    ⟨hx.1, fun h => hx.2 (mem_span_basisVec_three.2 ⟨h.1, h.2.1, h.2.2.1⟩)⟩
  have hext : ∀ e, ∃ g : Space 4 → 𝔸, ContDiffOn ℝ ∞ g (Q s) ∧ EqOn g (a e) U := fun e =>
    exists_contDiffOn_extension hnt hax (hQo s) hQconv
      ((ha e).mono (hUD.trans hDsub)) fun n => by
        obtain ⟨C, hC⟩ := hbound (n + 1)
        exact ⟨C, fun x hx => hC e n (Nat.lt_succ_self n) x (hUD hx)⟩
  choose g hg hgU using hext
  -- the extension of the change of gauge
  have hcl : Q s ⊆ closure U := fun x hx =>
    (dense_compl_subspace hnt).open_subset_closure_inter (hQo s) hx
  set v : Space 4 → 𝔸 := extendFrom U u with hv
  have hQW : Q s \ {0} ⊆ W := fun x hx =>
    ⟨mem_ball_zero_iff.2 (hQr x fun i => (hx.1 i).le.trans (by rw [hs]; linarith)), hx.2⟩
  have hloc : ∀ y ∈ Q s \ {0}, ContDiffAt ℝ ∞ v y ∧ v y ∈ unitary 𝔸 ∧ φ (v y) = φ 1 := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((hQo s).sdiff isClosed_singleton).mem_nhds hy)
    set O : Set (Space 4) := ball y ε \ (axis : Set (Space 4))
    have hOU : O ⊆ U := fun z hz => ⟨(hball (ball_subset_closedBall hz.1)).1, hz.2⟩
    have hOo : IsOpen O := isOpen_ball.sdiff hax
    have hcoef : ∀ e (m : ℕ), ∃ B, ∀ z ∈ O,
        ‖iteratedFDeriv ℝ m (A e) z‖ ≤ B ∧ ‖iteratedFDeriv ℝ m (g e) z‖ ≤ B := by
      intro e m
      obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall y ε).exists_bound_of_continuousOn
        (f := iteratedFDeriv ℝ m (A e)) fun z hz => (((hA e).contDiffAt (hWo.mem_nhds
          (hQW (hball hz)))).differentiableAt_iteratedFDeriv
            (by exact_mod_cast WithTop.coe_lt_top _)).continuousAt.continuousWithinAt
      obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall y ε).exists_bound_of_continuousOn
        (f := iteratedFDeriv ℝ m (g e)) fun z hz => (((hg e).contDiffAt ((hQo s).mem_nhds
          (hball hz).1)).differentiableAt_iteratedFDeriv
            (by exact_mod_cast WithTop.coe_lt_top _)).continuousAt.continuousWithinAt
      exact ⟨max B₁ B₂, fun z hz => ⟨(hB₁ z (ball_subset_closedBall hz.1)).trans (le_max_left _ _),
        (hB₂ z (ball_subset_closedBall hz.1)).trans (le_max_right _ _)⟩⟩
    choose B hB using hcoef
    obtain ⟨h, hh, hhu⟩ := exists_contDiffOn_extension hnt hax isOpen_ball (convex_ball y ε)
      (f := u) (hu.mono (hOU.trans (hUD.trans hDsub))) fun n => by
        obtain ⟨C, hC⟩ := exists_bound_gaugeChange (𝔸 := 𝔸) b
          (∑ e, ∑ m ∈ Finset.range (n + 1), |B e m|) n
        refine ⟨C, fun x hx => hC O u A g hOo (hu.mono (hOU.trans (hUD.trans hDsub)))
          (fun e => (hA e).mono fun z hz => hQW (hball (ball_subset_closedBall hz.1)))
          (fun e => (hg e).mono (hOU.trans sdiff_subset))
          (fun z hz => hunit z (hDsub (hUD (hOU hz)))) (fun e z hz => ?_)
          (fun e l hl z hz => ?_) n le_rfl x hx⟩
        · rw [hb, hgU e (hOU hz)]
          simp only [ha_def, transformed, mul_add, ← mul_assoc,
            (Unitary.mem_iff.1 (hunit z (hDsub (hUD (hOU hz))))).2, one_mul]
          abel
        · have hle : B e l ≤ ∑ e, ∑ m ∈ Finset.range (n + 1), |B e m| :=
            (le_abs_self _).trans ((Finset.single_le_sum (f := fun m => |B e m|)
              (fun m _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_lt hl))).trans
              (Finset.single_le_sum (f := fun e => ∑ m ∈ Finset.range (n + 1), |B e m|)
                (fun e _ => Finset.sum_nonneg fun m _ => abs_nonneg _) (Finset.mem_univ e)))
          exact ⟨(hB e l z hz).1.trans hle, (hB e l z hz).2.trans hle⟩
    have htend : ∀ z ∈ ball y ε, Tendsto u (𝓝[U] z) (𝓝 (h z)) := fun z hz => by
      refine Tendsto.congr' ?_
        ((hh.contDiffAt (isOpen_ball.mem_nhds hz)).continuousAt.continuousWithinAt (s := U))
      filter_upwards [inter_mem_nhdsWithin U (isOpen_ball.mem_nhds hz)] with w hw
      exact hhu ⟨hw.2, hw.1.2⟩
    have hveq : ∀ z ∈ ball y ε, v z = h z := fun z hz =>
      extendFrom_eq (hcl (hball (ball_subset_closedBall hz)).1) (htend z hz)
    refine ⟨(hh.contDiffAt (ball_mem_nhds y hε)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (ball_mem_nhds y hε) hveq), ?_⟩
    have hne : (𝓝[U] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hy.1)
    have hmem : ∀ᶠ z in 𝓝[U] y,
        u z ∈ {z : 𝔸 | star z * z = 1 ∧ z * star z = 1 ∧ φ z = φ 1} :=
      eventually_nhdsWithin_of_forall fun z hz => ⟨hstar z (hDsub (hUD hz)),
        (Unitary.mem_iff.1 (hunit z (hDsub (hUD hz)))).2, hφu z (hDsub (hUD hz))⟩
    have hclosed : IsClosed {z : 𝔸 | star z * z = 1 ∧ z * star z = 1 ∧ φ z = φ 1} :=
      (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
        ((isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
          (isClosed_eq hφ.continuous continuous_const))
    obtain ⟨h1, h2, h3⟩ := hclosed.mem_of_tendsto (htend y (mem_ball_self hε)) hmem
    rw [hveq y (mem_ball_self hε)]
    exact ⟨Unitary.mem_iff.2 ⟨h1, h2⟩, h3⟩
  have hQ'o : IsOpen (Q s \ {0}) := (hQo s).sdiff isClosed_singleton
  have hv' : ContDiffOn ℝ ∞ v (Q s \ {0}) := fun y hy => (hloc y hy).1.contDiffWithinAt
  have hUo : IsOpen U := (hQo s).sdiff hax
  have hvU : EqOn v u U := fun z hz => extendFrom_eq (subset_closure hz)
    (hudiff z (hDsub (hUD hz))).continuousAt.continuousWithinAt
  have hU0 : U ⊆ Q s \ {0} := fun z hz =>
    ⟨hz.1, fun h => hz.2 (by rw [mem_singleton_iff.1 h]; exact axis.zero_mem)⟩
  have hagree : ∀ e, EqOn (transformed v (A e) (basisVec e)) (g e) (Q s \ {0}) := fun e => by
    refine EqOn.of_subset_closure (s := U) (fun z hz => ?_) ?_
      ((hg e).continuousOn.mono sdiff_subset) hU0 (sdiff_subset.trans hcl)
    · rw [hgU e hz]
      simp only [ha_def, transformed, hvU hz,
        (eventuallyEq_of_mem (hUo.mem_nhds hz) hvU).fderiv_eq]
    · have hvs : ContDiffOn ℝ ∞ (fun z => star (v z)) (Q s \ {0}) :=
        (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.comp_contDiffOn hv'
      exact (((hvs.mul ((hA e).mono hQW)).mul hv').add (hvs.mul
        ((hv'.fderiv_of_isOpen hQ'o (by simp)).clm_apply contDiffOn_const))).continuousOn
  have hδ : ball (0 : Space 4) s ⊆ Q s := fun z hz i =>
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le z i)).trans_lt (mem_ball_zero_iff.1 hz)
  refine ⟨s, by linarith, by rw [hs, hc]; linarith, v, g, hv'.mono (sdiff_subset_sdiff_left hδ),
    fun x hx => (hloc x ⟨hδ hx.1, hx.2⟩).2, fun e => (hg e).mono hδ,
    fun e x hx => hagree e ⟨hδ hx.1, hx.2⟩⟩

end Gauge.RemovableSingularity
