/-
The index of an operator on a punctured surface does not change under small deformations.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.NearPotential
import Canon.Lemmas.FloerApplications.Taubes.Surface.BanachIndex
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# Small deformations

Two operators of Cauchy-Riemann type on a punctured surface whose limits at the punctures are near
the same nondegenerate loops have the same index, since the operators between them are Fredholm.

## Main results

* `FarFloer.Taubes.exists_forall_hasSurfaceIndex`: operators with near limits.
* `FarFloer.Taubes.HasSurfaceIndex.exists_forall_near`: near operators.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T T' : v.Domain → ℂ →L[ℝ] ℂ} {A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {p : v.Domain} {n : ℤ}

namespace IsSurfacePotential

/-- Near potentials have near limits. -/
theorem norm_limit_sub_le [T1Space v.Domain] (hT : IsSurfacePotential v σ l T A)
    (hT' : IsSurfacePotential v σ l T' A') {c : ℝ} (h : ∀ z ∈ v.interior, ‖T' z - T z‖ ≤ c)
    (hp : p ∈ v.punctures) (t : ℝ) : ‖A' p t - A p t‖ ≤ c := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 := tendsto_zero_iff_norm_tendsto_zero.1
    ((sub_zero (0 : ℂ →L[ℝ] ℂ)) ▸ (hT'.tendsto p hp).sub (hT.tendsto p hp))
  obtain ⟨R, hR⟩ := (eventually_nhdsNE_iff (σ p)).1
    ((h1.eventually_le_const hη).and (eventually_mem_interior p))
  obtain ⟨R', hR'⟩ := exists_endCoordinate_halfCylinder v p (σ p)
  set x := max R R' + 1
  have hx : max R R' < x := lt_add_one _
  obtain ⟨h2, h3⟩ := hR x ((le_max_left _ _).trans_lt hx) ((σ p : ℤ) * t)
  obtain ⟨k, hk⟩ := hR' x ((le_max_right _ _).trans_lt hx) ((σ p : ℤ) * t)
  set z := halfCylinder v p (σ p) x ((σ p : ℤ) * t)
  have h4 : (endCoordinate v p (σ p) z).im = t - k := by
    have h5 : ((σ p : ℤ) : ℝ) * (σ p : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    rw [hk]
    simp [← mul_assoc, h5]
  have h5 {B : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {S : v.Domain → ℂ →L[ℝ] ℂ}
      (hS : IsSurfacePotential v σ l S B) : B p (t - k) = B p t := by
    simpa using (hS.isSymmetricLoop p hp).periodic.sub_int_mul_eq k
  rw [h4, h5 hT, h5 hT'] at h2
  have h6 : ‖endTurn v p (σ p) (l p) z • (T' z - T z)‖ ≤ c :=
    (norm_smul _ _).trans_le (by rw [norm_endTurn, one_mul]; exact h z h3)
  have h7 : A' p t - A p t = endTurn v p (σ p) (l p) z • (T' z - T z) -
      (endTurn v p (σ p) (l p) z • T' z - A' p t - (endTurn v p (σ p) (l p) z • T z - A p t)) := by
    refine ContinuousLinearMap.ext fun w => ?_
    change A' p t w - A p t w = endTurn v p (σ p) (l p) z * (T' z w - T z w) -
      (endTurn v p (σ p) (l p) z * T' z w - A' p t w -
        (endTurn v p (σ p) (l p) z * T z w - A p t w))
    ring
  rw [h7]
  exact (norm_sub_le _ _).trans (add_le_add h6 h2)

/-- The potentials between two potentials. -/
theorem segment (hT : IsSurfacePotential v σ l T A) (hT' : IsSurfacePotential v σ l T' A') (s : ℝ) :
    IsSurfacePotential v σ l (fun z => (1 - s) • T z + s • T' z)
      fun p t => (1 - s) • A p t + s • A' p t where
  contMDiffOn := by
    have h (c : ℝ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun _ : v.Domain => c) v.interior :=
      contMDiffOn_const
    exact ((h (1 - s)).smul hT.contMDiffOn).add ((h s).smul hT'.contMDiffOn)
  isSymmetricLoop p hp := by
    have h1 := hT.isSymmetricLoop p hp
    have h2 := hT'.isSymmetricLoop p hp
    refine ⟨(h1.contDiff.const_smul (1 - s)).add (h2.contDiff.const_smul s),
      fun t => ?_, fun t v w => ?_⟩
    · simp only [h1.periodic t, h2.periodic t]
    · change inner ℝ ((1 - s) • A p t v + s • A' p t v) w =
        inner ℝ v ((1 - s) • A p t w + s • A' p t w)
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, h1.inner_apply, h2.inner_apply]
  tendsto p hp := by
    have h1 := ((hT.tendsto p hp).const_smul (1 - s)).add ((hT'.tendsto p hp).const_smul s)
    have h0 : (1 - s) • (0 : ℂ →L[ℝ] ℂ) + s • 0 = 0 := ContinuousLinearMap.ext fun w => by
      change (1 - s) • (0 : ℂ) + s • (0 : ℂ) = 0
      rw [smul_zero, smul_zero, add_zero]
    refine (h0 ▸ h1).congr fun z => ContinuousLinearMap.ext fun w => ?_
    change (1 - s) • (endTurn v p (σ p) (l p) z * T z w - A p _ w) +
      s • (endTurn v p (σ p) (l p) z * T' z w - A' p _ w) = endTurn v p (σ p) (l p) z *
        ((1 - s) • T z w + s • T' z w) - ((1 - s) • A p _ w + s • A' p _ w)
    simp only [real_smul]
    ring

end IsSurfacePotential

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

include hX

/-- **Operators with near limits** at the punctures have the same index. -/
theorem exists_forall_hasSurfaceIndex
    (hA : ∀ p ∈ v.punctures, IsSymmetricLoop (A p) ∧ IsNondegeneratePotential (A p)) :
    ∃ ε > 0, ∀ (T₁ T₂ : v.Domain → ℂ →L[ℝ] ℂ) (A₁ A₂ : v.Domain → ℝ → ℂ →L[ℝ] ℂ),
      IsSurfacePotential v σ l T₁ A₁ → IsSurfacePotential v σ l T₂ A₂ →
        (∀ p ∈ v.punctures, ∀ t, ‖A₁ p t - A p t‖ ≤ ε ∧ ‖A₂ p t - A p t‖ ≤ ε) →
          ∀ n, HasSurfaceIndex v σ X T₁ n → HasSurfaceIndex v σ X T₂ n := by
  -- all loops near the limits are nondegenerate
  obtain ⟨ε, h1, hε⟩ : ∃ ε : ℝ, (∀ p ∈ v.punctures, ∀ B : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ B →
      (∀ t, ‖B t - A p t‖ ≤ ε) → IsNondegeneratePotential B) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ v.punctures, ∀ B : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ B →
        (∀ t, ‖B t - A p t‖ ≤ ε) → IsNondegeneratePotential B :=
      (eventually_all_finset _).2 fun p hp => by
        obtain ⟨ε, hε, h⟩ := exists_forall_isNondegeneratePotential (hA p hp).1 (hA p hp).2
        filter_upwards [Ioc_mem_nhdsGT hε] with η hη B hB hBA
        exact h B hB fun t => (hBA t).trans hη.2
    exact (h1.and self_mem_nhdsWithin).exists
  refine ⟨ε / 2, half_pos hε, fun T₁ T₂ A₁ A₂ hT₁ hT₂ h2 n hn => ?_⟩
  have hid {c : ℝ} (hc : |c| ≤ ε / 2) : ‖c • ContinuousLinearMap.id ℝ ℂ‖ ≤ ε / 2 :=
    (norm_smul _ _).trans_le (by rwa [ContinuousLinearMap.norm_id, mul_one])
  have hadd {B C D : ℂ →L[ℝ] ℂ} (hB : ‖B - C‖ ≤ ε / 2) (hD : ‖D‖ ≤ ε / 2) : ‖B + D - C‖ ≤ ε := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  have hloop {T : v.Domain → ℂ →L[ℝ] ℂ} {B : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
      (hT : IsSurfacePotential v σ l T B) (hB : ∀ p ∈ v.punctures, ∀ t, ‖B p t - A p t‖ ≤ ε / 2) :
      ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 (ε / 2),
        IsNondegeneratePotential fun t => B p t - c • .id ℝ ℂ := fun p hp c hc =>
    h1 p hp _ ((hT.isSymmetricLoop p hp).contDiff.sub contDiff_const) fun t => by
      rw [sub_eq_add_neg (B p t)]
      exact hadd (hB p hp t) (by rw [norm_neg]; exact hid ((abs_of_pos hc.1).trans_le hc.2))
  have hr : ε / 4 ∈ Ioo 0 (ε / 2) := ⟨by positivity, by linarith⟩
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun _ => -(ε / 4)
  let P₁ := (hT₁.add_height hX hH).toPotential hX
  let P₂ := (hT₂.add_height hX hH).toPotential hX
  let u : unitInterval → (testSpace hX).fields →L[ℝ] (testSpace hX).values := fun s =>
    (testSpace hX).operator ((1 - (s : ℝ)) • P₁ + (s : ℝ) • P₂)
  have hu : Continuous u := TestSpace.continuous_operator.comp (by fun_prop)
  have hS (s : ℝ) := (hT₁.add_height hX hH).segment (hT₂.add_height hX hH) s
  have hF (s : unitInterval) : (u s).IsFredholm := (hS s).isFredholm hX fun p hp => by
    refine h1 p hp _ ((hS s).isSymmetricLoop p hp).contDiff fun t => ?_
    have h3 : ‖(-(ε / 4)) • ContinuousLinearMap.id ℝ ℂ‖ ≤ ε / 2 :=
      hid (by rw [abs_neg, abs_of_pos hr.1]; exact hr.2.le)
    exact mem_closedBall_iff_norm.1 (convex_closedBall (A p t) ε
      (mem_closedBall_iff_norm.2 (hadd (h2 p hp t).1 h3))
      (mem_closedBall_iff_norm.2 (hadd (h2 p hp t).2 h3)) (sub_nonneg.2 s.2.2) s.2.1
      (sub_add_cancel _ _))
  have h3 := (FloerAnalysis.isFredholm_index_eq_of_preconnected hu
    (fun s => ⟨(hF s).finite_ker, (hF s).isClosed_range⟩) (hF 0) 1).2
  have h0 : u 0 = (testSpace hX).operator P₁ := by simp [u]
  have h0' : u 1 = (testSpace hX).operator P₂ := by simp [u]
  rw [h0, h0', (hasSurfaceIndex_iff_index hT₁ (hloop hT₁ fun p hp t => (h2 p hp t).1) hH hr).1 hn]
    at h3
  exact (hasSurfaceIndex_iff_index hT₂ (hloop hT₂ fun p hp t => (h2 p hp t).2) hH hr).2 h3

/-- **Operators near an operator** with nondegenerate limits have the same index. -/
theorem HasSurfaceIndex.exists_forall_near (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p)) (hn : HasSurfaceIndex v σ X T n) :
    ∃ δ > 0, ∀ (T' : v.Domain → ℂ →L[ℝ] ℂ) (A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ),
      IsSurfacePotential v σ l T' A' → (∀ z ∈ v.interior, ‖T' z - T z‖ ≤ δ) →
        HasSurfaceIndex v σ X T' n := by
  obtain ⟨ε, hε, h⟩ := exists_forall_hasSurfaceIndex hX fun p hp =>
    ⟨hT.isSymmetricLoop p hp, hA p hp⟩
  exact ⟨ε, hε, fun T' A' hT' hTT' => h T T' A A' hT hT' (fun p hp t =>
    ⟨by simpa using hε.le, hT.norm_limit_sub_le hT' hTT' hp t⟩) n hn⟩

end FarFloer.Taubes
