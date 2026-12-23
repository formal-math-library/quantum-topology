/-
Exterior products of sections and their zeros.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Sections

/-!
# Frames of flat unitary bundles

Sections with a pole of order at most `n` that are independent at one point are so at all but a
bounded number of points: their exterior product is a function with invariant norm, and such a
function has no more zeros than poles.

## Main definitions

* `LaszloTheta.IsSectionFrame`: sections that are independent at some point.

## Main results

* `LaszloTheta.meromorphicAt_wedge`: the order of an exterior product.
* `LaszloTheta.IsSectionFrame.card_le`: `k` sections are dependent at no more than `k * n` orbits.
-/

noncomputable section

open Set Filter Finsupp Function Module
open Matrix (unitaryGroup)
open scoped InnerProductSpace Manifold MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g k M n : ℕ}

/-- The exterior product of analytic functions is analytic. -/
theorem analyticAt_wedge {u : Fin k → ℂ → Fin M → ℂ} {z : ℂ} (hu : ∀ a, AnalyticAt ℂ (u a) z) :
    AnalyticAt ℂ (fun w => wedge fun a => u a w) z := by
  induction k with
  | zero =>
    exact (analyticAt_const (v := wedge fun a => u a z)).congr
      (Eventually.of_forall fun w => congrArg wedge (Subsingleton.elim _ _))
  | succ k ih =>
    simp only [wedge_succ]
    exact analyticAt_bilinear wedgeMul.toContinuousBilinearMap (hu 0) (ih fun a => hu a.succ)

/-- The order of an exterior product is at least the sum of the orders. -/
theorem meromorphicAt_wedge {u : Fin k → ℂ → Fin M → ℂ} {z : ℂ} {m : ℤ}
    (hu : ∀ a, MeromorphicAt (u a) z ∧ (m : WithTop ℤ) ≤ meromorphicOrderAt (u a) z) :
    MeromorphicAt (fun w => wedge fun a => u a w) z ∧
      ((k * m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => wedge fun a => u a w) z := by
  induction k with
  | zero =>
    have h1 := analyticAt_wedge (u := u) (z := z) fun a => a.elim0
    exact ⟨h1.meromorphicAt, by simpa using h1.meromorphicOrderAt_nonneg⟩
  | succ k ih =>
    have h1 := ih fun a => hu a.succ
    have h2 := le_meromorphicOrderAt_bilinear wedgeMul.toContinuousBilinearMap (hu 0).1 h1.1
      (hu 0).2 h1.2
    simp only [wedge_succ]
    refine ⟨h2.1, le_trans (le_of_eq (congrArg _ ?_)) h2.2⟩
    push_cast
    ring

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}

/-- Sections with a pole of order at most `n` that are independent at some point. -/
structure IsSectionFrame (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ) (n : ℕ) (u : Fin k → ℂ → Fin M → ℂ) :
    Prop where
  mem : ∀ a, u a ∈ polarSections h R n
  exists_linearIndependent : ∃ z : ℍ, (z : ℂ) ∉ markedOrbit h ∧ LinearIndependent ℂ fun a => u a z

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}
  {u : Fin k → ℂ → Fin M → ℂ}

namespace IsSectionFrame

/-- Off the marked orbit the exterior product of a frame is holomorphic. -/
theorem analyticAt (hP : IsUniformisation h P) (hu : IsSectionFrame h R n u) {z : ℍ}
    (hz : (z : ℂ) ∉ markedOrbit h) : AnalyticAt ℂ (fun w => wedge fun a => u a w) z :=
  analyticAt_wedge fun a => analyticAt_of_mem hP (hu.mem a) hz

/-- The exterior product of a frame is meromorphic and has a pole of order at most `k * n`. -/
theorem meromorphicAt (hP : IsUniformisation h P) (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) (hu : IsSectionFrame h R n u) (z : ℍ) :
    MeromorphicAt (fun w => wedge fun a => u a w) z ∧
      ((k * -single (P Complex.I) (n : ℤ) (P z) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun w => wedge fun a => u a w) z :=
  meromorphicAt_wedge fun a => meromorphicAt_of_mem hP hc hR (hu.mem a) z

/-- The norm of the exterior product of a frame is invariant. -/
theorem norm_wedge_smul (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) (hu : IsSectionFrame h R n u)
    (y : SurfaceGroupExtension g) (z : ℍ) :
    ‖wedge fun a => u a (h y • z : ℍ)‖ = ‖wedge fun a => u a z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), inner_wedge_smul hc hR hu.mem hu.mem]

/-- The exterior product of a frame does not vanish identically. -/
theorem order_ne_top (hP : IsUniformisation h P) (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ) (hu : IsSectionFrame h R n u) (z : ℍ) :
    meromorphicOrderAt (fun w => wedge fun a => u a w) z ≠ ⊤ := by
  obtain ⟨z₀, hz₀, hu₀⟩ := hu.exists_linearIndependent
  refine MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (fun w hw => (hu.meromorphicAt hP hc hR ⟨w, hw⟩).1) (convex_halfSpace_im_gt 0).isPreconnected
    z₀.im_pos z.im_pos fun htop => wedge_ne_zero_iff.2 hu₀ ?_
  exact tendsto_nhds_unique
    ((hu.analyticAt hP hz₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.1 htop).mono fun w hw => hw.symm))

/-- **Few zeros**: a frame is dependent at no more than `k * n` orbits. -/
theorem card_le [CompactSpace X] [ConnectedSpace X] (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hu : IsSectionFrame h R n u) {q : ℕ} {x : Fin q → ℍ} (hx : InDifferentOrbits h x) :
    Nat.card {i | ¬ LinearIndependent ℂ fun a => u a (x i)} ≤ k * n := by
  classical
  set B : Finset (Fin q) := {i | ¬ LinearIndependent ℂ fun a => u a (x i)}
  set E : X →₀ ℤ := ∑ i ∈ B, single (P (x i)) 1
  have hcard : Nat.card {i | ¬ LinearIndependent ℂ fun a => u a (x i)} = B.card :=
    Nat.subtype_card _ fun i => by simp [B]
  have hE : ∀ z : ℍ, E (P z) = ∑ i ∈ B, if P (x i) = P z then 1 else 0 := fun z => by
    simp [E, Finsupp.finsetSum_apply, single_apply]
  have hdeg : (E - single (P Complex.I) (k * n : ℤ)).degree ≤ 0 := by
    refine degree_nonpos hP (ω := fun w => wedge fun a => u a w)
      (fun z hz => (hu.meromorphicAt hP hc hR ⟨z, hz⟩).1) (hu.norm_wedge_smul hc hR)
      (hu.order_ne_top hP hc hR) fun z => ?_
    rw [Finsupp.sub_apply, hE]
    by_cases hz : (z : ℂ) ∈ markedOrbit h
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun hi => hx.1 i ((hP.eq_iff_mem_markedOrbit _).1
        (hi.trans ((hP.eq_iff_mem_markedOrbit z).2 hz)))]
      refine le_trans (le_of_eq (congrArg _ ?_)) (hu.meromorphicAt hP hc hR z).2
      rw [(hP.eq_iff_mem_markedOrbit z).2 hz, single_eq_same, single_eq_same]
      ring
    · have ha := hu.analyticAt hP hz
      rw [single_eq_of_ne fun hm => hz ((hP.eq_iff_mem_markedOrbit z).1 hm), sub_zero]
      by_cases hi : ∃ i ∈ B, P (x i) = P z
      · obtain ⟨i, hi, hxi⟩ := hi
        have h0 : wedge (fun a => u a z) = 0 := by
          obtain ⟨y, hy⟩ := (hP.eq_iff (x i) z).1 hxi
          rw [← norm_eq_zero, ← hy, hu.norm_wedge_smul hc hR, norm_eq_zero]
          exact of_not_not (wedge_ne_zero_iff.not.2 (Finset.mem_filter.1 hi).2)
        have h1 := (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).1
          (h0 ▸ ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [Finset.sum_eq_single_of_mem i hi fun j _ hij => if_neg fun hj => hij ?_, if_pos hxi]
        · generalize meromorphicOrderAt (fun w => wedge fun a => u a w) z = m at h1
          cases m with
          | top => simp
          | coe m => exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 h1)
        · obtain ⟨y, hy⟩ := (hP.eq_iff (x j) (x i)).1 (hj.trans hxi.symm)
          exact hx.2 j i y hy
      · rw [Finset.sum_eq_zero fun i hiB => if_neg fun hxi => hi ⟨i, hiB, hxi⟩]
        exact ha.meromorphicOrderAt_nonneg
  rw [map_sub, map_sum, degree_single] at hdeg
  simp only [degree_single, Finset.sum_const, nsmul_eq_mul, mul_one] at hdeg
  omega

end IsSectionFrame

end LaszloTheta
