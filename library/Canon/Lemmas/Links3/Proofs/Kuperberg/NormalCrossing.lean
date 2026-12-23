/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Kuperberg.CollarCrossing
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Crossings of curves on a surface with a local collar

Two transverse curves on an oriented surface in an oriented 3-manifold cross on a Heegaard surface
with the sign of their frame, if near the crossing the surface has a product neighbourhood that goes
from the lower to the upper side.  The circles on the Heegaard surface may be other, continuous,
parametrisations of the two curves with the same directions.

## Main results

* `Published3.Links.DiagramCode.isHeegaardCrossing_of_localCollar`: the sign of such a crossing.
-/

open Set Filter Function Module Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.DiagramCode

open Canon Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane carried to a surface by two vectors that form a frame of sign `ε`, the second one
after the sign. -/
theorem preservesOrientation_of_sign
    {o : Orientation ℝ E2 (Fin (finrank ℝ E2))} {v w : E2} (hvw : LinearIndependent ℝ ![v, w])
    {ε : ℤˣ} (hε : ε = 1 ↔ IsPositiveFrame o (![v, w] ∘ Fin.cast finrank_euclideanSpace_fin))
    {c : ℝ} (hc : 0 < c) {B : E2 →ₗ[ℝ] E2}
    (hB : ∀ z, B z = (c * z 0) • v + (((ε : ℤ) : ℝ) * (c * z 1)) • w) :
    PreservesOrientation B (euclideanOrientation 2) o := by
  have hε0 : ((ε : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ε.ne_zero
  have hinj : Injective B := (injective_iff_map_eq_zero B).2 fun z hz => by
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 hvw _ _ ((hB z).symm.trans hz)
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_left hc.ne'
    · exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hε0)).resolve_left hc.ne'
  refine preservesOrientation_of_isPositiveFrame
    ⟨hinj, (LinearMap.injective_iff_surjective (f := B)).1 hinj⟩
    (isPositiveFrame_orientation_self _) rfl ?_
  have hf : frameMap B rfl ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)) =
        planeFrame (c • v) (c • (((ε : ℤ) : ℝ) • w)) := by
    funext k
    obtain ⟨i, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective k
    fin_cases i <;> simp [frameMap, planeFrame, hB, mul_smul, smul_comm c]
  rw [hf, isPositiveFrame_planeFrame_smul_iff o hc hc]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h : IsPositiveFrame o (planeFrame v w) := hε.1 rfl
    simpa using h
  · have hneg : ¬ IsPositiveFrame o (planeFrame v w) := fun h => by
      have := hε.2 h
      exact absurd this (by decide)
    have h := (isPositiveFrame_or_swap o hvw).resolve_left hneg
    obtain ⟨d, -, hd⟩ := exists_isPositiveFrame_planeFrame_iff o
    rw [hd] at h ⊢
    refine h.trans_eq (congrArg (d * ·) ?_)
    simp only [SmoothDisc.cross, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      PiLp.smul_apply, smul_eq_mul]
    ring

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oS : ManifoldOrientation (𝓡 2) S} {o : ManifoldOrientation (𝓡 3) M}

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The differential of a map of the plane along a line that it carries to a curve. -/
theorem apply_eq_velocity {κ : ℝ × ℝ → S} {D : ℝ × ℝ →L[ℝ] E2}
    (hκ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ 0 D) {γ : SimpleClosedCurve (𝓡 2) S} {x : ℝ}
    {w : ℝ × ℝ} (h : ∀ᶠ u in 𝓝 (0 : ℝ), κ (u • w) = γ (x + u)) : D w = γ.velocity x := by
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun u : ℝ => κ (u • w)) 0
      (D.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) := by
    refine HasMFDerivAt.comp (0 : ℝ) (by rwa [zero_smul]) ?_
    exact (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun u : ℝ => γ (x + u)) 0
      ((mfderiv 𝓘(ℝ) (𝓡 2) γ.toFun x).comp (ContinuousLinearMap.id ℝ ℝ)) := by
    refine HasMFDerivAt.comp (g := γ.toFun) (f := fun u : ℝ => x + u) (0 : ℝ) ?_
      ((hasFDerivAt_id (0 : ℝ)).const_add x).hasMFDerivAt
    rw [add_zero]
    exact (γ.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h)
  have h4 : D ((1 : ℝ) • w) = γ.velocity x := DFunLike.congr_fun h3 (1 : ℝ)
  rwa [one_smul] at h4

/-- Two transverse curves on a surface, of sign `ε` at a common point, cross with the sign `ε` in a
three-manifold if the surface has a product neighbourhood near the point, from the lower to the
upper side of a Heegaard splitting. -/
theorem isHeegaardCrossing_of_localCollar {g : ℕ} {H₁ H₂ : Set M}
    (hs : IsHeegaardSplitting g H₁ H₂) {a b : SimpleClosedCurve (𝓡 2) S} (hab : a.IsTransverse b)
    {x y : ℝ} (hxy : a x = b y) {G : S × ℝ → M}
    (hG : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ G (a x, 0))
    (hGo : PreservesOrientation (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G (a x, 0)).toLinearMap
      (prodOrientation (oS.orient (a x)) realOrientation) (o.orient (G (a x, 0))))
    (h₁ : ∀ᶠ z in 𝓝 (a x, (0 : ℝ)), G z ∈ H₁ ↔ z.2 ≤ 0)
    (h₂ : ∀ᶠ z in 𝓝 (a x, (0 : ℝ)), G z ∈ H₂ ↔ 0 ≤ z.2) {ε : ℤˣ}
    (hε : ε = 1 ↔ IsPositiveFrame (oS.orient (a x))
      (![a.velocity x, b.velocity y] ∘ Fin.cast finrank_euclideanSpace_fin))
    {α β : Circle → M} (hα : IsEmbedding α) (hβ : IsEmbedding β) (hαr : range α ⊆ H₁ ∩ H₂)
    (hβr : range β ⊆ H₁ ∩ H₂) {s t : Circle}
    (hαa : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ θ : ℝ, |θ| < π ∧ 0 ≤ u * θ ∧
      G (a (x + u), 0) = α (s * Circle.exp θ))
    (hβb : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ θ : ℝ, |θ| < π ∧ 0 ≤ u * θ ∧
      G (b (y + u), 0) = β (t * Circle.exp θ))
    (hα0 : G (a x, 0) = α s) (hβ0 : G (b y, 0) = β t) :
    IsHeegaardCrossing (Manifold.Orientation.ofOther o) H₁ H₂ α β s t ε := by
  obtain ⟨κ, ρ, hρ, hκi, hκa, hκb, hκ⟩ := exists_cornerChart oS hab hxy isOpen_univ (mem_univ _)
  have hκ0 : κ (0, 0) = a x := by simpa using hκa 0 (by simpa using hρ)
  have h0ρ : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) ρ := Metric.mem_ball_self hρ
  have hGd := hG.mdifferentiableAt (by simp)
  obtain ⟨Φ, hΦ, hGΦ⟩ := hG
  -- a small cube
  obtain ⟨δ, hδ, hδW⟩ : ∃ δ > 0, ∀ q : ℝ × ℝ, ∀ h : ℝ, |q.1| < δ → |q.2| < δ → |h| < δ →
      (κ q, h) ∈ Φ.source ∧ (G (κ q, h) ∈ H₁ ↔ h ≤ 0) ∧ (G (κ q, h) ∈ H₂ ↔ 0 ≤ h) := by
    have hm : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (κ z.1, z.2)) ((0, 0), 0) :=
      (ContinuousAt.comp (x := (((0, 0), 0) : (ℝ × ℝ) × ℝ)) (hκ 0 h0ρ).1.continuousAt
        continuousAt_fst).prodMk continuousAt_snd
    have hW : ∀ᶠ z in 𝓝 (κ (0, 0), (0 : ℝ)), z ∈ Φ.source ∧ (G z ∈ H₁ ↔ z.2 ≤ 0) ∧
        (G z ∈ H₂ ↔ 0 ≤ z.2) := by
      rw [hκ0]
      exact Filter.Eventually.and (Φ.open_source.mem_nhds hΦ) (h₁.and h₂)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hm.eventually hW)
    refine ⟨δ, hδ, fun q z h1 h2 h3 => h (q, z) ?_⟩
    rw [show (((0, 0), 0) : (ℝ × ℝ) × ℝ) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def,
      Prod.norm_def]
    exact max_lt (max_lt h1 h2) h3
  obtain ⟨δa, hδa, hαa⟩ := Metric.eventually_nhds_iff_ball.1 hαa
  obtain ⟨δb, hδb, hβb⟩ := Metric.eventually_nhds_iff_ball.1 hβb
  simp only [mem_ball_zero_iff, Real.norm_eq_abs] at hαa hβb
  obtain ⟨r, hr, hrδ, hrρ, hra, hrb⟩ : ∃ r > 0, r ≤ δ ∧ r ≤ ρ ∧ r ≤ δa ∧ r ≤ δb :=
    ⟨min (min δ ρ) (min δa δb), by positivity, by simp, by simp, by simp, by simp⟩
  set e : ℝ := ((ε : ℤ) : ℝ) with he
  have hee : |e| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [he]
  have he0 : e ≠ 0 := fun h => by simp [h] at hee
  have hsq : ∀ u : ℝ, |squeeze r u| < r := abs_squeeze_lt hr
  have hesq : ∀ u : ℝ, |e * squeeze r u| < r := fun u => by
    rw [abs_mul, hee, one_mul]
    exact hsq u
  -- the straightening
  let q : E3 → ℝ × ℝ := fun v => (squeeze r (v 0), e * squeeze r (v 1))
  let J : E3 → S × ℝ := fun v => (κ (q v), squeeze r (v 2))
  let ψ : E3 → M := fun v => Φ (J v)
  have hqb : ∀ v, q v ∈ Metric.ball (0 : ℝ × ℝ) ρ := fun v => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(hsq _).trans_le hrρ, (hesq _).trans_le hrρ⟩
  have hJ : ∀ v, J v ∈ Φ.source ∧ (G (J v) ∈ H₁ ↔ squeeze r (v 2) ≤ 0) ∧
      (G (J v) ∈ H₂ ↔ 0 ≤ squeeze r (v 2)) := fun v =>
    hδW (q v) _ ((hsq _).trans_le hrδ) ((hesq _).trans_le hrδ) ((hsq _).trans_le hrδ)
  have hψG : ∀ v, ψ v = G (J v) := fun v => (hGΦ (hJ v).1).symm
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => squeeze r (v i) := fun i =>
    (contDiff_squeeze r).comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  have hJs : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ J := fun v =>
    ((hκ _ (hqb v)).1.comp v
      ((hcoord 0).prodMk (contDiff_const.mul (hcoord 1))).contMDiff.contMDiffAt).prodMk
      (hcoord 2).contMDiff.contMDiffAt
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := fun v =>
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hJ v).1)).comp v (hJs v)
  have hψi : Injective ψ := fun v w h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Φ.injOn (hJ v).1 (hJ w).1 h)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hκi (hqb v) (hqb w) h1)
    ext i
    fin_cases i
    exacts [squeeze_injective hr h3, squeeze_injective hr (mul_left_cancel₀ he0 h4),
      squeeze_injective hr h2]
  -- its differential
  let d : ℝ → ℝ := fun u => r * (2 / π) * (1 / (1 + u ^ 2))
  have hd : ∀ u, 0 < d u := fun u => by
    show 0 < r * (2 / π) * (1 / (1 + u ^ 2))
    positivity
  have hdc : ∀ (i : Fin 3) (v : E3), HasFDerivAt (fun w : E3 => squeeze r (w i))
      (d (v i) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) v := fun i v =>
    HasDerivAt.comp_hasFDerivAt (h₂ := squeeze r) (f := fun w : E3 => w i) v
      (hasDerivAt_squeeze r (v i)) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hJd : ∀ v, HasMFDerivAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) J v
      (((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (q v)).comp
        ((d (v 0) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).prod
          (e • (d (v 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ))))).prod
        (d (v 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))) := fun v =>
    (((hκ _ (hqb v)).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      ((hdc 0 v).prodMk ((hdc 1 v).const_mul e)).hasMFDerivAt).prodMk (hdc 2 v).hasMFDerivAt
  have hψd : ∀ v, Bijective (differential (𝓡 3) (𝓡 3) ψ v) := fun v => by
    have hΦb : Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) Φ (J v)) :=
      bijective_differential (n := ∞) ⟨Φ, (hJ v).1, eqOn_refl _ _⟩ (by simp)
    have hΦd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) Φ (J v) :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hJ v).1)).mdifferentiableAt (by simp)
    rw [differential, show ψ = Φ ∘ J from rfl, (hΦd.hasMFDerivAt.comp v (hJd v)).mfderiv]
    refine Bijective.comp (g := differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) Φ (J v)) hΦb ?_
    set L : E3 →L[ℝ] E2 × ℝ := ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (q v)).comp
      ((d (v 0) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).prod
        (e • (d (v 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ))))).prod
      (d (v 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))
    have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((hκ _ (hqb v)).2.1.1 (h1.trans (map_zero _).symm))
      ext i
      fin_cases i
      exacts [(mul_eq_zero.1 h3).resolve_left (hd _).ne',
        (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left he0)).resolve_left (hd _).ne',
        (mul_eq_zero.1 h2).resolve_left (hd _).ne']
    exact ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hLi⟩
  -- its orientation
  have hq0 : q 0 = (0, 0) := by simp [q, Manifold3.squeeze_zero]
  have hJ0 : J 0 = (a x, 0) := by simp only [J, hq0, hκ0, PiLp.zero_apply, Manifold3.squeeze_zero]
  set D : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (0, 0)
  have hκd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (0, 0) D :=
    ((hκ 0 h0ρ).1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDa : D (1, 0) = a.velocity x := apply_eq_velocity hκd <| by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with u hu
    simpa using hκa u (by simpa using hu)
  have hDb : D (0, 1) = b.velocity y := apply_eq_velocity hκd <| by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with u hu
    simpa using hκb u (by simpa using hu)
  have hψo : PreservesOrientationAt (standardOrientation 3) o ψ 0 := by
    rw [← hJ0] at hGo hGd
    let B : E2 →L[ℝ] E2 := D.comp ((d 0 • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)).prod
      (e • (d 0 • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ))))
    have hB : PreservesOrientation B.toLinearMap (euclideanOrientation 2) (oS.orient (a x)) := by
      refine preservesOrientation_of_sign (v := a.velocity x) (w := b.velocity y) ?_ hε (hd 0)
        fun z => ?_
      · rw [← hDa, ← hDb]
        refine LinearIndependent.pair_iff.2 fun u v h => ?_
        have h' : D (u, v) = D 0 := by
          rw [map_zero, ← h, ← map_smul, ← map_smul, ← map_add]
          simp
        exact Prod.ext_iff.1 ((hκ 0 h0ρ).2.1.1 h')
      · show D (d 0 * z 0, e * (d 0 * z 1)) = _
        rw [← hDa, ← hDb, ← map_smul, ← map_smul, ← map_add]
        simp [he]
    have hc : PreservesOrientation (d 0 • LinearMap.id : ℝ →ₗ[ℝ] ℝ) realOrientation
        realOrientation := by
      rw [preservesOrientation_self_iff_det_pos]
      simpa using hd 0
    have h := (preservesOrientation_planeLineSplit.comp (hB.prodMap hc)).comp hGo
    rw [show ψ = G ∘ J from funext hψG]
    unfold PreservesOrientationAt
    rw [differential, (hGd.hasMFDerivAt.comp 0 (hJd 0)).mfderiv]
    refine cast (congrArg (fun X => PreservesOrientation X (euclideanOrientation 3)
      (o.orient (G (J 0)))) (LinearMap.ext fun v => ?_)) h
    have hD0 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ (q 0) : ℝ × ℝ →L[ℝ] E2) = D := by rw [hq0]
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] E2 => differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G (J 0)
      (A (d 0 * v 0, e * (d 0 * v 1)), d 0 * v 2)) hD0.symm
  -- the conclusion
  have hr' : 0 < r * (2 / π) := by positivity
  have hpos : ∀ u, 0 ≤ squeeze r u ↔ 0 ≤ u := fun u => by
    rw [squeeze, mul_nonneg_iff_of_pos_left hr', Real.arctan_nonneg]
  have hneg : ∀ u, squeeze r u ≤ 0 ↔ u ≤ 0 := fun u => by
    rw [squeeze, ← not_lt, mul_pos_iff_of_pos_left hr', Real.arctan_pos, not_lt]
  have hsign : ∀ f u θ : ℝ, 0 ≤ f * squeeze r u * θ → 0 ≤ f * u * θ := fun f u θ h => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have h0 : 0 < squeeze r u ^ 2 := by
        have := (squeeze_injective hr).ne hu
        rw [Manifold3.squeeze_zero] at this
        positivity
      refine nonneg_of_mul_nonneg_left (b := squeeze r u ^ 2) ?_ h0
      exact (mul_nonneg h (mul_squeeze_nonneg hr u)).trans_eq (by ring)
  refine ⟨⟨inferInstance, g, hs⟩, hα, hβ, hαr, hβr, ψ, hψs, hψi, ?_, ?_, ?_, fun v => ?_,
    fun v => ?_, fun u => ?_, fun u => ?_⟩
  · refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_euclidean]
    exact fun v => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun z _ => (hψs z).of_le (by simp)) (fun z _ => hψd z) (mem_univ 0) hψo (mem_univ v)
  · rw [hψG, hJ0, hα0]
  · rw [hψG, hJ0, hxy, hβ0]
  · rw [hψG, (hJ v).2.1, hneg]
  · rw [hψG, (hJ v).2.2, hpos]
  · obtain ⟨θ, hθ, h1, h2⟩ := hαa (squeeze r u) ((hsq u).trans_le hra)
    refine ⟨θ, hθ, by simpa using hsign 1 u θ (by simpa using h1), ?_⟩
    rw [hψG, ← h2, ← hκa _ ((hsq u).trans_le hrρ)]
    simp [J, q, Manifold3.squeeze_zero]
  · obtain ⟨θ, hθ, h1, h2⟩ := hβb (e * squeeze r u) ((hesq u).trans_le hrb)
    refine ⟨θ, hθ, hsign e u θ h1, ?_⟩
    rw [hψG, ← h2, ← hκb _ ((hesq u).trans_le hrρ)]
    simp [J, q, Manifold3.squeeze_zero]

end Published3.Links.DiagramCode
