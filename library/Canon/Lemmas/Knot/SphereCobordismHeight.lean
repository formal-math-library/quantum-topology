/-
The height of a knot cobordism in the three-sphere times an interval.
-/
import Canon.Knot.SphereCobordism
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.SphereConcordanceSurface

/-!
# The height of a knot cobordism

Near its two ends a knot cobordism is a product, so its height has no critical point there.
Hence the height is a Morse function on the bordism exactly when all its critical points are
non-degenerate.

## Main results

* `Knot.SphereCobordism.snd_mem_Ioo_of_fderiv_eq_zero`: critical heights lie in `(0, 1)`.
* `Knot.SphereCobordism.isMorse_iff`: the height is Morse exactly when its critical points are
  non-degenerate.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Knot.SphereCobordism

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A critical point of the height on a knot cobordism lies strictly between the two ends. -/
theorem snd_mem_Ioo_of_fderiv_eq_zero (S : SphereCobordism K₀ K₁) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) :
    0 < (φ q).2 ∧ (φ q).2 < 1 := by
  have hcomp : ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ},
      IsPositiveChart S.carrier S.coframe V φ → ∀ {q : ℝ × ℝ}, q ∈ V → ∀ v,
      fderiv ℝ (fun r => (φ r).2) q v = (fderiv ℝ φ q v).2 := fun hφ q hq v => by
    rw [(hφ.differentiableAt hq).hasFDerivAt.snd.fderiv]
    rfl
  -- over the two cylinders the vertical vector is tangent
  have hends : ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {V : Set (ℝ × ℝ)}
      {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ} {q : ℝ × ℝ},
      IsPositiveChart S.carrier S.coframe V φ → q ∈ V →
      (∀ᶠ t in 𝓝 (φ q).2, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ Subtype.val '' K.carrier) →
      fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
    intro K V φ q hφ hq hev hcrit
    set k := K.coeSphere with hk
    obtain ⟨y, hy, hyx⟩ :=
      (hev.self_of_nhds (φ q).1).1 (show ((φ q).1, (φ q).2) ∈ S.carrier from hφ.mapsTo hq)
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hd : DifferentiableAt ℝ (fun u : ℝ × ℝ => (k 0 u.1, u.2)) (s, (φ q).2) :=
      ((k.contDiff_cylinderMap 0).differentiable (by simp)) _
    have hmem : ∀ᶠ u in 𝓝 ((s, (φ q).2) : ℝ × ℝ), (k 0 u.1, u.2) ∈ S.carrier := by
      filter_upwards [(continuous_snd.tendsto (s, (φ q).2)).eventually hev] with u hu
      exact (hu _).2 ⟨K 0 u.1, mem_iUnion.2 ⟨0, u.1, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := hφ.fderiv_mem_range_of_eventually_mem hd hmem hq
      (show (k 0 s, (φ q).2) = φ q from Prod.ext hyx rfl) (0, 1)
    have h1 := congrArg Prod.snd hw
    rw [show fderiv ℝ (fun u : ℝ × ℝ => (k 0 u.1, u.2)) (s, (φ q).2) (0, 1) = (0, 1) from
      k.fderiv_cylinderMap_snd 0 _] at h1
    have h2 := hcomp hφ hq w
    rw [hcrit] at h2
    exact zero_ne_one (α := ℝ) (h2.trans h1)
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  constructor <;> by_contra hle
  · refine hends K₀ hφ hq ?_ hcrit
    filter_upwards [Iio_mem_nhds (show (φ q).2 < ε₀ by linarith)] with t h
    exact (hb t h).1
  · refine hends K₁ hφ hq ?_ hcrit
    filter_upwards [Ioi_mem_nhds (show 1 - ε₁ < (φ q).2 by linarith)] with t h
    exact (ht t h).1

/-- A height whose critical points are non-degenerate has finitely many of them. -/
theorem finite_critical_of_nondegenerate (S : SphereCobordism K₀ K₁)
    (hS : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q)) :
    {p | ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
      ∃ q ∈ V, φ q = p ∧ fderiv ℝ (fun r => (φ r).2) q = 0}.Finite := by
  have hcomp : ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ},
      IsPositiveChart S.carrier S.coframe V φ → ∀ {q : ℝ × ℝ}, q ∈ V → ∀ v,
      fderiv ℝ (fun r => (φ r).2) q v = (fderiv ℝ φ q v).2 := fun hφ q hq v => by
    rw [(hφ.differentiableAt hq).hasFDerivAt.snd.fderiv]
    rfl
  set C := {p | ∃ V φ, IsPositiveChart S.carrier S.coframe V φ ∧
    ∃ q ∈ V, φ q = p ∧ fderiv ℝ (fun r => (φ r).2) q = 0}
  -- every point of the surface has a neighbourhood with no other critical point
  have hiso : ∀ p ∈ S.surface, ∃ U ∈ 𝓝 p, C ∩ U ⊆ {p} := by
    intro p hp
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp.1
    have hg : ContDiffAt ℝ ∞ (fun r => (φ r).2) q :=
      contDiffAt_snd.comp q (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq))
    have hdd := ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
    have hev : ∀ᶠ r in 𝓝 q, r ≠ q → fderiv ℝ (fun r => (φ r).2) r ≠ 0 := by
      by_cases hc : fderiv ℝ (fun r => (φ r).2) q = 0
      · obtain ⟨K, -, hK⟩ := (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q).toLinearMap
          |>.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (hS V φ hφ q hq hc))
        have h := hdd.eventually_ne (c := fderiv ℝ (fun r => (φ r).2) q) ⟨K, hK⟩
        rw [hc] at h
        exact eventually_nhdsWithin_iff.1 h
      · exact (hdd.continuousAt.eventually_ne hc).mono fun r hr _ => hr
    obtain ⟨N, hN, hNo, hqN⟩ :=
      _root_.eventually_nhds_iff.1 (hev.and (hφ.isOpen.mem_nhds hq))
    obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image (fun r hr => (hN r hr).2) hNo
    refine ⟨U, hU.mem_nhds ?_, ?_⟩
    · have : φ q ∈ φ '' N := ⟨q, hqN, rfl⟩
      rw [hUeq] at this
      exact this.2
    rintro _ ⟨⟨W, ξ, hξ, u, hu, rfl, hcrit⟩, hpU⟩
    obtain ⟨r, hr, hru⟩ : ξ u ∈ φ '' N := by rw [hUeq]; exact ⟨hξ.mapsTo hu, hpU⟩
    by_contra hne
    refine (hN r hr).1 (fun h => hne (by rw [← hru, h]; rfl)) (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, hw⟩ := hφ.fderiv_mem_range hξ (hN r hr).2 hu hru v
    rw [hcomp hφ (hN r hr).2, ← hw]
    show (fderiv ℝ ξ u w).2 = 0
    rw [← hcomp hξ hu, hcrit]
    rfl
  choose! U hU hCU using hiso
  obtain ⟨T, hT, hcov⟩ := S.isCompact'.elim_nhds_subcover U hU
  refine T.finite_toSet.subset ?_
  rintro p hpC
  obtain ⟨V, φ, hφ, q, hq, rfl, hcrit⟩ := hpC
  have h01 := S.snd_mem_Ioo_of_fderiv_eq_zero hφ hq hcrit
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hcov ⟨hφ.mapsTo hq, h01.1.le, h01.2.le⟩)
  have := hCU a (hT a ha) ⟨⟨V, φ, hφ, q, hq, rfl, hcrit⟩, hpa⟩
  rw [mem_singleton_iff] at this
  rwa [this]

/-- The height of a knot cobordism is a Morse function on the bordism exactly when each of its
critical points is non-degenerate. -/
theorem isMorse_iff (S : SphereCobordism K₀ K₁) : S.IsMorse ↔
    ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q) := by
  constructor
  · intro h V φ hφ q hq hcrit
    have h01 := S.snd_mem_Ioo_of_fderiv_eq_zero hφ hq hcrit
    exact h.nondegenerate' V φ hφ q hq ⟨hφ.mapsTo hq, h01.1.le, h01.2.le⟩ hcrit
  intro h
  refine ⟨fun V φ hφ => contDiff_snd.comp_contDiffOn hφ.contDiffOn, ?_,
    (S.finite_critical_of_nondegenerate h).subset fun p hp => hp.2,
    fun V φ hφ q hq _ hcrit => h V φ hφ q hq hcrit⟩
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  refine ⟨0, 1, zero_lt_one, fun p hp => hp.2, ?_, ?_, ?_⟩
  · ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, -⟩, rfl : t = 0⟩
      exact ⟨((hb 0 hε₀).1 x).1 hx, rfl⟩
    · rintro ⟨hx, rfl : t = 0⟩
      exact ⟨⟨((hb 0 hε₀).1 x).2 hx, le_rfl, zero_le_one⟩, rfl⟩
  · ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, -⟩, rfl : t = 1⟩
      exact ⟨((ht 1 (by linarith)).1 x).1 hx, rfl⟩
    · rintro ⟨hx, rfl : t = 1⟩
      exact ⟨⟨((ht 1 (by linarith)).1 x).2 hx, zero_le_one, le_rfl⟩, rfl⟩
  · rintro _ - hv ⟨V, φ, hφ, q, hq, rfl, hcrit⟩
    have h01 := S.snd_mem_Ioo_of_fderiv_eq_zero hφ hq hcrit
    rcases hv with hv | hv
    · exact h01.1.ne' hv
    · exact h01.2.ne hv

end Knot.SphereCobordism
