/-
Near a page at which thin bands are straight, their link consists of product strips.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Straight
import Mathlib.Analysis.Calculus.Implicit

/-!
# Strips near a page

Near a page at which bands are straight, thin bands sweep out exactly the products of an interval of
pages with short arcs of the given curves.

## Main results

* `FurtherNotions.KirbyFullness.IsStraightAt.exists_strips`.
-/

open Set Function Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : Set ℝ} {U : Set E2} {χ : ℝ × E2 → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {r : ℝ}
  {ι : Type*} {γ : ι → ℝ → E2}

namespace IsStraightAt

variable [T2Space M]

/-- **Strips near a page.**  Near a page at which bands are straight, thin bands sweep out the
products of an interval of pages with short arcs of the given curves. -/
theorem exists_strips [Finite ι] (hs : IsStraightAt U χ b r γ) (h : IsBox I J U χ)
    (hb : IsBandFamily I b) (hγ : ∀ j, Continuous (γ j)) (hγU : ∀ j, γ j 0 ∈ U) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hJ : Icc (r - δ₀) (r + δ₀) ⊆ J) {K : Set E2} (hK : IsCompact K) (hKU : K ⊆ U)
    (hbK : ∀ r' ∈ Icc (r - δ₀) (r + δ₀), ∀ x ∈ U, χ (r', x) ∈ bandSet b → x ∈ K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ δ → ∀ r' ∈ Icc (r - δ) (r + δ), ∀ x ∈ U,
      (∃ i s, b i (s, t) = χ (r', x)) ↔ ∃ j, γ j t = x := by
  obtain ⟨i, σ, ρ, hρ, hcomp⟩ := hs
  have hrJ : r ∈ J := hJ ⟨by linarith, by linarith⟩
  -- the part of the band near a crossing
  have hN : ∀ j, ∃ N : Set (ℝ × ℝ), IsOpen N ∧ (σ j, 0) ∈ N ∧ ∀ q ∈ N,
      b (i j) q = χ (ρ j q, γ j q.2) ∧ (ρ j q, γ j q.2) ∈ J ×ˢ U := fun j => by
    obtain ⟨h1, h2, -, h4⟩ := hρ j
    have hc : ContinuousAt (fun q : ℝ × ℝ => (ρ j q, γ j q.2)) (σ j, 0) :=
      h1.continuousAt.prodMk ((hγ j).continuousAt.comp continuousAt_snd)
    have h5 := h4.and (hc.eventually (h.isOpen_prod.mem_nhds (by
      show (ρ j (σ j, 0), γ j 0) ∈ _
      rw [h2]
      exact ⟨hrJ, hγU j⟩)))
    obtain ⟨N, hN, hNo, hjN⟩ := _root_.eventually_nhds_iff.1 h5
    exact ⟨N, hNo, hjN, hN⟩
  choose N hNo hjN hN using hN
  -- all points of the page near the base point of a curve are reached
  have hup : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r' ∈ Icc (r - δ) (r + δ), ∀ t, |t| ≤ δ →
      ∃ q ∈ N j, ρ j q = r' ∧ q.2 = t := fun j => by
    obtain ⟨h1, h2, h3, -⟩ := hρ j
    have hd : HasStrictFDerivAt (fun q : ℝ × ℝ => (ρ j q, q.2))
        ((fderiv ℝ (ρ j) (σ j, 0)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ j, 0) :=
      (h1.hasStrictFDerivAt (by simp)).prodMk hasStrictFDerivAt_snd
    have hinj : Injective ((fderiv ℝ (ρ j) (σ j, 0)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨a, c⟩ h
      obtain ⟨h4, rfl⟩ := Prod.mk.inj h
      rw [show ((a, 0) : ℝ × ℝ) = a • (1, 0) by simp, map_smul, smul_eq_mul] at h4
      rw [(mul_eq_zero.1 h4).resolve_right h3]
      rfl
    have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
      (LinearMap.injective_iff_surjective.1 hinj))
    have hA : (fun q : ℝ × ℝ => (ρ j q, q.2)) '' N j ∈ 𝓝 ((r, 0) : ℝ × ℝ) := by
      have h4 := image_mem_map (m := fun q : ℝ × ℝ => (ρ j q, q.2)) ((hNo j).mem_nhds (hjN j))
      rwa [hm, h2] at h4
    obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
    filter_upwards [Ioc_mem_nhdsGT hη] with δ hδ r' hr' t ht
    obtain ⟨q, hq, e⟩ := hsub (show (r', t) ∈ Metric.closedBall ((r, 0) : ℝ × ℝ) η by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_le ((abs_le.2 ⟨by linarith [hr'.1], by linarith [hr'.2]⟩).trans hδ.2)
        (ht.trans hδ.2))
    exact ⟨q, hq, congrArg Prod.fst e, congrArg Prod.snd e⟩
  -- thin bands meet the page near the crossings only
  have hdown : ∀ i', ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s t, |t| ≤ δ →
      ∀ r' ∈ Icc (r - δ) (r + δ), ∀ x ∈ K, b i' (s, t) = χ (r', x) →
        ∃ j, i' = i j ∧ ∃ m : ℤ, (s + m, t) ∈ N j := fun i' => by
    let Q : Set (ℝ × E2) := Icc (r - δ₀) (r + δ₀) ×ˢ K
    have hQ : Q ⊆ J ×ˢ U := prod_mono hJ hKU
    have hQc : IsClosed (χ '' Q) := isClosed_image_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt
      (isCompact_Icc.prod hK) hQ
    let N' : Set (ℝ × ℝ) := {q | ∃ j, i' = i j ∧ ∃ m : ℤ, (q.1 + m, q.2) ∈ N j}
    have hN' : IsOpen N' := by
      have e : N' = ⋃ j, ⋃ (_ : i' = i j), ⋃ m : ℤ, {q | (q.1 + (m : ℝ), q.2) ∈ N j} := by
        ext q
        simp [N']
      rw [e]
      exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun m =>
        (hNo j).preimage ((continuous_fst.add continuous_const).prodMk continuous_snd)
    let A : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc (-1) 1) ∩ (b i' ⁻¹' (χ '' Q) \ N')
    have hA : IsCompact A := (isCompact_Icc.prod isCompact_Icc).inter_right
      ((hQc.preimage (hb.1 i').continuous).inter hN'.isClosed_compl)
    let g : ℝ × ℝ → ℝ := fun q => |q.2| + |(invFunOn χ (J ×ˢ U) (b i' q)).1 - r|
    have hg : ContinuousOn g A := fun q hq => by
      have h1 := (h.eventually_contDiffAt_coord (hb.1 i')
        (image_mono hQ hq.2.1)).self_of_nhds.2.continuousAt
      exact (continuousAt_snd.abs.add
        ((continuousAt_fst.comp h1).sub continuousAt_const).abs).continuousWithinAt
    obtain ⟨c, hc, hcg⟩ := hA.exists_forall_le' hg (a := 0) fun q hq => by
      refine (add_nonneg (abs_nonneg _) (abs_nonneg _)).lt_of_ne' fun h0 => hq.2.2 ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h0
      obtain ⟨z, hz, hzq⟩ := hq.2.1
      rw [← hzq, h.injOn.leftInvOn_invFunOn (hQ hz), abs_eq_zero, sub_eq_zero] at h2
      obtain ⟨j, hj, m, hm⟩ := hcomp i' q.1 ⟨z, ⟨h2, (hQ hz).2⟩, by
        rw [hzq, show (q.1, (0 : ℝ)) = q from Prod.ext rfl (abs_eq_zero.1 h1).symm]⟩
      refine ⟨j, hj, -m, ?_⟩
      rw [hm, abs_eq_zero.1 h1]
      simpa using hjN j
    filter_upwards [Ioc_mem_nhdsGT hδ₀, Ioc_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (half_pos hc)]
      with δ h1 h2 h3 s t ht r' hr' x hx hst
    have hr0 : |r' - r| ≤ δ := abs_le.2 ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    have hz : (r', x) ∈ Q := ⟨⟨by linarith [hr'.1, h1.2], by linarith [hr'.2, h1.2]⟩, hx⟩
    have hfr : b i' (Int.fract s, t) = χ (r', x) := by
      rw [← hst, ← apply_add_int_of_periodic (hb.2.1 i') ⌊s⌋ (Int.fract s) t, Int.fract_add_floor]
    by_contra hcon
    have hq : (Int.fract s, t) ∈ A := by
      refine ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 (ht.trans h2.2)⟩,
        ⟨_, hz, hfr.symm⟩, ?_⟩
      rintro ⟨j, hj, m, hm⟩
      refine hcon ⟨j, hj, m - ⌊s⌋, ?_⟩
      have e : s + ((m - ⌊s⌋ : ℤ) : ℝ) = Int.fract s + m := by
        rw [Int.cast_sub, ← Int.self_sub_floor]
        ring
      rwa [e]
    have h4 := hcg _ hq
    simp only [g, hfr, h.injOn.leftInvOn_invFunOn (hQ hz)] at h4
    linarith [h3.2]
  filter_upwards [eventually_all.2 hup, eventually_all.2 hdown, Ioc_mem_nhdsGT hδ₀,
    Ioc_mem_nhdsGT one_pos] with δ h1 h2 h3 h3' t ht r' hr' x hx
  have hr0 : r' ∈ Icc (r - δ₀) (r + δ₀) :=
    ⟨by linarith [hr'.1, h3.2], by linarith [hr'.2, h3.2]⟩
  constructor
  · rintro ⟨i', s, hst⟩
    have hxK : x ∈ K := hbK r' hr0 x hx ⟨i', s, t, ht.trans h3'.2, hst⟩
    obtain ⟨j, rfl, m, hm⟩ := h2 i' s t ht r' hr' x hxK hst
    obtain ⟨h4, h5⟩ := hN j _ hm
    rw [apply_add_int_of_periodic (hb.2.1 (i j)), hst] at h4
    exact ⟨j, congrArg Prod.snd (h.injOn ⟨hJ hr0, hx⟩ h5 h4).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨q, hq, rfl, rfl⟩ := h1 j r' hr' t ht
    exact ⟨i j, q.1, (hN j q hq).1⟩

end IsStraightAt

end FurtherNotions.KirbyFullness

end
