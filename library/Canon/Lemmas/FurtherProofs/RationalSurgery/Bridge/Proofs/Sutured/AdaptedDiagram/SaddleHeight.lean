/-
A height with saddles only, all at level zero, on a surface with boundary.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.MorseExtension
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.AdaptedDiagram.SurfacePair
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.OutwardHalfSpace

/-!
# Heights with saddles only on surfaces

A surface is given with a height and a field near its boundary: the field runs along the boundary
where the height is between the ends and the height increases along it except at some boundary
points at the ends.  If every component reaches both ends, there are a height and a field that
agree with these near the boundary, whose zeros are finitely many saddles at height zero and
along which the height increases elsewhere.

## Main results

* `Sutured.exists_saddleHeight`: the height and the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.Sutured

open _root_.Sutured
open FurtherProofs.RationalSurgery
open EndFlow

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P] [IsManifold (𝓡 2) ∞ P] {ι : P → S}

variable [CompactSpace S] [T2Space S]

/-- On a surface whose components reach both ends, a height and a field given near the boundary
extend to a height and a field with finitely many zeros, all saddles at height zero, such that
the height increases along the field elsewhere off the exceptional boundary points. -/
theorem exists_saddleHeight {g₀ : S → ℝ} {X₀ : ∀ x : S, TangentSpace (𝓡∂ 2) x} {U E : Set S}
    (hg₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g₀)
    (hX₀ : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun x => (⟨x, X₀ x⟩ : TangentBundle (𝓡∂ 2) S))
    (hU : IsOpen U) (hUb : (𝓡∂ 2).boundary S ⊆ U)
    (hE : ∀ x ∈ E, x ∈ (𝓡∂ 2).boundary S ∧ |g₀ x| = 1)
    (hle : ∀ x, |g₀ x| ≤ 1) (hlt : ∀ x ∈ (𝓡∂ 2).interior S, |g₀ x| < 1)
    (hne : ∀ x ∈ U, X₀ x ≠ 0) (hd : ∀ x ∈ E, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g₀ x ≠ 0)
    (hinc : ∀ x ∈ U, x ∉ E → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g₀ x (X₀ x)))
    (htan : ∀ x ∈ (𝓡∂ 2).boundary S, |g₀ x| < 1 →
      ¬Manifold.IsOutwardPointing (𝓡∂ 2) x (X₀ x) ∧ ¬Manifold.IsOutwardPointing (𝓡∂ 2) x (-X₀ x))
    (hends : ∀ x : S, ∀ r : ℝ, |r| = 1 → ∃ b ∈ connectedComponent x, g₀ b = r) :
    ∃ (g : S → ℝ) (X : ∀ x : S, TangentSpace (𝓡∂ 2) x),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      (∀ x ∈ (𝓡∂ 2).boundary S, g =ᶠ[𝓝 x] g₀ ∧ ∀ᶠ y in 𝓝 x, X y = X₀ y) ∧
      (∀ x, |g x| ≤ 1) ∧ (∀ x ∈ (𝓡∂ 2).interior S, |g x| < 1) ∧ {x | X x = 0}.Finite ∧
      (∀ p, X p = 0 → g p = 0 ∧ p ∈ (𝓡∂ 2).interior S ∧
        ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S, p ∈ e.source ∧
          e.source ⊆ (𝓡∂ 2).interior S ∧ ∀ q ∈ e.source,
            (show EuclideanSpace ℝ (Fin 2) from
                mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun r => (e r).1) q (X q)) =
              WithLp.toLp 2 fun i : Fin 2 =>
                (if (i : ℕ) < 1 then -1 else 1) * ((e q).1 i - (e p).1 i)) ∧
      ∀ x, x ∉ E → X x ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x)) := by
  classical
  obtain ⟨P, _, _, _, _, ι, hι₁, hι₂, hι₃⟩ := Canon.exists_interiorManifold (𝓡∂ 2) S
  have hι : IsInteriorModel (n := 2) ι := ⟨hι₁, hι₂, hι₃⟩
  obtain ⟨f, w, V, hVo, hVb, hVeq, hfs, hws, hfle, hfint, hwb, hwfin, hwlin, hwinc⟩ :=
    exists_morseExtension hι hg₀ hX₀ hU hUb isClosed_empty (empty_subset U)
      (fun x hx => (hE x hx).1) hle hlt (finite_empty.subset fun x hx => hne x hx.1 hx.2)
      (fun x hx => hne x (hUb hx))
      (fun x hx _ => by
        by_cases hxE : x ∈ E
        · exact hd x hxE
        · intro h0
          have := hinc x hx hxE
          rw [h0] at this
          exact lt_irrefl _ this) fun x hx _ => hinc x hx
  rw [union_empty] at hVb
  -- slow the field at the ends
  obtain ⟨c, hc, hcw⟩ : ∃ c ∈ Ioo (0 : ℝ) 1, ∀ y, pullField ι w y = 0 → |f (ι y)| < c := by
    have h0 : ∀ᶠ c in 𝓝[<] (1 : ℝ), ∀ y ∈ {y | pullField ι w y = 0}, |f (ι y)| < c :=
      hwfin.eventually_all.2 fun y _ => nhdsWithin_le_nhds (Ioi_mem_nhds (hfint y))
    obtain ⟨c, hc, hc'⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT (one_pos (α := ℝ))) h0)
    exact ⟨c, hc, hc'⟩
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  set ρ : ℝ → ℝ := fun t => Real.smoothTransition ((1 - t ^ 2) / (1 - c ^ 2))
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hρpos : ∀ t, 0 < ρ t ↔ |t| < 1 := fun t => by
    rw [← sq_lt_one_iff_abs_lt_one]
    constructor
    · intro h
      by_contra hn
      exact h.ne' (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hn]) hc2.le))
    · exact fun h => Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 h) hc2)
  have hρ0 : ∀ q, |f q| = 1 → ρ (f q) = 0 := fun q hq =>
    le_antisymm (not_lt.1 fun h => ((hρpos _).1 h).ne hq) (Real.smoothTransition.nonneg _)
  have hρ1 : ∀ y, pullField ι w y = 0 → ∀ᶠ r in 𝓝 (ι y), ρ (f r) = 1 := fun y hy => by
    filter_upwards [(isOpen_lt (continuous_abs.comp hfs.continuous) continuous_const).mem_nhds
      (show |f (ι y)| < c from hcw y hy)] with r hr
    refine Real.smoothTransition.one_of_one_le ((one_le_div hc2).2 ?_)
    have : f r ^ 2 ≤ c ^ 2 := sq_le_sq.2 ((show |f r| < c from hr).le.trans (le_abs_self c))
    linarith
  have hρi : ∀ y, 0 < ρ (f (ι y)) := fun y => (hρpos _).2 (hfint y)
  have hnotE : ∀ q, |f q| < 1 → q ∉ E := fun q hq hqE =>
    absurd ((hVeq q (hVb (hE q hqE).1)).1.symm ▸ (hE q hqE).2) hq.ne
  set v : S → EuclideanSpace ℝ (Fin 2) := fun q => ρ (f q) • w q
  have hvw : ∀ y, pullField ι v y = 0 ↔ pullField ι w y = 0 := fun y => by
    rw [hι.pullField_eq_zero_iff, hι.pullField_eq_zero_iff, smul_eq_zero, or_iff_right (hρi y).ne']
  have hpair : IsEndPair ι v f := by
    refine ⟨hι, (hρs.contMDiff.comp hfs).smul_section hws, hfs, hfle, hfint, fun q hq => ?_,
      fun q hq => ?_, fun y hy => ?_, hwfin.subset fun y hy => (hvw y).1 hy, fun q hq => ?_⟩
    · show (ρ (f q) • w q) 0 = 0
      rcases (hfle q).lt_or_eq with h1 | h1
      · rw [(hVeq q (hVb hq)).1] at h1
        obtain ⟨ho, ho'⟩ := htan q hq h1
        replace ho := mt (Manifold.isOutwardPointing_iff_apply_zero_neg q _).2 ho
        replace ho' := mt (Manifold.isOutwardPointing_iff_apply_zero_neg q _).2 ho'
        have h0 : (show EuclideanSpace ℝ (Fin 2) from X₀ q) 0 = 0 :=
          le_antisymm (not_lt.1 fun h => ho' ⟨hq, neg_lt_zero.2 h⟩)
            (not_lt.1 fun h => ho ⟨hq, h⟩)
        rw [PiLp.smul_apply, (hVeq q (hVb hq)).2]
        exact mul_eq_zero_of_right _ h0
      · simp [hρ0 q h1]
    · constructor
      · intro h0
        by_contra hn
        exact hwb q hq ((smul_eq_zero.1 h0).resolve_left
          ((hρpos _).2 (lt_of_le_of_ne (hfle q) hn)).ne')
      · intro h1
        show ρ (f q) • w q = 0
        rw [hρ0 q h1, zero_smul]
    · obtain ⟨i, hi⟩ := (hwlin y ((hvw y).1 hy)).resolve_left fun h => hne _ h.1 h.2.2
      refine ⟨i, hi.congr ?_⟩
      filter_upwards [hι.contMDiff.continuous.continuousAt.eventually (hρ1 y ((hvw y).1 hy))]
        with z hz
      exact hι.pullField_congr (show ρ (f (ι z)) • w (ι z) = w (ι z) by rw [hz, one_smul])
    · obtain ⟨hρq, hwq⟩ := smul_ne_zero_iff.1 hq
      have hpos : 0 < ρ (f q) := (Real.smoothTransition.nonneg _).lt_of_ne' hρq
      refine lt_of_lt_of_eq (mul_pos hpos (hwinc q hwq (hnotE q ((hρpos _).1 hpos)))) ?_
      exact (map_smul (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f q) _ _).symm
  -- every component reaches both ends
  have hreach : ∀ r : ℝ, |r| = 1 → ∀ z, ∃ b ∈ connectedComponent z, f b = r := fun r hr z => by
    obtain ⟨b, hbz, hb⟩ := hends z r hr
    refine ⟨b, hbz, ((hVeq b (hVb ?_)).1).trans hb⟩
    rw [← (𝓡∂ 2).compl_interior]
    exact fun hi => (hlt b hi).ne (by rw [hb, hr])
  obtain ⟨v', f', h', hch, hzero⟩ :=
    hpair.exists_saddles_at_zero (hreach (-1) (by norm_num)) (hreach 1 abs_one)
  obtain ⟨K, hK, hKe⟩ := hch.exists_compact
  have hKc : IsClosed (ι '' K) := (hK.image hι.contMDiff.continuous).isClosed
  have hKb : ∀ q ∈ (𝓡∂ 2).boundary S, q ∉ ι '' K := by
    rintro q hq ⟨y, -, rfl⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hι.mem_interior y) hq
  -- speed it up again where it changed
  let X : S → EuclideanSpace ℝ (Fin 2) := fun q =>
    if q ∈ ι '' K then (ρ (f q))⁻¹ • v' q else w q
  have hXw : ∀ q ∉ ι '' K, X q = w q := fun q hq => if_neg hq
  have hXv : ∀ y, X (ι y) = (ρ (f (ι y)))⁻¹ • v' (ι y) := fun y => by
    by_cases hy : ι y ∈ ι '' K
    · exact if_pos hy
    · refine (if_neg hy).trans ?_
      rw [(hKe _ hy).1]
      exact (inv_smul_smul₀ (hρi y).ne' (w (ι y))).symm
  have hX0 : ∀ y, X (ι y) = 0 ↔ pullField ι v' y = 0 := fun y => by
    rw [hι.pullField_eq_zero_iff, hXv, smul_eq_zero, or_iff_right (inv_ne_zero (hρi y).ne')]
  have hXr : ∀ q, X q = 0 → ∃ y, ι y = q := fun q hq => by
    by_contra hn
    have hb : q ∈ (𝓡∂ 2).boundary S := by
      rw [← (𝓡∂ 2).compl_interior]
      exact fun hi => hn (hι.range_eq.ge hi)
    exact hwb q hb ((hXw q (hKb q hb)).symm.trans hq)
  refine ⟨f', X, h'.contMDiff_height, fun q => ?_, fun q hq => ?_, h'.abs_le, fun q hq => ?_, ?_,
    fun p hp => ?_, fun q hqE hq => ?_⟩
  · by_cases hq : q ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hq
      refine (((hρs.contMDiff.comp hfs).contMDiffAt.inv₀ (hρi y).ne').smul_section
        h'.contMDiff_field.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hι.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self y)]
      rintro _ ⟨z, rfl⟩
      exact congrArg _ (hXv z)
    · exact hws.contMDiffAt.congr_of_eventuallyEq
        (by filter_upwards [hKc.isOpen_compl.mem_nhds hq] with r hr; rw [hXw r hr])
  · have hev : ∀ᶠ r in 𝓝 q, r ∈ V ∩ (ι '' K)ᶜ :=
      (hVo.inter hKc.isOpen_compl).mem_nhds ⟨hVb hq, hKb q hq⟩
    exact ⟨hev.mono fun r hr => (hKe r hr.2).2.trans (hVeq r hr.1).1,
      hev.mono fun r hr => (hXw r hr.2).trans (hVeq r hr.1).2⟩
  · obtain ⟨y, rfl⟩ := hι.range_eq.ge hq
    exact h'.abs_lt y
  · refine (h'.finite_zero.image ι).subset fun q hq => ?_
    obtain ⟨y, rfl⟩ := hXr q hq
    exact ⟨y, (hX0 y).1 hq, rfl⟩
  · obtain ⟨y, rfl⟩ := hXr p hp
    have hy := (hX0 y).1 hp
    obtain ⟨hsad, hlev⟩ := hzero y hy
    obtain ⟨hy0, hev⟩ := hch.of_zero y hy
    refine ⟨hlev, hι.mem_interior y, exists_linearChart hι hsad ?_⟩
    have hnear : ∀ᶠ r in 𝓝 (ι y), X r = v' r := by
      rw [← hι.isOpenEmbedding.map_nhds_eq, eventually_map]
      filter_upwards [hι.contMDiff.continuous.continuousAt.eventually (hρ1 y ((hvw y).1 hy0))]
        with z hz
      rw [hXv, hz, inv_one, one_smul]
    exact hnear
  · by_cases hqK : q ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hqK
      have hv : v' (ι y) ≠ 0 := fun h0 => hq ((hX0 y).2 ((hι.pullField_eq_zero_iff v' y).2 h0))
      refine lt_of_lt_of_eq (mul_pos (inv_pos.2 (hρi y)) (h'.increases _ hv)) ?_
      rw [hXv]
      exact (map_smul (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f' (ι y)) _ _).symm
    · have hev : f' =ᶠ[𝓝 q] f :=
        eventually_of_mem (hKc.isOpen_compl.mem_nhds hqK) fun r hr => (hKe r hr).2
      rw [hev.mfderiv_eq, hXw q hqK]
      exact hwinc q (by rwa [← hXw q hqK]) hqE

end FurtherProofs.RationalSurgery.Sutured
