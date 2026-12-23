/-
The complement of closed bands is the complement of their cores.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocalAtTarget

/-!
# Collapsing disjoint bands

## Main results

* `FurtherTheory.CutPieces.nonempty_homeomorph_compl_cores`: in a compact space the complement of
  the closed bands `|t| ≤ 1` of disjoint annuli is homeomorphic to the complement of their cores.
-/

open Set Function Topology Filter

noncomputable section

namespace FurtherTheory.CutPieces

/-- The map of the line that collapses `[-1, 1]` to zero and fixes the points beyond `±2`. -/
def collapseLine (t : ℝ) : ℝ :=
  max 0 (min t (2 * t - 2)) + min 0 (max t (2 * t + 2))

/-- The map on negative numbers. -/
theorem collapseLine_of_le {t : ℝ} (h : t ≤ 0) : collapseLine t = min 0 (max t (2 * t + 2)) := by
  rw [collapseLine, max_eq_left ((min_le_left _ _).trans h), zero_add]

/-- The map on positive numbers. -/
theorem collapseLine_of_ge {t : ℝ} (h : 0 ≤ t) : collapseLine t = max 0 (min t (2 * t - 2)) := by
  rw [collapseLine, min_eq_left (h.trans (le_max_left _ _)), add_zero]

/-- The map is continuous. -/
theorem continuous_collapseLine : Continuous collapseLine := by
  unfold collapseLine
  fun_prop

/-- Beyond `±2` nothing moves. -/
theorem collapseLine_eq_self {t : ℝ} (h : 2 ≤ |t|) : collapseLine t = t := by
  rcases le_abs.1 h with h | h
  · rw [collapseLine_of_ge (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [collapseLine_of_le (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]

/-- Exactly the band goes to zero. -/
theorem collapseLine_eq_zero_iff {t : ℝ} : collapseLine t = 0 ↔ t ∈ Icc (-1 : ℝ) 1 := by
  rcases le_total 0 t with h | h
  · rw [collapseLine_of_ge h, max_eq_left_iff, min_le_iff]
    exact ⟨fun h' => ⟨by linarith, by rcases h' with h' | h' <;> linarith⟩, fun h' =>
      Or.inr (by linarith [h'.2])⟩
  · rw [collapseLine_of_le h, min_eq_left_iff, le_max_iff]
    exact ⟨fun h' => ⟨by rcases h' with h' | h' <;> linarith, by linarith⟩, fun h' =>
      Or.inr (by linarith [h'.1])⟩

/-- Off the band the map is one to one. -/
theorem injOn_collapseLine : InjOn collapseLine (Icc (-1 : ℝ) 1)ᶜ := by
  have key : ∀ {t : ℝ}, t ∉ Icc (-1 : ℝ) 1 →
      (1 < t ∧ collapseLine t = min t (2 * t - 2) ∧ 0 < collapseLine t) ∨
        (t < -1 ∧ collapseLine t = max t (2 * t + 2) ∧ collapseLine t < 0) := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · have h' : max t (2 * t + 2) < 0 := max_lt (by linarith) (by linarith)
      rw [collapseLine_of_le (by linarith), min_eq_right h'.le]
      exact Or.inr ⟨h, rfl, h'⟩
    · have h' : 0 < min t (2 * t - 2) := lt_min (by linarith) (by linarith)
      rw [collapseLine_of_ge (by linarith), max_eq_right h'.le]
      exact Or.inl ⟨h, rfl, h'⟩
  intro t ht s hs hts
  rcases key ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases key hs with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
  · rw [h2, k2] at hts
    rcases min_cases t (2 * t - 2) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases min_cases s (2 * s - 2) with ⟨c, d⟩ | ⟨c, d⟩ <;> linarith
  · linarith
  · linarith
  · rw [h2, k2] at hts
    rcases max_cases t (2 * t + 2) with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rcases max_cases s (2 * s + 2) with ⟨c, d⟩ | ⟨c, d⟩ <;> linarith

/-- The map of the line is onto. -/
theorem surjective_collapseLine : Surjective collapseLine :=
  continuous_collapseLine.surjective
    (tendsto_id.congr' ((eventually_ge_atTop 2).mono fun t ht =>
      (collapseLine_eq_self (ht.trans (le_abs_self t))).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-2)).mono fun t ht =>
      (collapseLine_eq_self (le_abs.2 (Or.inr (by linarith)))).symm))

/-- In a compact space the complement of the closed bands `|t| ≤ 1` of disjoint annuli is
homeomorphic to the complement of their cores. -/
theorem nonempty_homeomorph_compl_cores {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] {ι : Type*} [Finite ι] {b : ι → Circle × ℝ → S}
    (hb : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    Nonempty (↥(⋃ i, b i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ ≃ₜ
      ↥(⋃ i, range fun z : Circle => b i (z, 0))ᶜ) := by
  classical
  let r : S → S := fun x => if h : ∃ (i : ι) (p : Circle × ℝ), b i p = x then
    b h.choose (h.choose_spec.choose.1, collapseLine h.choose_spec.choose.2) else x
  have hrb : ∀ i p, r (b i p) = b i (p.1, collapseLine p.2) := fun i p => by
    have h : ∃ (j : ι) (q : Circle × ℝ), b j q = b i p := ⟨i, p, rfl⟩
    have h1 := h.choose_spec.choose_spec
    have h2 : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, h1⟩ ⟨p, rfl⟩
    simp only [r, dif_pos h]
    generalize h.choose_spec.choose = q at h1 ⊢
    generalize h.choose = j at h1 h2 ⊢
    subst h2
    rw [(hb j).injective h1]
  have hro : ∀ x, (∀ i, x ∉ range (b i)) → r x = x := fun x hx =>
    dif_neg fun ⟨i, p, hp⟩ => hx i ⟨p, hp⟩
  have hrc : Continuous r := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : ∃ i, x ∈ range (b i)
    · obtain ⟨i, p, rfl⟩ := hx
      rw [(hb i).continuousAt_iff.symm]
      have h : r ∘ b i = fun p => b i (p.1, collapseLine p.2) := funext (hrb i)
      rw [h]
      exact ((hb i).continuous.comp
        (continuous_fst.prodMk (continuous_collapseLine.comp continuous_snd))).continuousAt
    · push Not at hx
      have hK : IsClosed (⋃ i, b i '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
        isClosed_iUnion_of_finite fun i =>
          ((isCompact_univ.prod isCompact_Icc).image (hb i).continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => by
        obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
        exact hx i ⟨p, hp⟩] with y hy
      by_cases hyr : ∃ i, y ∈ range (b i)
      · obtain ⟨i, p, rfl⟩ := hyr
        rw [hrb, collapseLine_eq_self]
        · rfl
        · by_contra! h
          exact hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, (abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, rfl⟩)
      · push Not at hyr
        exact (hro y hyr).symm
  set U : Set S := (⋃ i, range fun z : Circle => b i (z, 0))ᶜ with hU
  have hbU : ∀ i p, b i p ∈ U ↔ p.2 ≠ 0 := fun i p => by
    rw [hU, mem_compl_iff, not_iff_not, mem_iUnion]
    constructor
    · rintro ⟨j, z, hz⟩
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, hz⟩ ⟨p, rfl⟩
      rw [← (hb j).injective hz]
    · exact fun h => ⟨i, p.1, congrArg (b i) (Prod.ext rfl h.symm)⟩
  have hoU : ∀ x, (∀ i, x ∉ range (b i)) → x ∈ U := fun x hx h => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact hx i ⟨_, hz⟩
  have hpre : r ⁻¹' U = (⋃ i, b i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := by
    ext x
    by_cases hx : ∃ i, x ∈ range (b i)
    · obtain ⟨i, p, rfl⟩ := hx
      rw [mem_preimage, hrb, hbU, ne_eq, collapseLine_eq_zero_iff, mem_compl_iff, not_iff_not,
        mem_iUnion]
      refine ⟨fun h => ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩, ?_⟩
      rintro ⟨j, q, ⟨-, hq⟩, hqp⟩
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, hqp⟩ ⟨p, rfl⟩
      exact (hb j).injective hqp ▸ hq
    · push Not at hx
      refine iff_of_true ?_ fun h => ?_
      · rw [mem_preimage, hro x hx]
        exact hoU x hx
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
        exact hx i ⟨p, hp⟩
  have hbij : Bijective (U.restrictPreimage r) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : r x = r y := congrArg Subtype.val hxy
      refine Subtype.ext ?_
      by_cases hxr : ∃ i, x ∈ range (b i) <;> by_cases hyr : ∃ i, y ∈ range (b i)
      · obtain ⟨i, p, rfl⟩ := hxr
        obtain ⟨j, q, rfl⟩ := hyr
        rw [hrb, hrb] at hxy'
        obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (hd hne) ⟨_, hxy'⟩ ⟨_, rfl⟩
        have h := (hb i).injective hxy'
        rw [Prod.mk.injEq] at h
        rw [mem_preimage, hrb, hbU, ne_eq, collapseLine_eq_zero_iff] at hx hy
        exact congrArg (b i) (Prod.ext h.1 (injOn_collapseLine hx hy h.2))
      · obtain ⟨i, p, rfl⟩ := hxr
        push Not at hyr
        rw [hrb, hro y hyr] at hxy'
        exact absurd ⟨_, hxy'⟩ (hyr i)
      · obtain ⟨i, p, rfl⟩ := hyr
        push Not at hxr
        rw [hrb, hro x hxr] at hxy'
        exact absurd ⟨_, hxy'.symm⟩ (hxr i)
      · push Not at hxr hyr
        rwa [hro x hxr, hro y hyr] at hxy'
    · rintro ⟨y, hy⟩
      by_cases hyr : ∃ i, y ∈ range (b i)
      · obtain ⟨i, ⟨z, s⟩, rfl⟩ := hyr
        obtain ⟨t, rfl⟩ := surjective_collapseLine s
        exact ⟨⟨b i (z, t), by rwa [mem_preimage, hrb]⟩, Subtype.ext (hrb i (z, t))⟩
      · push Not at hyr
        exact ⟨⟨y, by rwa [mem_preimage, hro y hyr]⟩, Subtype.ext (hro y hyr)⟩
  exact ⟨(Homeomorph.setCongr hpre.symm).trans
    ((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
      hrc.restrictPreimage (IsClosedMap.restrictPreimage hrc.isClosedMap U))⟩

end FurtherTheory.CutPieces

end
