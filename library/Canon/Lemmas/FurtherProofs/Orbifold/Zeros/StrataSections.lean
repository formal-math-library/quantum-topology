/-
Sections over orbifolds with any local groups, with zeros in a given open set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Move
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.NearStratum

/-!
# Sections with zeros in a given open set, over all orbifolds

The zeros of a section of a quaternionic bundle over a four-dimensional orbifold are moved along the
strata, first at the points with the largest local groups.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_zero_mem_of_localOrder`: moving all zeros
  of a section into an open set.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]

/-- **Sections with zeros in a given open set.**  The section `f` is given by the smooth sections
`g i * f` over the open sets `A i`.  Off a compact set in their union its zeros are in the open set
`Q`.  Then it can be changed on a compact set in the union such that all zeros are in `Q`, if this
set meets all parts of the strata of the union. -/
theorem QuaternionBundle.exists_forall_zero_mem_of_localOrder {T : MetricFrame I X 4}
    (F : QuaternionBundle T) {ι : Type*} {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    {g : ι → X → ℍ[ℝ]} (hg : ∀ i x, g i x ≠ 0)
    (hgA : ∀ i j, ∀ x ∈ A i ∩ A j, F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x) {Q : Set X}
    (hQ : IsOpen Q)
    (hQS : ∀ x ∈ ⋃ i, A i, ∃ C ⊆ ⋃ i, A i, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Q).Nonempty ∧
      ∀ y ∈ C, localOrder I y = localOrder I x) {f : X → ℍ[ℝ]}
    (hf : ∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f y) x) {K : Set X} (hK : IsCompact K)
    (hKA : K ⊆ ⋃ i, A i) (hfK : ∀ x ∉ K, f x = 0 → x ∈ Q) :
    ∃ f' : X → ℍ[ℝ], (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f' y) x) ∧
      (∃ C ⊆ ⋃ i, A i, IsCompact C ∧ EqOn f' f Cᶜ) ∧ ∀ x, f' x = 0 → x ∈ Q := by
  have := locallyCompactSpace_quotient I X
  set D := ⋃ i, A i
  have hD : IsOpen D := isOpen_iUnion hA
  let Φ : Set (X → ℍ[ℝ]) := {f' | (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f' y) x) ∧
    ∃ C ⊆ D, IsCompact C ∧ EqOn f' f Cᶜ}
  -- the zeros on one stratum near a point
  have key (x : X) (hx : x ∈ D) : ∃ K ∈ 𝓝 x, ∀ y ∈ K, localOrder I y = localOrder I x →
      ∀ N ∈ 𝓝 y, ∀ f ∈ Φ, ∀ L, IsClosed L →
        (∀ z ∈ L ∩ D, localOrder I z = localOrder I x → f z ≠ 0) → ∃ f' ∈ Φ, ∃ C, IsCompact C ∧
          (∀ z ∈ C, localOrder I z ≤ localOrder I x) ∧ EqOn f' f Cᶜ ∧
            ∀ z ∈ (L ∪ K) ∩ D, z ∉ N → localOrder I z = localOrder I x → f' z ≠ 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hiD : A i ⊆ D := subset_iUnion A i
    obtain ⟨K, hK, hKA, hK'⟩ := F.exists_ne_zero_near_of_localOrder ((hA i).mem_nhds hi)
    refine ⟨K, hK, fun y hy hyx N hN f₀ hf L hL hfL => ?_⟩
    obtain ⟨f₁, C, hC, hCA, hCS, h1, h2, h3⟩ := hK' y hy hyx N hN (fun y => g i y * f₀ y) (hf.1 i)
      L hL fun z hz hzx => mul_ne_zero (hg i z) (hfL z ⟨hz.1, hiD hz.2⟩ hzx)
    have h4 : EqOn (fun z => (g i z)⁻¹ * f₁ z) f₀ Cᶜ := fun z hz =>
      (congrArg ((g i z)⁻¹ * ·) (h1 hz)).trans (inv_mul_cancel_left₀ (hg i z) _)
    obtain ⟨C₀, hC₀D, hC₀, h0⟩ := hf.2
    refine ⟨fun z => (g i z)⁻¹ * f₁ z, ⟨fun j z hz => ?_, C₀ ∪ C, union_subset hC₀D (hCA.trans hiD),
      hC₀.union hC, fun z hz => (h4 fun h => hz (.inr h)).trans (h0 fun h => hz (.inl h))⟩, C, hC,
        hCS, h4, fun z hz hzN hzx => ?_⟩
    · by_cases hzi : z ∈ A i
      · have h5 := isSmoothAt_mul (hgA j i z ⟨hz, hzi⟩) (h2 z hzi)
        simpa only [mul_assoc] using h5
      · refine MetricBundle.IsSmoothAt.congr_of_eventuallyEq (hf.1 j z hz) ?_
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hzi (hCA h)] with y hy
          using congrArg (g j y * ·) (h4 hy)
    · by_cases hzi : z ∈ A i
      · exact mul_ne_zero (inv_ne_zero (hg i z)) (h3 z hzi hz.1 hzN hzx)
      · rw [h4 fun h => hzi (hCA h)]
        exact hfL z ⟨hz.1.resolve_right fun h => hzi (hKA h), hz.2⟩ hzx
  -- off the union the zeros do not change
  have hout {f₁} (h1 : f₁ ∈ Φ) {x} (hx : x ∉ D) (h0 : f₁ x = 0) : x ∈ Q := by
    obtain ⟨C, hCD, -, h2⟩ := h1.2
    exact hfK x (mt (@hKA x) hx) ((h2 (mt (@hCD x) hx)).symm.trans h0)
  -- the local groups are bounded
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ K, localOrder I x ≤ n := by
    refine hK.induction_on (p := fun A => ∃ n, ∀ x ∈ A, localOrder I x ≤ n) ⟨0, by simp⟩
      (fun A B hAB => Exists.imp fun _ h x hx => h x (hAB hx)) ?_ fun x hx =>
        ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_localOrder_le I x), _, fun y hy => hy⟩
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a b, fun x hx => hx.elim (fun h => (ha x h).trans (le_max_left _ _))
      fun h => (hb x h).trans (le_max_right _ _)⟩
  suffices h : ∀ m ≤ n, ∃ f₁ ∈ Φ, ∀ x, n - m < localOrder I x → f₁ x = 0 → x ∈ Q by
    obtain ⟨f₁, hf₁, h1⟩ := h n le_rfl
    exact ⟨f₁, hf₁.1, hf₁.2, fun x => h1 x (by rw [Nat.sub_self]; exact localOrder_pos I x)⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨f, ⟨hf, ∅, empty_subset _, isCompact_empty, eqOn_refl _ _⟩,
      fun x hx => hfK x fun h => (hn x h).not_gt hx⟩
  | succ m ih =>
    intro hm
    obtain ⟨f₁, hf₁, hz₁⟩ := ih (by omega)
    obtain ⟨q, hq⟩ : ∃ q, n - m = q + 1 := ⟨n - m - 1, by omega⟩
    rw [hq] at hz₁
    rw [show n - (m + 1) = q by omega]
    have h0 : IsOpen {x ∈ D | f₁ x ≠ 0} := isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      filter_upwards [hD.mem_nhds hx.1, (MetricBundle.IsSmoothAt.continuousAt_norm
        (hf₁.1 i x hi)).eventually_ne (norm_ne_zero_iff.2 (mul_ne_zero (hg i x) hx.2))]
        with y hyD hy using ⟨hyD, fun hy0 => hy (by rw [hy0, mul_zero, norm_zero])⟩
    have hS : IsOpen {x : X | localOrder I x ≤ q} := isOpen_iff_mem_nhds.2 fun x hx =>
      (eventually_localOrder_le I x).mono fun y hy => hy.trans hx
    obtain ⟨C₁, hC₁D, hC₁, h₁⟩ := hf₁.2
    obtain ⟨f₂, hf₂, -, hz₂⟩ : ∃ f₂ ∈ {f ∈ Φ | ∀ x, q + 1 < localOrder I x → f x = 0 → x ∈ Q},
        (∃ C, IsCompact C ∧ EqOn f₂ f₁ Cᶜ) ∧
          ∀ x ∈ {x ∈ D | localOrder I x = q + 1}, f₂ x = 0 → x ∈ Q := by
      refine FurtherProofs.Orbifold.exists_forall_zero_mem
        (K := (K ∪ C₁) \ ({x ∈ D | f₁ x ≠ 0} ∪ Q ∪ {x | localOrder I x ≤ q})) (fun x hx => ?_) hQ
          (fun x hx => ?_) ⟨hf₁, hz₁⟩ ((hK.union hC₁).diff ((h0.union hQ).union hS))
            (fun x hx => ?_) fun x hx hx0 => ?_
      · obtain ⟨K, hK, h⟩ := key x hx.1
        refine ⟨K, hK, fun y hy N hN f hf L hL hfL => ?_⟩
        obtain ⟨f', hf', C, hC, hCS, h1, h2⟩ := h y hy.1 (hy.2.2.trans hx.2.symm) N hN f hf.1 L hL
          fun z hz hzx => hfL z ⟨hz.1, hz.2, hzx.trans hx.2⟩
        refine ⟨f', ⟨hf', fun z hz hz0 => hf.2 z hz ?_⟩, ⟨C, hC, h1⟩, fun z hz hzN =>
          h2 z ⟨hz.1, hz.2.1⟩ hzN (hz.2.2.trans hx.2.symm)⟩
        rwa [← h1 fun h => ((hCS z h).trans_eq hx.2).not_gt hz]
      · obtain ⟨C, hCD, hC, hxC, hCQ, h⟩ := hQS x hx.1
        exact ⟨C, fun y hy => ⟨hCD hy, (h y hy).trans hx.2⟩, hC, hxC, hCQ⟩
      · have hxD := union_subset hKA hC₁D hx.1
        have h2 : f₁ x = 0 := not_not.1 fun h => hx.2 (.inl (.inl ⟨hxD, h⟩))
        exact ⟨hxD, le_antisymm (not_lt.1 fun h => hx.2 (.inl (.inr (hz₁ x h h2))))
          (Nat.succ_le_of_lt (not_le.1 fun h => hx.2 (.inr h)))⟩
      · by_cases hxQ : x ∈ Q
        · exact .inr hxQ
        · refine .inl ⟨?_, fun h => ?_⟩
          · by_contra h
            exact hxQ (hfK x (fun h' => h (.inl h')) ((h₁ fun h' => h (.inr h')).symm.trans hx0))
          · rcases h with (h | h) | h
            exacts [h.2 hx0, hxQ h, Nat.not_succ_le_self q (hx.2.symm.trans_le h)]
    refine ⟨f₂, hf₂.1, fun x hx h2 => ?_⟩
    by_cases hxD : x ∈ D
    · rcases (Nat.succ_le_of_lt hx).eq_or_lt with h | h
      exacts [hz₂ x ⟨hxD, h.symm⟩ h2, hf₂.2 x h h2]
    · exact hout hf₂.1 hxD h2

end FurtherProofs.Orbifold
