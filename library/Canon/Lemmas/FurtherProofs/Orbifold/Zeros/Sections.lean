/-
Sections over orbifolds with zeros in a given open set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Move
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Near

/-!
# Sections with zeros in a given open set

A section of a quaternionic bundle over a four-dimensional orbifold without zeros off a compact set
can be changed such that its zeros are in a given open set.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_zero_mem_of_iUnion`: moving all zeros of
  a section into an open set.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_zero_mem_of_isOpen`,
  `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_zero_mem`: special cases.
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
set meets all parts of the singular set and of its complement in the union. -/
theorem QuaternionBundle.exists_forall_zero_mem_of_iUnion {T : MetricFrame I X 4}
    (F : QuaternionBundle T) {ι : Type*} {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    (h : ∀ i, ∀ x ∈ A i, IsDoubleAt I (lift x : Cover I X)) {g : ι → X → ℍ[ℝ]}
    (hg : ∀ i x, g i x ≠ 0)
    (hgA : ∀ i j, ∀ x ∈ A i ∩ A j, F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x) {Q : Set X}
    (hQ : IsOpen Q)
    (hQS : ∀ x ∈ ⋃ i, A i, ∃ C ⊆ ⋃ i, A i, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Q).Nonempty ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X) {f : X → ℍ[ℝ]}
    (hf : ∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f y) x) {K : Set X} (hK : IsCompact K)
    (hKA : K ⊆ ⋃ i, A i) (hfK : ∀ x ∉ K, f x = 0 → x ∈ Q) :
    ∃ f' : X → ℍ[ℝ], (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f' y) x) ∧
      (∃ C ⊆ ⋃ i, A i, IsCompact C ∧ EqOn f' f Cᶜ) ∧ ∀ x, f' x = 0 → x ∈ Q := by
  have := locallyCompactSpace_quotient I X
  set S := singularSet I X
  have hS : IsClosed S := isClosed_singularSet
  set D := ⋃ i, A i
  let Φ : Set (X → ℍ[ℝ]) := {f' | (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f' y) x) ∧
    ∃ C ⊆ D, IsCompact C ∧ EqOn f' f Cᶜ}
  -- the zeros of one kind near a point
  have key (x : X) (hx : x ∈ D) : ∃ K ∈ 𝓝 x, ∀ y ∈ K, (y ∈ S ↔ x ∈ S) → ∀ N ∈ 𝓝 y, ∀ f ∈ Φ,
      ∀ L, IsClosed L → (∀ z ∈ L ∩ D, (z ∈ S ↔ x ∈ S) → f z ≠ 0) → ∃ f' ∈ Φ, ∃ C, IsCompact C ∧
        (x ∉ S → Disjoint C S) ∧ EqOn f' f Cᶜ ∧
          ∀ z ∈ (L ∪ K) ∩ D, z ∉ N → (z ∈ S ↔ x ∈ S) → f' z ≠ 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hiD : A i ⊆ D := subset_iUnion A i
    obtain ⟨K, hK, hKA, hK'⟩ := F.exists_ne_zero_near (h i x hi) ((hA i).mem_nhds hi)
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
  -- the singular zeros
  obtain ⟨f₁, hf₁, -, hz₁⟩ :
      ∃ f₁ ∈ Φ, (∃ C, IsCompact C ∧ EqOn f₁ f Cᶜ) ∧ ∀ x ∈ S ∩ D, f₁ x = 0 → x ∈ Q := by
    refine FurtherProofs.Orbifold.exists_forall_zero_mem (fun x hx => ?_) hQ (fun x hx => ?_)
      ⟨hf, ∅, empty_subset _, isCompact_empty, eqOn_refl _ _⟩ (hK.inter_right hS)
      (fun x hx => ⟨hx.2, hKA hx.1⟩) fun x hx h0 => (em (x ∈ K)).imp (⟨·, hx.1⟩) fun h => hfK x h h0
    · obtain ⟨K, hK, h⟩ := key x hx.2
      refine ⟨K, hK, fun y hy N hN f hf L hL hfL => ?_⟩
      obtain ⟨f', hf', C, hC, -, h1, h2⟩ := h y hy.1 (iff_of_true hy.2.1 hx.1) N hN f hf L hL
        fun z hz hzx => hfL z ⟨hz.1, hzx.2 hx.1, hz.2⟩
      exact ⟨f', hf', ⟨C, hC, h1⟩, fun z hz hzN =>
        h2 z ⟨hz.1, hz.2.2⟩ hzN (iff_of_true hz.2.1 hx.1)⟩
    · obtain ⟨C, hCD, hC, hxC, hCQ, h⟩ := hQS x hx.2
      exact ⟨C, fun y hy => ⟨(h y hy).2 hx.1, hCD hy⟩, hC, hxC, hCQ⟩
  -- the other zeros
  have hD : IsOpen D := isOpen_iUnion hA
  have h0 : IsOpen {x ∈ D | f₁ x ≠ 0} := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    filter_upwards [hD.mem_nhds hx.1, (MetricBundle.IsSmoothAt.continuousAt_norm
      (hf₁.1 i x hi)).eventually_ne (norm_ne_zero_iff.2 (mul_ne_zero (hg i x) hx.2))] with y hyD hy
    exact ⟨hyD, fun hy0 => hy (by rw [hy0, mul_zero, norm_zero])⟩
  obtain ⟨C₁, hC₁D, hC₁, h₁⟩ := hf₁.2
  have hKD := union_subset hKA hC₁D
  obtain ⟨f₂, hf₂, -, hz₂⟩ : ∃ f₂ ∈ {f ∈ Φ | ∀ x ∈ S ∩ D, f x = 0 → x ∈ Q},
      (∃ C, IsCompact C ∧ EqOn f₂ f₁ Cᶜ) ∧ ∀ x ∈ Sᶜ ∩ D, f₂ x = 0 → x ∈ Q := by
    refine FurtherProofs.Orbifold.exists_forall_zero_mem
      (K := (K ∪ C₁) \ ({x ∈ D | f₁ x ≠ 0} ∪ Q)) (fun x hx => ?_) hQ (fun x hx => ?_) ⟨hf₁, hz₁⟩
        ((hK.union hC₁).diff (h0.union hQ)) (fun x hx => ?_) fun x hx hx0 => ?_
    · obtain ⟨K, hK, h⟩ := key x hx.2
      refine ⟨K, hK, fun y hy N hN f hf L hL hfL => ?_⟩
      obtain ⟨f', hf', C, hC, hCS, h1, h2⟩ := h y hy.1 (iff_of_false hy.2.1 hx.1) N hN f hf.1 L hL
        fun z hz hzx => hfL z ⟨hz.1, mt hzx.1 hx.1, hz.2⟩
      refine ⟨f', ⟨hf', fun z hz hz0 => hf.2 z hz ?_⟩, ⟨C, hC, h1⟩, fun z hz hzN =>
        h2 z ⟨hz.1, hz.2.2⟩ hzN (iff_of_false hz.2.1 hx.1)⟩
      rwa [← h1 fun h => disjoint_left.1 (hCS hx.1) h hz.1]
    · obtain ⟨C, hCD, hC, hxC, hCQ, h⟩ := hQS x hx.2
      exact ⟨C, fun y hy => ⟨mt (h y hy).1 hx.1, hCD hy⟩, hC, hxC, hCQ⟩
    · have hxD := hKD hx.1
      exact ⟨fun hxS => hx.2 (.inr (hz₁ x ⟨hxS, hxD⟩ (not_not.1 fun h => hx.2 (.inl ⟨hxD, h⟩)))),
        hxD⟩
    · by_cases hxQ : x ∈ Q
      · exact .inr hxQ
      · refine .inl ⟨?_, fun h => h.elim (fun h => h.2 hx0) hxQ⟩
        by_contra h
        exact hxQ (hfK x (fun h' => h (.inl h')) ((h₁ fun h' => h (.inr h')).symm.trans hx0))
  refine ⟨f₂, hf₂.1.1, hf₂.1.2, fun x hx => ?_⟩
  by_cases hxD : x ∈ D
  · by_cases hxS : x ∈ S
    exacts [hf₂.2 x ⟨hxS, hxD⟩ hx, hz₂ x ⟨hxS, hxD⟩ hx]
  · obtain ⟨C, hCD, -, h2⟩ := hf₂.1.2
    exact hfK x (mt (@hKA x) hxD) ((h2 (mt (@hCD x) hxD)).symm.trans hx)

/-- **Sections with zeros in a given open set**, if the zeros are in an open set `D` whose points
have local groups of order at most two. -/
theorem QuaternionBundle.exists_forall_zero_mem_of_isOpen {T : MetricFrame I X 4}
    (F : QuaternionBundle T) {D : Set X} (hD : IsOpen D)
    (h : ∀ y : Cover I X, proj y ∈ D → IsDoubleAt I y) {Q : Set X} (hQ : IsOpen Q)
    (hQS : ∀ x ∈ D, ∃ C ⊆ D, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Q).Nonempty ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X) {f : X → ℍ[ℝ]} (hf : F.IsSmooth f)
    {K : Set X} (hK : IsCompact K) (hKD : K ⊆ D) (hfK : ∀ x ∉ K, f x ≠ 0) :
    ∃ f' : X → ℍ[ℝ], F.IsSmooth f' ∧ (∃ C, IsCompact C ∧ EqOn f' f Cᶜ) ∧
      ∀ x, f' x = 0 → x ∈ Q := by
  have hD' : ⋃ _ : Unit, D = D := iUnion_const D
  obtain ⟨f', hf', ⟨C, hCD, hC, hfC⟩, h0⟩ := F.exists_forall_zero_mem_of_iUnion
    (A := fun _ : Unit => D) (fun _ => hD) (fun _ x hx => h _ (by rwa [proj_lift]))
    (g := fun _ _ => 1)
    (fun _ _ => one_ne_zero) (fun _ _ x _ => (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq
      (.of_forall fun _ => by simp)) hQ (by rwa [hD']) (f := f)
    (fun _ x _ => by simpa only [one_mul] using hf.isSmoothAt x) hK (hD'.symm ▸ hKD)
    fun x hx h0 => (hfK x hx h0).elim
  refine ⟨f', MetricBundle.isSmooth_iff.2 fun x => ?_, ⟨C, hC, hfC⟩, h0⟩
  by_cases hx : x ∈ D
  · simpa only [one_mul] using hf' () x hx
  · refine (hf.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hD' ▸ hCD h)] with y hy
      using hfC hy

/-- **Sections with zeros in a given open set**, over an orbifold with local groups of order at most
two. -/
theorem QuaternionBundle.exists_forall_zero_mem {T : MetricFrame I X 4} (F : QuaternionBundle T)
    (h : IsLocallyDouble I X) {ι : Type*} {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    (hAX : ∀ x, ∃ i, x ∈ A i) {g : ι → X → ℍ[ℝ]} (hg : ∀ i x, g i x ≠ 0)
    (hgA : ∀ i j, ∀ x ∈ A i ∩ A j, F.IsSmoothAt (fun y => g i y * (g j y)⁻¹) x) {Q : Set X}
    (hQ : IsOpen Q)
    (hQS : ∀ x, ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Q).Nonempty ∧
      ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X) {f : X → ℍ[ℝ]}
    (hf : ∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f y) x) {K : Set X} (hK : IsCompact K)
    (hfK : ∀ x ∉ K, f x = 0 → x ∈ Q) :
    ∃ f' : X → ℍ[ℝ], (∀ i, ∀ x ∈ A i, F.IsSmoothAt (fun y => g i y * f' y) x) ∧
      (∃ C, IsCompact C ∧ EqOn f' f Cᶜ) ∧ ∀ x, f' x = 0 → x ∈ Q := by
  have hD : ⋃ i, A i = univ := iUnion_eq_univ_iff.2 hAX
  obtain ⟨f', hf', ⟨C, -, hC⟩, h0⟩ := F.exists_forall_zero_mem_of_iUnion hA
    (fun _ x _ => h.isDoubleAt (lift x)) hg hgA hQ (fun x _ => by simpa [hD] using hQS x) hf hK
      (hD ▸ subset_univ K) hfK
  exact ⟨f', hf', ⟨C, hC⟩, h0⟩

end FurtherProofs.Orbifold
