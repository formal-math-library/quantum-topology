/-
Systems of disjoint closed curves and arcs with the same points.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.MixedLemmas.Manifold.ArcChange
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Systems of curves with the same points

Disjoint embedded closed curves and arcs are determined by the set of their points, up to their
numbers and smooth changes of parameter.

## Main definitions and results

* `Published2.Links.SurfaceGluing.IsCurveSystem`: disjoint embedded closed curves and arcs.
* `Published2.Links.SurfaceGluing.IsCurveSystem.exists_reparam`: systems with the same points differ
  by the numbers of the curves and smooth changes of parameter.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Disjoint embedded closed curves `l i` of period `1` and arcs `g j` on `[0, 1]`, whose points in
the set `B` are the ends of the arcs. -/
structure IsCurveSystem (B : Set M) {n m : ℕ} (l : Fin n → ℝ → M) (g : Fin m → ℝ → M) : Prop where
  loop_smooth : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (l i)
  loop_periodic : ∀ i, Periodic (l i) 1
  loop_velocity : ∀ i t, curveVelocity I (l i) t ≠ 0
  loop_injective : ∀ i j s t, l i s = l j t → i = j ∧ ∃ k : ℤ, t = s + k
  loop_notMem : ∀ i t, l i t ∉ B
  arc_smooth : ∀ j, ContMDiffOn 𝓘(ℝ) I ∞ (g j) (Icc 0 1)
  arc_velocity : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I (g j) (Icc 0 1) t ≠ 0
  arc_injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g i s = g j t → i = j ∧ s = t
  arc_mem_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g j t ∈ B ↔ t = 0 ∨ t = 1
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, l i s ≠ g j t

/-- The points of closed curves and arcs. -/
def curvePoints {n m : ℕ} (l : Fin n → ℝ → M) (g : Fin m → ℝ → M) : Set M :=
  (⋃ i, range (l i)) ∪ ⋃ j, g j '' Icc 0 1

/-- A connected set covered by finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isPreconnected {ι : Type*} [Finite ι] {A : ι → Set M}
    (hA : ∀ i, IsClosed (A i)) (hdis : Pairwise (Disjoint on A)) {s : Set M}
    (hs : IsPreconnected s) (hne : s.Nonempty) (hsub : s ⊆ ⋃ i, A i) : ∃ i, s ⊆ A i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  exact ⟨i, hs.subset_of_subset_iUnion_of_pairwise_disjoint hA hdis hsub ⟨x, hx, hi⟩⟩

/-- An increasing change of parameter of `[0, 1]` is the restriction of one of the line. -/
theorem exists_increasing_extend_Icc {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv θ t) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, κ t = θ t := by
  have hU : IsOpen {t | 0 < deriv θ t} :=
    isOpen_lt continuous_const (hθ.continuous_deriv (by simp))
  obtain ⟨r, hr, h0⟩ := Metric.isOpen_iff.1 hU 0 (hd 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨r', hr', h1⟩ := Metric.isOpen_iff.1 hU 1 (hd 1 ⟨zero_le_one, le_rfl⟩)
  refine Real.exists_increasing_extend (p := -r) (q := 1 + r') hθ.contDiffOn (fun t ht => ?_)
    (by linarith) zero_le_one (by linarith)
  rcases le_or_gt t 0 with h | h
  · refine h0 ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨ht.1, by linarith⟩
  rcases le_or_gt 1 t with h' | h'
  · refine h1 ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [ht.2]⟩
  · exact hd t ⟨h.le, h'.le⟩

namespace IsCurveSystem

variable {B : Set M} {n m n' m' : ℕ} {l : Fin n → ℝ → M} {g : Fin m → ℝ → M} {l' : Fin n' → ℝ → M}
  {g' : Fin m' → ℝ → M}

variable (l g) in
/-- The points of one component. -/
def component : Fin n ⊕ Fin m → Set M :=
  Sum.elim (fun i => range (l i)) fun j => g j '' Icc 0 1

omit [TopologicalSpace M] [ChartedSpace H M] in
theorem iUnion_component : ⋃ k, component l g k = curvePoints l g := by
  rw [iUnion_sum]
  rfl

omit [TopologicalSpace M] [ChartedSpace H M] in
theorem component_nonempty (k : Fin n ⊕ Fin m) : (component l g k).Nonempty := by
  rcases k with i | j
  exacts [range_nonempty _, (nonempty_Icc.2 zero_le_one).image _]

theorem isClosed_component [T2Space M] (h : IsCurveSystem I B l g) (k : Fin n ⊕ Fin m) :
    IsClosed (component l g k) := by
  rcases k with i | j
  · exact (Periodic.compact_of_continuous (h.loop_periodic i) one_ne_zero
      (h.loop_smooth i).continuous).isClosed
  · exact (isCompact_Icc.image_of_continuousOn (h.arc_smooth j).continuousOn).isClosed

theorem isPreconnected_component (h : IsCurveSystem I B l g) (k : Fin n ⊕ Fin m) :
    IsPreconnected (component l g k) := by
  rcases k with i | j
  · exact isPreconnected_range (h.loop_smooth i).continuous
  · exact isPreconnected_Icc.image _ (h.arc_smooth j).continuousOn

theorem disjoint_component (h : IsCurveSystem I B l g) :
    Pairwise (Disjoint on component l g) := by
  intro k k' hne
  refine disjoint_left.2 fun x hx hx' => hne ?_
  rcases k with i | j <;> rcases k' with i' | j'
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, ht⟩ := hx'
    exact congrArg _ (h.loop_injective i i' s t ht.symm).1
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, ht, e⟩ := hx'
    exact absurd e.symm (h.disjoint i j' s t ht)
  · obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, e⟩ := hx'
    exact absurd e (h.disjoint i' j t s hs)
  · obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, e⟩ := hx'
    exact congrArg _ (h.arc_injective j j' s hs t ht e.symm).1

/-- The components of systems with the same points are the same. -/
theorem exists_component_eq [T2Space M] (h : IsCurveSystem I B l g) (h' : IsCurveSystem I B l' g')
    (hset : curvePoints l g = curvePoints l' g') (k : Fin n ⊕ Fin m) :
    ∃ k', component l g k = component l' g' k' := by
  obtain ⟨k', hk'⟩ := exists_subset_of_isPreconnected h'.isClosed_component h'.disjoint_component
    (h.isPreconnected_component k) (component_nonempty k)
    (by rw [iUnion_component, ← hset, ← iUnion_component]; exact subset_iUnion _ k)
  obtain ⟨k'', hk''⟩ := exists_subset_of_isPreconnected h.isClosed_component h.disjoint_component
    (h'.isPreconnected_component k') (component_nonempty k')
    (by rw [iUnion_component, hset, ← iUnion_component]; exact subset_iUnion _ k')
  obtain rfl : k'' = k := by
    by_contra hne
    obtain ⟨x, hx⟩ := component_nonempty (l := l) (g := g) k
    exact (h.disjoint_component hne).notMem_of_mem_left (hk'' (hk' hx)) hx
  exact ⟨k', hk'.antisymm hk''⟩

end IsCurveSystem

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- Two embedded arcs with the same points and a common end differ by a change of parameter, which
may turn the direction. -/
theorem exists_arc_change {γ γ' : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) t ≠ 0) (hi : InjOn γ (Icc 0 1))
    (hγ' : ContMDiffOn 𝓘(ℝ) I ∞ γ' (Icc 0 1))
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I γ' (Icc 0 1) t ≠ 0)
    (hi' : InjOn γ' (Icc 0 1)) (him : γ '' Icc 0 1 = γ' '' Icc 0 1) (h0 : γ 0 = γ' 0 ∨ γ 0 = γ' 1) :
    ∃ κ : ℝ → ℝ, (ContDiff ℝ ∞ κ ∧ (∀ t, deriv κ t ≠ 0) ∧ κ '' Icc 0 1 = Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ' (κ t) = γ t := by
  have key : ∀ δ : ℝ → M, ContMDiffOn 𝓘(ℝ) I ∞ δ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) I δ (Icc 0 1) t ≠ 0) → InjOn δ (Icc 0 1) →
      γ '' Icc 0 1 = δ '' Icc 0 1 → γ 0 = δ 0 → ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
        (∀ t, 0 < deriv κ t) ∧ κ '' Icc 0 1 = Icc 0 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, δ (κ t) = γ t := by
    intro δ h1 h2 h3 h4 h5
    obtain ⟨θ, hθ, hθd, hθ0, hθ1, hθe⟩ := MixedLemmas.exists_reparam_of_image_Icc_eq zero_lt_one
      zero_lt_one hγ hd hi h1 h2 h3 h4 h5
    obtain ⟨κ, hκ, hκd, hκθ⟩ := exists_increasing_extend_Icc hθ hθd
    refine ⟨κ, hκ, hκd, ?_, fun t ht => by rw [hκθ t ht]; exact (hθe t ht).2.symm⟩
    refine Subset.antisymm (image_subset_iff.2 fun t ht => ?_) ?_
    · show κ t ∈ Icc (0 : ℝ) 1
      rw [hκθ t ht]
      exact (hθe t ht).1
    · have h6 := intermediate_value_Icc zero_le_one hκ.continuous.continuousOn
      rwa [hκθ 0 ⟨le_rfl, zero_le_one⟩, hκθ 1 ⟨zero_le_one, le_rfl⟩, hθ0, hθ1] at h6
  rcases h0 with h0 | h0
  · obtain ⟨κ, h1, h2, h3, h4⟩ := key γ' hγ' hd' hi' him h0
    exact ⟨κ, ⟨h1, fun t => (h2 t).ne', h3⟩, h4⟩
  · have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hr : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by
      rw [image_const_sub_Icc, sub_self, sub_zero]
    have hrd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - t) (-1) t := fun t => by
      simpa using (hasDerivAt_id t).const_sub 1
    obtain ⟨κ, h1, h2, h3, h4⟩ := key (fun t => γ' (1 - t))
      (hγ'.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hm) (fun t ht h => by
        have h2 := ((hγ'.mdifferentiableOn (by simp)) _ (hm ht)).hasMFDerivWithinAt.comp t
          (hrd t).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hm
        have h3 := (h2.mfderivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt).symm.trans h
        set L : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ) I γ' (Icc 0 1) (1 - t)
        have h4 : L ((1 : ℝ) • (-1)) = 0 := DFunLike.congr_fun h3 (1 : ℝ)
        rw [one_smul, map_neg, neg_eq_zero] at h4
        exact hd' _ (hm ht) (ContinuousLinearMap.ext_ring h4))
      (fun a ha b hb hab => by
        have := hi' (hm ha) (hm hb) hab
        linarith)
      (him.trans (by rw [← hr, ← image_comp]; rw [hr]; rfl)) (by rw [h0, sub_zero])
    refine ⟨fun t => 1 - κ t, ⟨contDiff_const.sub h1, fun t h => ?_, ?_⟩, h4⟩
    · have := ((h1.differentiable (by simp) t).hasDerivAt.const_sub 1).deriv
      rw [this] at h
      linarith [h2 t]
    · exact (image_image (fun t => 1 - t) κ _).symm.trans ((congrArg _ h3).trans hr)

namespace IsCurveSystem

variable {B : Set M} {n m n' m' : ℕ} {l : Fin n → ℝ → M} {g : Fin m → ℝ → M} {l' : Fin n' → ℝ → M}
  {g' : Fin m' → ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Closed curves correspond to closed curves. -/
theorem exists_range_eq (h : IsCurveSystem I B l g) (h' : IsCurveSystem I B l' g')
    (hset : curvePoints l g = curvePoints l' g') (i : Fin n) :
    ∃ i', range (l i) = range (l' i') := by
  obtain ⟨i' | j', hk⟩ := h.exists_component_eq h' hset (.inl i)
  · exact ⟨i', hk⟩
  · have h0 : g' j' 0 ∈ range (l i) :=
      hk.symm.subset (mem_image_of_mem (g' j') ⟨le_rfl, zero_le_one⟩)
    obtain ⟨t, ht⟩ := h0
    exact absurd (ht ▸ (h'.arc_mem_iff j' 0 ⟨le_rfl, zero_le_one⟩).2 (.inl rfl)) (h.loop_notMem i t)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Arcs correspond to arcs. -/
theorem exists_image_eq (h : IsCurveSystem I B l g) (h' : IsCurveSystem I B l' g')
    (hset : curvePoints l g = curvePoints l' g') (j : Fin m) :
    ∃ j', g j '' Icc 0 1 = g' j' '' Icc 0 1 := by
  obtain ⟨i' | j', hk⟩ := h.exists_component_eq h' hset (.inr j)
  · have h0 : g j 0 ∈ range (l' i') :=
      hk.subset (mem_image_of_mem (g j) ⟨le_rfl, zero_le_one⟩)
    obtain ⟨t, ht⟩ := h0
    exact absurd (ht ▸ (h.arc_mem_iff j 0 ⟨le_rfl, zero_le_one⟩).2 (.inl rfl)) (h'.loop_notMem i' t)
  · exact ⟨j', hk⟩

/-- **Systems of curves with the same points** differ by the numbers of the curves and smooth
changes of parameter. -/
theorem exists_reparam (h : IsCurveSystem I B l g) (h' : IsCurveSystem I B l' g')
    (hset : curvePoints l g = curvePoints l' g') :
    ∃ (σ : Fin n ≃ Fin n') (τ : Fin m ≃ Fin m') (ρ : Fin n → ℝ → ℝ) (κ : Fin m → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ (∀ s, deriv (ρ i) s ≠ 0) ∧
        ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1)) ∧
      (∀ j, ContDiff ℝ ∞ (κ j) ∧ (∀ t, deriv (κ j) t ≠ 0) ∧ κ j '' Icc 0 1 = Icc 0 1) ∧
      (∀ i t, l' (σ i) (ρ i t) = l i t) ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g' (τ j) (κ j t) = g j t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose σ hσ using h.exists_range_eq h' hset
  choose τ hτ using h.exists_image_eq h' hset
  have hσb : Bijective σ := by
    refine ⟨fun i j hij => ?_, fun i' => ?_⟩
    · obtain ⟨t, ht⟩ : l i 0 ∈ range (l j) := (hσ j).symm ▸ hij ▸ hσ i ▸ mem_range_self 0
      exact (h.loop_injective i j 0 t ht.symm).1
    · obtain ⟨i, hi⟩ := h'.exists_range_eq h hset.symm i'
      obtain ⟨t, ht⟩ : l' i' 0 ∈ range (l' (σ i)) := hσ i ▸ hi ▸ mem_range_self 0
      exact ⟨i, (h'.loop_injective i' _ 0 t ht.symm).1.symm⟩
  have hτb : Bijective τ := by
    refine ⟨fun i j hij => ?_, fun i' => ?_⟩
    · obtain ⟨t, ht, e⟩ : g i 0 ∈ g j '' Icc 0 1 := (hτ j).symm ▸ hij ▸ hτ i ▸ mem_image_of_mem _ h0
      exact (h.arc_injective i j 0 h0 t ht e.symm).1
    · obtain ⟨i, hi⟩ := h'.exists_image_eq h hset.symm i'
      obtain ⟨t, ht, e⟩ : g' i' 0 ∈ g' (τ i) '' Icc 0 1 := hτ i ▸ hi ▸ mem_image_of_mem _ h0
      exact ⟨i, (h'.arc_injective i' _ 0 h0 t ht e.symm).1.symm⟩
  have hl : ∀ i, ∃ ρ : ℝ → ℝ, (ContDiff ℝ ∞ ρ ∧ (∀ s, deriv ρ s ≠ 0) ∧
      ((∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1)) ∧ ∀ t, l' (σ i) (ρ t) = l i t := by
    intro i
    obtain ⟨u, d, hu, hus, hd, hud⟩ := exists_reparam_of_range_subset (h.loop_smooth i)
      (h'.loop_smooth (σ i)) (h.loop_periodic i) (h'.loop_periodic _) (h.loop_velocity i)
      (h'.loop_velocity _) (fun s t e => (h.loop_injective i i s t e).2)
      (fun s t e => (h'.loop_injective _ _ s t e).2) (hσ i).subset
    rcases hd with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact ⟨u, ⟨hus, fun s => (hd s).ne', .inl hud⟩, hu⟩
    · exact ⟨u, ⟨hus, fun s => (hd s).ne, .inr hud⟩, hu⟩
  have hg : ∀ j, ∃ κ : ℝ → ℝ, (ContDiff ℝ ∞ κ ∧ (∀ t, deriv κ t ≠ 0) ∧ κ '' Icc 0 1 = Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g' (τ j) (κ t) = g j t := by
    intro j
    refine exists_arc_change (h.arc_smooth j) (h.arc_velocity j)
      (fun s hs t ht e => (h.arc_injective j j s hs t ht e).2) (h'.arc_smooth _)
      (h'.arc_velocity _) (fun s hs t ht e => (h'.arc_injective _ _ s hs t ht e).2) (hτ j) ?_
    obtain ⟨t, ht, e⟩ : g j 0 ∈ g' (τ j) '' Icc 0 1 := hτ j ▸ mem_image_of_mem _ h0
    rcases (h'.arc_mem_iff _ t ht).1 (e ▸ (h.arc_mem_iff j 0 h0).2 (.inl rfl)) with rfl | rfl
    exacts [.inl e.symm, .inr e.symm]
  choose ρ hρ hρl using hl
  choose κ hκ hκg using hg
  exact ⟨.ofBijective σ hσb, .ofBijective τ hτb, ρ, κ, hρ, hκ, hρl, hκg⟩

end IsCurveSystem

end Published2.Links.SurfaceGluing
