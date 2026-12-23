/-
The points of a fibre near the parts of a special fibre.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.LocalCount
import Canon.Lemmas.OpenCochains.Thom.Quotient

/-!
# Counting the points of a fibre by parts

A compact orbifold is mapped to a space with a chart.  The fibre over the centre of the chart is the
disjoint union of closed parts, and the pull-back of a cocycle with the class of the centre is the
sum of cocycles that each vanish off one part.  The integral of such a cocycle is the number of the
points near its part over a point close to the centre, each divided by the order of its group.

## Main results

* `GromovWitten.eventually_exists_integral_eq`: these integrals are not negative, and their sum is
  the number of all points over a point close to the centre.
-/

open AlgebraicTopology Filter OpenCochains Set StableMappingClass StableMappingClass.Moduli
open Topology

noncomputable section

namespace GromovWitten

/-- **Counting the points over a point close to the centre of a chart.**  The cocycle `y` vanishes
off the part `C` of the fibre over the centre and is near it the pull-back of the cocycle `φ` of the
class of the centre. -/
theorem eventually_integral_eq_finsum_chart {d : ℕ} {X Y : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {weight : X → ℕ}
    {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {f : C(Fin d → ℂ, Y)} (hf : IsOpenEmbedding f) {φ : singularCochain Y ℂ (2 * d)}
    (hφ : singularCochainMap ℂ ℂ (2 * d) f φ - originCochain d ∈
      relativeCoboundaries ℂ (Fin d → ℂ) ℂ {0}ᶜ (2 * d)) (b : C(X, Y)) {C : Set X}
    (hC : IsClosed C) (hCb : C ∩ b ⁻¹' {f 0} ⊆ interior C)
    {y : singularCocyclesB ℂ X ℂ (2 * d)} (hy : IsVanishingOn y.1 (C ∩ b ⁻¹' {f 0})ᶜ)
    (hyφ : IsVanishingOn (y.1 - singularCochainMap ℂ ℂ (2 * d) b φ) C) :
    ∀ᶠ q in 𝓝 (0 : Fin d → ℂ), (∀ x ∈ C, b x = f q → ∃ O ∈ 𝓝 (0 : Fin d → ℂ),
      ∃ ψ : (Fin d → ℂ) → Fin d → ℂ, DifferentiableOn ℂ ψ O ∧ InjOn ψ O ∧
        ∀ v ∈ O, b ((chart x).toFun v) = f (ψ v)) →
      h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk y)) =
        ∑ᶠ x ∈ C ∩ b ⁻¹' {f q}, (weight x : ℂ)⁻¹ := by
  let N : Set X := C ∩ b ⁻¹' (f '' Metric.closedBall 0 1)
  have hN : IsClosed N := hC.inter
    (((isCompact_closedBall (0 : Fin d → ℂ) 1).image f.continuous).isClosed.preimage b.continuous)
  have hfN (x : N) : b x ∈ range f := image_subset_range _ _ x.2.2
  let π : C(N, Fin d → ℂ) := ⟨fun x => hf.isEmbedding.toHomeomorph.symm ⟨b x, hfN x⟩, by fun_prop⟩
  have hπ (x : N) : f (π x) = b x :=
    congrArg Subtype.val (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨b x, hfN x⟩)
  have hπ0 (x : N) {q : Fin d → ℂ} : π x = q ↔ b x = f q := by
    rw [← hπ x, hf.injective.eq_iff]
  have hF : C ∩ b ⁻¹' {f 0} ⊆ interior N := by
    rw [interior_inter]
    refine subset_inter hCb fun x hx => ?_
    refine interior_maximal (preimage_mono (image_mono Metric.ball_subset_closedBall))
      ((hf.isOpenMap _ Metric.isOpen_ball).preimage b.continuous) ?_
    exact ⟨0, Metric.mem_ball_self one_pos, hx.2.symm⟩
  let ι : C(N, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : singularCochainMap ℂ ℂ (2 * d) ι y.1 =
      singularCochainMap ℂ ℂ (2 * d) π (singularCochainMap ℂ ℂ (2 * d) f φ) := by
    have h1 := isVanishingOn_univ_iff.1 ((hyφ.singularCochainMap ℂ ι).mono fun x _ => x.2.1)
    rw [map_sub, sub_eq_zero] at h1
    exact h1.trans (singularCochainMap_comm (f := ι) (g := b) (f' := π) (g' := f)
      (ContinuousMap.ext fun x => (hπ x).symm) φ)
  have key := eventually_integral_eq_finsum h hd hN hF π
    (fun x => (hπ0 x).trans ⟨fun h => ⟨x.2.1, h⟩, And.right⟩) hy <| by
      rw [hι, ← map_sub]
      exact singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage _ _) hφ
  have hK : IsClosed (b '' (N \ interior N)) :=
    ((hN.sdiff isOpen_interior).isCompact.image b.continuous).isClosed
  have hK0 : ∀ᶠ q in 𝓝 (0 : Fin d → ℂ), f q ∉ b '' (N \ interior N) := by
    refine f.continuous.continuousAt.eventually (hK.isOpen_compl.mem_nhds ?_)
    rintro ⟨x, hx, hx0⟩
    exact hx.2 (hF ⟨hx.1.1, hx0⟩)
  filter_upwards [key, hK0, Metric.closedBall_mem_nhds (0 : Fin d → ℂ) one_pos] with q h1 h2 h3 h4
  rw [h1 fun x hx => ?_]
  · have h5 : C ∩ b ⁻¹' {f q} = Subtype.val '' (π ⁻¹' {q}) := by
      ext x
      constructor
      · exact fun hx => ⟨⟨x, hx.1, q, h3, hx.2.symm⟩, (hπ0 _).2 hx.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2.1, (hπ0 x).1 hx⟩
    rw [h5, finsum_mem_image Subtype.val_injective.injOn]
  · obtain ⟨O, hO, ψ, hψ, hψi, hψb⟩ := h4 x x.2.1 ((hπ0 x).1 hx)
    have h5 : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), (chart x).toFun v ∈ N := by
      have h6 := (chart x).continuousOn.continuousAt
        ((chart x).isOpen_source.mem_nhds (chart x).zero_mem)
      rw [ContinuousAt, h.apply_zero] at h6
      exact h6.eventually (mem_interior_iff_mem_nhds.1 (by_contra fun hx' =>
        h2 ⟨x, ⟨x.2, hx'⟩, (hπ0 x).1 hx⟩))
    exact ⟨O ∩ {v | (chart x).toFun v ∈ N}, inter_mem hO h5, ψ, hψ.mono inter_subset_left,
      hψi.mono inter_subset_left, fun v hv => ⟨hv.2, (hπ0 _).2 (hψb v hv.1)⟩⟩

/-- **The fibre over the centre of a chart in parts.**  The integrals of the cocycles of the parts
are not negative, and their sum is the number of the points over a point close to the centre. -/
theorem eventually_exists_integral_eq {ι : Type*} {d : ℕ} {X Y : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {weight : X → ℕ}
    {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {f : C(Fin d → ℂ, Y)} (hf : IsOpenEmbedding f) {φ : singularCochain Y ℂ (2 * d)}
    (hφ : singularCochainMap ℂ ℂ (2 * d) f φ - originCochain d ∈
      relativeCoboundaries ℂ (Fin d → ℂ) ℂ {0}ᶜ (2 * d)) {b : C(X, Y)} {s : Finset ι}
    {F : ι → Set X} (hF : ∀ i ∈ s, IsClosed (F i)) (hs : (s : Set ι).PairwiseDisjoint F)
    (hU : ⋃ i ∈ s, F i = b ⁻¹' {f 0}) {y : ι → singularCocyclesB ℂ X ℂ (2 * d)}
    (hy : ∀ i ∈ s, IsVanishingOn (y i).1 (F i)ᶜ)
    (hyφ : ∑ i ∈ s, (y i).1 = singularCochainMap ℂ ℂ (2 * d) b φ) :
    ∀ᶠ q in 𝓝 (0 : Fin d → ℂ), (∀ x, b x = f q → ∃ O ∈ 𝓝 (0 : Fin d → ℂ),
      ∃ ψ : (Fin d → ℂ) → Fin d → ℂ, DifferentiableOn ℂ ψ O ∧ InjOn ψ O ∧
        ∀ v ∈ O, b ((chart x).toFun v) = f (ψ v)) →
      (∀ i ∈ s, ∃ n : ℝ, 0 ≤ n ∧
        h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk (y i))) = n) ∧
      ∑ i ∈ s, h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk (y i))) =
        ∑ᶠ x ∈ b ⁻¹' {f q}, (weight x : ℂ)⁻¹ := by
  classical
  have h1 (i : ι) (hi : i ∈ s) : ∀ᶠ q in 𝓝 (0 : Fin d → ℂ), (∀ x, b x = f q →
      ∃ O ∈ 𝓝 (0 : Fin d → ℂ), ∃ ψ : (Fin d → ℂ) → Fin d → ℂ, DifferentiableOn ℂ ψ O ∧ InjOn ψ O ∧
        ∀ v ∈ O, b ((chart x).toFun v) = f (ψ v)) → ∃ n : ℝ, 0 ≤ n ∧
          h.integral (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk (y i))) = n := by
    have hcl : IsClosed (⋃ k ∈ s.erase i, F k) :=
      isClosed_biUnion_finset fun k hk => hF k (Finset.mem_of_mem_erase hk)
    obtain ⟨V, hV, hFV, hVc⟩ := normal_exists_closure_subset (hF i hi) hcl.isOpen_compl
      (subset_compl_iff_disjoint_right.2 (disjoint_iUnion₂_right.2 fun k hk =>
        hs hi (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm))
    have hC : closure V ∩ b ⁻¹' {f 0} = F i := by
      rw [← hU]
      refine Subset.antisymm (fun x hx => ?_) fun x hx =>
        ⟨subset_closure (hFV hx), mem_biUnion hi hx⟩
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx.2
      by_cases hki : k = i
      · exact hki ▸ hxk
      · exact absurd (mem_biUnion (Finset.mem_erase.2 ⟨hki, hk⟩) hxk) (hVc hx.1)
    have key := eventually_integral_eq_finsum_chart h hd hf hφ b isClosed_closure
      (hC ▸ hFV.trans (interior_maximal subset_closure hV)) (hC.symm ▸ hy i hi) fun σ hσ => by
        rw [← hyφ, ← Finset.add_sum_erase s _ hi, sub_add_cancel_left, Pi.neg_apply,
          Finset.sum_apply, neg_eq_zero]
        exact Finset.sum_eq_zero fun k hk => hy k (Finset.mem_of_mem_erase hk) σ fun t ht =>
          hVc (hσ t) (mem_biUnion hk ht)
    filter_upwards [key] with q hq hb
    rw [hq fun x _ hx => hb x hx]
    exact finsum_mem_induction (fun z : ℂ => ∃ n : ℝ, 0 ≤ n ∧ z = n) ⟨0, le_rfl, by simp⟩
      (fun _ _ ⟨n, hn, h⟩ ⟨n', hn', h'⟩ => ⟨n + n', add_nonneg hn hn', by simp [h, h']⟩)
      fun x _ => ⟨(weight x : ℝ)⁻¹, by positivity, by simp⟩
  have hsum : (∑ i ∈ s, y i).1 = ∑ i ∈ s, (y i).1 := map_sum (Submodule.subtype _) y s
  have h2 := eventually_integral_eq_finsum_chart h hd hf hφ b isClosed_univ
    (by rw [interior_univ]; exact subset_univ _) (y := ∑ i ∈ s, y i) (fun σ hσ => ?_) fun σ _ => ?_
  · filter_upwards [(Finset.eventually_all s).2 h1, h2] with q h3 h4 hb
    rw [univ_inter] at h4
    exact ⟨fun i hi => h3 i hi hb, (map_sum ((h.integral ∘ₗ ComplexCohomology.of (2 * d)) ∘ₗ
      Submodule.mkQ _) y s).symm.trans (h4 fun x _ => hb x)⟩
  · rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => hy i hi σ fun t ht =>
      hσ t ⟨mem_univ _, hU ▸ mem_biUnion hi ht⟩
  · rw [hsum, hyφ, sub_self]
    rfl

end GromovWitten
