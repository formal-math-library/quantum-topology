/-
Thin ribbons about loops on a surface and their complements.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageComponents
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.LoopComplement
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.RibbonWays

/-!
# Thin ribbons about loops

A closed set crosses some loops at a point of a closed surface at their middles only.  Then it does
not disconnect a thin ribbon about the loops.  If it does not disconnect the surface with or without
the loops, neither does its union with a thin ribbon.

## Main results

* `FurtherProofs.ContactClass.IsSurfaceRibbon.closure_eq`: closed ribbons.
* `FurtherProofs.ContactClass.IsLoopSystem.eventually_isPreconnected_diff`: the ribbon.
* `FurtherProofs.ContactClass.IsLoopSystem.eventually_isPreconnected_compl`: the complement.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {κ : Type*} {g : κ → ℝ → S} {w : S}
  {χ : ℂ → S} {a : κ × Bool → ℂ} {T : κ → ℝ × ℝ → S} {m : κ → ℝ} {B Γ V : Set S} {ε ρ : ℝ}
  {f : S → ℝ}

namespace IsSurfaceRibbon

variable (hf : IsSurfaceRibbon (E := ℂ) T Γ V ε ρ f)
include hf

/-- The points up to a small distance from the loops form a closed set. -/
theorem isClosed_le [T2Space S] {t : ℝ} (ht : t ≤ ε) : IsClosed {x ∈ V | f x ≤ t} := by
  have h1 := hf.isCompact.isClosed.inter
    (isClosed_Iic.preimage hf.continuous : IsClosed (f ⁻¹' Iic t))
  convert h1 using 1
  ext x
  exact ⟨fun hx => ⟨⟨hx.1, hx.2.trans ht⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩

/-- **Closed ribbons.** -/
theorem closure_eq [T2Space S] {t : ℝ} (h0 : 0 < t) (ht : t ≤ ε) :
    closure {x ∈ V | f x < t} = {x ∈ V | f x ≤ t} := by
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1, hx.2.le⟩) (hf.isClosed_le ht))
    fun x hx => ?_
  rcases hx.2.lt_or_eq with h | h
  · exact subset_closure ⟨hx.1, h⟩
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨C, hC, -, -, -, y, hy, hyx⟩ := hf.exists_way hx.1 (h0.trans_eq h.symm)
      (inter_mem hN (hf.isOpen.mem_nhds hx.1)) (b := -1) (by norm_num)
    exact ⟨y, (hC hy).1, (hC hy).2, by linarith⟩

/-- Near the loops a closed set lies in each open set that contains its points on the loops. -/
theorem eventually_mem (hε : 0 < ε) {O : Set S} (hB : IsClosed B) (hO : IsOpen O)
    (h : B ∩ Γ ⊆ O) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ V ∩ B, f x ≤ t → x ∈ O := by
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ ({x ∈ V | f x ≤ ε} ∩ B) \ O, δ ≤ f x :=
    ((hf.isCompact.inter_right hB).diff hO).exists_forall_le' (a := 0) hf.continuous.continuousOn
      fun x hx => (hf.nonneg x).lt_of_ne fun h0 =>
        hx.2 (h ⟨hx.1.2, (hf.eq_zero_iff x hx.1.1.1).1 h0.symm⟩)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with t ht x hx hxt
  by_contra hxO
  exact (hδK x ⟨⟨⟨hx.1, hxt.trans (ht.2.le.trans (min_le_right _ _))⟩, hx.2⟩, hxO⟩).not_gt
    (hxt.trans_lt (ht.2.trans_le (min_le_left _ _)))

end IsSurfaceRibbon

/-- Small squares lie in a neighbourhood of the middle. -/
theorem eventually_middleSquare_subset {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 ((1 / 2 : ℝ), (0 : ℝ))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), middleSquare r ⊆ W := by
  filter_upwards [eventually_square_subset hW] with r hr p hp
  have h1 := abs_le.1 hp.1
  exact hr ⟨⟨by linarith, by linarith⟩, by simpa using abs_le.1 hp.2⟩

namespace IsLoopSystem

variable (h : IsLoopSystem (E := ℂ) g w χ a T)

include h in
/-- The loops lead to the vertex off a set that meets them at their middles only. -/
theorem exists_leg (hB : IsLoopCut g T m B) {x : S} (hx : x ∈ ⋃ i, g i '' Icc 0 1) (hxB : x ∉ B) :
    ∃ C ⊆ (⋃ i, g i '' Icc 0 1) \ B, IsPreconnected C ∧ x ∈ C ∧ w ∈ C := by
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
  have hu2 : u ≠ 1 / 2 := fun h1 => hxB (by
    rw [h1, h.apply_half i]
    exact (hB.eventually_mem_iff i).self_of_nhds.2 (by simp))
  have key : ∀ I ⊆ Icc (0 : ℝ) 1, OrdConnected I → u ∈ I → (1 / 2 : ℝ) ∉ I → w ∈ g i '' I →
      ∃ C ⊆ (⋃ i, g i '' Icc 0 1) \ B, IsPreconnected C ∧ g i u ∈ C ∧ w ∈ C := by
    intro I hI hc hu hI2 hw
    refine ⟨g i '' I, ?_, hc.isPreconnected.image _ (h.contMDiff i).continuous.continuousOn,
      mem_image_of_mem _ hu, hw⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_iUnion.2 ⟨i, v, hI hv, rfl⟩, fun h1 => hI2 (hB.eq_half i v (hI hv) h1 ▸ hv)⟩
  rcases lt_or_gt_of_ne hu2 with h1 | h1
  · exact key (Icc 0 u) (Icc_subset_Icc_right hu.2) ordConnected_Icc ⟨hu.1, le_rfl⟩
      (fun h2 => h1.not_ge h2.2) ⟨0, ⟨le_rfl, hu.1⟩, h.apply_zero i⟩
  · exact key (Icc u 1) (Icc_subset_Icc_left hu.1) ordConnected_Icc ⟨le_rfl, hu.2⟩
      (fun h2 => h1.not_ge h2.1) ⟨1, ⟨hu.2, le_rfl⟩, h.apply_one i⟩

variable [T2Space S] [Finite κ] (hf : IsSurfaceRibbon (E := ℂ) T (⋃ i, g i '' Icc 0 1) V ε ρ f)
  (hρ : 0 < ρ) (hε : 0 < ε) (hB : IsLoopCut g T m B)
include h hf hρ hε hB

/-- Near the loops the set is in squares about the middles of the loops, where it is a line. -/
theorem exists_isCrossing : ∃ (φ : κ → OpenPartialHomeomorph (ℝ × ℝ) S) (r : ℝ),
    IsCrossing V f B φ r ∧
      (∀ i, ∀ p ∈ middleSquare r, φ i p = T i (p.1, p.2 + m i * (p.1 - 1 / 2))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ V ∩ B, f x ≤ t → ∃ i, ∃ p ∈ middleSquare r, φ i p = x := by
  choose φ hφ hφT using fun i => h.exists_chart_strip i (m i)
  have hφg : ∀ i, φ i (1 / 2, 0) = g i (1 / 2) := fun i => by
    rw [hφT i _ (hφ i), h.apply_half]
    simp
  obtain ⟨U, hU, hUd⟩ := (finite_range fun i => g i (1 / 2)).t2_separation
  have hW : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), p ∈ (φ i).source ∧ φ i p ∈ U (g i (1 / 2)) ∧
      (φ i p ∈ V ∧ f (φ i p) = |p.1 - 1 / 2|) ∧ (φ i p ∈ B ↔ p.2 = 0) := fun i => by
    have hσ : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 + m i * (p.1 - 1 / 2)))
        (𝓝 (1 / 2, 0)) (𝓝 (1 / 2, 0)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + m i * (p.1 - 1 / 2))).tendsto' _ _
        (by simp)
    filter_upwards [(φ i).open_source.mem_nhds (hφ i), ((φ i).continuousAt (hφ i)).eventually
      ((hU (g i (1 / 2))).2.mem_nhds (hφg i ▸ (hU _).1)), hσ.eventually (hB.eventually_mem_iff i),
      hσ.eventually (prod_mem_nhds (Icc_mem_nhds (show 1 / 2 - ρ < 1 / 2 by linarith)
        (show 1 / 2 < 1 / 2 + ρ by linarith)) (Icc_mem_nhds (neg_lt_zero.2 hρ) hρ))]
      with p h1 h2 h3 h4
    have h5 := hf.apply_square i _ h4
    rw [← hφT i p h1] at h3 h5
    exact ⟨h1, h2, h5, h3.trans (by simp)⟩
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 fun i => eventually_middleSquare_subset (hW i)).and
    self_mem_nhdsWithin).exists
  have hφr : IsCrossing V f B φ r := by
    refine ⟨hr0, fun i p hp => (hr i hp).1, fun i k p hp q hq he => ?_,
      fun i p hp => (hr i hp).2.2.1, fun i p hp => (hr i hp).2.2.2⟩
    obtain rfl : i = k := by_contra fun hik => by
      refine disjoint_left.1 (hUd (mem_range_self i) (mem_range_self k) fun h1 => hik ?_)
        (hr i hp).2.1 (he ▸ (hr k hq).2.1)
      exact (h.eq_of_eq i k (1 / 2) (by norm_num) (1 / 2) (by norm_num) h1).1
    exact ⟨rfl, (φ i).injOn (hr i hp).1 (hr i hq).1 he⟩
  refine ⟨φ, r, hφr, fun i p hp => hφT i p (hr i hp).1, ?_⟩
  have hBO : B ∩ ⋃ i, g i '' Icc 0 1 ⊆ lineStrips φ r r := fun x hx => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx.2
    obtain rfl := hB.eq_half i u hu hx.1
    exact mem_iUnion.2 ⟨i, (1 / 2, 0), by simpa using hφr.pos, hφg i⟩
  filter_upwards [hf.eventually_mem hε hB.isClosed (hφr.isOpen_lineStrips le_rfl) hBO]
    with t ht x hx hxt
  obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 (ht x hx hxt)
  exact ⟨i, p, ⟨le_of_lt hp.1, le_of_lt hp.2⟩, hpx⟩

/-- **The set does not disconnect a thin ribbon.** -/
theorem eventually_isPreconnected_diff :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsPreconnected ({x ∈ V | f x < t} \ B) := by
  obtain ⟨φ, r, hφ, -, hφB⟩ := h.exists_isCrossing hf hρ hε hB
  filter_upwards [hφB, Ioo_mem_nhdsGT (lt_min hφ.pos hε)] with t h1 ht
  refine isPreconnected_of_forall w fun x hx => ?_
  have hΓ : (⋃ i, g i '' Icc 0 1) \ B ⊆ {x ∈ V | f x < t} \ B := fun y hy =>
    ⟨⟨hf.subset hy.1, ((hf.eq_zero_iff y (hf.subset hy.1)).2 hy.1).trans_lt ht.1⟩, hy.2⟩
  rcases (hf.nonneg x).eq_or_lt with h0 | h0
  · obtain ⟨C, hC, hCc, hxC, hwC⟩ := h.exists_leg hB ((hf.eq_zero_iff x hx.1.1).1 h0.symm) hx.2
    exact ⟨C, hC.trans hΓ, hwC, hxC, hCc⟩
  · obtain ⟨D, hD, hDc, hxD, hDf, y, hy, hy0⟩ := hφ.exists_way hf (ht.2.trans_le (min_le_left _ _))
      (ht.2.le.trans (min_le_right _ _)) hx.1.1 h0 hx.1.2.le ⟨le_rfl, ht.1.le⟩ h1 hx.2
    obtain ⟨C, hC, hCc, hyC, hwC⟩ := h.exists_leg hB ((hf.eq_zero_iff y (hD hy).1).1 hy0) (hD hy).2
    refine ⟨D ∪ C, union_subset (fun z hz => ⟨⟨(hD hz).1, ?_⟩, (hD hz).2⟩) (hC.trans hΓ),
      Or.inr hwC, Or.inl hxD, hDc.union y hy hyC hCc⟩
    exact (hDf z hz).2.trans_lt (max_lt hx.1.2 ht.1)

/-- **Thin ribbons do not disconnect more than their loops.**  If a set that crosses the loops at
their middles only disconnects the surface neither with them nor without them, then it does not
disconnect the surface together with a thin closed ribbon. -/
theorem eventually_isPreconnected_compl [Nonempty κ] (hBc : IsPreconnected Bᶜ)
    (hBΓ : IsPreconnected (B ∪ ⋃ i, g i '' Icc 0 1)ᶜ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsPreconnected ({x ∈ V | f x ≤ t} ∪ B)ᶜ := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hl : ∀ Ω : Set S, IsOpen Ω → ∀ z ∈ Ω, ∀ N ∈ 𝓝 z, ∃ C ⊆ N ∩ Ω, IsPreconnected C ∧
      C ∈ 𝓝 z := fun Ω hΩ z hz N hN => by
    obtain ⟨C, ⟨hC, hzC, hCc⟩, hCN⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.1
      (inter_mem hN (hΩ.mem_nhds hz))
    exact ⟨C, hCN, hCc.isPreconnected, hC.mem_nhds hzC⟩
  obtain ⟨φ, r, hφ, -, hφB⟩ := h.exists_isCrossing hf hρ hε hB
  obtain ⟨t₁, h1, ht₁⟩ := (hφB.and (Ioo_mem_nhdsGT (lt_min hφ.pos hε))).exists
  have htr : t₁ < r := ht₁.2.trans_le (min_le_left _ _)
  have htε : t₁ ≤ ε := ht₁.2.le.trans (min_le_right _ _)
  set K : ℝ → Set S := fun t => {x ∈ V | f x ≤ t}
  have hKm : Monotone K := fun s t hst x hx => ⟨hx.1, hx.2.trans hst⟩
  have hKc : ∀ t ≤ ε, IsClosed (K t) := fun t ht => hf.isClosed_le ht
  -- all points are joined to points at the distance `t₁`
  have hup : ∀ t ∈ Ioo 0 t₁, ∀ x ∈ (K t ∪ B)ᶜ, ∃ C ⊆ (K t ∪ B)ᶜ, IsPreconnected C ∧ x ∈ C ∧
      ∃ y ∈ C, y ∈ V ∧ f y = t₁ := by
    intro t ht x hx
    rw [compl_union] at hx
    by_cases hx₁ : x ∈ K t₁
    · have htx : t < f x := not_le.1 fun h2 => hx.1 ⟨hx₁.1, h2⟩
      obtain ⟨C, hC, hCc, hxC, hCf, y, hy, hyt⟩ := hφ.exists_way hf htr htε hx₁.1
        (ht.1.trans htx) hx₁.2 ⟨ht₁.1.le, le_rfl⟩ h1 hx.2
      refine ⟨C, fun z hz => ?_, hCc, hxC, y, hy, (hC hy).1, hyt⟩
      rintro (h2 | h2)
      · exact ((lt_min htx ht.2).trans_le (hCf z hz).1).not_ge h2.2
      · exact (hC hz).2 h2
    · have hΩ : IsOpen (K t₁ ∪ B)ᶜ := ((hKc t₁ htε).union hB.isClosed).isOpen_compl
      have hxΩ : x ∈ (K t₁ ∪ B)ᶜ := fun h2 => h2.elim hx₁ hx.2
      obtain ⟨y, hyc, hy, hyB⟩ := nonempty_closure_connectedComponentIn_inter (S := (K t₁ ∪ B)ᶜ)
        (B := K t₁ \ B) hBc (fun z hz => (em (z ∈ K t₁)).symm.imp (fun h2 h3 => h3.elim h2 hz)
          fun h2 => ⟨h2, hz⟩) hx.2 hxΩ (by
          obtain ⟨i⟩ := ‹Nonempty κ›
          have hwΓ : w ∈ ⋃ i, g i '' Icc 0 1 := mem_iUnion.2 ⟨i, 0, by simp, h.apply_zero i⟩
          have hwB : w ∉ B := fun h2 => by
            have := hB.eq_half i 0 (by simp) (h.apply_zero i ▸ h2)
            norm_num at this
          exact ⟨w, hwB, ⟨hf.subset hwΓ, ((hf.eq_zero_iff w (hf.subset hwΓ)).2 hwΓ).trans_le
            ht₁.1.le⟩, hwB⟩) fun z hz => by
          obtain ⟨C, hC, hCc, hCz⟩ := hl _ hΩ z hz univ univ_mem
          exact ⟨C, fun y hy => (hC hy).2, hCc, eventually_of_mem hCz fun y hy _ => hy⟩
      have hyt : f y = t₁ := by
        refine hy.2.eq_of_not_lt fun h2 => ?_
        obtain ⟨z, hz, hzD⟩ := mem_closure_iff_nhds.1 hyc _ ((hf.isOpen.inter
          (isOpen_Iio.preimage hf.continuous : IsOpen (f ⁻¹' Iio t₁))).mem_nhds ⟨hy.1, h2⟩)
        exact connectedComponentIn_subset _ _ hzD (Or.inl ⟨hz.1, le_of_lt hz.2⟩)
      obtain ⟨N, hN, hNc, hNy⟩ := hl (K t ∪ B)ᶜ
        ((hKc t (ht.2.le.trans htε)).union hB.isClosed).isOpen_compl y
        (fun h2 => h2.elim (fun h3 => (hyt ▸ h3.2 : t₁ ≤ t).not_gt ht.2) hyB) univ univ_mem
      obtain ⟨z, hzN, hzD⟩ := mem_closure_iff_nhds.1 hyc N hNy
      exact ⟨connectedComponentIn (K t₁ ∪ B)ᶜ x ∪ N, union_subset
        ((connectedComponentIn_subset _ x).trans (compl_subset_compl.2
          (union_subset_union_left B (hKm ht.2.le)))) fun z hz => (hN hz).2,
        isPreconnected_connectedComponentIn.union z hzD hzN hNc,
        Or.inl (mem_connectedComponentIn hxΩ), y, Or.inr (mem_of_mem_nhds hNy), hy.1, hyt⟩
  -- these are joined to points outside the squares
  set O : Set S := lineStrips φ r r
  have hsq : {p : ℝ × ℝ | |p.1 - 1 / 2| < r ∧ |p.2| < r} ⊆ middleSquare r :=
    fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hO : IsOpen O := hφ.isOpen_lineStrips le_rfl
  have hlevel : ∀ y ∈ V \ B, f y = t₁ → ∃ C ⊆ {x ∈ V | f x = t₁} \ B, IsPreconnected C ∧ y ∈ C ∧
      ∃ z ∈ C, z ∉ O := by
    intro y hy hyt
    by_cases hyO : y ∈ O
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hyO
      have hp0 : 0 < |p.2| := abs_pos.2 fun h2 => hy.2 ((hφ.mem_iff i p (hsq hp)).2 h2)
      have hq : ∀ s ∈ Icc 1 (r / |p.2|), (p.1, s * p.2) ∈ middleSquare r ∧ s * p.2 ≠ 0 := by
        refine fun s hs => ⟨⟨hp.1.le, ?_⟩, mul_ne_zero (one_pos.trans_le hs.1).ne' (abs_pos.1 hp0)⟩
        rw [abs_mul, abs_of_pos (one_pos.trans_le hs.1)]
        exact (le_div_iff₀ hp0).1 hs.2
      have h1r : 1 ≤ r / |p.2| := (one_le_div hp0).2 hp.2.le
      refine ⟨φ i '' ((fun s => (p.1, s * p.2)) '' Icc 1 (r / |p.2|)), ?_,
        (isPreconnected_Icc.image _ (by fun_prop)).image _ ((φ i).continuousOn.mono ?_),
        ⟨p, ⟨1, ⟨le_rfl, h1r⟩, by simp⟩, rfl⟩, _, ⟨_, ⟨_, ⟨h1r, le_rfl⟩, rfl⟩, rfl⟩, fun h2 => ?_⟩
      · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        have h2 := hφ.apply_square i _ (hq s hs).1
        exact ⟨⟨h2.1, h2.2.trans ((hφ.apply_square i p (hsq hp)).2.symm.trans hyt)⟩,
          fun h3 => (hq s hs).2 ((hφ.mem_iff i _ (hq s hs).1).1 h3)⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact hφ.subset_source i (hq s hs).1
      · obtain ⟨k, q, hqs, hqe⟩ := mem_iUnion.1 h2
        obtain ⟨-, rfl⟩ := hφ.eq_of_eq k i q (hsq hqs) _ (hq _ ⟨h1r, le_rfl⟩).1 hqe
        refine hqs.2.ne ?_
        rw [abs_mul, abs_of_pos (one_pos.trans_le h1r), div_mul_cancel₀ _ hp0.ne']
    · exact ⟨{y}, singleton_subset_iff.2 ⟨⟨hy.1, hyt⟩, hy.2⟩, isPreconnected_singleton, rfl, y, rfl,
        hyO⟩
  -- and these to one point off the loops, at a distance from them
  obtain hne | ⟨x₀, hx₀⟩ := (B ∪ ⋃ i, g i '' Icc 0 1)ᶜ.eq_empty_or_nonempty
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h3 : ({x ∈ V | f x ≤ t} ∪ B)ᶜ ⊆ (B ∪ ⋃ i, g i '' Icc 0 1)ᶜ := by
      rintro x hx (h2 | h2)
      · exact hx (Or.inr h2)
      · exact hx (Or.inl ⟨hf.subset h2, ((hf.eq_zero_iff x (hf.subset h2)).2 h2).trans_le
          (le_of_lt ht)⟩)
    rw [subset_empty_iff.1 (h3.trans_eq hne)]
    exact isPreconnected_empty
  · have hL : IsCompact ({x ∈ V | f x = t₁} \ O) := by
      refine (hf.isCompact.of_isClosed_subset ?_ fun x hx => ⟨hx.1, hx.2.trans_le htε⟩).diff hO
      convert (hKc t₁ htε).inter (isClosed_singleton.preimage hf.continuous :
        IsClosed (f ⁻¹' {t₁})) using 1
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, hx.2.le⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
    have hLΓ : ∀ x ∈ {x ∈ V | f x = t₁} \ O, x ∈ (B ∪ ⋃ i, g i '' Icc 0 1)ᶜ := by
      rintro x ⟨⟨hxV, hxt⟩, hxO⟩ (h2 | h2)
      · obtain ⟨i, p, hp, rfl⟩ := h1 x ⟨hxV, h2⟩ hxt.le
        refine hxO (mem_iUnion.2 ⟨i, p, ⟨?_, ?_⟩, rfl⟩)
        · rwa [← (hφ.apply_square i p hp).2, hxt]
        · rw [(hφ.mem_iff i p hp).1 h2, abs_zero]
          exact hφ.pos
      · exact ht₁.1.ne' (hxt.symm.trans ((hf.eq_zero_iff x hxV).2 h2))
    obtain ⟨t₂, ht₂, h2⟩ : ∃ t > 0, ∀ x ∈ {x ∈ V | f x = t₁} \ O, ∃ C ⊆ Bᶜ \ K t,
        IsPreconnected C ∧ x ∈ C ∧ (C ∩ {x₀}).Nonempty := by
      refine exists_forall_isPreconnected (Γ := ⋃ i, g i '' Icc 0 1) hKm (fun z hz => ?_)
        (fun z hz N hN => ?_) hL fun x hx => ⟨(B ∪ ⋃ i, g i '' Icc 0 1)ᶜ, ?_, hBΓ, hLΓ x hx, x₀,
          hx₀, rfl⟩
      · by_cases hzV : z ∈ V
        · have hz0 : 0 < f z := (hf.nonneg z).lt_of_ne fun h2 =>
            hz.2 ((hf.eq_zero_iff z hzV).1 h2.symm)
          exact ⟨min (f z / 2) ε, lt_min (half_pos hz0) hε, fun h2 =>
            (h2.2.trans (min_le_left _ _)).not_gt (half_lt_self hz0), hKc _ (min_le_right _ _)⟩
        · exact ⟨ε, hε, fun h2 => hzV h2.1, hKc ε le_rfl⟩
      · obtain ⟨C, hC, hCc, hCz⟩ := hl _ hB.isClosed.isOpen_compl z hz N hN
        exact ⟨C, hC, hCc, eventually_of_mem hCz fun y hy _ => hy⟩
      · rw [compl_union]
        exact fun x hx => hx
    filter_upwards [Ioo_mem_nhdsGT (lt_min ht₁.1 ht₂)] with t ht
    have htt₁ : t < t₁ := ht.2.trans_le (min_le_left _ _)
    refine isPreconnected_of_forall x₀ fun x hx => ?_
    obtain ⟨C, hC, hCc, hxC, y, hyC, hyV, hyt⟩ := hup t ⟨ht.1, htt₁⟩ x hx
    obtain ⟨D, hD, hDc, hyD, z, hzD, hzO⟩ := hlevel y ⟨hyV, fun h3 => hC hyC (Or.inr h3)⟩ hyt
    obtain ⟨E, hE, hEc, hzE, _, hx₀E, rfl⟩ := h2 z ⟨(hD hzD).1, hzO⟩
    refine ⟨C ∪ D ∪ E, union_subset (union_subset hC fun u hu => ?_) fun u hu => ?_, Or.inr hx₀E,
      Or.inl (Or.inl hxC), (hCc.union y hyC hyD hDc).union z (Or.inr hzD) hzE hEc⟩
    · rintro (h3 | h3)
      · exact (h3.2.trans_lt htt₁).ne (hD hu).1.2
      · exact (hD hu).2 h3
    · rintro (h3 | h3)
      · exact (hE hu).2 (hKm (ht.2.le.trans (min_le_right _ _)) h3)
      · exact (hE hu).1 h3

end IsLoopSystem

end FurtherProofs.ContactClass
