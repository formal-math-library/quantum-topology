/-
Homeomorphisms of surfaces are made smooth on a compact set by small isotopies.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Homeomorphisms of surfaces made smooth on a compact set

A homeomorphism of compact surfaces is made smooth by motions, each with support in an open set
that consists of small separate cells of a chart.  The motion keeps the cells, so it changes the
homeomorphism little.  Four such sets cover a compact part of a chart, however small the cells are,
so the number of motions does not depend on the size of the cells.

## Main results

* `FurtherTheorems.FibredClass.exists_motion_of_isOpen`: a motion with support in an open set.
* `FurtherTheorems.FibredClass.exists_cells`: the four sets.
* `FurtherTheorems.FibredClass.exists_isotopy_localDiffeomorphAt`: a homeomorphism is made smooth on a
  compact set, relative to a closed set.
-/

open Set Function Filter Metric TopologicalSpace Topology
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.FibredClass

section Cells

/-- A path in the real line on which the sine stays away from `-1` is shorter than a period. -/
theorem abs_sub_lt_of_neg_one_lt_sin {r : ℝ} (hr : 0 < r) {γ : I → ℝ} (hγ : Continuous γ)
    (h : ∀ t, -1 < Real.sin (γ t / r)) (a b : I) : |γ a - γ b| < 2 * Real.pi * r := by
  wlog hab : γ a ≤ γ b generalizing a b
  · rw [abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  by_contra! hlt
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ :=
    existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (-(Real.pi / 2)) (γ a / r)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hγ
    ⟨a, (div_le_iff₀ hr).1 hn1⟩ ⟨b, ((lt_div_iff₀ hr).1 (hn2.trans_le (by
      rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hr]
      exact hlt))).le⟩
  have h1 := h t
  rw [ht, mul_div_cancel_right₀ _ hr.ne', zsmul_eq_mul, Real.sin_add_int_mul_two_pi, Real.sin_neg,
    Real.sin_pi_div_two] at h1
  exact h1.false

/-- A compact part of a plane chart is covered by compact parts of four open sets in each of which a
path has ends that are as near in another metric as wanted. -/
theorem exists_cells {S S' : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [PseudoMetricSpace S'] {b : S → S'} (hb : Continuous b) (c : OpenPartialHomeomorph S ℂ)
    {D : Set S} (hD : IsCompact D) (hDc : D ⊆ c.source) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O C : Fin 2 × Fin 2 → Set S, (∀ i, IsOpen (O i)) ∧ (∀ i, O i ⊆ c.source) ∧
      (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ O i) ∧ D = ⋃ i, C i ∧
      ∀ i (γ : I → S), Continuous γ → (∀ t, γ t ∈ O i) → dist (b (γ 1)) (b (γ 0)) < ρ := by
  obtain ⟨D', hD', hDD', hD'c⟩ := exists_compact_between hD c.open_source hDc
  obtain ⟨η, hη, hηρ⟩ := Metric.uniformContinuousOn_iff.1
    ((hD'.image_of_continuousOn (c.continuousOn.mono hD'c)).uniformContinuousOn_of_continuous
      (f := b ∘ c.symm) (hb.comp_continuousOn (c.continuousOn_symm.mono
        (image_subset_iff.2 fun x hx => c.map_source (hD'c hx))))) ρ hρ
  set r : ℝ := η / (4 * Real.pi)
  have hr : 0 < r := by positivity
  let f : Fin 2 → ℝ → ℝ := fun k x => Real.sin ((-1) ^ (k : ℕ) * x / r)
  have hf : ∀ k, Continuous (f k) := fun k => by fun_prop
  have hf0 : ∀ x, ∃ k, 0 ≤ f k x := fun x => by
    rcases le_total 0 (Real.sin (x / r)) with h | h
    · exact ⟨0, by simpa [f] using h⟩
    · exact ⟨1, by simpa [f, neg_div] using h⟩
  have hpath : ∀ k (γ : I → ℝ), Continuous γ → (∀ t, -1 < f k (γ t)) →
      |γ 1 - γ 0| < 2 * Real.pi * r := fun k γ hγ h => by
    have h1 := abs_sub_lt_of_neg_one_lt_sin hr (hγ.const_mul ((-1) ^ (k : ℕ))) h 1 0
    rwa [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
  refine ⟨fun i => interior D' ∩ (c.source ∩ c ⁻¹' {z | -1 < f i.1 z.re ∧ -1 < f i.2 z.im}),
    fun i => D ∩ c ⁻¹' {z | 0 ≤ f i.1 z.re ∧ 0 ≤ f i.2 z.im}, fun i => ?_, fun i x hx => hx.2.1,
    fun i => ?_, fun i x hx => ⟨hDD' hx.1, hDc hx.1, ?_⟩, ?_, fun i γ hγ h => ?_⟩
  · exact isOpen_interior.inter (c.isOpen_inter_preimage
      ((isOpen_lt continuous_const ((hf _).comp Complex.continuous_re)).inter
        (isOpen_lt continuous_const ((hf _).comp Complex.continuous_im))))
  · exact hD.of_isClosed_subset ((c.continuousOn.mono hDc).preimage_isClosed_of_isClosed hD.isClosed
      ((isClosed_le continuous_const ((hf _).comp Complex.continuous_re)).inter
        (isClosed_le continuous_const ((hf _).comp Complex.continuous_im)))) inter_subset_left
  · exact ⟨neg_one_lt_zero.trans_le hx.2.1, neg_one_lt_zero.trans_le hx.2.2⟩
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => inter_subset_left)
    obtain ⟨k, hk⟩ := hf0 (c x).re
    obtain ⟨l, hl⟩ := hf0 (c x).im
    exact mem_iUnion.2 ⟨(k, l), hx, hk, hl⟩
  · have hc : Continuous fun t => c (γ t) := c.continuousOn.comp_continuous hγ fun t => (h t).2.1
    have h1 := hpath i.1 _ (Complex.continuous_re.comp hc) fun t => (h t).2.2.1
    have h2 := hpath i.2 _ (Complex.continuous_im.comp hc) fun t => (h t).2.2.2
    have h3 := hηρ (c (γ 1)) (mem_image_of_mem _ (interior_subset (h 1).1)) (c (γ 0))
      (mem_image_of_mem _ (interior_subset (h 0).1)) (by
        rw [Complex.dist_eq]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_lt_add h1 h2).trans_eq ?_)
        simp only [r]
        field_simp
        norm_num)
    simpa only [comp_apply, c.left_inv (h _).2.1] using h3

end Cells

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]

/-- A homeomorphism of surfaces that is a local diffeomorphism on a closed set is made one also on a
compact part of an open set, by a motion with support in the open set. -/
theorem exists_motion_of_isOpen [LocallyCompactSpace S] [TopologicalSpace S'] [ChartedSpace H S']
    (b : S ≃ₜ S') {K C O : Set S} (hK : IsClosed K)
    (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt J J ∞ b x) (hO : IsOpen O) (hC : IsCompact C)
    (hCO : C ⊆ O)
    (hchart : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source)
    (hchart' : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, b x ∈ c.source) :
    ∃ T : I → S ≃ₜ S, Continuous (fun p : I × S => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ s, ∀ x ∉ O, T s x = x) ∧ ∀ x ∈ K ∪ C, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x := by
  let U : Opens S := ⟨O, hO⟩
  let W : Opens S' := ⟨b '' O, b.isOpenMap _ hO⟩
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  let bU : U ≃ₜ W := b.subtype fun x => (b.injective.mem_set_image (s := O)).symm
  have hU : ∀ x : U, IsLocalDiffeomorphAt J J ∞ (Subtype.val : U → S) x :=
    Manifold.isLocalDiffeomorph_subtype_val U
  have hW : ∀ x : W, IsLocalDiffeomorphAt J J ∞ (Subtype.val : W → S') x :=
    Manifold.isLocalDiffeomorph_subtype_val W
  obtain ⟨T, Q, hQ, hT, hTb, hT0, hTQ, hTd⟩ :=
    BorderedFloer.exists_compact_motion_localDiffeomorphAt (J := J) bU (K := Subtype.val ⁻¹' K)
      (C := Subtype.val ⁻¹' C) (hK.preimage continuous_subtype_val)
      (fun x hx => Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hW _)
        ((hU x).comp (K := J) (P := S') (hKreg x hx)))
      (IsEmbedding.subtypeVal.isCompact_iff.2 (by
        rwa [image_preimage_eq_of_subset fun x hx => ⟨⟨x, hCO hx⟩, rfl⟩]))
      (fun x hx => by
        obtain ⟨c, hc⟩ := hchart x hx
        obtain ⟨Φ, hΦ, -⟩ := (hU x).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) ⟨c, hc, fun _ _ => rfl⟩
        obtain ⟨N, hN, -, hNc⟩ := local_compact_nhds (Φ.open_source.mem_nhds hΦ)
        let e := Φ.toOpenPartialHomeomorph.restrOpen (interior N) isOpen_interior
        exact ⟨{ toPartialEquiv := e.toPartialEquiv
                 open_source := e.open_source
                 open_target := e.open_target
                 contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono fun _ h => h.1
                 contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun _ h => h.1 },
          ⟨hΦ, mem_interior_iff_mem_nhds.2 hN⟩, hNc.of_isClosed_subset isClosed_closure
            (closure_minimal (fun _ h => interior_subset h.2) hNc.isClosed)⟩)
      fun x hx => by
        obtain ⟨c, hc⟩ := hchart' x hx
        obtain ⟨Φ, hΦ, -⟩ := (hW (bU x)).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) ⟨c, hc, fun _ _ => rfl⟩
        exact ⟨Φ, hΦ⟩
  obtain ⟨G, hG, hGT, hGQ⟩ := BorderedFloer.exists_motion_extend (hO.isOpenEmbedding_subtypeVal)
    hT hTb hQ hTQ
  have hQO : ∀ x ∉ O, x ∉ Subtype.val '' Q := by
    rintro _ hx ⟨y, -, rfl⟩
    exact hx y.2
  refine ⟨G, hG, fun x => ?_, fun s x hx => hGQ s x (hQO x hx), fun x hx => ?_⟩
  · by_cases h : x ∈ O
    · exact (hGT 0 ⟨x, h⟩).trans (congrArg Subtype.val (hT0 ⟨x, h⟩))
    · exact hGQ 0 x (hQO x h)
  by_cases h : x ∈ O
  · refine Manifold.isLocalDiffeomorphAt_of_comp_right (hU ⟨x, h⟩) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hTd ⟨x, h⟩ (hx.imp id id)).comp (K := J) (P := S') (hW _))
      (Eventually.of_forall fun y => ?_)
    exact congrArg b (hGT 1 y).symm
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hKreg x (hx.resolve_right fun h' => h (hCO h'))) ?_
    filter_upwards [(hQ.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds (hQO x h)]
      with y hy
    exact congrArg b (hGQ 1 y hy).symm

/-- A homeomorphism of compact surfaces that is a local diffeomorphism on a closed set is made one
also on a compact set covered by plane charts, by an isotopy that stays as near to it as wanted. -/
theorem exists_isotopy_localDiffeomorphAt [CompactSpace S] [MetricSpace S'] [ChartedSpace H S']
    (b : S ≃ₜ S') {K C : Set S} (hK : IsClosed K) (hKreg : ∀ x ∈ K, IsLocalDiffeomorphAt J J ∞ b x)
    (hC : IsCompact C)
    (hchart : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source)
    (hchart' : ∀ x ∈ C, ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, b x ∈ c.source) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ f : S ≃ₜ S', (b : C(S, S')).HomotopicWith f
        (fun g => Bijective g ∧ ∀ x, dist (g x) (b x) < ε) ∧
      ∀ x ∈ K ∪ C, IsLocalDiffeomorphAt J J ∞ f x := by
  classical
  let V : Set S' := {y | ∃ c : PartialDiffeomorph J 𝓘(ℝ, ℂ) S' ℂ ∞, y ∈ c.source}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun y ⟨c, hc⟩ =>
    mem_of_superset (c.open_source.mem_nhds hc) fun _ h => ⟨c, h⟩
  choose c hc using fun x : C => hchart x x.2
  have hD : ∀ x : C, ∃ D, D ∈ 𝓝 (x : S) ∧ D ⊆ (c x).source ∩ b ⁻¹' V ∧ IsCompact D := fun x =>
    local_compact_nhds (((c x).open_source.inter (hV.preimage b.continuous)).mem_nhds
      ⟨hc x, hchart' x x.2⟩)
  choose D hDn hDs hDc using hD
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => interior (D x))
    (fun _ => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hDn ⟨x, hx⟩)⟩
  -- the motions are so small that the values stay in charts
  obtain ⟨δ, hδ, hδV⟩ := (t.isCompact_biUnion fun x _ => (hDc x).image
    b.continuous).exists_thickening_subset_open hV (iUnion₂_subset fun x _ =>
      image_subset_iff.2 fun y hy => (hDs x hy).2)
  let ι := C × (Fin 2 × Fin 2)
  let u : Finset ι := t ×ˢ Finset.univ
  set ρ : ℝ := min ε δ / (u.card + 1)
  have hρ : 0 < ρ := by positivity
  have hu : ∀ s ⊆ u, s.card * ρ < min ε δ := fun s hs => by
    have h1 : (s.card : ℝ) ≤ u.card := Nat.cast_le.2 (Finset.card_le_card hs)
    have h2 : (u.card + 1) * ρ = min ε δ := mul_div_cancel₀ _ (by positivity)
    nlinarith
  choose O A hO hOc hA hAO hDA hOρ using fun x : C => exists_cells b.continuous
    (c x).toOpenPartialHomeomorph (hDc x) (fun y hy => (hDs x hy).1) hρ
  suffices h : ∀ s ⊆ u, ∃ T : I → S ≃ₜ S, Continuous (fun p : I × S => T p.1 p.2) ∧
      (∀ x, T 0 x = x) ∧ (∀ r x, dist (b (T r x)) (b x) ≤ s.card * ρ) ∧
      ∀ x ∈ K ∪ ⋃ i ∈ s, A i.1 i.2, IsLocalDiffeomorphAt J J ∞ (b ∘ T 1) x by
    obtain ⟨T, hT, hT0, hTρ, hTd⟩ := h u subset_rfl
    refine ⟨(T 1).trans b, ⟨{
        toFun := fun p => b (T p.1 p.2)
        continuous_toFun := b.continuous.comp hT
        map_zero_left := fun x => congrArg b (hT0 x)
        map_one_left := fun _ => rfl
        prop' := fun r => ⟨b.bijective.comp (T r).bijective, fun x =>
          (hTρ r x).trans_lt ((hu u subset_rfl).trans_le (min_le_left _ _))⟩ }⟩,
      fun x hx => hTd x (hx.imp_right fun hxC => ?_)⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hxC)
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((hDA y).subset (interior_subset hxy))
    exact mem_iUnion₂.2 ⟨(y, k), Finset.mem_product.2 ⟨hy, Finset.mem_univ k⟩, hk⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun _ => .refl S, continuous_snd, fun _ => rfl, fun _ x => by simp,
      fun x hx => hKreg x (by simpa using hx)⟩
  | insert j s hjs ih =>
    intro hs
    obtain ⟨hj, hs'⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨T, hT, hT0, hTρ, hTd⟩ := ih hs'
    obtain ⟨T', hT', hT'0, hT'O, hT'd⟩ := exists_motion_of_isOpen (J := J) ((T 1).trans b)
      (hK.union (s.isCompact_biUnion fun i _ => hA i.1 i.2).isClosed) hTd (hO j.1 j.2)
      (hA j.1 j.2) (hAO j.1 j.2) (fun x hx => ⟨c j.1, hOc j.1 j.2 (hAO j.1 j.2 hx)⟩)
      fun x hx => hδV (mem_thickening_iff.2 ⟨b x, mem_iUnion₂.2 ⟨j.1, (Finset.mem_product.1 hj).1,
        mem_image_of_mem b ((hDA j.1).superset (mem_iUnion_of_mem j.2 hx))⟩,
        (hTρ 1 x).trans_lt ((hu s hs').trans_le (min_le_right _ _))⟩)
    have hmem : ∀ r, ∀ x ∈ O j.1 j.2, T' r x ∈ O j.1 j.2 := fun r x hx => by
      by_contra h
      exact h (by rwa [(T' r).injective (hT'O r _ h)])
    refine ⟨fun r => (T' r).trans (T r), hT.comp (continuous_fst.prodMk hT'), fun x => ?_,
      fun r x => ?_, fun x hx => hT'd x ?_⟩
    · exact (congrArg (T 0) (hT'0 x)).trans (hT0 x)
    · have h1 : dist (b (T' r x)) (b x) ≤ ρ := by
        by_cases h : x ∈ O j.1 j.2
        · have := hOρ j.1 j.2 (fun s => T' (s * r) x)
            (hT'.comp ((continuous_id.mul continuous_const).prodMk continuous_const))
            fun s => hmem _ x h
          rw [zero_mul, one_mul, hT'0] at this
          exact this.le
        · rw [hT'O r x h, dist_self]
          exact hρ.le
      show dist (b (T r (T' r x))) (b x) ≤ _
      rw [Finset.card_insert_of_notMem hjs]
      push_cast
      linarith [dist_triangle (b (T r (T' r x))) (b (T' r x)) (b x), hTρ r (T' r x)]
    · rwa [Finset.set_biUnion_insert, union_comm (A j.1 j.2), ← union_assoc] at hx

end FurtherTheorems.FibredClass
