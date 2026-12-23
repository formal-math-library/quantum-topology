/-
Collars in the total space of a relative 2-handlebody.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Collar
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace

/-!
# Collars of total spaces

The collars of the floor and of the ceiling of a relative 2-handlebody avoid its 2-handles when they
are thin.  So they are collars in the total space, and every compact subset of the total space is
avoided by still thinner ones.

## Main results

* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.isClosed_image`: closed sets off the
  attaching circles remain closed when the 2-handles are attached.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTotalSpace.exists_collars`: the two collars.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_disjoint_range`: thin collars avoid
  compact sets.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace IsTwoHandleAttachment

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- The old manifold without the attaching circles is an open subset of the new one. -/
theorem isOpenEmbedding_comp (hX : IsTwoHandleAttachment T f h) {C : Type*} [TopologicalSpace C]
    [ChartedSpace (EuclideanHalfSpace 4) C] {ι : C → B} (hι : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ ι)
    (hi : Injective ι) (hd : ∀ c, ι c ∉ attachingCircles T) : IsOpenEmbedding (f ∘ ι) := by
  have h1 : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ (f ∘ ι) := fun c =>
    (hι c).comp _ _ (hX.isLocalDiffeomorphAt _ (hd c))
  exact h1.isLocalHomeomorph.isOpenEmbedding_of_injective fun x y e => hi (hX.injOn (hd x) (hd y) e)

/-- **Closed sets off the attaching circles** remain closed when the 2-handles are attached. -/
theorem isClosed_image [T2Space B] (hT : IsHalfTubeFamily T) (hX : IsTwoHandleAttachment T f h)
    {K : Set B} (hK : IsClosed K) (hd : Disjoint (attachingCircles T) K) : IsClosed (f '' K) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have hK' : ∀ b ∈ K, b ∉ attachingCircles T := fun b hb hb' => disjoint_left.1 hd hb' hb
  obtain ⟨b, hb, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
  · rw [← (hX.isLocalDiffeomorphAt b hb).map_nhds_eq', Filter.mem_map]
    filter_upwards [hK.isOpen_compl.mem_nhds fun hbK => hx ⟨b, hbK, rfl⟩,
      hT.isClosed_attachingCircles.isOpen_compl.mem_nhds hb]
    rintro c hc hc' ⟨c', hc'K, e⟩
    exact hc (hX.injOn (hK' c' hc'K) hc' e ▸ hc'K)
  · obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (⟨0, le_rfl⟩ : EuclideanHalfSpace 3)))
      (hK.isOpen_compl.preimage (hT.isLocalDiffeomorph i).contMDiff.continuous) (by
        rintro ⟨u, w⟩ ⟨-, rfl⟩ hw
        exact hK' _ hw ⟨i, u, rfl⟩)
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO 0 (h0 rfl)
    have h1 : {q : ℂ × Kirby.UnknotZeroTrace.Disc | ‖q.1‖ < ρ} ∈ 𝓝 ((0 : ℂ), v) :=
      (isOpen_lt continuous_fst.norm continuous_const).mem_nhds (by simpa using hρ)
    rw [← (hX.handle_isLocalDiffeomorph i (0, v)).map_nhds_eq', Filter.mem_map]
    filter_upwards [h1]
    rintro ⟨a, w⟩ ha ⟨c, hc, e⟩
    by_cases h2 : a = 0
    · exact hX.handle_zero_ne (hK' c hc) i w (h2 ▸ e.symm)
    · rw [hX.handle_eq_of_ne_zero h2] at e
      have h3 : ‖(bowl ‖a‖ w.val).1‖ = ‖a‖ := by rw [norm_bowl, abs_norm]
      have h4 := hX.injOn (hK' c hc) (hT.apply_mem_attachingCircles_iff.not.2
        (norm_ne_zero_iff.1 (h3.trans_ne (norm_ne_zero_iff.2 h2)))) e
      refine @hUV (Circle.exp a.arg, bowl ‖a‖ w.val) ⟨hU (mem_univ _), hρO ?_⟩ (h4 ▸ hc)
      rwa [mem_ball_zero_iff, h3]

end IsTwoHandleAttachment

/-- **Thin collars avoid compact sets.**  If no points behind a region lie at the height `z`, then
thin layers at this height avoid the 2-handles and a given compact set. -/
theorem IsTwoHandleAttachment.exists_disjoint_range {R : Region} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → R.Body} {f : R.Body → X}
    {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hX : IsTwoHandleAttachment T f h)
    (hT : IsHalfTubeFamily T) {z : ℝ} (hz : ∀ x : R.back, face x 2 ≠ z) {K : Set X}
    (hK : IsCompact K) :
    ∃ ε > 0, ∀ (t : ℕ) (a b : ℝ), -ε ≤ a → b ≤ ε →
      ∀ H : (layer t a b).IsBodyEmbedding R (raise z),
        (∀ x, H.map x ∉ attachingCircles T) ∧ Disjoint K (range (f ∘ H.map)) := by
  obtain ⟨δ₀, hδ₀, hC⟩ := R.exists_subset_far hT.isCompact_attachingCircles fun x _ => hz x
  have hC' : ∀ δ ≤ δ₀, Disjoint (attachingCircles T) (R.far z δ)ᶜ := fun δ hδ =>
    disjoint_compl_right_iff_subset.2 (hC.trans (R.far_anti z hδ))
  have : Nonempty {δ : ℝ // 0 < δ ∧ δ ≤ δ₀} := ⟨⟨δ₀, hδ₀, le_rfl⟩⟩
  obtain ⟨⟨δ, hδ, hδ'⟩, hK'⟩ := hK.elim_directed_cover
    (fun δ : {δ : ℝ // 0 < δ ∧ δ ≤ δ₀} => (f '' (R.far z δ)ᶜ)ᶜ)
    (fun δ => (hX.isClosed_image hT (R.isOpen_far z δ).isClosed_compl (hC' δ δ.2.2)).isOpen_compl)
    (fun x _ => by
      obtain ⟨c, hc, rfl⟩ | ⟨i, v, rfl⟩ := hX.exists_eq x
      · obtain ⟨δ, hδ, h1⟩ := R.exists_subset_far (isCompact_singleton (x := c)) fun x _ => hz x
        refine mem_iUnion.2 ⟨⟨min δ δ₀, lt_min hδ hδ₀, min_le_right _ _⟩, ?_⟩
        rintro ⟨c', hc', e⟩
        rw [hX.injOn (fun h => disjoint_left.1 (hC' _ (min_le_right δ δ₀)) h hc') hc e] at hc'
        exact hc' (R.far_anti z (min_le_left _ _) (h1 rfl))
      · refine mem_iUnion.2 ⟨⟨δ₀, hδ₀, le_rfl⟩, ?_⟩
        rintro ⟨c', hc', e⟩
        exact hX.handle_zero_ne (fun h => disjoint_left.1 (hC' _ le_rfl) h hc') i v e.symm)
    fun δ δ' => ⟨⟨min δ δ', lt_min δ.2.1 δ'.2.1, (min_le_left _ _).trans δ.2.2⟩,
      compl_subset_compl.2 (image_mono (compl_subset_compl.2 (R.far_anti z (min_le_left _ _)))),
      compl_subset_compl.2 (image_mono (compl_subset_compl.2 (R.far_anti z (min_le_right _ _))))⟩
  refine ⟨δ / 4, by positivity, fun t a b ha hb H => ?_⟩
  have h1 := R.disjoint_far_range_map H (δ := δ) (by linarith) (by linarith)
  refine ⟨fun x hx => disjoint_left.1 h1 (R.far_anti z hδ' (hC hx)) ⟨x, rfl⟩, ?_⟩
  rw [disjoint_left]
  rintro _ hxK ⟨x, rfl⟩
  exact hK' hxK ⟨_, disjoint_right.1 h1 ⟨x, rfl⟩, rfl⟩

/-- **The collars** of the ceiling and of the floor of a relative 2-handlebody, chosen off its
2-handles. -/
theorem Handlebody.IsTotalSpace.exists_collars {s t : ℕ} {W : Handlebody s t} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    {o : Manifold.Orientation (𝓡∂ 4) X} {n : ℕ}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body} {f : W.region.Body → X}
    {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hX : W.IsTotalSpace o T f h) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ (c : (layer t (-ε) 0).IsBodyEmbedding W.region (raise W.height))
      (c' : (layer s 0 ε).IsBodyEmbedding W.region (raise 0)),
      (∀ x, c.map x ∉ attachingCircles T) ∧ ∀ x, c'.map x ∉ attachingCircles T := by
  obtain ⟨ε₁, h₁, c⟩ := W.exists_isBodyEmbedding_ceiling
  obtain ⟨ε₂, h₂, c'⟩ := W.exists_isBodyEmbedding_floor
  obtain ⟨ε₃, h₃, H⟩ := hX.isTwoHandleAttachment.exists_disjoint_range hX.isHalfTubeFamily
    (z := W.height) (fun x => (W.mem_region_carrier.1 x.2.1).2.ne) isCompact_empty
  obtain ⟨ε₄, h₄, H'⟩ := hX.isTwoHandleAttachment.exists_disjoint_range hX.isHalfTubeFamily
    (z := 0) (fun x => (W.mem_region_carrier.1 x.2.1).1.ne') isCompact_empty
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min (lt_min h₁ h₂) (lt_min (lt_min h₃ h₄) (one_pos (α := ℝ))))
  simp only [lt_min_iff] at hε'
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, e₅⟩ := hε'
  have d : (layer t (-ε) 0).IsBodyEmbedding W.region (raise W.height) :=
    c.comp (isBodyEmbedding_layer (neg_le_neg e₁.le) le_rfl)
  have d' : (layer s 0 ε).IsBodyEmbedding W.region (raise 0) :=
    c'.comp (isBodyEmbedding_layer le_rfl e₂.le)
  exact ⟨ε, hε, e₅.le, d, d', (H t _ _ (neg_le_neg e₃.le) h₃.le d).1,
    (H' s _ _ (neg_nonpos.2 h₄.le) e₄.le d').1⟩

end FurtherNotions.RelativeHandlebody

end
