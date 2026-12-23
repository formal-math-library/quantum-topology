/-
Collars of the floor and of the ceiling in the 4-manifold of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Layer
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.StackBody

/-!
# Collars of the floor and of the ceiling

Near its ceiling the 4-manifold of the 1-handles of a relative 2-handlebody is a layer of standard
handles, and so it is near its floor.  In a composite these two collars are the two halves of a
neighbourhood of the wall.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isBodyEmbedding_ceiling`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isBodyEmbedding_floor`: the two collars.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.isBodyEmbedding_wall`: the neighbourhood of the wall.
* `FurtherNotions.RelativeHandlebody.Region.disjoint_far_range_map`,
  `FurtherNotions.RelativeHandlebody.Region.exists_subset_far`: thin layers avoid compact sets.
-/

open Set Metric Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {t : ℕ} {a b z : ℝ} {R S T : Region} {g g' : Space → Space}

/-- Embeddings of regions with feet can be composed. -/
theorem Region.IsBodyEmbedding.comp (h' : S.IsBodyEmbedding T g') (h : R.IsBodyEmbedding S g) :
    R.IsBodyEmbedding T (g' ∘ g) where
  contDiff := h'.contDiff.comp h.contDiff
  injective := h'.injective.comp h.injective
  det_pos p := by
    rw [fderiv_comp p (h'.contDiff.differentiable (by simp)).differentiableAt
      (h.contDiff.differentiable (by simp)).differentiableAt]
    exact (mul_pos (h'.det_pos _) (h.det_pos _)).trans_eq (LinearMap.det_comp _ _).symm
  mem_carrier p hp := h'.mem_carrier _ (h.mem_carrier p hp)
  exists_foot φ hφ := by
    obtain ⟨ψ, hψ, h1⟩ := h.exists_foot φ hφ
    obtain ⟨χ, hχ, h2⟩ := h'.exists_foot ψ hψ
    exact ⟨χ, hχ, fun c v hv => (h2 c hv).trans (congrArg g' (h1 c hv))⟩
  exists_foot_of_eq χ hχ c v hv p hp e := by
    obtain ⟨ψ, hψ, h2⟩ := h'.exists_foot_of_eq χ hχ c v hv _ (h.mem_carrier p hp) e
    obtain ⟨φ, hφ, h1⟩ := h.exists_foot_of_eq ψ hψ c v hv p hp
      (h'.injective ((h2 c hv).symm.trans e))
    exact ⟨φ, hφ, fun d w hw => (h2 d hw).trans (congrArg g' (h1 d hw))⟩

/-- The map induced by a composite. -/
theorem Region.IsBodyEmbedding.comp_map (h' : S.IsBodyEmbedding T g') (h : R.IsBodyEmbedding S g)
    (x : R.Body) : (h'.comp h).map x = h'.map (h.map x) := by
  obtain ⟨x, rfl⟩ := R.surjective_toBody x
  exact congrArg T.toBody (Subtype.ext (ext_face (by simp [mapBack]) (by simp [mapBack])))

/-- Two composite embeddings of regions that agree on points induce the same map. -/
theorem Region.IsBodyEmbedding.map_map {S' : Region} {k k' : Space → Space}
    (h' : S.IsBodyEmbedding T g') (h : R.IsBodyEmbedding S g) (l' : S'.IsBodyEmbedding T k')
    (l : R.IsBodyEmbedding S' k) (e : ∀ p, g' (g p) = k' (k p)) (x : R.Body) :
    h'.map (h.map x) = l'.map (l.map x) := by
  obtain ⟨x, rfl⟩ := R.surjective_toBody x
  exact congrArg T.toBody (Subtype.ext (ext_face (by simp [mapBack, e]) (by simp [mapBack])))

/-- Feet at which a function is positive keep it away from zero. -/
theorem Region.exists_pos_forall_le (R : Region) {F : Set AttachingMap} (hF : F ⊆ R.feet)
    {f : Space → ℝ} (hf : Continuous f)
    (h : ∀ φ ∈ F, ∀ c, ∀ v ∈ closedBall (0 : Space) 2, 0 < f (φ c v)) :
    ∃ ε > 0, ∀ φ ∈ F, ∀ c, ∀ v ∈ closedBall (0 : Space) 2, ε ≤ f (φ c v) := by
  have hK : IsCompact (⋃ φ ∈ F, ⋃ c, φ c '' closedBall 0 2) :=
    (R.isFeet.finite.subset hF).isCompact_biUnion fun φ hφ => isCompact_iUnion fun c =>
      (isCompact_closedBall 0 2).image (R.isFeet.contDiff φ (hF hφ) c).continuous
  obtain ⟨ε, hε, h1⟩ := hK.exists_forall_le' hf.continuousOn fun p hp => by
    simp only [mem_iUnion] at hp
    obtain ⟨φ, hφ, c, v, hv, rfl⟩ := hp
    exact h φ hφ c v hv
  exact ⟨ε, hε, fun φ hφ c v hv => h1 _ (mem_biUnion hφ (mem_iUnion.2 ⟨c, v, hv, rfl⟩))⟩

/-- A layer is embedded in a region that contains it and in which it meets no other feet. -/
theorem isBodyEmbedding_of_feet (hc : ∀ p : Space, a < p 2 → p 2 < b → raise z p ∈ R.carrier)
    (hf : standardFeet t z ⊆ R.feet)
    (hf' : ∀ φ ∈ R.feet, φ ∉ standardFeet t z → ∀ c, ∀ v ∈ closedBall (0 : Space) 2,
      a < φ c v 2 - z → b ≤ φ c v 2 - z) :
    (layer t a b).IsBodyEmbedding R (raise z) where
  contDiff := contDiff_raise z
  injective := injective_raise z
  det_pos p := by
    rw [fderiv_raise]
    exact one_pos.trans_eq LinearMap.det_id.symm
  mem_carrier p hp := hc p hp.1 hp.2
  exists_foot φ hφ := ⟨_, hf ((standardFeet_eq_raiseFeet t z).ge (mem_image_of_mem _ hφ)),
    fun _ _ _ => rfl⟩
  exists_foot_of_eq ψ hψ c v hv p hp e := by
    by_cases h : ψ ∈ standardFeet t z
    · rw [standardFeet_eq_raiseFeet] at h
      obtain ⟨φ, hφ, rfl⟩ := h
      exact ⟨φ, hφ, fun _ _ _ => rfl⟩
    · have e' : ψ c v 2 - z = p 2 := by rw [e, raise_apply_two, add_sub_cancel_right]
      have h1 := hf' ψ hψ h c v hv
      rw [e'] at h1
      exact absurd hp.2 (h1 hp.1).not_gt

namespace OneHandlebody

variable {s u : ℕ} (V : OneHandlebody s t) (V' : OneHandlebody t u)

/-- **The collar of the ceiling.** -/
theorem exists_isBodyEmbedding_ceiling :
    ∃ ε > 0, (layer t (-ε) 0).IsBodyEmbedding V.region (raise V.height) := by
  obtain ⟨ε, hε, h⟩ := V.region.exists_pos_forall_le (F := V.region.feet \ standardFeet t V.height)
    sdiff_subset (f := fun p => V.height - p 2) (by fun_prop)
    fun φ hφ c v hv => sub_pos.2 (apply_two_lt hφ.1 hφ.2 c hv)
  refine ⟨min ε 1, lt_min hε one_pos, isBodyEmbedding_of_feet (fun p h1 h2 => ?_)
    (fun φ hφ => Or.inr hφ) fun φ hφ hφ' c v hv h1 => ?_⟩
  · rw [mem_region_carrier, raise_apply_two]
    have := min_le_right ε 1
    have := V.one_le_height
    constructor <;> linarith
  · have := min_le_left ε 1
    have := h φ ⟨hφ, hφ'⟩ c v hv
    linarith

/-- **The collar of the floor.** -/
theorem exists_isBodyEmbedding_floor :
    ∃ ε > 0, (layer s 0 ε).IsBodyEmbedding V.region (raise 0) := by
  obtain ⟨ε, hε, h⟩ := V.region.exists_pos_forall_le (F := V.region.feet \ standardFeet s 0)
    sdiff_subset (f := fun p => p 2) (by fun_prop)
    fun φ hφ c v hv => apply_two_pos hφ.1 hφ.2 c hv
  refine ⟨min ε 1, lt_min hε one_pos, isBodyEmbedding_of_feet (fun p h1 h2 => ?_)
    (fun φ hφ => Or.inl (Or.inl hφ)) fun φ hφ hφ' c v hv h1 => ?_⟩
  · rw [mem_region_carrier, raise_apply_two, add_zero]
    exact ⟨h1, h2.trans_le ((min_le_right ε 1).trans V.one_le_height)⟩
  · rw [sub_zero]
    exact (min_le_left ε 1).trans (h φ ⟨hφ, hφ'⟩ c v hv)

variable {V V'} in
/-- **The neighbourhood of the wall** in a composite: the collar of the ceiling of the lower part
and that of the floor of the upper part. -/
theorem isBodyEmbedding_wall (h : (layer t a 0).IsBodyEmbedding V.region (raise V.height))
    (h' : (layer t 0 b).IsBodyEmbedding V'.region (raise 0)) :
    (layer t a b).IsBodyEmbedding (V.stack V').region (raise V.height) where
  contDiff := h.contDiff
  injective := h.injective
  det_pos := h.det_pos
  mem_carrier p hp := by
    rw [mem_region_carrier, raise_apply_two]
    change 0 < _ ∧ _ < V.height + V'.height
    obtain h0 | h0 | h0 := lt_trichotomy (p 2) 0
    · have := (V.mem_region_carrier).1 (h.mem_carrier p ⟨hp.1, h0⟩)
      rw [raise_apply_two] at this
      exact ⟨this.1, this.2.trans (lt_add_of_pos_right _ V'.height_pos)⟩
    · rw [h0, zero_add]
      exact ⟨V.height_pos, lt_add_of_pos_right _ V'.height_pos⟩
    · have := (V'.mem_region_carrier).1 (h'.mem_carrier p ⟨h0, hp.2⟩)
      rw [raise_apply_two, add_zero] at this
      exact ⟨add_pos h0 V.height_pos, by linarith [this.2]⟩
  exists_foot φ hφ := by
    obtain ⟨ψ, hψ, e⟩ := h.exists_foot φ hφ
    exact ⟨ψ, (V.stack_region_feet V').ge (Or.inl hψ), e⟩
  exists_foot_of_eq ψ hψ c v hv p hp e := by
    rw [stack_region_feet] at hψ
    obtain hψ | ⟨ψ, hψ, rfl⟩ := hψ
    · by_cases h0 : p 2 < 0
      · exact h.exists_foot_of_eq ψ hψ c v hv p ⟨hp.1, h0⟩ e
      · by_cases h1 : ψ ∈ standardFeet t V.height
        · rw [standardFeet_eq_raiseFeet] at h1
          obtain ⟨φ, hφ, rfl⟩ := h1
          exact ⟨φ, hφ, fun _ _ _ => rfl⟩
        · have h2 := apply_two_lt hψ h1 c hv
          rw [e, raise_apply_two] at h2
          exact absurd (by linarith) h0
    · have e' : ψ c v = p := injective_raise _ e
      by_cases h0 : 0 < p 2
      · obtain ⟨φ, hφ, h1⟩ := h'.exists_foot_of_eq ψ hψ c v hv p ⟨h0, hp.2⟩
          (by rw [raise_zero, e', id])
        refine ⟨φ, hφ, fun d w hw => ?_⟩
        change raise _ (ψ d w) = raise _ (φ d w)
        rw [h1 d hw, Function.comp_apply, raise_zero, id]
      · by_cases h1 : ψ ∈ standardFeet t 0
        · exact ⟨ψ, h1, fun _ _ _ => rfl⟩
        · exact absurd (e' ▸ apply_two_pos hψ h1 c hv) h0

end OneHandlebody

/-! ### Thin layers -/

/-- A layer contains the points at its heights. -/
theorem toBody_mem_range_map (h : (layer t a b).IsBodyEmbedding R (raise z)) {x : R.back}
    (ha : a < face x 2 - z) (hb : face x 2 - z < b) : R.toBody x ∈ range h.map := by
  have h1 : ∀ p : Space, SignType.sign (min (p 2 - z - a) (b - (p 2 - z))) = 1 ↔
      a < p 2 - z ∧ p 2 - z < b := fun p => by
    rw [sign_eq_one_iff, lt_min_iff, sub_pos, sub_pos]
  rw [h.range_map (F := fun p => min (p 2 - z - a) (b - (p 2 - z))) (σ := 1) (Set.ext fun p => ?_)]
  · exact ⟨x, (h1 _).2 ⟨ha, hb⟩, rfl⟩
  · rw [mem_ofPred_eq, h1]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨h.mem_carrier p hp, ?_⟩
      rwa [raise_apply_two, add_sub_cancel_right]
    · rintro ⟨-, hp⟩
      refine ⟨raise (-z) p, ?_, by rw [raise_raise, neg_add_cancel, raise_zero, id]⟩
      rwa [SetLike.mem_coe, mem_layer_carrier, raise_apply_two, ← sub_eq_add_neg]

/-- All points behind a region that give a point of a thin layer lie near its height. -/
theorem abs_sub_le_of_toBody_eq (h : (layer t a b).IsBodyEmbedding R (raise z)) {x : R.back}
    {y : (layer t a b).back} (e : R.toBody x = h.map ((layer t a b).toBody y)) :
    |face x 2 - z| ≤ 4 * |face y 2| := by
  obtain e | ⟨φ, hφ, c, v, hv, e, e'⟩ := Region.toBody_eq_toBody_iff.1 e
  · have h1 : face x = raise z (face y) := by rw [e]; exact face_thicken _ _
    rw [h1, raise_apply_two, add_sub_cancel_right]
    linarith [abs_nonneg (face y 2)]
  · have hw := (halfInvert_mem_halfShell hv).2.le
    obtain ⟨_, ⟨i, -, rfl⟩, h1⟩ := h.exists_foot_of_thicken_eq hφ hw y.2.1 e'.symm
    have h2 : face x = raise z (standardFoot i 0 c (face v)) := by
      rw [e, h1 c v hv.2.le, face_thicken, face_thicken]
    have h3 : face y = standardFoot i 0 (!c) (face (halfInvert v)) := by
      have e2 := congrArg face (e'.trans (h1 _ _ hw))
      rw [face_thicken, face_thicken] at e2
      exact injective_raise z ((face_thicken _ _).symm.trans e2)
    have h0 : 0 < ‖v.1‖ := norm_pos_iff.2 (val_ne_zero_of_mem_halfShell hv)
    rw [h2, h3, raise_apply_two, add_sub_cancel_right, standardFoot_apply_two,
      standardFoot_apply_two, zero_add, zero_add, face_halfInvert, PiLp.smul_apply, smul_eq_mul,
      mul_div_assoc, abs_mul, abs_of_pos (inv_pos.2 (pow_pos h0 2)), ← mul_assoc]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [← div_eq_mul_inv, one_le_div (pow_pos h0 2)]
    nlinarith [hv.2]

namespace Region

/-- The points that some point behind the region at a distance of more than `δ` from the height `z`
gives. -/
def far (R : Region) (z δ : ℝ) : Set R.Body :=
  R.toBody '' {x | δ < |face x 2 - z|}

/-- The points far from a height form an open set. -/
theorem isOpen_far (R : Region) (z δ : ℝ) : IsOpen (R.far z δ) :=
  isOpenQuotientMap_toBody.isOpenMap _ (isOpen_lt continuous_const
    ((((EuclideanSpace.proj 2).continuous.comp
      (continuous_face.comp continuous_subtype_val)).sub continuous_const).abs))

/-- The farther from a height, the fewer points. -/
theorem far_anti (R : Region) (z : ℝ) : Antitone (R.far z) := fun _ _ h =>
  image_mono fun _ hx => lt_of_le_of_lt h hx

/-- Thin layers do not meet the points far from their height. -/
theorem disjoint_far_range_map {δ : ℝ} (h : (layer t a b).IsBodyEmbedding R (raise z))
    (ha : -δ ≤ 4 * a) (hb : 4 * b ≤ δ) : Disjoint (R.far z δ) (range h.map) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
  obtain ⟨y, rfl⟩ := (layer t a b).surjective_toBody y
  have h1 : a < face y 2 ∧ face y 2 < b := y.2.1
  refine (abs_sub_le_of_toBody_eq h hy.symm).not_gt (hx.trans_le' ?_)
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, abs_le]
  constructor <;> linarith

/-- A compact set without points at a height is far from it. -/
theorem exists_subset_far {R : Region} {K : Set R.Body} (hK : IsCompact K)
    (hz : ∀ x : R.back, R.toBody x ∈ K → face x 2 ≠ z) : ∃ δ > 0, K ⊆ R.far z δ := by
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, one_pos⟩⟩
  obtain ⟨⟨δ, hδ⟩, h⟩ := hK.elim_directed_cover (fun δ : {δ : ℝ // 0 < δ} => R.far z δ)
    (fun δ => R.isOpen_far z δ) (fun x hx => by
      obtain ⟨x, rfl⟩ := R.surjective_toBody x
      have h0 := abs_pos.2 (sub_ne_zero.2 (hz x hx))
      exact mem_iUnion.2 ⟨⟨_, half_pos h0⟩, x, half_lt_self h0, rfl⟩)
    fun δ δ' => ⟨⟨min δ δ', lt_min δ.2 δ'.2⟩,
      R.far_anti z (min_le_left _ _), R.far_anti z (min_le_right _ _)⟩
  exact ⟨δ, hδ, h⟩

end Region

end FurtherNotions.RelativeHandlebody

end
