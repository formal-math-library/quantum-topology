import Canon.Published2.Punctures.Filled
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The topology of a space with its punctures filled in

The space and the discs glued onto its ends are open subsets, the filled space is Hausdorff when
the space is so, and it is determined by the discs.
-/

open TopologicalSpace Topology Set

namespace Published2.Punctures

variable {E X ι : Type*} [NormedAddCommGroup E] [TopologicalSpace X] (P : Punctures E X ι)

/-- A point of the filled space is a point of the space or an added one. -/
private noncomputable def split : P.Filled → X ⊕ ι :=
  open Classical in
  Quot.lift (Sum.elim Sum.inl fun v => if h : v.2.1 = 0 then Sum.inr v.1 else
      Sum.inl (P.chart v.1 ⟨v.2.1, h, mem_ball_zero_iff.1 v.2.2⟩)) <| by
    rintro _ _ ⟨i, v, rfl, rfl⟩
    rw [Sum.elim_inl, Sum.elim_inr, dif_neg v.2.1]

private theorem split_inclusion (x : X) : P.split (P.inclusion x) = Sum.inl x :=
  rfl

private theorem split_point (i : ι) : P.split (P.point i) = Sum.inr i :=
  dif_pos rfl

variable {P} in
/-- A subset is open when its preimages in the space and in the discs are open. -/
theorem isOpen_iff {s : Set P.Filled} :
    IsOpen s ↔ IsOpen (P.inclusion ⁻¹' s) ∧ ∀ i, IsOpen (P.disc i ⁻¹' s) := by
  refine isOpen_coinduced.trans (isOpen_sum_iff.trans (and_congr_right fun _ => ?_))
  exact isOpen_sigma_iff

theorem continuous_inclusion : Continuous P.inclusion :=
  continuous_def.2 fun _ h => (isOpen_iff.1 h).1

theorem continuous_disc (i : ι) : Continuous (P.disc i) :=
  continuous_def.2 fun _ h => (isOpen_iff.1 h).2 i

theorem inclusion_injective : Function.Injective P.inclusion := fun _ _ h =>
  Sum.inl_injective (congrArg P.split h)

theorem point_injective : Function.Injective P.point := fun i j h => by
  have := congrArg P.split h
  rw [split_point, split_point] at this
  exact Sum.inr_injective this

theorem inclusion_ne_point (x : X) (i : ι) : P.inclusion x ≠ P.point i := fun h => by
  have := congrArg P.split h
  rw [split_inclusion, split_point] at this
  exact Sum.inl_ne_inr this

/-- The centre of a disc is the added point. -/
theorem disc_zero (i : ι) {v : Metric.ball (0 : E) 1} (hv : v.1 = 0) : P.disc i v = P.point i :=
  congrArg (P.disc i) (Subtype.ext hv)

/-- The other points of a disc are points of the space. -/
theorem disc_coe (i : ι) (v : puncturedBall E) :
    P.disc i ⟨v.1, mem_ball_zero_iff.2 v.2.2⟩ = P.inclusion (P.chart i v) :=
  (Quot.sound ⟨i, v, rfl, rfl⟩).symm

theorem disc_of_ne_zero (i : ι) {v : Metric.ball (0 : E) 1} (hv : v.1 ≠ 0) :
    P.disc i v = P.inclusion (P.chart i ⟨v.1, hv, mem_ball_zero_iff.1 v.2⟩) :=
  P.disc_coe i ⟨v.1, hv, mem_ball_zero_iff.1 v.2⟩

/-- Every point is a point of the space or an added one. -/
theorem exists_inclusion_or_point (y : P.Filled) :
    (∃ x, P.inclusion x = y) ∨ ∃ i, P.point i = y := by
  obtain ⟨x | ⟨i, v⟩, rfl⟩ := Quot.exists_rep y
  · exact .inl ⟨x, rfl⟩
  · by_cases hv : v.1 = 0
    · exact .inr ⟨i, (P.disc_zero i hv).symm⟩
    · exact .inl ⟨_, (P.disc_of_ne_zero i hv).symm⟩

/-- Points of the discs of two punctures agree only if the punctures do, and then the coordinates
agree. -/
theorem disc_eq_disc_iff {i j : ι} {v w : Metric.ball (0 : E) 1} :
    P.disc i v = P.disc j w ↔ i = j ∧ v = w := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  by_cases hv : v.1 = 0 <;> by_cases hw : w.1 = 0
  · rw [disc_zero P i hv, disc_zero P j hw] at h
    exact ⟨P.point_injective h, Subtype.ext (hv.trans hw.symm)⟩
  · rw [disc_zero P i hv, disc_of_ne_zero P j hw] at h
    exact absurd h.symm (P.inclusion_ne_point _ _)
  · rw [disc_of_ne_zero P i hv, disc_zero P j hw] at h
    exact absurd h (P.inclusion_ne_point _ _)
  · rw [disc_of_ne_zero P i hv, disc_of_ne_zero P j hw] at h
    have h' := P.inclusion_injective h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (P.disjoint_range_chart hij) (mem_range_self _) ⟨_, h'.symm⟩
    have := congrArg Subtype.val ((P.isOpenEmbedding_chart i).injective h')
    exact ⟨rfl, Subtype.ext this⟩

theorem disc_injective (i : ι) : Function.Injective (P.disc i) := fun _ _ h =>
  (P.disc_eq_disc_iff.1 h).2

/-- The space is an open subset of the space with the punctures filled in. -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding P.inclusion := by
  refine .of_continuous_injective_isOpenMap P.continuous_inclusion P.inclusion_injective
    fun s hs => isOpen_iff.2 ⟨?_, fun i => ?_⟩
  · rwa [preimage_image_eq _ P.inclusion_injective]
  · have h := (P.isOpenEmbedding_chart i).continuous.isOpen_preimage s hs
    have h' := (puncturedBall E).2.isOpenEmbedding_subtypeVal.isOpenMap _ h
    convert h'.preimage (continuous_subtype_val (p := (· ∈ Metric.ball (0 : E) 1))) using 1
    ext v
    constructor
    · rintro ⟨x, hx, hxv⟩
      by_cases hv : v.1 = 0
      · rw [P.disc_zero i hv] at hxv
        exact absurd hxv (P.inclusion_ne_point _ _)
      · rw [P.disc_of_ne_zero i hv] at hxv
        rw [P.inclusion_injective hxv] at hx
        exact ⟨⟨v.1, hv, mem_ball_zero_iff.1 v.2⟩, hx, rfl⟩
    · rintro ⟨w, hw, hwv⟩
      refine ⟨_, hw, ?_⟩
      rw [← P.disc_coe]
      exact congrArg _ (Subtype.ext hwv)

/-- The discs are open subsets of the space with the punctures filled in. -/
theorem isOpenEmbedding_disc (i : ι) : IsOpenEmbedding (P.disc i) := by
  refine .of_continuous_injective_isOpenMap (P.continuous_disc i) (P.disc_injective i)
    fun s hs => isOpen_iff.2 ⟨?_, fun j => ?_⟩
  · have hc : Continuous fun v : puncturedBall E =>
        (⟨v.1, mem_ball_zero_iff.2 v.2.2⟩ : Metric.ball (0 : E) 1) :=
      continuous_subtype_val.subtype_mk _
    convert (P.isOpenEmbedding_chart i).isOpenMap _ (hs.preimage hc) using 1
    ext x
    constructor
    · rintro ⟨v, hv, hvx⟩
      by_cases h : v.1 = 0
      · rw [P.disc_zero i h] at hvx
        exact absurd hvx.symm (P.inclusion_ne_point _ _)
      · rw [P.disc_of_ne_zero i h] at hvx
        exact ⟨⟨v.1, h, mem_ball_zero_iff.1 v.2⟩, hv, P.inclusion_injective hvx⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, hv, P.disc_coe i v⟩
  · by_cases hij : i = j
    · subst hij
      rwa [preimage_image_eq _ (P.disc_injective i)]
    · convert isOpen_empty
      exact eq_empty_of_forall_notMem fun w ⟨v, _, hv⟩ => hij (P.disc_eq_disc_iff.1 hv).1

/-- Filling in the punctures of a Hausdorff space gives a Hausdorff space. -/
theorem t2Space [T2Space X] : T2Space P.Filled := by
  have key (x : X) (i : ι) : ∃ u v : Set P.Filled, IsOpen u ∧ IsOpen v ∧ P.inclusion x ∈ u ∧
      P.point i ∈ v ∧ Disjoint u v := by
    obtain ⟨r, hr₀, hr₁, hx⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x ∉ P.chart i '' {v | ‖v.1‖ ≤ r} := by
      by_cases hx : x ∈ range (P.chart i)
      · obtain ⟨v, rfl⟩ := hx
        have hv := norm_pos_iff.2 v.2.1
        refine ⟨‖v.1‖ / 2, half_pos hv, (half_lt_self hv).trans v.2.2, ?_⟩
        rintro ⟨w, hw, hwv⟩
        rw [(P.isOpenEmbedding_chart i).injective hwv] at hw
        exact (half_lt_self hv).not_ge hw
      · exact ⟨1 / 2, by norm_num, by norm_num, fun ⟨v, _, hv⟩ => hx ⟨v, hv⟩⟩
    refine ⟨P.inclusion '' (P.chart i '' {v | ‖v.1‖ ≤ r})ᶜ, P.disc i '' {v | ‖v.1‖ < r},
      P.isOpenEmbedding_inclusion.isOpenMap _ (P.isClosed_image_chart i r hr₁).isOpen_compl,
      (P.isOpenEmbedding_disc i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const),
      mem_image_of_mem _ hx,
      ⟨⟨0, Metric.mem_ball_self one_pos⟩, by simpa using hr₀, P.disc_zero i rfl⟩,
      disjoint_left.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩ ⟨v, hv, hvy⟩
    by_cases h : v.1 = 0
    · rw [P.disc_zero i h] at hvy
      exact P.inclusion_ne_point _ _ hvy.symm
    · rw [P.disc_of_ne_zero i h] at hvy
      exact hy ⟨⟨v.1, h, mem_ball_zero_iff.1 v.2⟩, (le_of_lt hv : ‖v.1‖ ≤ r),
        P.inclusion_injective hvy⟩
  refine ⟨fun y z hyz => ?_⟩
  obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := P.exists_inclusion_or_point y <;>
    obtain ⟨x', rfl⟩ | ⟨j, rfl⟩ := P.exists_inclusion_or_point z
  · obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ := t2_separation (ne_of_apply_ne _ hyz)
    exact ⟨_, _, P.isOpenEmbedding_inclusion.isOpenMap u hu,
      P.isOpenEmbedding_inclusion.isOpenMap v hv, mem_image_of_mem _ hxu, mem_image_of_mem _ hxv,
      (disjoint_image_iff P.inclusion_injective).2 huv⟩
  · exact key x j
  · obtain ⟨u, v, hu, hv, h₁, h₂, h⟩ := key x' i
    exact ⟨v, u, hv, hu, h₂, h₁, h.symm⟩
  · refine ⟨range (P.disc i), range (P.disc j), (P.isOpenEmbedding_disc i).isOpen_range,
      (P.isOpenEmbedding_disc j).isOpen_range,
      ⟨⟨0, Metric.mem_ball_self one_pos⟩, P.disc_zero i rfl⟩,
      ⟨⟨0, Metric.mem_ball_self one_pos⟩, P.disc_zero j rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact hyz (congrArg _ (P.disc_eq_disc_iff.1 hw).1.symm)

variable {Y : Type*} [TopologicalSpace Y]

/-- The space with the punctures filled in is determined by the discs: a space that consists of
`X` as an open subset and of one further point for each puncture, where the coordinates around the
punctures extend to open embeddings of the ball, is homeomorphic to it. -/
theorem exists_homeomorph {j : X → Y} (hj : IsOpenEmbedding j) {d : ι → Metric.ball (0 : E) 1 → Y}
    (hd : ∀ i, IsOpenEmbedding (d i))
    (hdj : ∀ i (v : puncturedBall E), d i ⟨v.1, mem_ball_zero_iff.2 v.2.2⟩ = j (P.chart i v))
    (hinj : Function.Injective fun i => d i ⟨0, Metric.mem_ball_self one_pos⟩)
    (hr : (range j)ᶜ = range fun i => d i ⟨0, Metric.mem_ball_self one_pos⟩) :
    ∃ h : P.Filled ≃ₜ Y, (∀ x, h (P.inclusion x) = j x) ∧ ∀ i v, h (P.disc i v) = d i v := by
  let f : P.Filled → Y := Quot.lift (Sum.elim j fun v => d v.1 v.2) <| by
    rintro _ _ ⟨i, v, rfl, rfl⟩
    exact (hdj i v).symm
  have hf₁ (x : X) : f (P.inclusion x) = j x := rfl
  have hf₂ (i : ι) (v : Metric.ball (0 : E) 1) : f (P.disc i v) = d i v := rfl
  have hc (i : ι) : d i ⟨0, Metric.mem_ball_self one_pos⟩ ∉ range j := by
    have : d i ⟨0, Metric.mem_ball_self one_pos⟩ ∈ (range j)ᶜ := hr ▸ mem_range_self i
    exact this
  have hbij : Function.Bijective f := by
    constructor
    · intro y z h
      obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := P.exists_inclusion_or_point y <;>
        obtain ⟨x', rfl⟩ | ⟨i', rfl⟩ := P.exists_inclusion_or_point z
      · exact congrArg _ (hj.injective h)
      · exact absurd ⟨x, h⟩ (hc i')
      · exact absurd ⟨x', h.symm⟩ (hc i)
      · exact congrArg _ (hinj h)
    · intro y
      by_cases hy : y ∈ range j
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨P.inclusion x, rfl⟩
      · have : y ∈ (range j)ᶜ := hy
        rw [hr] at this
        obtain ⟨i, hi⟩ := this
        exact ⟨P.point i, hi⟩
  have hcont : Continuous f := continuous_def.2 fun s hs => isOpen_iff.2
    ⟨hs.preimage hj.continuous, fun i => by
      rw [← preimage_comp, show f ∘ P.disc i = d i from funext (hf₂ i)]
      exact hs.preimage (hd i).continuous⟩
  have hopen : IsOpenMap f := fun s hs => by
    have : f '' s = j '' (P.inclusion ⁻¹' s) ∪ ⋃ i, d i '' (P.disc i ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ | ⟨i, rfl⟩ := P.exists_inclusion_or_point z
        · exact .inl ⟨x, hz, rfl⟩
        · refine .inr (mem_iUnion.2 ⟨i, ⟨0, Metric.mem_ball_self one_pos⟩, ?_, rfl⟩)
          rwa [mem_preimage, P.disc_zero i rfl]
      · rintro (⟨x, hx, rfl⟩ | h)
        · exact ⟨_, hx, rfl⟩
        · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 h
          exact ⟨_, hv, hf₂ i v⟩
    rw [this]
    exact (hj.isOpenMap _ (isOpen_iff.1 hs).1).union
      (isOpen_iUnion fun i => (hd i).isOpenMap _ ((isOpen_iff.1 hs).2 i))
  exact ⟨(Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hcont hopen, hf₁, hf₂⟩

end Published2.Punctures
