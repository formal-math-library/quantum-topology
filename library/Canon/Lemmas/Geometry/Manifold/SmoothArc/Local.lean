import Canon.Lemmas.Geometry.Manifold.SmoothArc.Arc

/-!
# From arcs to local pictures

Three ways of producing the local pictures of a graph in a Hausdorff manifold: a smooth immersed
curve which is injective on a compact interval of parameters is a smooth embedded arc there; a
subset which, up to a closed set missing the inside of an arc, is covered by that arc is a smooth
curve through each inner point of the arc; and a subset with a star of one arc at a point is a
smooth curve ending at that point.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

namespace Manifold

/-- A map of the real line which is smooth with nowhere vanishing velocity on a set `J` of
parameters, and injective on a compact interval inside `J`, is a smooth embedded arc on that
interval. -/
theorem isSmoothArcOn_Icc_of_injOn {γ : ℝ → M} {J : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (hd : ∀ t ∈ J, mfderivWithin 𝓘(ℝ, ℝ) I γ J t ≠ 0) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ J) (hinj : InjOn γ (Icc a b)) : IsSmoothArcOn I γ (Icc a b) := by
  refine ⟨hγ.mono hsub, fun t ht => ?_, ?_⟩
  · rw [mfderivWithin_subset hsub ((uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt)
      ((hγ t (hsub ht)).mdifferentiableWithinAt (by simp))]
    exact hd t (hsub ht)
  · have hc : Continuous ((Icc a b).domRestrict γ) := (hγ.mono hsub).continuousOn.domRestrict
    exact (hc.isClosedEmbedding (injOn_iff_injective.1 hinj)).isEmbedding

/-- A subset `S` which is covered by a smooth embedded arc with parameters in `[a, b]` and a
closed set `K` missing the inner points of the arc, and which contains those inner points, is a
smooth curve through each of them. -/
theorem IsSmoothArcOn.isCurveAt_Ioo {γ : ℝ → M} {a b : ℝ} (hγ : IsSmoothArcOn I γ (Icc a b))
    {S K : Set M} (hK : IsClosed K) (hS : γ '' Ioo a b ⊆ S) (hcov : S ⊆ γ '' Icc a b ∪ K)
    (hdisj : Disjoint (γ '' Ioo a b) K) {s : ℝ} (hs : s ∈ Ioo a b) :
    IsCurveAt I S (γ s) (Ioo (-1) 1) := by
  obtain ⟨δ, hδ, hδa, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ a < s - δ ∧ s + δ < b := by
    refine ⟨min (s - a) (b - s) / 2, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2)
      linarith
    · have := min_le_left (s - a) (b - s)
      linarith [hs.1]
    · have := min_le_right (s - a) (b - s)
      linarith [hs.2]
  have hcl : ∀ c d : ℝ, a ≤ c → d ≤ b → IsClosed (γ '' Icc c d) := fun c d hc hd =>
    (isCompact_Icc.image_of_continuousOn
      (hγ.continuousOn.mono (Icc_subset_Icc hc hd))).isClosed
  refine ⟨(K ∪ γ '' Icc a (s - δ) ∪ γ '' Icc (s + δ) b)ᶜ,
    ((hK.union (hcl _ _ le_rfl (by linarith))).union (hcl _ _ (by linarith) le_rfl)).isOpen_compl,
    fun t => γ (δ * t + s), by simp, ?_, ?_⟩
  · refine hγ.comp_affine hδ.ne' (uniqueDiffOn_Ioo _ _) fun t ht => ?_
    have h1 : -δ < δ * t := by nlinarith [ht.1]
    have h2 : δ * t < δ := by nlinarith [ht.2]
    exact ⟨by linarith, by linarith⟩
  · ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_union, not_or]
    constructor
    · rintro ⟨hxS, ⟨hxK, hx1⟩, hx2⟩
      rcases hcov hxS with ⟨t, ht, rfl⟩ | hxK'
      · have ht1 : s - δ < t := by
          by_contra hlt
          exact hx1 ⟨t, ⟨ht.1, not_lt.1 hlt⟩, rfl⟩
        have ht2 : t < s + δ := by
          by_contra hlt
          exact hx2 ⟨t, ⟨not_lt.1 hlt, ht.2⟩, rfl⟩
        refine ⟨(t - s) / δ, ⟨?_, ?_⟩, ?_⟩
        · rw [lt_div_iff₀ hδ]
          linarith
        · rw [div_lt_iff₀ hδ]
          linarith
        · change γ (δ * ((t - s) / δ) + s) = γ t
          rw [mul_div_cancel₀ _ hδ.ne']
          ring_nf
      · exact absurd hxK' hxK
    · rintro ⟨u, hu, rfl⟩
      have h1 : -δ < δ * u := by nlinarith [hu.1]
      have h2 : δ * u < δ := by nlinarith [hu.2]
      have ht : δ * u + s ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hmem : γ (δ * u + s) ∈ γ '' Ioo a b := ⟨_, ht, rfl⟩
      refine ⟨hS hmem, ⟨Set.disjoint_left.1 hdisj hmem, ?_⟩, ?_⟩
      · rintro ⟨t', ht', h⟩
        have := hγ.injOn ⟨ht'.1, by linarith [ht'.2]⟩ ⟨ht.1.le, ht.2.le⟩ h
        linarith [ht'.2]
      · rintro ⟨t', ht', h⟩
        have := hγ.injOn ⟨by linarith [ht'.1], ht'.2⟩ ⟨ht.1.le, ht.2.le⟩ h
        linarith [ht'.1]

/-- A subset with a star of one arc at one of its points which is not in the set avoided by the
star is, after removing that set, a smooth curve ending at the point. -/
theorem HasStarAt.isCurveAt_Ico {Γ V : Set M} {v : M} (h : HasStarAt I Γ V v 1)
    (hv : v ∈ Γ \ V) : IsCurveAt I (Γ \ V) v (Ico 0 1) := by
  obtain ⟨γ, hγ, -, hnhds, hsub⟩ := h
  obtain ⟨h0, harc⟩ := hγ 0
  have hU : (⋃ i, γ i '' Icc 0 1) = γ 0 '' Icc 0 1 := iSup_unique _
  rw [hU] at hnhds hsub
  have hmem0 : v ∈ γ 0 '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  rw [insert_eq_of_mem hmem0, mem_nhdsWithin] at hnhds
  obtain ⟨U, hUo, hvU, hUsub⟩ := hnhds
  have hpre : γ 0 ⁻¹' U ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (harc.continuousOn 0 ⟨le_rfl, zero_le_one⟩) (hUo.mem_nhds (h0 ▸ hvU))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  have hε' : 0 < min ε 1 := lt_min hε zero_lt_one
  have hcl : IsClosed (γ 0 '' Icc (min ε 1) 1) :=
    (isCompact_Icc.image_of_continuousOn
      (harc.continuousOn.mono (Icc_subset_Icc hε'.le le_rfl))).isClosed
  have hpar : ∀ u ∈ Ico (0 : ℝ) 1, min ε 1 * u + 0 ∈ Ico 0 (min ε 1) := fun u hu => by
    constructor
    · nlinarith [hu.1]
    · nlinarith [hu.2]
  refine ⟨U ∩ (γ 0 '' Icc (min ε 1) 1)ᶜ, hUo.inter hcl.isOpen_compl,
    fun t => γ 0 (min ε 1 * t + 0), by simp [h0], ?_, ?_⟩
  · refine harc.comp_affine hε'.ne' (uniqueDiffOn_Ico 0 1) fun t ht => ?_
    have := hpar t ht
    exact ⟨this.1, by linarith [this.2, min_le_right ε 1]⟩
  · ext x
    simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
    constructor
    · rintro ⟨⟨hxΓ, -⟩, hxU, hxn⟩
      obtain ⟨t, ht, rfl⟩ := hUsub ⟨hxU, hxΓ⟩
      have ht1 : t < min ε 1 := by
        by_contra hlt
        exact hxn ⟨t, ⟨not_lt.1 hlt, ht.2⟩, rfl⟩
      refine ⟨t / min ε 1, ⟨div_nonneg ht.1 hε'.le, (div_lt_one hε').2 ht1⟩, ?_⟩
      change γ 0 (min ε 1 * (t / min ε 1) + 0) = γ 0 t
      rw [mul_div_cancel₀ _ hε'.ne', add_zero]
    · rintro ⟨u, hu, rfl⟩
      have ht := hpar u hu
      have ht1 : min ε 1 * u + 0 ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, min_le_right ε 1]⟩
      refine ⟨?_, ?_, ?_⟩
      · by_cases hz : γ 0 (min ε 1 * u + 0) = v
        · change γ 0 (min ε 1 * u + 0) ∈ Γ ∧ γ 0 (min ε 1 * u + 0) ∉ V
          rw [hz]
          exact hv
        · exact hsub ⟨⟨_, ht1, rfl⟩, hz⟩
      · refine hball ⟨?_, ht1⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact lt_of_lt_of_le ht.2 (min_le_left ε 1)
      · rintro ⟨t', ht', h⟩
        have := harc.injOn ⟨by linarith [ht'.1], ht'.2⟩ ht1 h
        linarith [ht'.1, ht.2]

omit [T2Space M] in
/-- A subset which, after removing a closed set `V`, is a smooth curve ending at a point has a
star of one arc there, off `V`. -/
theorem IsCurveAt.hasStarAt_one {Γ V : Set M} {x : M} (hV : IsClosed V)
    (h : IsCurveAt I (Γ \ V) x (Ico 0 1)) : HasStarAt I Γ V x 1 := by
  obtain ⟨U, hU, γ, h0, harc, hγ⟩ := h
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hx : x ∈ (Γ \ V) ∩ U := by
    rw [hγ]
    exact ⟨0, hz, h0⟩
  obtain ⟨W, hW, hpre⟩ := harc.2.2.isInducing.isOpen_iff.1
    (isOpen_Iio.preimage continuous_subtype_val : IsOpen {t : Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2})
  have hmemW : ∀ t (ht : t ∈ Ico (0 : ℝ) 1), γ t ∈ W ↔ t < 1 / 2 := fun t ht => by
    have := Set.ext_iff.1 hpre ⟨t, ht⟩
    exact this
  refine ⟨fun _ t => γ (1 / 2 * t + 0), fun _ => ⟨by simp [h0], ?_⟩, fun i j hij =>
    absurd (Subsingleton.elim i j) hij, ?_, ?_⟩
  · exact harc.comp_affine (by norm_num) (uniqueDiffOn_Icc zero_lt_one) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [mem_nhdsWithin]
    refine ⟨U ∩ Vᶜ ∩ W, (hU.inter hV.isOpen_compl).inter hW, ⟨⟨hx.2, hx.1.2⟩, ?_⟩, ?_⟩
    · rw [← h0, hmemW 0 hz]
      norm_num
    · rintro y ⟨⟨⟨hyU, hyV⟩, hyW⟩, hyΓ⟩
      have hy : y ∈ γ '' Ico 0 1 := by
        rw [← hγ]
        exact ⟨⟨hyΓ, hyV⟩, hyU⟩
      obtain ⟨t, ht, rfl⟩ := hy
      have ht2 := (hmemW t ht).1 hyW
      refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, 2 * t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩)
      change γ (1 / 2 * (2 * t) + 0) = γ t
      congr 1
      ring
  · rintro y ⟨hy, -⟩
    obtain ⟨-, t, ht, rfl⟩ := mem_iUnion.1 hy
    have : γ (1 / 2 * t + 0) ∈ (Γ \ V) ∩ U := by
      rw [hγ]
      exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    exact this.1

omit [T2Space M] in
/-- A subset which, after removing a closed set `V`, is a smooth curve through a point has a star
of two arcs there, off `V`. -/
theorem IsCurveAt.hasStarAt_two {Γ V : Set M} {x : M} (hV : IsClosed V)
    (h : IsCurveAt I (Γ \ V) x (Ioo (-1) 1)) : HasStarAt I Γ V x 2 := by
  obtain ⟨U, hU, γ, h0, harc, hγ⟩ := h
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, zero_lt_one⟩
  have hx : x ∈ (Γ \ V) ∩ U := by
    rw [hγ]
    exact ⟨0, hz, h0⟩
  obtain ⟨W, hW, hpre⟩ := harc.2.2.isInducing.isOpen_iff.1
    (isOpen_Ioo.preimage continuous_subtype_val :
      IsOpen {t : Ioo (-1 : ℝ) 1 | (t : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)})
  have hmemW : ∀ t (ht : t ∈ Ioo (-1 : ℝ) 1), γ t ∈ W ↔ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    fun t ht => by
      have := Set.ext_iff.1 hpre ⟨t, ht⟩
      exact this
  have hc : ∀ i : Fin 2, (if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) ≠ 0 := fun i => by
    split_ifs <;> norm_num
  have hmaps : ∀ (i : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) * t + 0 ∈ Ioo (-1 : ℝ) 1 := fun i t ht => by
    split_ifs
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun i t => γ ((if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) * t + 0), fun i =>
    ⟨by simp [h0], harc.comp_affine (hc i) (uniqueDiffOn_Icc zero_lt_one) (hmaps i)⟩, ?_, ?_, ?_⟩
  · intro i j hij
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩⟩)
    rintro y ⟨⟨t, ht, rfl⟩, t', ht', h⟩
    have hinj := harc.injOn (hmaps j t' ht') (hmaps i t ht) h
    have ht0 : t = 0 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp at hinj
        linarith [ht.1, ht'.1]
      · simp at hinj
        linarith [ht.1, ht'.1]
      · exact absurd rfl hij
    rw [ht0]
    simp [h0]
  · rw [mem_nhdsWithin]
    refine ⟨U ∩ Vᶜ ∩ W, (hU.inter hV.isOpen_compl).inter hW, ⟨⟨hx.2, hx.1.2⟩, ?_⟩, ?_⟩
    · rw [← h0, hmemW 0 hz]
      constructor <;> norm_num
    · rintro y ⟨⟨⟨hyU, hyV⟩, hyW⟩, hyΓ⟩
      have hy : y ∈ γ '' Ioo (-1) 1 := by
        rw [← hγ]
        exact ⟨⟨hyΓ, hyV⟩, hyU⟩
      obtain ⟨t, ht, rfl⟩ := hy
      have ht2 := (hmemW t ht).1 hyW
      refine mem_insert_of_mem _ ?_
      rcases le_total 0 t with hpos | hneg
      · refine mem_iUnion.2 ⟨0, 2 * t, ⟨by linarith, by linarith [ht2.2]⟩, ?_⟩
        change γ ((if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else -(1 / 2)) * (2 * t) + 0) = γ t
        congr 1
        simp
      · refine mem_iUnion.2 ⟨1, -2 * t, ⟨by linarith, by linarith [ht2.1]⟩, ?_⟩
        change γ ((if (1 : Fin 2) = 0 then (1 / 2 : ℝ) else -(1 / 2)) * (-2 * t) + 0) = γ t
        congr 1
        simp
  · rintro y ⟨hy, -⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
    have : γ ((if i = 0 then (1 / 2 : ℝ) else -(1 / 2)) * t + 0) ∈ (Γ \ V) ∩ U := by
      rw [hγ]
      exact ⟨_, hmaps i t ht, rfl⟩
    exact this.1

end Manifold
