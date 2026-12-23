/-
The arc of a link with an arc, as a curve ending on the link.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.InstantonFloer.ArcLink
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Manifold.CurvePairChart
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A link with an arc as a pair of subsets

For a link with an arc in a 3-manifold the image of the link is a smooth link and the image of
the arc is a one-manifold of the 3-manifold whose boundary is its intersection with the link and
which leaves the link at right angles in suitable charts.

## Main results

* `InstantonFloer.isSmoothLink_iff_exists_link`: smooth links are the images of parametrized links.
* `SingularInstanton.ArcLink.isSmoothLink_carrier`: the link is a smooth link.
* `SingularInstanton.ArcLink.isLinkLocus_arc`: in suitable charts of the smooth structure the arc
  is a straight line away from the link, and at each of its ends the link is a line and the arc a
  perpendicular half-line.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- **The links in a 3-manifold as subsets** are the images of the parametrized links. -/
theorem InstantonFloer.isSmoothLink_iff_exists_link [T2Space M] [IsManifold (𝓡 3) ∞ M]
    {K : Set M} : IsSmoothLink K ↔ ∃ n, ∃ L : Knot.Link (𝓡 3) M n, L.carrier = K := by
  constructor
  · rintro ⟨n, e, he, hd, rfl⟩
    exact ⟨n, .ofCircle e he hd, Knot.Link.carrier_ofCircle e he hd⟩
  · rintro ⟨n, L, rfl⟩
    exact ⟨n, L.toCircle, L.isSmoothEmbedding_toCircle, L.pairwise_disjoint_range_toCircle,
      L.carrier_eq_iUnion_range_toCircle.symm⟩

namespace SingularInstanton

namespace ArcLink

/-- The link of a link with an arc is a smooth link as a subset. -/
theorem isSmoothLink_carrier (Γ : ArcLink M n) : InstantonFloer.IsSmoothLink Γ.link.carrier :=
  have := Γ.link.isManifold
  have := Γ.link.t2Space
  InstantonFloer.isSmoothLink_iff_exists_link.2 ⟨n, Γ.link, rfl⟩

/-- The part of a link outside a short piece around one of its points is closed and does not
contain that point; every other point of the link lies in the short piece. -/
theorem exists_isClosed_link_sdiff [T2Space M] (L : Knot.Link (𝓡 3) M n) (i : Fin n) (t₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Set M, IsClosed B ∧ L i t₀ ∉ B ∧
      ∀ y ∈ L.carrier, y ∉ B → ∃ r : ℝ, |r| < δ ∧ y = L i (t₀ + r) := by
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hπ := Real.pi_gt_three
  have hδ1 : δ' ≤ 1 := min_le_right _ _
  let I := Icc (t₀ + δ') (t₀ + 2 * Real.pi - δ')
  refine ⟨(⋃ k ∈ {k : Fin n | k ≠ i}, range (L k)) ∪ L i '' I, ?_, ?_, ?_⟩
  · refine ((toFinite _).isClosed_biUnion fun k _ => ?_).union
      (isCompact_Icc.image (L.contMDiff i).continuous).isClosed
    exact ((L.periodic k).compact_of_continuous (by positivity)
      (L.contMDiff k).continuous).isClosed
  · simp only [mem_union, mem_iUnion, mem_ofPred_eq, mem_range, mem_image, not_or, not_exists,
      not_and]
    refine ⟨fun k hk u hu => hk (L.injective hu).1, fun u hu hu' => ?_⟩
    obtain ⟨m, hm⟩ := (L.injective hu').2
    rcases lt_trichotomy m 0 with h | h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [hu.1, hu.2]
    · subst h
      simp at hm
      linarith [hu.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [hu.1, hu.2]
  · intro y hy hyB
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, mem_range, mem_image, not_or, not_exists,
      not_and] at hyB
    obtain ⟨k, u, rfl⟩ := by simpa [Knot.Link.carrier] using hy
    have hk : k = i := by
      by_contra hk
      exact hyB.1 k hk u rfl
    subst hk
    obtain ⟨v, hv, hv'⟩ := (L.periodic k).exists_mem_Ico (by positivity) u (t₀ - δ')
    have hlt : v < t₀ + δ' := by
      by_contra hge
      exact hyB.2 v ⟨not_lt.1 hge, by linarith [hv.2]⟩ hv'.symm
    refine ⟨v - t₀, ?_, by rw [hv', add_sub_cancel]⟩
    rcases hv.1.eq_or_lt with heq | hgt
    · exact absurd hv'.symm (by
        rw [← L.periodic k v]
        exact hyB.2 (v + 2 * Real.pi) ⟨by linarith, by linarith⟩)
    · rw [abs_lt]
      constructor <;> linarith [min_le_left δ 1]

/-- The image of a link with an arc is closed. -/
theorem isClosed_image_arc [T2Space M] (Γ : ArcLink M n) : IsClosed (Γ.arc '' Icc 0 1) :=
  (isCompact_Icc.image Γ.contMDiff_arc.continuous).isClosed

/-- A point of the arc that is not in the image of `[0, 1]` outside a short piece lies in that
piece. -/
theorem exists_of_notMem_image_sdiff (Γ : ArcLink M n) {s₀ δ : ℝ} {y : M}
    (hy : y ∈ Γ.arc '' Icc 0 1) (hyB : y ∉ Γ.arc '' (Icc 0 1 \ Metric.ball s₀ δ)) :
    ∃ s ∈ Icc (0 : ℝ) 1, |s - s₀| < δ ∧ y = Γ.arc s := by
  obtain ⟨s, hs, rfl⟩ := hy
  refine ⟨s, hs, ?_, rfl⟩
  by_contra h
  exact hyB ⟨s, ⟨hs, by simpa [Real.dist_eq] using h⟩, rfl⟩

/-- The parameters at which the arc is on the link, with linearly independent velocities. -/
theorem exists_link_apply_of_mem_carrier (Γ : ArcLink M n) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (h : Γ.arc s₀ ∈ Γ.link.carrier) :
    (s₀ = 0 ∨ s₀ = 1) ∧ ∃ i t, Γ.arc s₀ = Γ.link i t ∧
      LinearIndependent ℝ
        (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc s₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
          Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
  have hends : s₀ = 0 ∨ s₀ = 1 := by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨i, t, ht⟩ := by simpa [Knot.Link.carrier] using h
    exact Γ.arc_ne_link s₀ ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hne.1), lt_of_le_of_ne hs₀.2 hne.2⟩ i t
      ht.symm
  refine ⟨hends, ?_⟩
  obtain ⟨i, j, s, t, -, e0, e1, h0, h1⟩ := Γ.exists_ends
  have key : ∀ (k : Fin n) (r : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link k) r : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) ≠ 0 :=
    fun k r h => Γ.link.mfderiv_ne_zero k r (ContinuousLinearMap.ext_ring h)
  rcases hends with rfl | rfl
  · exact ⟨i, s, e0, (LinearIndependent.pair_iff' (key i s)).2 fun c e => h0 c e.symm⟩
  · exact ⟨j, t, e1, (LinearIndependent.pair_iff' (key j t)).2 fun c e => h1 c e.symm⟩

/-- Near a point of the arc off the link the arc is a coordinate line of a chart. -/
theorem exists_chart_arc [IsManifold (𝓡 3) ∞ M] [T2Space M] (Γ : ArcLink M n) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, Γ.arc s₀ ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ Γ.arc '' Icc 0 1 ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  obtain ⟨φ, hφ, hx, hx0, δ, hδ, h⟩ := Manifold.exists_chart_curve Γ.contMDiff_arc
    (Γ.mfderiv_arc_ne_zero s₀ (Ioo_subset_Icc_self hs₀))
  set ε := min δ (min s₀ (1 - s₀)) with hε
  have hε0 : 0 < ε := lt_min hδ (lt_min hs₀.1 (by linarith [hs₀.2]))
  set B := Γ.arc '' (Icc 0 1 \ Metric.ball s₀ ε)
  have hB : IsClosed B :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image Γ.contMDiff_arc.continuous).isClosed
  set S := (φ.source ∩ φ ⁻¹' {v | |v 0| < ε}) ∩ Bᶜ
  have hS : IsOpen S :=
    (φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).inter hB.isOpen_compl
  refine ⟨φ.restr S, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hS, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hS.interior_eq]
    refine ⟨hx, ⟨hx, by simp [hx0, hε0]⟩, ?_⟩
    rintro ⟨s, ⟨hs, hsb⟩, he⟩
    exact hsb (by rw [Γ.injOn_arc hs (Ioo_subset_Icc_self hs₀) he]; exact Metric.mem_ball_self hε0)
  rw [OpenPartialHomeomorph.restr_source, hS.interior_eq] at hy
  show y ∈ Γ.arc '' Icc 0 1 ↔ φ y 1 = 0 ∧ φ y 2 = 0
  constructor
  · intro hC
    obtain ⟨s, hs, hd, rfl⟩ := Γ.exists_of_notMem_image_sdiff hC hy.2.2
    have := (h (s - s₀) (lt_of_lt_of_le hd (min_le_left _ _))).2
    rw [add_sub_cancel] at this
    simp [this]
  · rintro ⟨h1, h2⟩
    have hr : |φ y 0| < ε := hy.2.1.2
    obtain ⟨hsrc, hval⟩ := h (φ y 0) (lt_of_lt_of_le hr (min_le_left _ _))
    have heq : φ y = EuclideanSpace.single 0 (φ y 0) := by
      ext k
      fin_cases k <;> simp [h1, h2]
    rw [φ.injOn hy.1 hsrc (heq.trans hval.symm)]
    refine ⟨s₀ + φ y 0, ?_, rfl⟩
    rw [abs_lt] at hr
    have := min_le_left s₀ (1 - s₀)
    have := min_le_right s₀ (1 - s₀)
    have := min_le_right δ (min s₀ (1 - s₀))
    constructor <;> linarith

/-- Near an end of the arc there is a chart in which the link is a line and the arc a
perpendicular half-line. -/
theorem exists_chart_end_arc [IsManifold (𝓡 3) ∞ M] [T2Space M] (Γ : ArcLink M n) {s₀ σ : ℝ}
    (hend : s₀ = 0 ∧ σ = 1 ∨ s₀ = 1 ∧ σ = -1) {i : Fin n} {t₀ : ℝ}
    (he : Γ.arc s₀ = Γ.link i t₀)
    (hind : LinearIndependent ℝ
      (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link i) t₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc s₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
        Fin 2 → EuclideanSpace ℝ (Fin 3))) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, Γ.arc s₀ ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ Γ.link.carrier ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
        (y ∈ Γ.arc '' Icc 0 1 ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1) := by
  have hσ : σ * σ = 1 := by rcases hend with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := by rcases hend with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hmem : ∀ b : ℝ, |b| < 1 → (s₀ + σ * b ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ b) := by
    intro b hb
    rw [abs_lt] at hb
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [mem_Icc]
      constructor
      · intro hb'
        linarith [hb'.1, hb'.2]
      · intro hb'
        constructor <;> linarith
  obtain ⟨φ, hφ, hx, hx0, δ, hδ, h⟩ := Manifold.exists_chart_curve_pair (Γ.link.contMDiff i)
    Γ.contMDiff_arc (σ := σ) (left_ne_zero_of_mul_eq_one hσ) he hind
  set ε := min δ 1 with hε
  have hε0 : 0 < ε := lt_min hδ one_pos
  obtain ⟨B₂, hB₂, hxB₂, hB₂'⟩ := exists_isClosed_link_sdiff Γ.link i t₀ hε0
  set B₁ := Γ.arc '' (Icc 0 1 \ Metric.ball s₀ ε)
  have hB₁ : IsClosed B₁ :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image Γ.contMDiff_arc.continuous).isClosed
  set S := (φ.source ∩ φ ⁻¹' {v | |v 0| < ε ∧ |v 1| < ε}) ∩ (B₁ ∪ B₂)ᶜ
  have hW : IsOpen {v : EuclideanSpace ℝ (Fin 3) | |v 0| < ε ∧ |v 1| < ε} :=
    (isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => |v 0|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => |v 1|) (by fun_prop) continuous_const)
  have hS : IsOpen S := (φ.isOpen_inter_preimage hW).inter (hB₁.union hB₂).isOpen_compl
  refine ⟨φ.restr S, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hS, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hS.interior_eq, he]
    refine ⟨hx, ⟨hx, by simp [hx0, hε0]⟩, ?_⟩
    rintro (⟨s, ⟨hs, hsb⟩, hse⟩ | hB)
    · exact hsb (by
        rw [Γ.injOn_arc hs hs₀ (hse.trans he.symm)]
        exact Metric.mem_ball_self hε0)
    · exact hxB₂ hB
  rw [OpenPartialHomeomorph.restr_source, hS.interior_eq] at hy
  obtain ⟨hy0, hy1⟩ := hy.2.1.2
  have hyB₁ : y ∉ B₁ := fun hh => hy.2.2 (Or.inl hh)
  have hyB₂ : y ∉ B₂ := fun hh => hy.2.2 (Or.inr hh)
  show (y ∈ Γ.link.carrier ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
    (y ∈ Γ.arc '' Icc 0 1 ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1)
  constructor
  · constructor
    · intro hK
      obtain ⟨r, hr, rfl⟩ := hB₂' y hK hyB₂
      simp [(h r (lt_of_lt_of_le hr (min_le_left _ _))).1.2]
    · rintro ⟨h1, h2⟩
      obtain ⟨hsrc, hval⟩ := (h (φ y 0) (lt_of_lt_of_le hy0 (min_le_left _ _))).1
      have heq : φ y = EuclideanSpace.single 0 (φ y 0) := by
        ext k
        fin_cases k <;> simp [h1, h2]
      rw [φ.injOn hy.1 hsrc (heq.trans hval.symm)]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
  · constructor
    · intro hC
      obtain ⟨s, hs, hd, rfl⟩ := Γ.exists_of_notMem_image_sdiff hC hyB₁
      have hb : |σ * (s - s₀)| < ε := by
        rcases hend with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simpa [abs_sub_comm] using hd
      have hs' : s₀ + σ * (σ * (s - s₀)) = s := by
        rw [← mul_assoc, hσ, one_mul, add_sub_cancel]
      have hv := (h _ (lt_of_lt_of_le hb (min_le_left _ _))).2.2
      rw [hs'] at hv
      have hnn : 0 ≤ σ * (s - s₀) :=
        (hmem _ (lt_of_lt_of_le hb (min_le_right _ _))).1 (hs'.symm ▸ hs)
      rw [hv]
      simpa using hnn
    · rintro ⟨h0, h2, hnn⟩
      obtain ⟨hsrc, hval⟩ := (h (φ y 1) (lt_of_lt_of_le hy1 (min_le_left _ _))).2
      have heq : φ y = EuclideanSpace.single 1 (φ y 1) := by
        ext k
        fin_cases k <;> simp [h0, h2]
      rw [φ.injOn hy.1 hsrc (heq.trans hval.symm)]
      exact ⟨_, (hmem _ (lt_of_lt_of_le hy1 (min_le_right _ _))).2 hnn, rfl⟩

/-- **The arc is a curve ending on the link.**  As subsets of the 3-manifold the arc is a closed
one-manifold whose boundary is its intersection with the link: in suitable charts it is a
straight line away from the link, and at each end the link is a line and the arc a half-line at
right angles to it. -/
theorem isLinkLocus_arc (Γ : ArcLink M n) :
    InstantonFloer.IsLinkLocus Γ.link.carrier (Γ.arc '' Icc 0 1) := by
  have := Γ.link.isManifold
  have := Γ.link.t2Space
  refine ⟨Γ.isClosed_image_arc, ?_, ?_⟩
  · rintro _ ⟨⟨s₀, hs₀, rfl⟩, hK⟩
    refine Γ.exists_chart_arc ?_
    obtain ⟨i, j, s, t, -, e0, e1, -, -⟩ := Γ.exists_ends
    refine ⟨lt_of_le_of_ne hs₀.1 ?_, lt_of_le_of_ne hs₀.2 ?_⟩
    · rintro rfl
      exact hK (mem_iUnion.2 ⟨i, s, e0.symm⟩)
    · rintro rfl
      exact hK (mem_iUnion.2 ⟨j, t, e1.symm⟩)
  · rintro _ ⟨⟨s₀, hs₀, rfl⟩, hK⟩
    obtain ⟨hends, i, t, he, hind⟩ := Γ.exists_link_apply_of_mem_carrier hs₀ hK
    exact Γ.exists_chart_end_arc (σ := if s₀ = 0 then 1 else -1)
      (by rcases hends with rfl | rfl <;> norm_num) he hind

end ArcLink

end SingularInstanton
