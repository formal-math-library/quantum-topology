/-
The carrier and the pair of forms of the stack of two link cobordisms.
-/
import Canon.Lemmas.Knot.Cobordism.Charts

/-!
# The data of a stack of link cobordisms

For link cobordisms `S` from `L₀` to `L₁` and `S'` from `L₁` to `L₂`, the set
`Knot.stackCarrier S S'` is `S` squeezed into the heights below `1 / 2` followed by `S'` squeezed
into the heights above `1 / 2`, and `Knot.stackCoframe S S'` is the pair of fields of forms made
of the rescaled pairs of `S` and of `S'`.  This file proves what is needed to make them a link
cobordism from `L₀` to `L₂`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- The carrier of the stack of two link cobordisms. -/
def stackCarrier (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.2 ≤ 1 / 2 ∧ (p.1, 2 * p.2) ∈ S.carrier} ∪
    {p | 1 / 2 ≤ p.2 ∧ (p.1, 2 * p.2 - 1) ∈ S'.carrier}

/-- The pair of fields of forms of the stack of two link cobordisms. -/
noncomputable def stackCoframe (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if p.2 ≤ 1 / 2 then rescaleCoframe 2 (S.coframe (p.1, 2 * p.2))
  else rescaleCoframe 2 (S'.coframe (p.1, 2 * p.2 - 1))

variable (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)

/-- At the height `1 / 2` both descriptions of the stack give the middle link. -/
theorem mem_carrier_one_iff_mem_carrier_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (1 : ℝ)) ∈ S.carrier ↔ (x, (0 : ℝ)) ∈ S'.carrier := by
  obtain ⟨ε, hε, h⟩ := S.top'
  obtain ⟨ε', hε', h'⟩ := S'.bottom'
  rw [(h 1 (sub_lt_self _ hε)).1 x, (h' 0 hε').1 x]

theorem coframe_one_eq_coframe_zero (i : Fin n₁) (s : ℝ) :
    S.coframe (L₁ i s, 1) = S'.coframe (L₁ i s, 0) := by
  obtain ⟨ε, hε, h⟩ := S.top'
  obtain ⟨ε', hε', h'⟩ := S'.bottom'
  rw [(h 1 (sub_lt_self _ hε)).2 i s, (h' 0 hε').2 i s]

/-- Up to the height `1 / 2` the stack is the first cobordism, squeezed. -/
theorem isPieceOn_stack_left :
    IsPieceOn (stackCarrier S S') (stackCoframe S S') (Set.Iic (1 / 2)) S 2 0 := by
  intro t ht x
  have ht' : t ≤ 1 / 2 := ht
  rw [add_zero]
  refine ⟨⟨?_, fun h => Or.inl ⟨ht', h⟩⟩, fun _ => ?_⟩
  · rintro (h | h)
    · exact h.2
    · have ht2 : t = 1 / 2 := le_antisymm ht' h.1
      have h2 : (x, 2 * t - 1) ∈ S'.carrier := h.2
      have e1 : 2 * t - 1 = 0 := by rw [ht2]; norm_num
      have e2 : 2 * t = 1 := by rw [ht2]; norm_num
      rw [e1] at h2
      rw [e2]
      exact (mem_carrier_one_iff_mem_carrier_zero S S' x).2 h2
  · show stackCoframe S S' (x, t) = _
    rw [stackCoframe, if_pos ht']

/-- From the height `1 / 2` on the stack is the second cobordism, squeezed. -/
theorem isPieceOn_stack_right :
    IsPieceOn (stackCarrier S S') (stackCoframe S S') (Set.Ici (1 / 2)) S' 2 (-1) := by
  intro t ht x
  have ht' : 1 / 2 ≤ t := ht
  rw [← sub_eq_add_neg]
  have hcar : (x, t) ∈ stackCarrier S S' ↔ (x, 2 * t - 1) ∈ S'.carrier := by
    refine ⟨?_, fun h => Or.inr ⟨ht', h⟩⟩
    rintro (h | h)
    · have ht2 : t = 1 / 2 := le_antisymm h.1 ht'
      have h2 : (x, 2 * t) ∈ S.carrier := h.2
      have e1 : 2 * t - 1 = 0 := by rw [ht2]; norm_num
      have e2 : 2 * t = 1 := by rw [ht2]; norm_num
      rw [e2] at h2
      rw [e1]
      exact (mem_carrier_one_iff_mem_carrier_zero S S' x).1 h2
    · exact h.2
  refine ⟨hcar, fun hC => ?_⟩
  show stackCoframe S S' (x, t) = _
  rcases ht'.lt_or_eq with hlt | heq
  · rw [stackCoframe, if_neg (not_le.2 hlt)]
  · have e1 : 2 * t - 1 = 0 := by rw [← heq]; norm_num
    have e2 : 2 * t = 1 := by rw [← heq]; norm_num
    have hx : (x, (0 : ℝ)) ∈ S'.carrier := by
      rw [← e1]
      exact hcar.1 hC
    obtain ⟨ε', hε', h'⟩ := S'.bottom'
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((h' 0 hε').1 x).1 hx)
    rw [stackCoframe, if_pos heq.symm.le]
    show rescaleCoframe 2 (S.coframe (L₁ i s, 2 * t)) =
      rescaleCoframe 2 (S'.coframe (L₁ i s, 2 * t - 1))
    rw [e1, e2, coframe_one_eq_coframe_zero S S' i s]

/-- Near the height `1 / 2` the stack is a collar over the middle link. -/
theorem exists_isCollarOn_stack_middle :
    ∃ η > 0, IsCollarOn (stackCarrier S S') (stackCoframe S S')
      (Set.Ioo (1 / 2 - η) (1 / 2 + η)) L₁ := by
  obtain ⟨ε, hε, h⟩ := S.exists_isCollarOn_top
  obtain ⟨ε', hε', h'⟩ := S'.exists_isCollarOn_bottom
  have h1 := (isPieceOn_stack_left S S').isCollarOn two_ne_zero h
  have h2 := (isPieceOn_stack_right S S').isCollarOn two_ne_zero h'
  refine ⟨min (ε / 2) (ε' / 2), by positivity, (h1.union h2).mono ?_⟩
  rintro t ⟨ht1, ht2⟩
  have hm1 : min (ε / 2) (ε' / 2) ≤ ε / 2 := min_le_left _ _
  have hm2 : min (ε / 2) (ε' / 2) ≤ ε' / 2 := min_le_right _ _
  rcases le_total t (1 / 2) with ht | ht
  · refine Or.inl ⟨ht, ?_⟩
    show 1 - ε < 2 * t + 0
    linarith
  · refine Or.inr ⟨ht, ?_⟩
    show 2 * t + -1 < ε'
    linarith

/-- Near and below the height `0` the stack is a collar over the source of the first
cobordism. -/
theorem stack_bottom :
    ∃ ε > 0, ∀ t < ε, (∀ x, (x, t) ∈ stackCarrier S S' ↔ x ∈ L₀.carrier) ∧
      ∀ i s, stackCoframe S S' (L₀ i s, t) = collarCoframe (deriv (L₀ i) s) := by
  obtain ⟨ε, hε, h⟩ := S.exists_isCollarOn_bottom
  have h1 := (isPieceOn_stack_left S S').isCollarOn two_ne_zero h
  refine ⟨min (1 / 2) (ε / 2), by positivity, fun t ht => h1 t ⟨?_, ?_⟩⟩
  · exact (ht.trans_le (min_le_left _ _)).le
  · show 2 * t + 0 < ε
    have := ht.trans_le (min_le_right _ _)
    linarith

/-- Near and above the height `1` the stack is a collar over the target of the second
cobordism. -/
theorem stack_top :
    ∃ ε > 0, ∀ t > 1 - ε, (∀ x, (x, t) ∈ stackCarrier S S' ↔ x ∈ L₂.carrier) ∧
      ∀ i s, stackCoframe S S' (L₂ i s, t) = collarCoframe (deriv (L₂ i) s) := by
  obtain ⟨ε, hε, h⟩ := S'.exists_isCollarOn_top
  have h1 := (isPieceOn_stack_right S S').isCollarOn two_ne_zero h
  refine ⟨min (1 / 2) (ε / 2), by positivity, fun t ht => h1 t ⟨?_, ?_⟩⟩
  · have := min_le_left (1 / 2 : ℝ) (ε / 2)
    show 1 / 2 ≤ t
    linarith
  · show 1 - ε < 2 * t + -1
    have := min_le_right (1 / 2 : ℝ) (ε / 2)
    linarith

/-- The part of the stack between the heights `0` and `1` is compact. -/
theorem stack_isCompact :
    IsCompact (stackCarrier S S' ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  have h1 : IsCompact ((fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, p.2 / 2)) ''
      (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) := S.isCompact'.image (by fun_prop)
  have h2 : IsCompact ((fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, (p.2 + 1) / 2)) ''
      (S'.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) := S'.isCompact'.image (by fun_prop)
  convert h1.union h2 using 1
  ext p
  constructor
  · rintro ⟨h | h, h0, h1⟩
    · refine Or.inl ⟨(p.1, 2 * p.2), ⟨h.2, ?_, ?_⟩, ?_⟩
      · show 0 ≤ 2 * p.2
        exact mul_nonneg zero_le_two h0
      · show 2 * p.2 ≤ 1
        linarith [h.1]
      · refine Prod.ext rfl ?_
        show 2 * p.2 / 2 = p.2
        ring
    · refine Or.inr ⟨(p.1, 2 * p.2 - 1), ⟨h.2, ?_, ?_⟩, ?_⟩
      · show 0 ≤ 2 * p.2 - 1
        linarith [h.1]
      · show 2 * p.2 - 1 ≤ 1
        linarith
      · refine Prod.ext rfl ?_
        show (2 * p.2 - 1 + 1) / 2 = p.2
        ring
  · rintro (⟨q, ⟨hq, hq0, hq1⟩, rfl⟩ | ⟨q, ⟨hq, hq0, hq1⟩, rfl⟩)
    · have hq0' : 0 ≤ q.2 := hq0
      have hq1' : q.2 ≤ 1 := hq1
      refine ⟨Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
      · show q.2 / 2 ≤ 1 / 2
        exact div_le_div_of_nonneg_right hq1 zero_le_two
      · show (q.1, 2 * (q.2 / 2)) ∈ S.carrier
        have : 2 * (q.2 / 2) = q.2 := by ring
        rw [this]
        exact hq
      · show 0 ≤ q.2 / 2
        exact div_nonneg hq0 zero_le_two
      · show q.2 / 2 ≤ 1
        exact (div_le_one₀ zero_lt_two).2 (hq1.trans one_le_two)
    · have hq0' : 0 ≤ q.2 := hq0
      have hq1' : q.2 ≤ 1 := hq1
      refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
      · show 1 / 2 ≤ (q.2 + 1) / 2
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hq0) zero_le_two
      · show (q.1, 2 * ((q.2 + 1) / 2) - 1) ∈ S'.carrier
        have : 2 * ((q.2 + 1) / 2) - 1 = q.2 := by ring
        rw [this]
        exact hq
      · show 0 ≤ (q.2 + 1) / 2
        exact div_nonneg (add_nonneg hq0 zero_le_one) zero_le_two
      · show (q.2 + 1) / 2 ≤ 1
        linarith

/-- Every point of the stack lies in a positive parametrization. -/
theorem stack_exists_chart :
    ∀ p ∈ stackCarrier S S', ∃ V φ,
      IsPositiveChart (stackCarrier S S') (stackCoframe S S') V φ ∧ p ∈ φ '' V := by
  intro p hp
  rcases lt_trichotomy p.2 (1 / 2) with h | h | h
  · exact ((isPieceOn_stack_left S S').mono Set.Iio_subset_Iic_self).exists_chart isOpen_Iio
      two_pos hp h
  · obtain ⟨η, hη, hcol⟩ := exists_isCollarOn_stack_middle S S'
    refine hcol.exists_chart isOpen_Ioo hp ?_
    rw [h]
    constructor <;> linarith
  · exact ((isPieceOn_stack_right S S').mono Set.Ioi_subset_Ici_self).exists_chart isOpen_Ioi
      two_pos hp h

end Knot
