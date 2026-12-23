/-
The closure of a homology cylinder is a closed manifold of dimension three.
-/
import Canon.HomologyCylinder.Closure
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.BoundaryParametrisation
import Canon.Lemmas.TopManifold.Closed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The closure of a homology cylinder is a closed manifold

The identification of `i₊(x)` with `i₋(x)` is a closed map onto a Hausdorff space.  Away from
`∂Σ` it glues two product neighbourhoods along a piece of boundary; at a point of `∂Σ` it folds
the boundary plane of a product neighbourhood along the line `∂Σ`, which the squaring map of the
plane turns into a chart.

## Main results

* `HomologyCylinder.toClosure_eq_iff`: the fibres of `M → M̂`.
* `HomologyCylinder.isClosedMap_toClosure`, `HomologyCylinder.t2Space_closure`.
* `HomologyCylinder.isClosedManifold_closure`: `M̂` is a closed manifold of dimension `3`.
-/

open Set Topology Metric TopManifold

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The values of `i₊` lie in the boundary. -/
theorem plus_mem_boundary (x : S.carrier) : M.plus x ∈ manifoldBoundary 3 M.carrier :=
  subset_left_of_union_eq M.range_union_range ⟨x, rfl⟩

/-- The values of `i₋` lie in the boundary. -/
theorem minus_mem_boundary (x : S.carrier) : M.minus x ∈ manifoldBoundary 3 M.carrier :=
  subset_right_of_union_eq M.range_union_range ⟨x, rfl⟩

variable {M} in
/-- The two embeddings share only their common values on `∂Σ`. -/
theorem eq_and_mem_boundary_of_plus_eq_minus {x y : S.carrier} (h : M.plus x = M.minus y) :
    x = y ∧ x ∈ S.boundary := by
  obtain ⟨z, hz, hzx⟩ := M.range_inter_range.subset ⟨mem_range_self x, y, h.symm⟩
  obtain rfl := M.isEmbedding_plus.injective hzx
  exact ⟨M.isEmbedding_minus.injective ((M.eq_on_boundary z hz).symm.trans h), hz⟩

variable {M} in
/-- The fibres of `M → M̂`: besides equal points, only the two values `i₊(x)`, `i₋(x)`. -/
theorem toClosure_eq_iff {a b : M.carrier} :
    M.toClosure a = M.toClosure b ↔ a = b ∨
      ∃ x, (a = M.plus x ∧ b = M.minus x) ∨ (b = M.plus x ∧ a = M.minus x) := by
  constructor
  · intro h
    have hg : Relation.EqvGen M.closureRel a b := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel a b h =>
      obtain ⟨x, hx⟩ := h
      exact Or.inr ⟨x, Or.inl hx⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨x, hx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx.symm⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨x, hx⟩
      · exact ih₂
      rcases ih₂ with rfl | ⟨y, hy⟩
      · exact Or.inr ⟨x, hx⟩
      refine Or.inl ?_
      rcases hx with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases hy with ⟨hb', hc⟩ | ⟨hc, hb'⟩
      · obtain ⟨rfl, hy⟩ := eq_and_mem_boundary_of_plus_eq_minus (hb'.symm.trans hb)
        rw [ha, hc, M.eq_on_boundary y hy]
      · rw [ha, hc, M.isEmbedding_minus.injective (hb.symm.trans hb')]
      · rw [ha, hc, M.isEmbedding_plus.injective (hb.symm.trans hb')]
      · obtain ⟨rfl, hy⟩ := eq_and_mem_boundary_of_plus_eq_minus (hb.symm.trans hb')
        rw [ha, hc, M.eq_on_boundary x hy]
  · rintro (rfl | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact Quot.sound ⟨x, rfl, rfl⟩
    · exact (Quot.sound ⟨x, rfl, rfl⟩).symm

/-- The map `M → M̂` is surjective. -/
theorem toClosure_surjective : Function.Surjective M.toClosure :=
  Quot.exists_rep

/-- The map `M → M̂` is a quotient map. -/
theorem isQuotientMap_toClosure : IsQuotientMap M.toClosure :=
  isQuotientMap_quot_mk

/-- The map `M → M̂` is closed. -/
theorem isClosedMap_toClosure : IsClosedMap M.toClosure := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := S.isOfType.compactSpace
  intro C hC
  rw [← M.isQuotientMap_toClosure.isClosed_preimage]
  have h : M.toClosure ⁻¹' (M.toClosure '' C) =
      C ∪ M.minus '' (M.plus ⁻¹' C) ∪ M.plus '' (M.minus ⁻¹' C) := by
    ext b
    constructor
    · rintro ⟨a, ha, hab⟩
      rcases toClosure_eq_iff.1 hab with rfl | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ⟨x, ha, rfl⟩)
      · exact Or.inr ⟨x, ha, rfl⟩
    · rintro ((hb | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact ⟨b, hb, rfl⟩
      · exact ⟨M.plus x, hx, toClosure_eq_iff.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩)⟩
      · exact ⟨M.minus x, hx, toClosure_eq_iff.2 (Or.inr ⟨x, Or.inr ⟨rfl, rfl⟩⟩)⟩
  rw [h]
  exact (hC.union ((hC.preimage M.plus.continuous).isCompact.image
    M.minus.continuous).isClosed).union
    ((hC.preimage M.minus.continuous).isCompact.image M.plus.continuous).isClosed

/-- The closure is compact. -/
theorem compactSpace_closure : CompactSpace M.Closure := by
  have := M.compactSpace
  exact M.toClosure_surjective.compactSpace M.toClosure.continuous

/-- The closure is Hausdorff. -/
theorem t2Space_closure : T2Space M.Closure := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  refine ⟨fun p q hpq => ?_⟩
  have hfib : ∀ p, IsClosed (M.toClosure ⁻¹' {p}) := fun p => by
    obtain ⟨a, rfl⟩ := M.toClosure_surjective p
    have := M.isClosedMap_toClosure {a} isClosed_singleton
    rw [image_singleton] at this
    exact this.preimage M.toClosure.continuous
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
    normal_separation (hfib p) (hfib q) ((disjoint_singleton.2 hpq).preimage _)
  refine ⟨(M.toClosure '' Uᶜ)ᶜ, (M.toClosure '' Vᶜ)ᶜ,
    (M.isClosedMap_toClosure _ hU.isClosed_compl).isOpen_compl,
    (M.isClosedMap_toClosure _ hV.isClosed_compl).isOpen_compl,
    fun ⟨a, ha, hap⟩ => ha (hpU hap), fun ⟨a, ha, haq⟩ => ha (hqV haq), ?_⟩
  rw [disjoint_left]
  intro z hzU hzV
  obtain ⟨a, rfl⟩ := M.toClosure_surjective z
  exact disjoint_left.1 hUV (by_contra fun ha => hzU ⟨a, ha, rfl⟩)
    (by_contra fun ha => hzV ⟨a, ha, rfl⟩)

/-- An interior point of `M` gives a point of `M̂` with a chart. -/
private theorem exists_chart_interior {a : M.carrier} (ha : a ∉ manifoldBoundary 3 M.carrier) :
    ∃ Ψ : OpenPartialHomeomorph M.Closure (EuclideanSpace ℝ (Fin 3)),
      M.toClosure a ∈ Ψ.source := by
  have := M.t2Space_closure
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := S.isOfType.compactSpace
  obtain ⟨Φ, hΦ⟩ := (M.isTopologicalManifold.exists_chart a).resolve_right ha
  have hcl : IsClosed (range M.plus ∪ range M.minus) :=
    (isCompact_range M.plus.continuous).isClosed.union
      (isCompact_range M.minus.continuous).isClosed
  rw [M.range_union_range] at hcl
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1
    ((Φ.symm.isOpen_inter_preimage hcl.isOpen_compl).mem_nhds
      (show Φ a ∈ Φ.target ∩ Φ.symm ⁻¹' (manifoldBoundary 3 M.carrier)ᶜ from
        ⟨Φ.map_source hΦ, by rw [mem_preimage, Φ.left_inv hΦ]; exact ha⟩))
  have hF : ContinuousOn (fun v => M.toClosure (Φ.symm v)) (closedBall (Φ a) r) :=
    M.toClosure.continuous.comp_continuousOn
      (Φ.continuousOn_symm.mono fun v hv => (hrW hv).1)
  have hinj : InjOn (fun v => M.toClosure (Φ.symm v)) (closedBall (Φ a) r) := by
    intro u hu v hv h
    rcases toClosure_eq_iff.1 h with h | ⟨x, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact Φ.symm.injOn (hrW hu).1 (hrW hv).1 h
    · exact ((hrW hu).2 (h ▸ M.plus_mem_boundary x)).elim
    · exact ((hrW hu).2 (h ▸ M.minus_mem_boundary x)).elim
  have hn : (fun v => M.toClosure (Φ.symm v)) '' (closedBall (Φ a) r ∩ id ⁻¹' ball (Φ a) r) ∈
      𝓝 (M.toClosure a) := by
    refine M.isClosedMap_toClosure.mem_nhds_of_forall_preimage_mem M.toClosure_surjective
      fun b hb => ?_
    obtain rfl : b = a := by
      rcases toClosure_eq_iff.1 hb with h | ⟨x, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact h
      · exact (ha (h ▸ M.minus_mem_boundary x)).elim
      · exact (ha (h ▸ M.plus_mem_boundary x)).elim
    refine Filter.mem_of_superset ((Φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hΦ, mem_ball_self hr⟩) ?_
    rintro y ⟨hy, hyB⟩
    exact ⟨Φ y, ⟨ball_subset_closedBall hyB, hyB⟩, by simp only [Φ.left_inv hy]⟩
  obtain ⟨Ψ, hΨ⟩ := exists_chart_of_isCompact_parametrisation (isCompact_closedBall _ _) hF
    continuousOn_id (fun u hu v hv => (hinj.eq_iff hu hv).trans Iff.rfl) isOpen_ball (s := id)
    (fun v hv => ⟨v, ball_subset_closedBall hv, rfl⟩) (z := Φ a)
    (by simpa only [Φ.left_inv hΦ] using hn)
  simp only [Φ.left_inv hΦ] at hΨ
  exact ⟨Ψ, hΨ⟩

/-- The chart of `M̂` at the image of `i₊(x)` for an interior point `x` of `Σ`: the two product
neighbourhoods of `i₊(x)` and `i₋(x)` face to face. -/
private theorem exists_chart_plus {x : S.carrier} (hx : x ∉ S.boundary) :
    ∃ Ψ : OpenPartialHomeomorph M.Closure (EuclideanSpace ℝ (Fin 3)),
      M.toClosure (M.plus x) ∈ Ψ.source := by
  have := M.t2Space_closure
  have := M.isTopologicalManifold.t2Space
  obtain ⟨Φ, hΦ⟩ := (S.isOfType.isTopologicalManifold.exists_chart x).resolve_right hx
  let σ : EuclideanSpace ℝ (Fin 2) → S.carrier := fun v => Φ.symm (v + Φ x)
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {v | v + Φ x ∈ Φ.target}
  have hV : IsOpen V := Φ.open_target.preimage (continuous_add_const (Φ x))
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := by
    simp only [V, mem_ofPred_eq, zero_add]
    exact Φ.map_source hΦ
  have hσ : ContinuousOn σ V :=
    Φ.continuousOn_symm.comp (continuous_add_const (Φ x)).continuousOn fun v hv => hv
  have hσi : InjOn σ V := fun a ha b hb h => add_right_cancel (Φ.symm.injOn ha hb h)
  have hσb : ∀ v ∈ V, σ v ∉ S.boundary := fun v hv =>
    notMem_boundary_of_mem_source Φ (Φ.map_target hv)
  have hσ0 : σ 0 = x := by simp only [σ, zero_add, Φ.left_inv hΦ]
  obtain ⟨r₁, P, hr₁, hr₁V, hPc, hPi, hP0, hPint, hPn⟩ :=
    M.isTopologicalManifold.exists_boundary_parametrisation hV h0
      (M.plus.continuous.comp_continuousOn hσ) (M.isEmbedding_plus.injective.comp_injOn hσi)
      fun v _ => M.plus_mem_boundary (σ v)
  obtain ⟨r₂, Q, hr₂, hr₂V, hQc, hQi, hQ0, hQint, hQn⟩ :=
    M.isTopologicalManifold.exists_boundary_parametrisation hV h0
      (M.minus.continuous.comp_continuousOn hσ) (M.isEmbedding_minus.injective.comp_injOn hσi)
      fun v _ => M.minus_mem_boundary (σ v)
  -- separate the two neighbourhoods
  have hne : M.plus x ≠ M.minus x := fun h => hx (eq_and_mem_boundary_of_plus_eq_minus h).2
  obtain ⟨U₁, U₂, hU₁, hU₂, hxU₁, hxU₂, hU⟩ := t2_separation hne
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.mem_nhdsWithin_iff.1
    (hPc ((0 : EuclideanSpace ℝ (Fin 2)), 0)
      ⟨mem_closedBall_self hr₁.le, left_mem_Icc.2 zero_le_one⟩ (hU₁.mem_nhds (by
        rw [hP0 0 (mem_closedBall_self hr₁.le)]
        simpa [Function.comp, hσ0] using hxU₁)))
  obtain ⟨δ₂, hδ₂, hδ₂U⟩ := Metric.mem_nhdsWithin_iff.1
    (hQc ((0 : EuclideanSpace ℝ (Fin 2)), 0)
      ⟨mem_closedBall_self hr₂.le, left_mem_Icc.2 zero_le_one⟩ (hU₂.mem_nhds (by
        rw [hQ0 0 (mem_closedBall_self hr₂.le)]
        simpa [Function.comp, hσ0] using hxU₂)))
  set δ := min (min r₁ r₂) (min (min (δ₁ / 2) (δ₂ / 2)) 1) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) (lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) one_pos)
  have hδr₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδr₂ : δ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδd₁ : δ < δ₁ :=
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self hδ₁)
  have hδd₂ : δ < δ₂ :=
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hδ₂)
  set K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 δ
  have hK₁ : K ⊆ closedBall 0 r₁ := closedBall_subset_closedBall hδr₁
  have hK₂ : K ⊆ closedBall 0 r₂ := closedBall_subset_closedBall hδr₂
  have hPU : ∀ v ∈ K, ∀ t ∈ Icc (0 : ℝ) δ, P (v, t) ∈ U₁ := fun v hv t ht => by
    refine hδ₁U ⟨?_, hK₁ hv, ht.1, ht.2.trans hδ1⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(mem_closedBall.1 hv).trans_lt hδd₁, ?_⟩
    change dist t 0 < δ₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδd₁
  have hQU : ∀ v ∈ K, ∀ t ∈ Icc (0 : ℝ) δ, Q (v, t) ∈ U₂ := fun v hv t ht => by
    refine hδ₂U ⟨?_, hK₂ hv, ht.1, ht.2.trans hδ1⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(mem_closedBall.1 hv).trans_lt hδd₂, ?_⟩
    change dist t 0 < δ₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδd₂
  -- the parametrisation of the closure
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → M.Closure := fun p =>
    if 0 ≤ p.2 then M.toClosure (P p) else M.toClosure (Q (p.1, -p.2))
  have hFneg : ∀ v ∈ K, ∀ t : ℝ, t ≤ 0 → F (v, t) = M.toClosure (Q (v, -t)) := by
    intro v hv t ht
    rcases ht.lt_or_eq with ht | rfl
    · simp only [F, if_neg (not_le.2 ht)]
    · simp only [F, le_refl, if_true, neg_zero, hP0 v (hK₁ hv), hQ0 v (hK₂ hv)]
      exact toClosure_eq_iff.2 (Or.inr ⟨σ v, Or.inl ⟨rfl, rfl⟩⟩)
  set L : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ Icc (-δ) δ
  have hF : ContinuousOn F L := by
    have hL : L = K ×ˢ Icc (-δ) 0 ∪ K ×ˢ Icc 0 δ := by
      rw [← prod_union, Icc_union_Icc_eq_Icc (neg_nonpos.2 hδ.le) hδ.le]
    rw [hL]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedBall.prod isClosed_Icc)
      (isClosed_closedBall.prod isClosed_Icc)
    · refine (M.toClosure.continuous.comp_continuousOn (hQc.comp
        (continuous_fst.prodMk continuous_snd.neg).continuousOn fun p hp =>
          ⟨hK₂ hp.1, neg_nonneg.2 hp.2.2, (neg_le.1 hp.2.1).trans hδ1⟩)).congr ?_
      exact fun p hp => hFneg p.1 hp.1 p.2 hp.2.2
    · refine (M.toClosure.continuous.comp_continuousOn (hPc.mono
        fun p hp => ⟨hK₁ hp.1, hp.2.1, hp.2.2.trans hδ1⟩)).congr ?_
      exact fun p hp => by simp only [F, if_pos hp.2.1, Function.comp_apply]
  -- points of `M` over the parameters
  let X : EuclideanSpace ℝ (Fin 2) × ℝ → M.carrier := fun p =>
    if 0 ≤ p.2 then P p else Q (p.1, -p.2)
  have hFX : ∀ p, F p = M.toClosure (X p) := fun p => by
    simp only [F, X]; split <;> rfl
  have hXb : ∀ p ∈ L, X p ∈ manifoldBoundary 3 M.carrier → X p = M.plus (σ p.1) := by
    rintro ⟨v, t⟩ hp hm
    by_cases ht : 0 ≤ t
    · simp only [X, if_pos ht] at hm ⊢
      rcases ht.lt_or_eq with ht' | rfl
      · exact (hPint v (hK₁ hp.1) t ⟨ht', hp.2.2.trans hδ1⟩ hm).elim
      · exact hP0 v (hK₁ hp.1)
    · simp only [X, if_neg ht] at hm
      exact (hQint v (hK₂ hp.1) (-t)
        ⟨neg_pos.2 (not_le.1 ht), (neg_le.1 hp.2.1).trans hδ1⟩ hm).elim
  have hXi : InjOn X L := by
    rintro ⟨v, t⟩ hp ⟨v', t'⟩ hp' h
    by_cases ht : 0 ≤ t <;> by_cases ht' : 0 ≤ t' <;>
      simp only [X, if_pos, if_neg, ht, ht', not_false_iff] at h
    · exact hPi ⟨hK₁ hp.1, ht, hp.2.2.trans hδ1⟩ ⟨hK₁ hp'.1, ht', hp'.2.2.trans hδ1⟩ h
    · exact (disjoint_left.1 hU (h ▸ hPU v hp.1 t ⟨ht, hp.2.2⟩)
        (hQU v' hp'.1 (-t') ⟨neg_nonneg.2 (not_le.1 ht').le, neg_le.1 hp'.2.1⟩)).elim
    · exact (disjoint_left.1 hU (hPU v' hp'.1 t' ⟨ht', hp'.2.2⟩)
        (h ▸ hQU v hp.1 (-t) ⟨neg_nonneg.2 (not_le.1 ht).le, neg_le.1 hp.2.1⟩)).elim
    · have h' := hQi
        (x₁ := (v, -t)) ⟨hK₂ hp.1, neg_nonneg.2 (not_le.1 ht).le, (neg_le.1 hp.2.1).trans hδ1⟩
        (x₂ := (v', -t'))
        ⟨hK₂ hp'.1, neg_nonneg.2 (not_le.1 ht').le, (neg_le.1 hp'.2.1).trans hδ1⟩ h
      simpa using h'
  have hFs : ∀ p ∈ L, ∀ q ∈ L, F p = F q ↔ id p = id q := by
    refine fun p hp q hq => ⟨fun h => hXi hp hq ?_, fun h => by rw [show p = q from h]⟩
    rw [hFX, hFX] at h
    rcases toClosure_eq_iff.1 h with h | ⟨y, ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩⟩
    · exact h
    · have := eq_and_mem_boundary_of_plus_eq_minus
        ((hXb q hq (h₂ ▸ M.minus_mem_boundary y)).symm.trans h₂)
      exact (hσb _ (hr₁V (hK₁ hq.1)) this.2).elim
    · have := eq_and_mem_boundary_of_plus_eq_minus
        ((hXb p hp (h₁ ▸ M.minus_mem_boundary y)).symm.trans h₁)
      exact (hσb _ (hr₁V (hK₁ hp.1)) this.2).elim
  have hF0 : F (0, 0) = M.toClosure (M.plus x) := by
    simp only [F, le_refl, if_true, hP0 0 (mem_closedBall_self hr₁.le), Function.comp_apply, hσ0]
  have hn : F '' (L ∩ id ⁻¹' ball 0 δ ×ˢ Ioo (-δ) δ) ∈ 𝓝 (F (0, 0)) := by
    rw [hF0]
    set O : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := ball 0 δ ×ˢ ball 0 δ
    have hO : O ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :=
      prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
    refine M.isClosedMap_toClosure.mem_nhds_of_forall_preimage_mem M.toClosure_surjective
      fun b hb => ?_
    have hb' : b = M.plus x ∨ b = M.minus x := by
      rcases toClosure_eq_iff.1 hb with h | ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · exact Or.inl h
      · exact absurd (eq_and_mem_boundary_of_plus_eq_minus h').1.symm
          fun hyx => hx (hyx ▸ (eq_and_mem_boundary_of_plus_eq_minus h').2)
      · exact Or.inr (by rw [h', M.isEmbedding_plus.injective h])
    rcases hb' with rfl | rfl
    · have h := hPn O hO
      rw [Function.comp_apply, hσ0] at h
      refine Filter.mem_of_superset h ?_
      rintro _ ⟨⟨v, t⟩, ⟨⟨-, ht⟩, hv, ht'⟩, rfl⟩
      have ht'' : t < δ := by
        have := mem_ball.1 ht'
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self t).trans_lt this
      exact ⟨(v, t), ⟨⟨ball_subset_closedBall hv, (neg_nonpos.2 hδ.le).trans ht.1, ht''.le⟩,
        hv, (neg_neg_of_pos hδ).trans_le ht.1, ht''⟩, by simp only [F, if_pos ht.1]⟩
    · have h := hQn O hO
      rw [Function.comp_apply, hσ0] at h
      refine Filter.mem_of_superset h ?_
      rintro _ ⟨⟨v, t⟩, ⟨⟨-, ht⟩, hv, ht'⟩, rfl⟩
      have ht'' : -δ < -t := by
        have := mem_ball.1 ht'
        rw [Real.dist_eq, sub_zero] at this
        exact neg_lt_neg ((le_abs_self t).trans_lt this)
      exact ⟨(v, -t), ⟨⟨ball_subset_closedBall hv, ht''.le, (neg_nonpos.2 ht.1).trans hδ.le⟩,
        hv, ht'', (neg_nonpos.2 ht.1).trans_lt hδ⟩,
        by rw [hFneg v (ball_subset_closedBall hv) (-t) (neg_nonpos.2 ht.1), neg_neg]⟩
  obtain ⟨Ψ, hΨ⟩ := exists_chart_of_isCompact_parametrisation
    ((isCompact_closedBall _ _).prod isCompact_Icc) hF continuousOn_id hFs
    (isOpen_ball.prod isOpen_Ioo)
    (fun p hp => ⟨p, ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩) hn
  rw [hF0] at hΨ
  exact ⟨Ψ.transHomeomorph (((Homeomorph.refl _).prodCongr realEuclidean).trans
    (euclideanAppend 2 1)), hΨ⟩

/-- The chart of `M̂` at the image of a point of `i₊(∂Σ)`: the boundary plane of a product
neighbourhood is folded along the line of `∂Σ`, straightened by squaring. -/
private theorem exists_chart_seam {x : S.carrier} (hx : x ∈ S.boundary) :
    ∃ Ψ : OpenPartialHomeomorph M.Closure (EuclideanSpace ℝ (Fin 3)),
      M.toClosure (M.plus x) ∈ Ψ.source := by
  have := M.t2Space_closure
  obtain ⟨Φ, hΦ, hΦ0⟩ := hx
  obtain ⟨A, hA, hA0, hAabs⟩ : ∃ A : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2,
      Continuous A ∧ A 0 = Φ x ∧
      ∀ v, (A v).1 0 = |v 0| ∧ (A v).1 1 = v 1 + (Φ x).1 1 := by
    refine ⟨fun v => ⟨!₂[|v 0|, v 1 + (Φ x).1 1], by simp⟩, ?_, ?_, fun v => ⟨rfl, rfl⟩⟩
    · refine Continuous.subtype_mk (by fun_prop) _
    · refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [hΦ0]
  let σ : EuclideanSpace ℝ (Fin 2) → S.carrier := fun v => Φ.symm (A v)
  let V : Set (EuclideanSpace ℝ (Fin 2)) := A ⁻¹' Φ.target
  have hV : IsOpen V := Φ.open_target.preimage hA
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ V := by
    rw [mem_preimage, hA0]
    exact Φ.map_source hΦ
  have hσ : ContinuousOn σ V := Φ.continuousOn_symm.comp hA.continuousOn fun v hv => hv
  have hσb : ∀ v ∈ V, (σ v ∈ S.boundary ↔ v 0 = 0) := fun v hv => by
    change σ v ∈ TopManifold.boundary 2 S.carrier ↔ _
    rw [mem_boundary_iff_of_mem_source Φ (Φ.map_target hv), Φ.right_inv hv, (hAabs v).1,
      abs_eq_zero]
  have hσeq : ∀ v ∈ V, ∀ w ∈ V, σ v = σ w → |v 0| = |w 0| ∧ v 1 = w 1 := fun v hv w hw h => by
    have h' := Φ.symm.injOn hv hw h
    refine ⟨by rw [← (hAabs v).1, ← (hAabs w).1, h'], ?_⟩
    have := (hAabs v).2.symm.trans ((congrArg (fun p => p.1 1) h').trans (hAabs w).2)
    linarith
  have hσ0 : σ 0 = x := by simp only [σ, hA0, Φ.left_inv hΦ]
  let e : EuclideanSpace ℝ (Fin 2) → M.carrier := fun v =>
    if 0 ≤ v 0 then M.plus (σ v) else M.minus (σ v)
  have he : ContinuousOn e V := by
    refine ContinuousOn.if (fun v hv => ?_) ((M.plus.continuous.comp_continuousOn hσ).mono
      inter_subset_left) ((M.minus.continuous.comp_continuousOn hσ).mono inter_subset_left)
    exact M.eq_on_boundary _ ((hσb v hv.1).2 (frontier_le_subset_eq continuous_const
      (by fun_prop) hv.2).symm)
  have hei : InjOn e V := by
    intro v hv w hw h
    simp only [e] at h
    split_ifs at h with h₁ h₂ h₃
    · obtain ⟨ha, hb⟩ := hσeq v hv w hw (M.isEmbedding_plus.injective h)
      rw [abs_of_nonneg h₁, abs_of_nonneg h₂] at ha
      ext i
      fin_cases i <;> assumption
    · obtain ⟨he', hb⟩ := eq_and_mem_boundary_of_plus_eq_minus h
      exact absurd ((hσb w hw).1 (he' ▸ hb)).ge h₂
    · obtain ⟨he', hb⟩ := eq_and_mem_boundary_of_plus_eq_minus h.symm
      exact absurd ((hσb v hv).1 (he' ▸ hb)).ge h₁
    · obtain ⟨ha, hb⟩ := hσeq v hv w hw (M.isEmbedding_minus.injective h)
      rw [abs_of_neg (not_le.1 h₁), abs_of_neg (not_le.1 h₃), neg_inj] at ha
      ext i
      fin_cases i <;> assumption
  have heb : MapsTo e V (TopManifold.boundary 3 M.carrier) := fun v _ => by
    simp only [e]
    split
    · exact M.plus_mem_boundary _
    · exact M.minus_mem_boundary _
  obtain ⟨r, P, hr, hrV, hPc, hPi, hP0, hPint, hPn⟩ :=
    M.isTopologicalManifold.exists_boundary_parametrisation hV h0 he hei heb
  set L : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 r ×ˢ Icc (0 : ℝ) 1
  obtain ⟨s, hs, hs0, hs1, hs2⟩ :
      ∃ s : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3), Continuous s ∧
        (∀ p, s p 0 = p.1 0 ^ 2 - p.2 ^ 2) ∧ (∀ p, s p 1 = 2 * p.1 0 * p.2) ∧
        ∀ p, s p 2 = p.1 1 :=
    ⟨fun p => !₂[p.1 0 ^ 2 - p.2 ^ 2, 2 * p.1 0 * p.2, p.1 1], by fun_prop,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  -- a pair identified in `M̂` consists of opposite points of the boundary plane
  have hpair : ∀ p ∈ L, ∀ q ∈ L, ∀ y, P p = M.plus y → P q = M.minus y →
      p.2 = 0 ∧ q.2 = 0 ∧ q.1 0 = -p.1 0 ∧ q.1 1 = p.1 1 := by
    intro p hp q hq y h₁ h₂
    have hzero : ∀ p ∈ L, P p ∈ TopManifold.boundary 3 M.carrier → p.2 = 0 := fun p hp hm => by
      by_contra hne
      exact hPint p.1 hp.1 p.2 ⟨lt_of_le_of_ne hp.2.1 (Ne.symm hne), hp.2.2⟩ hm
    have hp2 := hzero p hp (h₁ ▸ M.plus_mem_boundary y)
    have hq2 := hzero q hq (h₂ ▸ M.minus_mem_boundary y)
    rw [show p = (p.1, 0) from Prod.ext rfl hp2, hP0 _ hp.1] at h₁
    rw [show q = (q.1, 0) from Prod.ext rfl hq2, hP0 _ hq.1] at h₂
    have hpV := hrV hp.1
    have hqV := hrV hq.1
    have hy : σ p.1 = y ∧ σ q.1 = y ∧ 0 ≤ p.1 0 ∧ q.1 0 ≤ 0 := by
      simp only [e] at h₁ h₂
      split_ifs at h₁ with hp0
      · split_ifs at h₂ with hq0
        · obtain ⟨he', hb⟩ := eq_and_mem_boundary_of_plus_eq_minus h₂
          exact ⟨M.isEmbedding_plus.injective h₁, he', hp0, ((hσb q.1 hqV).1 hb).le⟩
        · exact ⟨M.isEmbedding_plus.injective h₁, M.isEmbedding_minus.injective h₂, hp0,
            (not_le.1 hq0).le⟩
      · obtain ⟨he', hb⟩ := eq_and_mem_boundary_of_plus_eq_minus h₁.symm
        exact absurd ((hσb p.1 hpV).1 (he' ▸ hb)).ge hp0
    obtain ⟨hyp, hyq, hp0, hq0⟩ := hy
    obtain ⟨ha, hb⟩ := hσeq p.1 hpV q.1 hqV (hyp.trans hyq.symm)
    rw [abs_of_nonneg hp0, abs_of_nonpos hq0] at ha
    exact ⟨hp2, hq2, by linarith, hb.symm⟩
  have hFs : ∀ p ∈ L, ∀ q ∈ L, M.toClosure (P p) = M.toClosure (P q) ↔ s p = s q := by
    refine fun p hp q hq => ⟨fun h => ?_, fun h => ?_⟩
    · rcases toClosure_eq_iff.1 h with h | ⟨y, ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩⟩
      · rw [hPi hp hq h]
      · obtain ⟨hp2, hq2, ha, hb⟩ := hpair p hp q hq y h₁ h₂
        ext i
        fin_cases i <;> simp [hs0, hs1, hs2, hp2, hq2, ha, hb]
      · obtain ⟨hq2, hp2, ha, hb⟩ := hpair q hq p hp y h₂ h₁
        ext i
        fin_cases i <;> simp [hs0, hs1, hs2, hp2, hq2, ha, hb]
    · have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
      have h1' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
      have h2' : p.1 1 = q.1 1 := by rw [← hs2, ← hs2, h]
      simp only [hs0, hs1] at h0' h1'
      have hw : (⟨p.1 0, p.2⟩ : ℂ) ^ 2 = ⟨q.1 0, q.2⟩ ^ 2 := by
        apply Complex.ext <;> simp [pow_two] <;> linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with hw | hw
      · have : p = q := by
          refine Prod.ext (PiLp.ext fun i => ?_) (congrArg Complex.im hw)
          fin_cases i
          · exact congrArg Complex.re hw
          · exact h2'
        rw [this]
      · have hre : p.1 0 = -q.1 0 := congrArg Complex.re hw
        have him : p.2 = -q.2 := congrArg Complex.im hw
        have hp2 : p.2 = 0 := le_antisymm (him ▸ neg_nonpos.2 hq.2.1) hp.2.1
        have hq2 : q.2 = 0 := by linarith
        rw [show p = (p.1, 0) from Prod.ext rfl hp2, show q = (q.1, 0) from Prod.ext rfl hq2,
          hP0 _ hp.1, hP0 _ hq.1]
        have hσpq : σ p.1 = σ q.1 := by
          simp only [σ]
          congr 1
          refine Subtype.ext (PiLp.ext fun i => ?_)
          fin_cases i
          · simp [(hAabs p.1).1, (hAabs q.1).1, hre]
          · simp [(hAabs p.1).2, (hAabs q.1).2, h2']
        simp only [e]
        split_ifs with h₁ h₂ h₂
        · rw [hσpq]
        · exact toClosure_eq_iff.2 (Or.inr ⟨σ p.1, Or.inl ⟨rfl, by rw [hσpq]⟩⟩)
        · exact toClosure_eq_iff.2 (Or.inr ⟨σ q.1, Or.inr ⟨rfl, by rw [hσpq]⟩⟩)
        · exact absurd (hre ▸ neg_nonneg.2 (not_le.1 h₂).le) h₁
  -- the model neighbourhood
  set δ := min (1 / 3) (r ^ 2 / 3) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let W : Set (EuclideanSpace ℝ (Fin 3)) := {X | |X 0| < δ} ∩ {X | |X 1| < δ} ∩ {X | |X 2| < δ}
  have hW : IsOpen W := ((isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter (isOpen_lt (by fun_prop) continuous_const)
  have hWL : W ⊆ s '' L := by
    rintro X ⟨⟨hX0, hX1⟩, hX2⟩
    obtain ⟨w, hw, hwi⟩ : ∃ w : ℂ, w ^ 2 = ⟨X 0, X 1⟩ ∧ 0 ≤ w.im := by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (⟨X 0, X 1⟩ : ℂ) two_pos
      rcases le_total 0 w.im with h | h
      · exact ⟨w, hw, h⟩
      · exact ⟨-w, by rw [neg_sq, hw], by simpa using h⟩
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    simp [pow_two] at hre him
    have hsq : w.re ^ 2 + w.im ^ 2 < 2 * δ := by
      have h : ‖(⟨X 0, X 1⟩ : ℂ)‖ ≤ |X 0| + |X 1| := Complex.norm_le_abs_re_add_abs_im _
      have hX0' : |X 0| < δ := hX0
      have hX1' : |X 1| < δ := hX1
      rw [← hw, norm_pow, Complex.sq_norm, Complex.normSq_apply] at h
      nlinarith
    have hδ3 : δ ≤ 1 / 3 := min_le_left _ _
    have hδr : δ ≤ r ^ 2 / 3 := min_le_right _ _
    have hX2' : X 2 ^ 2 ≤ δ / 3 := by
      have h : |X 2| < δ := hX2
      nlinarith [sq_abs (X 2), abs_nonneg (X 2)]
    refine ⟨(!₂[w.re, X 2], w.im), ⟨?_, hwi, by nlinarith⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
      nlinarith
    · ext i
      fin_cases i
      · simp [hs0]; linarith
      · simp [hs1]; linarith
      · simp [hs2]
  have he0 : e 0 = M.plus x := by simp [e, hσ0]
  have hP00 : P (0, 0) = M.plus x := by rw [hP0 0 (mem_closedBall_self hr.le), he0]
  have hn : (M.toClosure ∘ P) '' (L ∩ s ⁻¹' W) ∈ 𝓝 ((M.toClosure ∘ P) (0, 0)) := by
    rw [Function.comp_apply, hP00]
    have hx' : x ∈ S.boundary := ⟨Φ, hΦ, hΦ0⟩
    refine M.isClosedMap_toClosure.mem_nhds_of_forall_preimage_mem M.toClosure_surjective
      fun b hb => ?_
    obtain rfl : b = M.plus x := by
      rcases toClosure_eq_iff.1 hb with h | ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · exact h
      · rw [h, (eq_and_mem_boundary_of_plus_eq_minus h').1]
      · rw [h', ← M.isEmbedding_plus.injective h, M.eq_on_boundary x hx']
    have hO : s ⁻¹' W ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :=
      (hW.preimage hs).mem_nhds (by simp [W, hs0, hs1, hs2, hδ])
    have h := hPn _ hO
    rw [he0] at h
    refine Filter.mem_of_superset h ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := exists_chart_of_isCompact_parametrisation
    ((isCompact_closedBall _ _).prod isCompact_Icc) (M.toClosure.continuous.comp_continuousOn hPc)
    hs.continuousOn hFs hW hWL hn
  rw [Function.comp_apply, hP00] at hΨ
  exact ⟨Ψ, hΨ⟩

/-- **The closure of a homology cylinder is a closed manifold of dimension `3`.** -/
theorem isClosedManifold_closure : IsClosedManifold 3 M.Closure := by
  have := M.compactSpace_closure
  have := M.t2Space_closure
  refine isClosedManifold_of_compactSpace fun p => ?_
  obtain ⟨a, rfl⟩ := M.toClosure_surjective p
  by_cases ha : a ∈ manifoldBoundary 3 M.carrier
  · rw [← M.range_union_range] at ha
    obtain ⟨x, hx⟩ : ∃ x, M.toClosure a = M.toClosure (M.plus x) := by
      rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨x, toClosure_eq_iff.2 (Or.inr ⟨x, Or.inr ⟨rfl, rfl⟩⟩)⟩
    rw [hx]
    by_cases hxb : x ∈ S.boundary
    · exact M.exists_chart_seam hxb
    · exact M.exists_chart_plus hxb
  · exact M.exists_chart_interior ha

end HomologyCylinder
