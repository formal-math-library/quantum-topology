/-
The facets of two foams with the same points.
-/
import Canon.Lemmas.FloerLinks.TraceBinding
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHandSides
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Facets of foams with the same points

The facets of a foam in space are cut out by its binding points, so two foams with the same points
have corresponding facets, and whether a facet is turned as its partner is the same all over it.

## Main definitions

* `FloerLinks.Trace.SamePolyhedron`: two foams in space with the same points.
* `FloerLinks.Trace.SamePolyhedron.facetEquiv`: the bijection of their facets.

## Main results

* `FloerLinks.Trace.SamePolyhedron.facetEquiv_facet`: triangles that share inner points lie in
  partner facets.
* `FloerLinks.Trace.SamePolyhedron.sameTurn_iff_of_facet`: turns agree facet by facet.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

variable {T : ℕ} {V : Fin T → Fin 3 → Space}

/-- A point inside the edge of a side is inside that of each side along it. -/
theorem exists_param_of_mem_sidesAlong {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ η ∈ Ioo (0 : ℝ) 1,
      tail V s' + η • (head V s' - tail V s') = tail V s + θ • (head V s - tail V s) := by
  rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hs').2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨θ, hθ, by rw [h1, h2]⟩
  · exact ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, by rw [h1, h2]; module⟩

/-- A side lies along its own edge. -/
theorem mem_sidesAlong_self (s : Fin T × Fin 3) : s ∈ sidesAlong V s :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩

/-- A vector with vanishing determinant against two others lies in their span. -/
theorem exists_combination_of_det3_eq_zero {u v w z : Space} (hw : det3 u v w ≠ 0)
    (hz : det3 u v z = 0) : ∃ a b : ℝ, z = a • u + b • v := by
  refine ⟨det3 z v w / det3 u v w, det3 u z w / det3 u v w, smul_right_injective Space hw ?_⟩
  simp only [smul_add, smul_smul, mul_div_cancel₀ _ hw]
  have key : det3 u v w • z = det3 z v w • u + det3 u z w • v + det3 u v z • w := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  rw [key, hz, zero_smul, add_zero]

/-- Triangles with proportional determinants are turned alike exactly when the factor is
positive. -/
theorem sameTurn_iff_pos (h : IsSpatial V) {T' : ℕ} {V' : Fin T' → Fin 3 → Space} {t : Fin T}
    {t' : Fin T'} {c : ℝ} (hc : ∀ w, turnOf V' t' w = c * turnOf V t w) :
    SameTurn V V' t t' ↔ 0 < c := by
  constructor
  · intro hs
    obtain ⟨w, hw⟩ := h.exists_turnOf_ne_zero t
    have hneg : turnOf V t (-w) = -turnOf V t w := by simp [turnOf, det3]; ring
    rcases lt_or_gt_of_ne hw with hlt | hlt
    · have := (hs (-w)).1 (by rw [hneg]; linarith)
      rw [hc, hneg] at this
      exact pos_of_mul_pos_left this (by linarith)
    · have := (hs w).1 hlt
      rw [hc] at this
      exact pos_of_mul_pos_left this hlt.le
  · intro hpos w
    rw [hc, mul_pos_iff_of_pos_left hpos]

variable {F F' : Foam Space}

/-- Two foams in space with the same points. -/
structure SamePolyhedron (F F' : Foam Space) : Prop where
  /-- The first lies in space. -/
  left : IsSpatial F.vertex
  /-- The second lies in space. -/
  right : IsSpatial F'.vertex
  /-- They have the same points. -/
  eq : polyhedron F.vertex = polyhedron F'.vertex

theorem SamePolyhedron.symm (h : SamePolyhedron F F') : SamePolyhedron F' F :=
  ⟨h.right, h.left, h.eq.symm⟩

/-- Away from vertices and bindings the triangles at a point lie in one facet. -/
theorem facet_eq_at (h : IsSpatial F.vertex) {x : Space} (hv : x ∉ points F.vertex)
    (hb : ¬ IsBindingPoint F.vertex x) {t₁ t₂ : Fin F.numTriangles}
    (h₁ : x ∈ convexHull ℝ (range (F.vertex t₁))) (h₂ : x ∈ convexHull ℝ (range (F.vertex t₂))) :
    F.facet t₁ = F.facet t₂ := by
  rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t₁, h₁⟩) hv with
    ⟨t, w, hw₀, hw, rfl⟩ | ⟨s, θ, hθ, rfl⟩
  · rw [h.eq_of_mem hw₀ hw h₁, h.eq_of_mem hw₀ hw h₂]
  obtain ⟨s₁, hs₁, rfl⟩ := h.exists_side_of_mem hθ h₁
  obtain ⟨s₂, hs₂, rfl⟩ := h.exists_side_of_mem hθ h₂
  rcases eq_or_ne s₁.1 s₂.1 with e | hne
  · rw [e]
  refine Quot.sound ⟨hne, s₁.2, s₂.2,
    (Finset.mem_filter.1 hs₁).2.trans (Finset.mem_filter.1 hs₂).2.symm, ?_⟩
  have h2 : 2 ≤ (sidesAlong F.vertex s₁).card := by
    rw [sidesAlong_eq_of_mem hs₁]
    exact Finset.one_lt_card.2 ⟨s₁, hs₁, s₂, hs₂, fun e => hne (congrArg Prod.fst e)⟩
  have h3 : (sidesAlong F.vertex s₁).card ≠ 3 := fun e => hb ⟨s, θ, hθ, rfl, by
    rw [IsBinding, ← sidesAlong_eq_of_mem hs₁]
    exact e⟩
  show (sidesAlong F.vertex (s₁.1, s₁.2)).card = 2
  have := F.sides_le s₁
  rw [Prod.mk.eta]
  omega

/-- Away from vertices and bindings triangles in one plane are turned alike. -/
theorem turn_pos_at (h : IsSpatial F.vertex) {x : Space} (hv : x ∉ points F.vertex)
    (hb : ¬ IsBindingPoint F.vertex x) {t₁ t₂ : Fin F.numTriangles}
    (h₁ : x ∈ convexHull ℝ (range (F.vertex t₁))) (h₂ : x ∈ convexHull ℝ (range (F.vertex t₂)))
    {c : ℝ} (hc : ∀ w, turnOf F.vertex t₂ w = c * turnOf F.vertex t₁ w) : 0 < c := by
  obtain ⟨w₀, hw₀⟩ := h.exists_turnOf_ne_zero t₁
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · have := hc w₀
    rw [eq_comm, ← sub_eq_zero, show c * turnOf F.vertex t₁ w₀ - turnOf F.vertex t₁ w₀ =
      (c - 1) * turnOf F.vertex t₁ w₀ by ring, mul_eq_zero] at this
    linarith [this.resolve_right hw₀]
  rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t₁, h₁⟩) hv with
    ⟨t, w, hw₀', hw, rfl⟩ | ⟨s, θ, hθ, rfl⟩
  · exact (hne ((h.eq_of_mem hw₀' hw h₁).trans (h.eq_of_mem hw₀' hw h₂).symm)).elim
  obtain ⟨s₁, hs₁, rfl⟩ := h.exists_side_of_mem hθ h₁
  obtain ⟨η, hη, hx⟩ := exists_param_of_mem_sidesAlong hs₁ hθ
  rw [← hx] at hv h₂
  obtain ⟨s₂, hs₂, rfl⟩ := h.exists_side_of_mem hη h₂
  obtain ⟨η₂, hη₂, hx₂⟩ := exists_param_of_mem_sidesAlong hs₂ hη
  have hreg : IsRegular F.vertex s₁ := by
    have h2 : 2 ≤ (sidesAlong F.vertex s₁).card :=
      Finset.one_lt_card.2 ⟨s₁, mem_sidesAlong_self _, s₂, hs₂, fun e => hne (congrArg Prod.fst e)⟩
    have h3 : (sidesAlong F.vertex s₁).card ≠ 3 := fun e => hb ⟨s, θ, hθ, rfl, by
      rw [IsBinding, ← sidesAlong_eq_of_mem hs₁]
      exact e⟩
    have := F.sides_le s₁
    show (sidesAlong F.vertex s₁).card = 2
    omega
  have he := (Finset.mem_filter.1 hs₂).2
  have hne' : s₁ ≠ s₂ := fun e => hne (congrArg Prod.fst e)
  have ht := F.regular_opposite s₁ s₂ hne' he hreg
  have hh : head F.vertex s₂ = tail F.vertex s₁ := by
    rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd (ht.symm.trans e1) fun e => h.edge_ne_zero s₁ (sub_eq_zero.2 e)
    · exact e2
  set x' := tail F.vertex s₁ + η • (head F.vertex s₁ - tail F.vertex s₁) with hx'
  set D := head F.vertex s₁ - tail F.vertex s₁ with hD
  have t1 : ∀ w, turnOf F.vertex s₁.1 w = det3 D (apexFrom F.vertex x' s₁) w :=
    fun w => turnOf_side s₁ η w
  have t2 : ∀ w, turnOf F.vertex s₂.1 w = det3 (-D) (apexFrom F.vertex x' s₂) w := fun w => by
    rw [turnOf_side s₂ η₂ w, hx₂, hh, ht, hD, neg_sub]
  have hzero : det3 D (apexFrom F.vertex x' s₁) (apexFrom F.vertex x' s₂) = 0 := by
    have := hc (apexFrom F.vertex x' s₂)
    rw [t1, t2] at this
    rcases mul_eq_zero.1 (this.symm.trans (by simp [det3]; ring)) with h0 | h0
    · exfalso
      obtain ⟨w, hw⟩ := h.exists_turnOf_ne_zero s₂.1
      exact hw (by rw [hc, h0, zero_mul])
    · exact h0
  obtain ⟨a, b, hab⟩ := exists_combination_of_det3_eq_zero (t1 w₀ ▸ hw₀) hzero
  have hcb : c = -b := by
    have e := hc w₀
    rw [t1, t2, hab] at e
    refine mul_right_cancel₀ (t1 w₀ ▸ hw₀) (e.symm.trans ?_)
    rw [show -D = (-1 : ℝ) • D + (0 : ℝ) • apexFrom F.vertex x' s₁ by module, det3_combine]
    ring
  rw [hcb, neg_pos]
  by_contra hb'
  rcases (not_lt.1 hb').lt_or_eq with hpos | h0
  · exact hpos.ne' (h.halfPlanes_meet (mem_sidesAlong_self s₁) hs₂ hne' hη (a₁ := a) (a₂ := 0)
      hpos.le zero_le_one (by rw [← hx', ← hD, hab]; module))
  · exact one_ne_zero (h.halfPlanes_meet hs₂ (mem_sidesAlong_self s₁) hne'.symm hη (a₁ := 0)
      (a₂ := a) zero_le_one le_rfl (by rw [← hx', ← hD, hab, ← h0]; module))

/-- The points inside a triangle are not contained in a finite set. -/
theorem inner_infinite (h : IsSpatial V) (t : Fin T) : (inner V t).Infinite := by
  have hx : comb V t (fun _ => 1 / 3) ∈ inner V t :=
    ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num, rfl⟩
  have hmem := IsSpatial.eventually_mem_inner hx
    (v := V t 1 - V t 0) ⟨1, 0, by simp⟩
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hmem)
  refine Set.infinite_of_injOn_mapsTo (s := Ioo 0 δ)
    (f := fun r : ℝ => comb V t (fun _ => 1 / 3) + r • (V t 1 - V t 0)) ?_ ?_
    (Ioo_infinite hδ)
  · intro r _ r' _ e
    exact smul_left_injective ℝ
      (sub_ne_zero.2 ((h.vertex_injective t).ne (by decide : (1 : Fin 3) ≠ 0))) (add_left_cancel e)
  · exact fun r hr => hsub hr

/-- Inside an edge there are points outside any finite set. -/
theorem exists_param_not_mem (h : IsSpatial V) (s : Fin T × Fin 3) (P : Finset Space) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, tail V s + θ • (head V s - tail V s) ∉ P := by
  by_contra hall
  push Not at hall
  exact Ioo_infinite (zero_lt_one (α := ℝ)) ((P.finite_toSet.preimage
    ((add_right_injective (tail V s)).comp (smul_left_injective ℝ (h.edge_ne_zero s))).injOn).subset
      fun θ hθ => hall θ hθ)

/-- Close to a point inside an edge and inside one of its triangles there are points outside a
finite set whose triangles in a second triangulation pass through that point. -/
theorem exists_near_inner (h : IsSpatial V) {T' : ℕ} (V' : Fin T' → Fin 3 → Space)
    (P : Finset Space) {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ y ∈ inner V s'.1, y ∉ P ∧
      ∀ t', y ∈ convexHull ℝ (range (V' t')) →
        tail V s + θ • (head V s - tail V s) ∈ convexHull ℝ (range (V' t')) := by
  set x := tail V s + θ • (head V s - tail V s) with hx
  have hne : apexFrom V x s' ≠ 0 := fun e => by
    obtain ⟨w, hw⟩ := h.exists_turnOf_ne_zero s'.1
    obtain ⟨η, hη, hxη⟩ := exists_param_of_mem_sidesAlong hs' hθ
    refine hw ?_
    rw [turnOf_side s' η w, hxη, ← hx, e]
    simp [det3]
  have hev := ((IsSpatial.eventually_mem_inner_of_side hs' hθ 0 (b := 1) one_pos).and
    ((tendsto_ray x (apexFrom V x s')).eventually (eventually_mem_hull (V := V') x)))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  by_contra hall
  push Not at hall
  refine Ioo_infinite (mem_Ioi.1 hδ) ((P.finite_toSet.preimage
    ((add_right_injective x).comp (smul_left_injective ℝ hne)).injOn).subset fun r hr => ?_)
  obtain ⟨h1, h2⟩ := hsub hr
  by_contra hnP
  obtain ⟨t', ht', hx'⟩ := hall _ h1 (by simpa [← hx] using hnP)
  exact hx' (h2 t' (by simpa [← hx] using ht'))

namespace SamePolyhedron

variable (h : SamePolyhedron F F')
include h

/-- Binding points of the two foams agree away from their vertices. -/
theorem binding_imp {x : Space} (hv : x ∉ points F'.vertex) (hb : IsBindingPoint F.vertex x) :
    IsBindingPoint F'.vertex x := by
  obtain ⟨s, θ, hθ, rfl, hs⟩ := hb
  obtain ⟨s', θ', hθ', e, hb', -⟩ := exists_binding_match h.left h.right F'.sides_le h.eq hθ hs hv
  exact ⟨s', θ', hθ', e, hb'⟩

theorem not_binding_of_inner {t : Fin F.numTriangles} {x : Space} (hx : x ∈ inner F.vertex t) :
    ¬ IsBindingPoint F'.vertex x :=
  fun hb => h.left.inner_not_binding hx (h.symm.binding_imp (h.left.inner_not_vertex hx) hb)

theorem exists_mem_of_inner {t : Fin F.numTriangles} {x : Space} (hx : x ∈ inner F.vertex t) :
    ∃ t', x ∈ convexHull ℝ (range (F'.vertex t')) := by
  have hm : x ∈ polyhedron F.vertex := mem_iUnion.2 ⟨t, inner_subset_hull t hx⟩
  rw [h.eq] at hm
  exact mem_iUnion.1 hm

/-- Every triangle shares inner points with one of the other foam. -/
theorem exists_meets (t : Fin F.numTriangles) : ∃ t', Meets F.vertex F'.vertex t t' := by
  obtain ⟨x, hx, hv⟩ := (inner_infinite h.left t).exists_notMem_finset (points F'.vertex)
  obtain ⟨t', ht'⟩ := h.exists_mem_of_inner hx
  exact ⟨t', h.left.meets_of_mem h.right h.eq hx hv ht'⟩

/-- **Regular points.**  At a point that is no vertex or binding point of either foam two pairs of
triangles that share inner points are turned alike or both not. -/
theorem sameTurn_iff_at {x : Space} (hv : x ∉ points F.vertex) (hb : ¬ IsBindingPoint F.vertex x)
    (hv' : x ∉ points F'.vertex) (hb' : ¬ IsBindingPoint F'.vertex x)
    {t₁ t₂ : Fin F.numTriangles} {t₁' t₂' : Fin F'.numTriangles}
    (x₁ : x ∈ convexHull ℝ (range (F.vertex t₁))) (x₂ : x ∈ convexHull ℝ (range (F.vertex t₂)))
    (x₁' : x ∈ convexHull ℝ (range (F'.vertex t₁')))
    (x₂' : x ∈ convexHull ℝ (range (F'.vertex t₂')))
    (m₁ : Meets F.vertex F'.vertex t₁ t₁') (m₂ : Meets F.vertex F'.vertex t₂ t₂') :
    SameTurn F.vertex F'.vertex t₁ t₁' ↔ SameTurn F.vertex F'.vertex t₂ t₂' := by
  obtain ⟨c₁, hc₁0, hc₁⟩ := h.left.exists_turnOf_eq_mul h.right h.eq m₁
  obtain ⟨c₂, hc₂0, hc₂⟩ := h.left.exists_turnOf_eq_mul h.right h.eq m₂
  rw [sameTurn_iff_pos h.left hc₁, sameTurn_iff_pos h.left hc₂]
  by_cases hprop : ∃ d, ∀ w, turnOf F.vertex t₂ w = d * turnOf F.vertex t₁ w
  · obtain ⟨d, hd⟩ := hprop
    have hd0 : 0 < d := turn_pos_at h.left hv hb x₁ x₂ hd
    have hd' : ∀ w, turnOf F'.vertex t₂' w = c₂ * d / c₁ * turnOf F'.vertex t₁' w := fun w => by
      rw [hc₁, hc₂, hd]
      field_simp
    have hpos := turn_pos_at h.right hv' hb' x₁' x₂' hd'
    constructor <;> intro hc
    · exact pos_of_mul_pos_left (by rw [div_pos_iff] at hpos
                                    rcases hpos with ⟨p, -⟩ | ⟨-, q⟩
                                    · exact p
                                    · linarith) hd0.le
    · rw [div_pos_iff] at hpos
      rcases hpos with ⟨-, q⟩ | ⟨p, -⟩
      · exact q
      · nlinarith
  have hne : t₁ ≠ t₂ := fun e => hprop ⟨1, fun w => by rw [e, one_mul]⟩
  -- the point lies inside an edge of both foams
  rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t₁, x₁⟩) hv with
    ⟨t, w, hw₀, hw, rfl⟩ | ⟨s, θ, hθ, rfl⟩
  · exact (hne ((h.left.eq_of_mem hw₀ hw x₁).trans (h.left.eq_of_mem hw₀ hw x₂).symm)).elim
  obtain ⟨s₁, hs₁, rfl⟩ := h.left.exists_side_of_mem hθ x₁
  obtain ⟨η₁, hη₁, hx₁⟩ := exists_param_of_mem_sidesAlong hs₁ hθ
  rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t₁', x₁'⟩) hv' with
    ⟨t', w, hw₀, hw, hx'⟩ | ⟨σ, φ, hφ, hx'⟩
  · rw [← hx'] at x₁' x₂'
    have e₁ := h.right.eq_of_mem hw₀ hw x₁'
    have e₂ := h.right.eq_of_mem hw₀ hw x₂'
    refine absurd ⟨c₁ / c₂, fun w => ?_⟩ hprop
    have := hc₂ w
    rw [e₂, ← e₁, hc₁] at this
    field_simp
    linarith
  rw [← hx'] at x₁'
  obtain ⟨σ₁, hσ₁, rfl⟩ := h.right.exists_side_of_mem hφ x₁'
  obtain ⟨φ₁, hφ₁, hxσ⟩ := exists_param_of_mem_sidesAlong hσ₁ hφ
  rw [hx'] at hxσ x₁'
  rw [← hx₁] at x₁ x₂ x₂' hv hv' hb hb' hxσ
  set x := tail F.vertex s₁ + η₁ • (head F.vertex s₁ - tail F.vertex s₁) with hxdef
  obtain ⟨s₂, hs₂, rfl⟩ := h.left.exists_side_of_mem hη₁ x₂
  obtain ⟨η₂, hη₂, hx₂⟩ := exists_param_of_mem_sidesAlong hs₂ hη₁
  set D := head F.vertex s₁ - tail F.vertex s₁ with hD
  set D' := head F'.vertex σ₁ - tail F'.vertex σ₁ with hD'
  have hc : coneAt F.vertex x = coneAt F'.vertex x := by rw [coneAt, coneAt, h.eq]
  have hc' : coneAt F'.vertex x = _ := hxσ ▸ h.right.coneAt_side hφ₁
  -- the turns through the two sides
  have ht : tail F.vertex s₂ = head F.vertex s₁ ∧ head F.vertex s₂ = tail F.vertex s₁ := by
    have h2 : 2 ≤ (sidesAlong F.vertex s₁).card :=
      Finset.one_lt_card.2 ⟨s₁, mem_sidesAlong_self _, s₂, hs₂, fun e => hne (congrArg Prod.fst e)⟩
    have h3 : (sidesAlong F.vertex s₁).card ≠ 3 := fun e => hb ⟨s₁, η₁, hη₁, hxdef.symm, e⟩
    have h4 := F.sides_le s₁
    have he := (Finset.mem_filter.1 hs₂).2
    have e := F.regular_opposite s₁ s₂ (fun e => hne (congrArg Prod.fst e)) he
      (show (sidesAlong F.vertex s₁).card = 2 by omega)
    refine ⟨e, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd (e.symm.trans e1) fun e => h.left.edge_ne_zero s₁ (sub_eq_zero.2 e)
    · exact e2
  have t1 : ∀ w, turnOf F.vertex s₁.1 w = det3 D (apexFrom F.vertex x s₁) w :=
    fun w => turnOf_side s₁ η₁ w
  have t2 : ∀ w, turnOf F.vertex s₂.1 w = det3 (-D) (apexFrom F.vertex x s₂) w := fun w => by
    rw [turnOf_side s₂ η₂ w, hx₂, ht.1, ht.2, hD, neg_sub]
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, D' = γ • D := by
    by_contra hno
    push Not at hno
    have hspan := pages_in_span (D := D) (D' := D') hno
      (fun i : {i // i ∈ sidesAlong F.vertex s₁} => apexFrom F.vertex x i.1) fun i r => by
        have hi : apexFrom F.vertex x i.1 ∈ coneAt F.vertex x := by
          rw [hxdef, h.left.coneAt_side hη₁]
          exact ⟨_, i.2, 0, 1, zero_le_one, by simp [hD]⟩
        rw [hc, hc'] at hi
        obtain ⟨j, hj, a, b, hb₀, he⟩ := hi
        have hmem : apexFrom F.vertex x i.1 + r • D' ∈ coneAt F'.vertex x := by
          rw [hc']
          exact ⟨j, hj, a + r, b, hb₀, by rw [he]; module⟩
        rw [← hc, hxdef, h.left.coneAt_side hη₁] at hmem
        obtain ⟨k, hk, a', b', -, he'⟩ := hmem
        exact ⟨⟨k, hk⟩, a', b', by simpa [← hxdef, ← hD] using he'⟩
    obtain ⟨a, b, hab⟩ := hspan ⟨s₁, mem_sidesAlong_self _⟩
    obtain ⟨a', b', hab'⟩ := hspan ⟨s₂, hs₂⟩
    have hb0 : b ≠ 0 := fun h0 => by
      obtain ⟨w, hw⟩ := h.left.exists_turnOf_ne_zero s₁.1
      refine hw ?_
      rw [t1, hab, h0]
      simp [det3]
      ring
    refine hprop ⟨-b' / b, fun w => ?_⟩
    rw [t1, t2, hab, hab']
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_neg, Prod.snd_neg]
    field_simp
    ring
  obtain ⟨σ₂, hσ₂', rfl⟩ := h.right.exists_side_of_mem hφ (t := t₂')
    (by rw [hx', ← hx₁]; exact x₂')
  have hσ₂ : σ₂ ∈ sidesAlong F'.vertex σ₁ := sidesAlong_eq_of_mem hσ₁ ▸ hσ₂'
  obtain ⟨φ₂, hφ₂, hxσ₂⟩ := exists_param_of_mem_sidesAlong hσ₂ hφ₁
  rw [hxσ] at hxσ₂
  -- shared inner points compare the half-planes
  have page : ∀ {i : Fin F.numTriangles × Fin 3} {j : Fin F'.numTriangles × Fin 3},
      i ∈ sidesAlong F.vertex s₁ → j ∈ sidesAlong F'.vertex σ₁ →
      Meets F.vertex F'.vertex i.1 j.1 → ∃ α β : ℝ, 0 < β ∧
        apexFrom F'.vertex x j = α • D + β • apexFrom F.vertex x i := by
    rintro i j hi hj ⟨y, hy, hy'⟩
    obtain ⟨a, b, hb₀, e⟩ := h.left.exists_pos_of_mem_inner hi hη₁ hy
    obtain ⟨a', b', hb₀', e'⟩ := h.right.exists_pos_of_mem_inner hj hφ₁ hy'
    rw [← hxdef, ← hD] at e
    rw [hxσ, ← hD', hγ, smul_smul] at e'
    refine ⟨(a - a' * γ) / b', b / b', div_pos hb₀ hb₀', smul_right_injective Space hb₀'.ne' ?_⟩
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hb₀'.ne']
    linear_combination (norm := module) e - e'
  obtain ⟨α₁, β₁, hβ₁, hn₁⟩ := page (mem_sidesAlong_self _) (mem_sidesAlong_self _) m₁
  obtain ⟨α₂, β₂, hβ₂, hn₂⟩ := page hs₂ hσ₂ m₂
  have hne' : σ₁ ≠ σ₂ := by
    rintro rfl
    refine hβ₁.ne' (h.left.halfPlanes_meet (mem_sidesAlong_self s₁) hs₂
      (fun e => hne (congrArg Prod.fst e)) hη₁ (a₁ := α₁) (a₂ := α₂) hβ₁.le hβ₂.le ?_)
    rw [← hxdef, ← hD, ← hn₁, ← hn₂]
  have htσ : tail F'.vertex σ₂ = head F'.vertex σ₁ ∧ head F'.vertex σ₂ = tail F'.vertex σ₁ := by
    have h2 : 2 ≤ (sidesAlong F'.vertex σ₁).card :=
      Finset.one_lt_card.2 ⟨σ₁, mem_sidesAlong_self _, σ₂, hσ₂, hne'⟩
    have h3 : (sidesAlong F'.vertex σ₁).card ≠ 3 := fun e => hb' ⟨σ₁, φ₁, hφ₁, hxσ, e⟩
    have h4 := F'.sides_le σ₁
    have he := (Finset.mem_filter.1 hσ₂).2
    have e := F'.regular_opposite σ₁ σ₂ hne' he
      (show (sidesAlong F'.vertex σ₁).card = 2 by omega)
    refine ⟨e, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨e1, -⟩ | ⟨-, e2⟩
    · exact absurd (e.symm.trans e1) fun e => h.right.edge_ne_zero σ₁ (sub_eq_zero.2 e)
    · exact e2
  have u1 : ∀ w, turnOf F'.vertex σ₁.1 w = γ * β₁ * turnOf F.vertex s₁.1 w := fun w => by
    rw [turnOf_side σ₁ φ₁ w, hxσ, ← hD', hγ, hn₁, t1]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have u2 : ∀ w, turnOf F'.vertex σ₂.1 w = γ * β₂ * turnOf F.vertex s₂.1 w := fun w => by
    rw [turnOf_side σ₂ φ₂ w, hxσ₂, htσ.1, htσ.2, ← neg_sub, ← hD', hγ, hn₂, t2]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_neg, Prod.snd_neg]
    ring
  obtain ⟨w₁, hw₁⟩ := h.left.exists_turnOf_ne_zero s₁.1
  obtain ⟨w₂, hw₂⟩ := h.left.exists_turnOf_ne_zero s₂.1
  rw [mul_right_cancel₀ hw₁ ((hc₁ w₁).symm.trans (u1 w₁)),
    mul_right_cancel₀ hw₂ ((hc₂ w₂).symm.trans (u2 w₂)), mul_pos_iff_of_pos_right hβ₁,
    mul_pos_iff_of_pos_right hβ₂]

/-- **One triangle.**  All triangles that share inner points with a triangle lie in one facet and
are turned alike against it or all not. -/
theorem facet_eq_of_meets {t : Fin F.numTriangles} {t₁' t₂' : Fin F'.numTriangles}
    (m₁ : Meets F.vertex F'.vertex t t₁') (m₂ : Meets F.vertex F'.vertex t t₂') :
    F'.facet t₁' = F'.facet t₂' ∧
      (SameTurn F.vertex F'.vertex t t₁' ↔ SameTurn F.vertex F'.vertex t t₂') := by
  classical
  have pick : ∀ {t' : Fin F'.numTriangles}, Meets F.vertex F'.vertex t t' → ∀ P : Finset Space,
      ∃ y ∈ inner F.vertex t ∩ inner F'.vertex t', y ∉ P := by
    rintro t' m P
    obtain ⟨x, hx, hx'⟩ := m
    have hc : coneAt F.vertex x = coneAt F'.vertex x := by rw [coneAt, coneAt, h.eq]
    rw [h.left.coneAt_inner hx, h.right.coneAt_inner hx'] at hc
    have hu : ∃ a b : ℝ, F.vertex t 1 - F.vertex t 0 =
        a • (F'.vertex t' 1 - F'.vertex t' 0) + b • (F'.vertex t' 2 - F'.vertex t' 0) :=
      (Set.ext_iff.1 hc _).1 ⟨1, 0, by simp⟩
    have hev := (IsSpatial.eventually_mem_inner hx (v := F.vertex t 1 - F.vertex t 0)
      ⟨1, 0, by simp⟩).and (IsSpatial.eventually_mem_inner hx' hu)
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    by_contra hall
    push Not at hall
    exact Ioo_infinite (mem_Ioi.1 hδ) ((P.finite_toSet.preimage
      ((add_right_injective x).comp (smul_left_injective ℝ (sub_ne_zero.2
        ((h.left.vertex_injective t).ne (by decide : (1 : Fin 3) ≠ 0))))).injOn).subset
          fun r hr => hall _ ⟨(hsub hr).1, (hsub hr).2⟩)
  obtain ⟨x₁, ⟨hx₁, hx₁'⟩, hv₁⟩ := pick m₁ (points F'.vertex)
  obtain ⟨x₂, ⟨hx₂, hx₂'⟩, hv₂⟩ := pick m₂ (insert x₁ (points F'.vertex))
  -- a segment that avoids the vertices of the second foam
  obtain ⟨y, ⟨hy, hy'⟩, hseg⟩ : ∃ y ∈ inner F.vertex t ∩ inner F'.vertex t₂',
      ∀ z ∈ segment ℝ x₁ y, z ∉ points F'.vertex := by
    have hc : coneAt F.vertex x₂ = coneAt F'.vertex x₂ := by rw [coneAt, coneAt, h.eq]
    rw [h.left.coneAt_inner hx₂, h.right.coneAt_inner hx₂'] at hc
    obtain ⟨e, he, hpar⟩ : ∃ e, (∃ a b : ℝ, e = a • (F.vertex t 1 - F.vertex t 0) +
        b • (F.vertex t 2 - F.vertex t 0)) ∧ ∀ p q : ℝ, p • (x₂ - x₁) + q • e = 0 → q = 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨p, q, e1, hq⟩ := hno _ ⟨1, 0, rfl⟩
      obtain ⟨p', q', e2, hq'⟩ := hno _ ⟨0, 1, rfl⟩
      obtain ⟨w, hw⟩ := h.left.exists_turnOf_ne_zero t
      refine hw ?_
      have k1 : F.vertex t 1 - F.vertex t 0 = (-p / q) • (x₂ - x₁) := by
        refine smul_right_injective Space hq ?_
        simp only [smul_smul, mul_div_cancel₀ _ hq]
        linear_combination (norm := module) e1
      have k2 : F.vertex t 2 - F.vertex t 0 = (-p' / q') • (x₂ - x₁) := by
        refine smul_right_injective Space hq' ?_
        simp only [smul_smul, mul_div_cancel₀ _ hq']
        linear_combination (norm := module) e2
      rw [turnOf, k1, k2]
      simp [det3]
      ring
    have hev := (IsSpatial.eventually_mem_inner hx₂ he).and
      (IsSpatial.eventually_mem_inner hx₂' (hc ▸ he : e ∈ {v | ∃ a b : ℝ,
        v = a • (F'.vertex t₂' 1 - F'.vertex t₂' 0) + b • (F'.vertex t₂' 2 - F'.vertex t₂' 0)}))
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    by_contra hall
    push Not at hall
    choose! z hz hzP using fun r (hr : r ∈ Ioo 0 δ) => hall (x₂ + r • e) (hsub hr)
    refine Ioo_infinite (mem_Ioi.1 hδ) (((points F'.vertex).finite_toSet.subset
      (image_subset_iff.2 fun r hr => hzP r hr)).of_finite_image fun r hr r' hr' hzz => ?_)
    obtain ⟨c, -, hce⟩ := segment_eq_image' ℝ x₁ (x₂ + r • e) ▸ hz r hr
    obtain ⟨c', -, hce'⟩ := segment_eq_image' ℝ x₁ (x₂ + r' • e) ▸ hz r' hr'
    simp only at hce hce'
    have e3 : (c - c') • (x₂ - x₁) + (c * r - c' * r') • e = 0 := by
      linear_combination (norm := module) hce - hce' + hzz
    have hq := hpar _ _ e3
    rw [hq, zero_smul, add_zero, smul_eq_zero] at e3
    obtain rfl : c = c' := sub_eq_zero.1 (e3.resolve_right fun h1 =>
      hv₂ (Finset.mem_insert.2 (Or.inl (sub_eq_zero.1 h1))))
    rcases eq_or_ne c 0 with rfl | hc0
    · simp only [zero_smul, add_zero] at hce
      exact absurd (hce ▸ hzP r hr) hv₁
    · exact mul_left_cancel₀ hc0 (sub_eq_zero.1 hq)
  -- along it facet and turn stay
  let S := segment ℝ x₁ y
  have hin : ∀ z ∈ S, z ∈ inner F.vertex t := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    obtain ⟨u, hu, hu1, rfl⟩ := hx₁
    obtain ⟨v, hv, hv1, rfl⟩ := hy
    refine ⟨a • u + b • v, fun k => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; simp [hab, hv k]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu k)) (mul_nonneg hb (hv k).le)
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, hv1, hab]
    · simp [comb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  let Q : S → Prop := fun z => ∀ t', (z : Space) ∈ convexHull ℝ (range (F'.vertex t')) →
    F'.facet t' = F'.facet t₁' ∧
      (SameTurn F.vertex F'.vertex t t₁' ↔ SameTurn F.vertex F'.vertex t t')
  have uniform : ∀ z : S, ∀ t' t'', (z : Space) ∈ convexHull ℝ (range (F'.vertex t')) →
      (z : Space) ∈ convexHull ℝ (range (F'.vertex t'')) → F'.facet t' = F'.facet t'' ∧
        (SameTurn F.vertex F'.vertex t t' ↔ SameTurn F.vertex F'.vertex t t'') := by
    intro z t' t'' h1 h2
    have hi := hin z z.2
    have hvz := hseg z z.2
    exact ⟨facet_eq_at h.right hvz (h.not_binding_of_inner hi) h1 h2,
      h.sameTurn_iff_at (h.left.inner_not_vertex hi) (h.left.inner_not_binding hi) hvz
        (h.not_binding_of_inner hi) (inner_subset_hull t hi) (inner_subset_hull t hi) h1 h2
        (h.left.meets_of_mem h.right h.eq hi hvz h1) (h.left.meets_of_mem h.right h.eq hi hvz h2)⟩
  have hloc : IsLocallyConstant Q := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_mem_hull (V := F'.vertex) (z : Space))] with w hw
    obtain ⟨tw, htw⟩ := h.exists_mem_of_inner (hin w w.2)
    refine propext ⟨fun hQ t' ht' => ?_, fun hQ t' ht' => hQ t' (hw t' ht')⟩
    obtain ⟨e1, e2⟩ := uniform z tw t' (hw tw htw) ht'
    obtain ⟨e3, e4⟩ := hQ tw htw
    exact ⟨e1.symm.trans e3, e4.trans e2⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace (convex_segment x₁ y).isPreconnected
  have hQ : Q ⟨y, right_mem_segment ℝ _ _⟩ := by
    rw [hloc.apply_eq_of_preconnectedSpace _ ⟨x₁, left_mem_segment ℝ _ _⟩]
    intro t' ht'
    obtain rfl : t' = t₁' := h.right.inner_inj hx₁' ht'
    exact ⟨rfl, Iff.rfl⟩
  obtain ⟨e1, e2⟩ := hQ t₂' (inner_subset_hull _ hy')
  exact ⟨e1.symm, e2⟩

/-- **Neighbours.**  Across a regular edge facet and turn are kept. -/
theorem facet_eq_of_regularAdj {t₁ t₂ : Fin F.numTriangles} (hadj : RegularAdj F.vertex t₁ t₂)
    {t₁' t₂' : Fin F'.numTriangles} (m₁ : Meets F.vertex F'.vertex t₁ t₁')
    (m₂ : Meets F.vertex F'.vertex t₂ t₂') :
    F'.facet t₁' = F'.facet t₂' ∧
      (SameTurn F.vertex F'.vertex t₁ t₁' ↔ SameTurn F.vertex F'.vertex t₂ t₂') := by
  classical
  obtain ⟨-, k, k', he, hreg⟩ := hadj
  obtain ⟨θ, hθ, hP⟩ := exists_param_not_mem h.left (t₁, k) (points F.vertex ∪ points F'.vertex)
  rw [Finset.mem_union, not_or] at hP
  set x := tail F.vertex (t₁, k) + θ • (head F.vertex (t₁, k) - tail F.vertex (t₁, k)) with hx
  have hb : ¬ IsBindingPoint F.vertex x := by
    rintro ⟨s, φ, hφ, e, hs⟩
    have hall : ∀ i ∈ sidesAlong F.vertex s, ∃ j ∈ sidesAlong F.vertex (t₁, k), j.1 = i.1 :=
      fun i hi => h.left.exists_side_of_mem hθ (by
        rw [← hx, ← e]; exact IsSpatial.mem_hull_of_mem_sidesAlong hi ⟨hφ.1.le, hφ.2.le⟩)
    choose! g hg hg1 using hall
    have : (sidesAlong F.vertex s).card ≤ (sidesAlong F.vertex (t₁, k)).card :=
      Finset.card_le_card_of_injOn g hg fun i hi j hj hij => h.left.side_ext
        ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
        (by rw [← hg1 i hi, ← hg1 j hj, hij])
    rw [show (sidesAlong F.vertex s).card = 3 from hs,
      show (sidesAlong F.vertex (t₁, k)).card = 2 from hreg] at this
    omega
  have hb' : ¬ IsBindingPoint F'.vertex x := fun hb' => hb (h.symm.binding_imp hP.1 hb')
  have near : ∀ {i : Fin F.numTriangles × Fin 3} {j : Fin F'.numTriangles},
      i ∈ sidesAlong F.vertex (t₁, k) → Meets F.vertex F'.vertex i.1 j →
      ∃ j', x ∈ convexHull ℝ (range (F'.vertex j')) ∧ Meets F.vertex F'.vertex i.1 j' ∧
        F'.facet j = F'.facet j' ∧
        (SameTurn F.vertex F'.vertex i.1 j ↔ SameTurn F.vertex F'.vertex i.1 j') := by
    intro i j hi m
    obtain ⟨y, hy, hyP, hnear⟩ := exists_near_inner h.left F'.vertex (points F'.vertex) hi hθ
    obtain ⟨j', hj'⟩ := h.exists_mem_of_inner hy
    have m' := h.left.meets_of_mem h.right h.eq hy hyP hj'
    exact ⟨j', hnear j' hj', m', h.facet_eq_of_meets m m'⟩
  have hi₂ : (t₂, k') ∈ sidesAlong F.vertex (t₁, k) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, he.symm⟩
  obtain ⟨j₁, hj₁, n₁, f₁, g₁⟩ := near (mem_sidesAlong_self (t₁, k)) m₁
  obtain ⟨j₂, hj₂, n₂, f₂, g₂⟩ := near hi₂ m₂
  exact ⟨f₁.trans ((facet_eq_at h.right hP.2 hb' hj₁ hj₂).trans f₂.symm),
    g₁.trans ((h.sameTurn_iff_at hP.1 hb hP.2 hb'
      (IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self (t₁, k)) ⟨hθ.1.le, hθ.2.le⟩)
      (IsSpatial.mem_hull_of_mem_sidesAlong hi₂ ⟨hθ.1.le, hθ.2.le⟩) hj₁ hj₂ n₁ n₂).trans g₂.symm)⟩

/-- A triangle of the other foam that shares inner points with the given one. -/
noncomputable def partner (t : Fin F.numTriangles) : Fin F'.numTriangles :=
  (h.exists_meets t).choose

theorem meets_partner (t : Fin F.numTriangles) : Meets F.vertex F'.vertex t (h.partner t) :=
  (h.exists_meets t).choose_spec

/-- The facet of the other foam with the same points. -/
noncomputable def facetMap : Facet F.vertex → Facet F'.vertex :=
  Quot.lift (fun t => F'.facet (h.partner t)) fun t₁ t₂ hadj =>
    (h.facet_eq_of_regularAdj hadj (h.meets_partner t₁) (h.meets_partner t₂)).1

theorem facetMap_facet {t : Fin F.numTriangles} {t' : Fin F'.numTriangles}
    (m : Meets F.vertex F'.vertex t t') : h.facetMap (F.facet t) = F'.facet t' :=
  (h.facet_eq_of_meets (h.meets_partner t) m).1

/-- **Facets correspond.** -/
noncomputable def facetEquiv : Facet F.vertex ≃ Facet F'.vertex where
  toFun := h.facetMap
  invFun := h.symm.facetMap
  left_inv f := by
    induction f using Quot.ind with
    | _ t =>
      exact (congrArg h.symm.facetMap (h.facetMap_facet (h.meets_partner t))).trans
        (h.symm.facetMap_facet (h.meets_partner t).symm)
  right_inv f := by
    induction f using Quot.ind with
    | _ t =>
      exact (congrArg h.facetMap (h.symm.facetMap_facet (h.symm.meets_partner t))).trans
        (h.facetMap_facet (h.symm.meets_partner t).symm)

theorem facetEquiv_facet {t : Fin F.numTriangles} {t' : Fin F'.numTriangles}
    (m : Meets F.vertex F'.vertex t t') : h.facetEquiv (F.facet t) = F'.facet t' :=
  h.facetMap_facet m

/-- **Turns are facet by facet.**  If two pairs of triangles that share inner points lie in one
facet, both are turned alike or both not. -/
theorem sameTurn_iff_of_facet {t₁ t₂ : Fin F.numTriangles} (hf : F.facet t₁ = F.facet t₂)
    {t₁' t₂' : Fin F'.numTriangles} (m₁ : Meets F.vertex F'.vertex t₁ t₁')
    (m₂ : Meets F.vertex F'.vertex t₂ t₂') :
    SameTurn F.vertex F'.vertex t₁ t₁' ↔ SameTurn F.vertex F'.vertex t₂ t₂' := by
  have key : ∀ {a b}, Relation.EqvGen (RegularAdj F.vertex) a b →
      (SameTurn F.vertex F'.vertex a (h.partner a) ↔ SameTurn F.vertex F'.vertex b (h.partner b)) :=
    fun hg => by
      induction hg with
      | rel a b hab =>
        exact (h.facet_eq_of_regularAdj hab (h.meets_partner a) (h.meets_partner b)).2
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ((h.facet_eq_of_meets m₁ (h.meets_partner t₁)).2.trans (key (Quot.eqvGen_exact hf))).trans
    (h.facet_eq_of_meets (h.meets_partner t₂) m₂).2

end SamePolyhedron

end FloerLinks.Trace
