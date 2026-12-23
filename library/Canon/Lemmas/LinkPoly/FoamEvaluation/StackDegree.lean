/-
The degree of stacked foams.
-/
import Canon.LinkPoly.FoamEvaluation.Stack
import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeStar

/-!
# The degree of stacked foams

In a collar the weight of a vertex over a point `p` of the web is half the sum of `T (N - T)` over
the segments of thickness `T` at `p`, so the weights over a web cancel and the degree of a stack is
the sum of the degrees.

* `GlFoam.Foam.two_mul_starWeight`: the weight of the end of an upright edge of a collar.
* `GlFoam.FoamBetween.stack_degree`: the degree is additive under stacking.
-/

namespace GlFoam

open Triangulation

/-- The weight `T (N - T)` of a thickness. -/
def facetWeight (N T : ℕ) : ℤ := (T : ℤ) * ((N : ℤ) - T)

namespace Foam

section

variable {α : Type} [DecidableEq α] (F : Foam α) (N : ℕ)

/-- The weight of a set of triangles is that of its greatest thickness. -/
theorem topWeight_eq (A : Finset (Fin F.numTriangles)) :
    F.topWeight N A = facetWeight N (A.sup fun t => F.thickness (F.facet t)) := rfl

open scoped Classical in
/-- The weight of the edge of a side, over the sides along it. -/
theorem edgeWeight_edge (s : F.Side) :
    F.edgeWeight N (edge F.vertex s) = F.topWeight N ((sidesAlong F.vertex s).image Prod.fst) +
      ∑ x ∈ (sidesAlong F.vertex s).filter (IsThick F.vertex F.prev), F.thinProduct x := by
  simp only [Foam.edgeWeight, sidesAlong, Finset.filter_filter]

open scoped Classical in
/-- The weight of a vertex, over the triangles and the thick sides at it. -/
theorem vertexWeight_eq (v : α) :
    F.vertexWeight N v = F.topWeight N (F.starTriangles v) +
      (∑ s ∈ F.thickAt v, F.thinProduct s) / max 1 (min 2 ((F.thickAt v).card : ℤ)) := by
  simp only [Foam.vertexWeight, Foam.starTriangles, Foam.thickAt]

end

variable {E : Type} [Fintype E] [Nonempty E] {F : Foam ((ℝ × ℝ) × ℝ)} {v tip : (ℝ × ℝ) × ℝ}
  {mid far : E → (ℝ × ℝ) × ℝ} {top side : E → Fin F.numTriangles} {th : E → ℕ}

open scoped Classical in
/-- At the outer end `v` of an upright edge of a collar over two or three segments, of thicknesses
`th`, there is one thick side if there are three segments and none if there are two, and twice the
weight there is the sum of the weights of the segments. -/
theorem two_mul_starWeight (h : IsCollarStar F.vertex v tip mid far top side)
    (hE : Fintype.card E = 2 ∨ Fintype.card E = 3) (hmf : ∀ e e', mid e ≠ far e')
    (hff : Function.Injective far) (hfv : ∀ e, far e ≠ v)
    (htop : ∀ e, F.thickness (F.facet (top e)) = th e)
    (hside : ∀ e, F.thickness (F.facet (side e)) = th e) (N : ℕ) :
    (F.starTriangles v).sup (fun t => F.thickness (F.facet t)) = Finset.univ.sup th ∧
      (F.thickAt v).card = Fintype.card E - 2 ∧
      2 * (facetWeight N (Finset.univ.sup th) + ∑ s ∈ F.thickAt v, F.thinProduct s) =
        ∑ e, facetWeight N (th e) := by
  have hstar : F.starTriangles v = Finset.univ.image top ∪ Finset.univ.image side := by
    ext t
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Foam.mem_starTriangles]
    constructor
    · intro ht
      obtain ⟨e, rfl | rfl⟩ := h.exhaust t ht
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr ⟨e, rfl⟩
    · rintro (⟨e, rfl⟩ | ⟨e, rfl⟩)
      · show v ∈ Set.range (F.vertex (top e))
        simp [h.range_top]
      · show v ∈ Set.range (F.vertex (side e))
        simp [h.range_side]
  have hsup : (F.starTriangles v).sup (fun t => F.thickness (F.facet t)) = Finset.univ.sup th := by
    rw [hstar, Finset.sup_union, Finset.sup_image, Finset.sup_image]
    simp [Function.comp_def, htop, hside]
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨d, -, -, hd⟩ := exists_dart (vertex := F.vertex) ((h.both_iff (side e₀)).2 ⟨e₀, rfl⟩).1
    ((h.both_iff (side e₀)).2 ⟨e₀, rfl⟩).2 h.tip_ne.1.symm
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, edge F.vertex s₀ = s(v, tip) := ⟨d.1, hd⟩
  set S := sidesAlong F.vertex s₀ with hS
  have hSfst : S.image Prod.fst = Finset.univ.image side := by
    ext t
    simp only [hS, Finset.mem_image, Finset.mem_univ, true_and, Foam.mem_sidesAlong]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨e, he⟩ := (h.both_iff _).1 (mem_range_of_edge (hs.trans hs₀))
      exact ⟨e, he.symm⟩
    · rintro ⟨e, rfl⟩
      obtain ⟨h1, h2⟩ := (h.both_iff (side e)).2 ⟨e, rfl⟩
      obtain ⟨k, hk⟩ := exists_side h1 h2 h.tip_ne.1.symm
      exact ⟨(side e, k), hk.trans hs₀.symm, rfl⟩
  have hinj : Set.InjOn Prod.fst (S : Set F.Side) := fun s hs s' hs' e =>
    Foam.eq_of_edge_eq e ((Foam.mem_sidesAlong.1 hs).trans (Foam.mem_sidesAlong.1 hs').symm)
  have hcard : S.card = Fintype.card E := by
    rw [← Finset.card_image_of_injOn hinj, hSfst, Finset.card_image_of_injective _ h.side_injective,
      Finset.card_univ]
  have hsum : ∑ e, facetWeight N (th e) =
      ∑ s ∈ S, facetWeight N (F.thickness (F.facet s.1)) := by
    rw [← Finset.sum_image (f := fun t => facetWeight N (F.thickness (F.facet t))) hinj, hSfst,
      Finset.sum_image fun _ _ _ _ e => h.side_injective e]
    simp [hside]
  have hS' : Finset.univ.sup th = S.sup fun s => F.thickness (F.facet s.1) := by
    have e1 : (S.image Prod.fst).sup (fun t => F.thickness (F.facet t)) =
        S.sup fun s => F.thickness (F.facet s.1) := Finset.sup_image _ _ _
    rw [← e1, hSfst, Finset.sup_image]
    simp [Function.comp_def, hside]
  have hthick : F.thickAt v = S.filter (IsThick F.vertex F.prev) := by
    ext s
    simp only [Foam.mem_thickAt, Finset.mem_filter, hS, Foam.mem_sidesAlong]
    refine ⟨fun ⟨hv, hs⟩ => ⟨?_, hs⟩, fun ⟨he, hs⟩ => ⟨by rw [he, hs₀]; simp, hs⟩⟩
    obtain ⟨x, hx⟩ : ∃ x, edge F.vertex s = s(v, x) := hv
    have h3 : 3 = Nat.card {t // v ∈ Set.range (F.vertex t) ∧ x ∈ Set.range (F.vertex t)} := by
      rw [← card_sidesAlong_eq F.vertex_injective hx]
      exact hs.1.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h3
    have hne : x ≠ v := fun e => by
      rcases Sym2.eq_iff.1 hx with ⟨a, b⟩ | ⟨a, b⟩
      · exact Foam.tail_ne_head s (a.trans (e.symm.trans b.symm))
      · exact Foam.tail_ne_head s (a.trans (e.trans b.symm))
    have small : ∀ A : Finset (Fin F.numTriangles), A.card ≤ 2 →
        (∀ t, v ∈ Set.range (F.vertex t) → x ∈ Set.range (F.vertex t) → t ∈ A) → False := by
      intro A hA hmem
      have := h3.trans_le (Finset.card_le_card fun t ht => hmem t (Finset.mem_filter.1 ht).2.1
        (Finset.mem_filter.1 ht).2.2)
      omega
    obtain ⟨hv', hx'⟩ := mem_range_of_edge hx
    obtain ⟨e, he | he⟩ := h.exhaust _ hv' <;> rw [he] at hx'
    · rw [h.range_top] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact absurd rfl hne
      · refine (small {top e, side e} Finset.card_le_two fun t ht ht' => ?_).elim
        obtain ⟨a, rfl | rfl⟩ := h.exhaust t ht
        · rw [h.range_top] at ht'
          rcases ht' with h' | h' | h'
          · exact absurd h' hne
          · simp [h.mid_injective h']
          · exact absurd h' (hmf e a)
        · rw [h.range_side] at ht'
          rcases ht' with h' | h' | h'
          · exact absurd h' hne
          · simp [h.mid_injective h']
          · exact absurd h' (h.mid_ne e).2
      · refine (small {top e} (by simp) fun t ht ht' => ?_).elim
        obtain ⟨a, rfl | rfl⟩ := h.exhaust t ht
        · rw [h.range_top] at ht'
          rcases ht' with h' | h' | h'
          · exact absurd h' (hfv e)
          · exact absurd h'.symm (hmf a e)
          · simp [hff h']
        · rw [h.range_side] at ht'
          rcases ht' with h' | h' | h'
          · exact absurd h' (hfv e)
          · exact absurd h'.symm (hmf a e)
          · exact absurd h'.symm (h.tip_ne.2 e)
    · rw [h.range_side] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact absurd rfl hne
      · refine (small {top e, side e} Finset.card_le_two fun t ht ht' => ?_).elim
        obtain ⟨a, rfl | rfl⟩ := h.exhaust t ht
        · rw [h.range_top] at ht'
          rcases ht' with h' | h' | h'
          · exact absurd h' hne
          · simp [h.mid_injective h']
          · exact absurd h' (hmf e a)
        · rw [h.range_side] at ht'
          rcases ht' with h' | h' | h'
          · exact absurd h' hne
          · simp [h.mid_injective h']
          · exact absurd h' (h.mid_ne e).2
      · exact hx.trans hs₀.symm
  refine ⟨hsup, ?_⟩
  rw [hthick, hsum, hS']
  rcases hE with hE | hE
  · have hreg : Triangulation.IsRegular F.vertex s₀ := hcard.trans hE
    have hf : S.filter (IsThick F.vertex F.prev) = ∅ := by
      refine Finset.filter_false_of_mem fun s hs hth => ?_
      have h3 : (sidesAlong F.vertex s).card = 3 := hth.1
      rw [Foam.sidesAlong_congr (Foam.mem_sidesAlong.1 hs)] at h3
      have h2 : (sidesAlong F.vertex s₀).card = 2 := hreg
      omega
    have hlab : ∀ s ∈ S, F.thickness (F.facet s.1) = F.thickness (F.facet s₀.1) := fun s hs => by
      rw [Foam.facet_eq_of_regular hreg (Foam.mem_sidesAlong.1 hs)]
    have hc : (S.card : ℤ) = 2 := by omega
    refine ⟨by rw [hf, hE]; rfl, ?_⟩
    rw [hf, Finset.sum_empty, add_zero, Finset.sum_congr rfl fun s hs => by rw [hlab s hs],
      Finset.sum_const, nsmul_eq_mul, hc, Finset.sup_congr rfl hlab,
      Finset.sup_const ⟨s₀, Foam.mem_sidesAlong_self s₀⟩]
  · have hb : IsBinding F.vertex s₀ := hcard.trans hE
    obtain ⟨t, ⟨ht, hte⟩, hu⟩ := Foam.existsUnique_thick hb
    obtain ⟨n1, n2, n3, hall⟩ := Foam.sidesAlong_of_binding ht.1
    have hSt : S = {t, F.prev t, F.prev (F.prev t)} := by
      rw [hS, ← Foam.sidesAlong_congr hte]
      exact hall
    have hf : S.filter (IsThick F.vertex F.prev) = {t} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton, hS, Foam.mem_sidesAlong]
      exact ⟨fun hs => hu s ⟨hs.2, hs.1⟩, fun hs => hs ▸ ⟨hte, ht⟩⟩
    refine ⟨by rw [hf, hE]; rfl, ?_⟩
    have hl : F.thickness (F.facet t.1) =
        F.thickness (F.facet (F.prev t).1) + F.thickness (F.facet (F.prev (F.prev t)).1) :=
      F.flow t ht
    rw [hf, Finset.sum_singleton, hSt,
      Finset.sum_insert (by simp [n1.symm, n2.symm]),
      Finset.sum_insert (by simp [n3.symm]), Finset.sum_singleton, Finset.sup_insert,
      Finset.sup_insert, Finset.sup_singleton]
    rw [max_eq_left (show F.thickness (F.facet (F.prev t).1) ⊔
      F.thickness (F.facet (F.prev (F.prev t)).1) ≤ F.thickness (F.facet t.1) from
        max_le (by omega) (by omega))]
    simp only [facetWeight, Foam.thinProduct]
    rw [hl]
    push_cast
    ring

end Foam

/-- A collar star over a point of a web, with the thicknesses of the segments there. -/
theorem exists_collarWeight {F : Foam ((ℝ × ℝ) × ℝ)} {Γ : PlaneWeb}
    (fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles) (a b : Fin Γ.numEdges → ℝ × ℝ)
    (hab : ∀ e, (a e = Γ.tail e ∧ b e = Γ.head e) ∨ (a e = Γ.head e ∧ b e = Γ.tail e))
    {z z' : ℝ} (hz : z ≠ z')
    (hfan : ∀ e j, F.thickness (F.facet (fan (e, j))) = Γ.thickness e ∧
      ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (a e) (b e) z z' j k)
    (hcover : ∀ t k, (F.vertex t k).2 = z → t ∈ Set.range fan) (N : ℕ) (p : ℝ × ℝ)
    [Fintype (Γ.SegmentsAt p)] (hp : Nonempty (Γ.SegmentsAt p)) :
    (F.starTriangles (p, z)).sup (fun t => F.thickness (F.facet t)) =
        Finset.univ.sup (fun e : Γ.SegmentsAt p => Γ.thickness e.1) ∧
      (F.thickAt (p, z)).card = Fintype.card (Γ.SegmentsAt p) - 2 ∧
      2 * (facetWeight N (Finset.univ.sup fun e : Γ.SegmentsAt p => Γ.thickness e.1) +
          ∑ s ∈ F.thickAt (p, z), F.thinProduct s) =
        ∑ e : Γ.SegmentsAt p, facetWeight N (Γ.thickness e.1) := by
  obtain ⟨top, side, h⟩ := exists_isCollarStar fan a b hab hz (fun e j => (hfan e j).2) hcover p
  have hz2 : (z + z') / 2 ≠ z ∧ (z + z') / 2 ≠ z' :=
    ⟨fun e => hz (by linarith), fun e => hz (by linarith)⟩
  have label : ∀ t e, (p, z) ∈ Set.range (F.vertex t) →
      (Γ.segmentMiddle e, (z + z') / 2) ∈ Set.range (F.vertex t) →
      F.thickness (F.facet t) = Γ.thickness e := by
    rintro t e ⟨k, hk⟩ ⟨m, hm⟩
    obtain ⟨⟨e', j⟩, rfl⟩ := hcover t k (by rw [hk])
    obtain ⟨hth, r, hr⟩ := hfan e' j
    have hm' := hr (m - r)
    rw [sub_add_cancel, hm] at hm'
    rw [hth]
    congr 1
    refine (Γ.segmentMiddle_injective ?_).symm
    have h2 := congrArg Prod.snd hm'
    have h1 := congrArg Prod.fst hm'
    rcases hab e' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at h1 h2 <;>
      revert h1 h2 <;> generalize m - r = i <;> fin_cases j <;> fin_cases i <;>
      simp [collarFan, hz2.1, hz2.2, PlaneWeb.segmentMiddle, add_comm]
  refine Foam.two_mul_starWeight h (Γ.card_segmentsAt hp) (fun e e' he => hz2.1 ?_)
    (fun e e' he => Γ.farEnd_injective (congrArg Prod.fst he))
    (fun e he => Γ.farEnd_ne e (congrArg Prod.fst he)) (fun e => ?_) (fun e => ?_) N
  · exact congrArg Prod.snd he
  · exact label _ _ (by simp [h.range_top]) (by simp [h.range_top])
  · exact label _ _ (by simp [h.range_side]) (by simp [h.range_side])

namespace Foam

variable {α β : Type} [DecidableEq α] [DecidableEq β] {F : Foam α} {F' : Foam β}
  {ι : Fin F.numTriangles → Fin F'.numTriangles} {φ : α → β}

section Transport

variable (h : IsTransport F.vertex F.prev F'.vertex F'.prev ι φ)
  (hlab : ∀ t, F'.thickness (F'.facet (ι t)) = F.thickness (F.facet t))

include h in
/-- The thick sides are mapped, if the bindings are. -/
theorem isThick_map (hb : ∀ s : F.Side, IsBinding F'.vertex (ι s.1, s.2) ↔ IsBinding F.vertex s)
    (s : F.Side) : IsThick F'.vertex F'.prev (ι s.1, s.2) ↔ IsThick F.vertex F.prev s := by
  unfold IsThick
  rw [hb, h.next_eq, h.next_eq]
  simp only [tail, h.vertex_eq, h.inj_point.ne_iff]

include h hlab in
/-- The products of thin thicknesses are kept. -/
theorem thinProduct_map (s : F.Side) : F'.thinProduct (ι s.1, s.2) = F.thinProduct s := by
  unfold Foam.thinProduct
  rw [h.next_eq, h.next_eq]
  simp only [hlab]

include h in
/-- The sides are mapped one to one. -/
theorem side_map_injective : Function.Injective fun s : F.Side => (ι s.1, s.2) :=
  fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (h.inj_index e.1) e.2

include h hlab in
/-- An edge whose sides correspond keeps its weight. -/
theorem edgeWeight_map (hb : ∀ s : F.Side, IsBinding F'.vertex (ι s.1, s.2) ↔ IsBinding F.vertex s)
    (N : ℕ) (s : F.Side) (hs : sidesAlong F'.vertex (ι s.1, s.2) =
      (sidesAlong F.vertex s).image fun x => (ι x.1, x.2)) :
    F'.edgeWeight N (edge F'.vertex (ι s.1, s.2)) = F.edgeWeight N (edge F.vertex s) := by
  classical
  rw [edgeWeight_edge, edgeWeight_edge, hs, topWeight_eq, topWeight_eq, Finset.filter_image,
    Finset.sum_image fun _ _ _ _ e => side_map_injective h e]
  simp only [Finset.sup_image, Function.comp_def, hlab, isThick_map h hb, thinProduct_map h hlab]

include h in
/-- The triangles at a point in the image correspond. -/
theorem mem_starTriangles_map (v : α) (t : Fin F.numTriangles) :
    ι t ∈ F'.starTriangles (φ v) ↔ t ∈ F.starTriangles v := by
  simp only [mem_starTriangles, h.vertex_eq, h.inj_point.eq_iff]

include h in
/-- The thick sides at a point in the image correspond. -/
theorem mem_thickAt_map (hb : ∀ s : F.Side, IsBinding F'.vertex (ι s.1, s.2) ↔ IsBinding F.vertex s)
    (v : α) (s : F.Side) : (ι s.1, s.2) ∈ F'.thickAt (φ v) ↔ s ∈ F.thickAt v := by
  simp only [mem_thickAt, isThick_map h hb, h.edge_map, Sym2.mem_map, h.inj_point.eq_iff,
    exists_eq_right]

include h hlab in
/-- A point with its whole star in the image keeps its weight. -/
theorem vertexWeight_map
    (hb : ∀ s : F.Side, IsBinding F'.vertex (ι s.1, s.2) ↔ IsBinding F.vertex s)
    (N : ℕ) {v : α} (hfull : IsFull F'.vertex ι φ v) :
    F'.vertexWeight N (φ v) = F.vertexWeight N v := by
  classical
  have hs : F'.starTriangles (φ v) = (F.starTriangles v).image ι := by
    ext t
    simp only [Finset.mem_image]
    refine ⟨fun ht => ?_, fun ⟨a, ha, e⟩ => e ▸ (mem_starTriangles_map h v a).2 ha⟩
    obtain ⟨a, rfl⟩ := hfull t (mem_starTriangles.1 ht)
    exact ⟨a, (mem_starTriangles_map h v a).1 ht, rfl⟩
  have ht : F'.thickAt (φ v) = (F.thickAt v).image fun x => (ι x.1, x.2) := by
    ext x
    simp only [Finset.mem_image]
    refine ⟨fun hx => ?_, fun ⟨a, ha, e⟩ => e ▸ (mem_thickAt_map h hb v a).2 ha⟩
    obtain ⟨a, ha⟩ := hfull x.1
      (mem_starTriangles.1 (mem_starTriangles_of_mem_edge (mem_thickAt.1 hx).1))
    have e : (ι a, x.2) = x := Prod.ext ha rfl
    exact ⟨(a, x.2), (mem_thickAt_map h hb v (a, x.2)).1 (e.symm ▸ hx), e⟩
  rw [vertexWeight_eq, vertexWeight_eq, hs, ht, topWeight_eq, topWeight_eq,
    Finset.sum_image fun _ _ _ _ e => side_map_injective h e,
    Finset.card_image_of_injective _ (side_map_injective h)]
  simp only [Finset.sup_image, Function.comp_def, hlab, thinProduct_map h hlab]

end Transport

open scoped Classical in
/-- An edge that is no binding and has one thickness weighs as that thickness. -/
theorem edgeWeight_of_not_binding {γ : Type} [DecidableEq γ] (F : Foam γ) (N : ℕ) {s : F.Side}
    {T : ℕ} (hb : ¬ IsBinding F.vertex s)
    (hT : ∀ x ∈ sidesAlong F.vertex s, F.thickness (F.facet x.1) = T) :
    F.edgeWeight N (edge F.vertex s) = facetWeight N T := by
  rw [edgeWeight_edge, topWeight_eq, Finset.sup_image,
      Finset.filter_false_of_mem fun x hx hth => ?_,
    Finset.sum_empty, add_zero]
  · congr 1
    exact (Finset.sup_congr rfl hT).trans (Finset.sup_const ⟨s, mem_sidesAlong_self s⟩ T)
  · refine hb ?_
    have hx := hth.1
    rwa [IsBinding, sidesAlong_congr (mem_sidesAlong.1 ‹x ∈ _›)] at hx

variable {γ : Type} [DecidableEq γ] {G : Foam γ}

/-- The triangles at a common point of two parts that make up a foam. -/
theorem starTriangles_union {ι' : Fin G.numTriangles → Fin F'.numTriangles} {ψ : γ → β}
    (h : IsTransport F.vertex F.prev F'.vertex F'.prev ι φ)
    (h' : IsTransport G.vertex G.prev F'.vertex F'.prev ι' ψ)
    (hb : ∀ s : F.Side, IsBinding F'.vertex (ι s.1, s.2) ↔ IsBinding F.vertex s)
    (hb' : ∀ s : G.Side, IsBinding F'.vertex (ι' s.1, s.2) ↔ IsBinding G.vertex s)
    (hcover : ∀ t, t ∈ Set.range ι ∨ t ∈ Set.range ι') {v : α} {w : γ} (hvw : φ v = ψ w) :
    F'.starTriangles (φ v) = (F.starTriangles v).image ι ∪ (G.starTriangles w).image ι' ∧
      F'.thickAt (φ v) = (F.thickAt v).image (fun x => (ι x.1, x.2)) ∪
        (G.thickAt w).image (fun x => (ι' x.1, x.2)) := by
  constructor
  · ext t
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro ht
      rcases hcover t with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, (mem_starTriangles_map h v a).1 ht, rfl⟩
      · exact Or.inr ⟨a, (mem_starTriangles_map h' w a).1 (hvw ▸ ht), rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact (mem_starTriangles_map h v a).2 ha
      · exact hvw ▸ (mem_starTriangles_map h' w a).2 ha
  · ext ⟨t, k⟩
    simp only [Finset.mem_union, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · intro ht
      rcases hcover t with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, k, (mem_thickAt_map h hb v (a, k)).1 ht, rfl, rfl⟩
      · exact Or.inr ⟨a, k, (mem_thickAt_map h' hb' w (a, k)).1 (hvw ▸ ht), rfl, rfl⟩
    · rintro (⟨a, _, ha, rfl, rfl⟩ | ⟨a, _, ha, rfl, rfl⟩)
      · exact (mem_thickAt_map h hb v (a, _)).2 ha
      · exact hvw ▸ (mem_thickAt_map h' hb' w (a, _)).2 ha

/-- Where two parts meet in a point of which at most one thick side of each part passes, and they
have the same weights there, the foam has that weight too. -/
theorem vertexWeight_union (N : ℕ) {ι' : Fin G.numTriangles → Fin F'.numTriangles} {ψ : γ → β}
    (h : IsTransport F.vertex F.prev F'.vertex F'.prev ι φ)
    (h' : IsTransport G.vertex G.prev F'.vertex F'.prev ι' ψ)
    (hlab : ∀ t, F'.thickness (F'.facet (ι t)) = F.thickness (F.facet t))
    (hlab' : ∀ t, F'.thickness (F'.facet (ι' t)) = G.thickness (G.facet t))
    (hb : ∀ s : F.Side, IsBinding F'.vertex (ι s.1, s.2) ↔ IsBinding F.vertex s)
    (hb' : ∀ s : G.Side, IsBinding F'.vertex (ι' s.1, s.2) ↔ IsBinding G.vertex s)
    (hcover : ∀ t, t ∈ Set.range ι ∨ t ∈ Set.range ι') (hdisj : ∀ a b, ι a ≠ ι' b)
    {v : α} {w : γ} (hvw : φ v = ψ w)
    (hsup : (G.starTriangles w).sup (fun t => G.thickness (G.facet t)) =
      (F.starTriangles v).sup fun t => F.thickness (F.facet t))
    (hsum : ∑ s ∈ G.thickAt w, G.thinProduct s = ∑ s ∈ F.thickAt v, F.thinProduct s)
    (hcard : (G.thickAt w).card = (F.thickAt v).card) (hone : (F.thickAt v).card ≤ 1) :
    F'.vertexWeight N (φ v) = F.vertexWeight N v := by
  classical
  obtain ⟨hs, ht⟩ := starTriangles_union h h' hb hb' hcover hvw
  have hd : Disjoint ((F.thickAt v).image fun x => (ι x.1, x.2))
      ((G.thickAt w).image fun x => (ι' x.1, x.2)) := by
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    exact hdisj a.1 b.1 (congrArg Prod.fst e).symm
  rw [vertexWeight_eq, vertexWeight_eq, hs, ht, topWeight_eq, topWeight_eq, Finset.sup_union,
    Finset.sum_union hd, Finset.card_union_of_disjoint hd,
    Finset.sum_image fun _ _ _ _ e => side_map_injective h e,
    Finset.sum_image fun _ _ _ _ e => side_map_injective h' e,
    Finset.card_image_of_injective _ (side_map_injective h),
    Finset.card_image_of_injective _ (side_map_injective h')]
  simp only [Finset.sup_image, Function.comp_def, hlab, hlab', thinProduct_map h hlab,
    thinProduct_map h' hlab', hsup, hsum, hcard, sup_idem]
  congr 1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hone with h0 | h0
  · simp [Finset.card_eq_zero.1 h0]
  · rw [h0]
    norm_num
    omega

/-- A foam made of two parts, whose edges, points and triangles keep their weights, has as degree
the sum of theirs, corrected by the weights counted twice. -/
theorem degree_union (N : ℕ) {ι' : Fin G.numTriangles → Fin F'.numTriangles} {ψ : γ → β}
    (h : IsTransport F.vertex F.prev F'.vertex F'.prev ι φ)
    (h' : IsTransport G.vertex G.prev F'.vertex F'.prev ι' ψ)
    (hlab : ∀ t, F'.thickness (F'.facet (ι t)) = F.thickness (F.facet t))
    (hlab' : ∀ t, F'.thickness (F'.facet (ι' t)) = G.thickness (G.facet t))
    (hcover : ∀ t, t ∈ Set.range ι ∨ t ∈ Set.range ι') (hdisj : ∀ a b, ι a ≠ ι' b)
    (he : ∀ s : F.Side, F'.edgeWeight N (edge F'.vertex (ι s.1, s.2)) =
      F.edgeWeight N (edge F.vertex s))
    (he' : ∀ s : G.Side, F'.edgeWeight N (edge F'.vertex (ι' s.1, s.2)) =
      G.edgeWeight N (edge G.vertex s))
    (hv : ∀ v ∈ points F.vertex, F'.vertexWeight N (φ v) = F.vertexWeight N v)
    (hv' : ∀ v ∈ points G.vertex, F'.vertexWeight N (ψ v) = G.vertexWeight N v) :
    F'.degree N + (∑ x ∈ (Finset.univ.image (edge F.vertex)).image (Sym2.map φ) ∩
          (Finset.univ.image (edge G.vertex)).image (Sym2.map ψ), F'.edgeWeight N x -
        ∑ x ∈ (points F.vertex).image φ ∩ (points G.vertex).image ψ, F'.vertexWeight N x) =
      F.degree N + G.degree N := by
  classical
  have hE : Finset.univ.image (edge F'.vertex) =
      (Finset.univ.image (edge F.vertex)).image (Sym2.map φ) ∪
        (Finset.univ.image (edge G.vertex)).image (Sym2.map ψ) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    constructor
    · rintro ⟨⟨t, k⟩, rfl⟩
      rcases hcover t with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨(a, k), (h.edge_map (a, k)).symm⟩
      · exact Or.inr ⟨(a, k), (h'.edge_map (a, k)).symm⟩
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ⟨_, h.edge_map u⟩
      · exact ⟨_, h'.edge_map u⟩
  have hP : points F'.vertex = (points F.vertex).image φ ∪ (points G.vertex).image ψ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, points, Finset.mem_univ, true_and,
      exists_exists_eq_and]
    constructor
    · rintro ⟨⟨t, k⟩, rfl⟩
      rcases hcover t with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨(a, k), (h.vertex_eq a k).symm⟩
      · exact Or.inr ⟨(a, k), (h'.vertex_eq a k).symm⟩
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact ⟨(ι u.1, u.2), h.vertex_eq u.1 u.2⟩
      · exact ⟨(ι' u.1, u.2), h'.vertex_eq u.1 u.2⟩
  have hT : (Finset.univ : Finset (Fin F'.numTriangles)) =
      Finset.univ.image ι ∪ Finset.univ.image ι' := by
    ext t
    simpa using hcover t
  have sT : ∑ t, F'.topWeight N {t} = ∑ t, F.topWeight N {t} + ∑ t, G.topWeight N {t} := by
    rw [hT, Finset.sum_union (by simp [Finset.disjoint_left]; exact fun a b e => hdisj a b e.symm),
      Finset.sum_image fun _ _ _ _ e => h.inj_index e,
      Finset.sum_image fun _ _ _ _ e => h'.inj_index e]
    simp only [topWeight_eq, Finset.sup_singleton, hlab, hlab']
  have sE := Finset.sum_union_inter (f := F'.edgeWeight N)
    (s₁ := (Finset.univ.image (edge F.vertex)).image (Sym2.map φ))
    (s₂ := (Finset.univ.image (edge G.vertex)).image (Sym2.map ψ))
  have sP := Finset.sum_union_inter (f := F'.vertexWeight N)
    (s₁ := (points F.vertex).image φ) (s₂ := (points G.vertex).image ψ)
  rw [← hE, Finset.sum_image fun _ _ _ _ e => Sym2.map.injective h.inj_point e,
    Finset.sum_image (g := Sym2.map ψ) fun _ _ _ _ e => Sym2.map.injective h'.inj_point e] at sE
  rw [← hP, Finset.sum_image fun _ _ _ _ e => h.inj_point e,
    Finset.sum_image (g := ψ) fun _ _ _ _ e => h'.inj_point e, Finset.sum_congr rfl hv,
    Finset.sum_congr rfl hv'] at sP
  have eF : ∑ x ∈ Finset.univ.image (edge F.vertex), F'.edgeWeight N (x.map φ) =
      ∑ x ∈ Finset.univ.image (edge F.vertex), F.edgeWeight N x :=
    Finset.sum_congr rfl fun x hx => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← h.edge_map, he]
  have eG : ∑ x ∈ Finset.univ.image (edge G.vertex), F'.edgeWeight N (x.map ψ) =
      ∑ x ∈ Finset.univ.image (edge G.vertex), G.edgeWeight N x :=
    Finset.sum_congr rfl fun x hx => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← h'.edge_map, he']
  unfold Foam.degree
  linarith

end Foam

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂) (N : ℕ)

/-- The thickness of a triangle of the lower foam in the stack. -/
theorem stack_thickness_castAdd (t : Fin F.numTriangles) :
    (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.castAdd G.numTriangles t)) =
      F.thickness (F.toFoam.facet t) := by
  show F.stackLabel G (Fin.castAdd G.numTriangles t) = _
  simp [stackLabel]

/-- The thickness of a triangle of the upper foam in the stack. -/
theorem stack_thickness_natAdd (t : Fin G.numTriangles) :
    (F.stack G).thickness ((F.stack G).toFoam.facet (Fin.natAdd F.numTriangles t)) =
      G.thickness (G.toFoam.facet t) := by
  show F.stackLabel G (Fin.natAdd F.numTriangles t) = _
  simp [stackLabel]

/-- The weight of an edge of the lower foam in the stack. -/
theorem edgeWeight_lowerSide (u : Fin F.numTriangles × Fin 3) :
    (F.stack G).toFoam.edgeWeight N (edge (F.stack G).toFoam.vertex (F.lowerSide G u)) =
      F.toFoam.edgeWeight N (edge F.vertex u) := by
  rcases F.stackSide_spec G (F.lowerSide G u) with ⟨v, hv, h⟩ | ⟨v, hv, -⟩ |
    ⟨v, w, hv, hb, -, h, -, -, e, he, he'⟩
  · obtain rfl := F.lowerSide_injective G hv
    exact Foam.edgeWeight_map (F.isTransport_lower G) (F.stack_thickness_castAdd G)
      (F.isBinding_lowerSide G) N u h
  · exact absurd hv (F.lowerSide_ne_upperSide G u v)
  · obtain rfl := F.lowerSide_injective G (hv.resolve_right (F.lowerSide_ne_upperSide G u w))
    have hnb : ¬ IsBinding F.vertex u := fun h3 => by
      unfold IsBinding at h3
      unfold IsBoundary at hb
      omega
    rw [(F.stack G).toFoam.edgeWeight_of_not_binding N (s := F.lowerSide G u) (T := Γ₁.thickness e)
      (fun h3 => hnb ((F.isBinding_lowerSide G u).1 h3)) fun x hx => ?_,
      F.toFoam.edgeWeight_of_not_binding N hnb (T := Γ₁.thickness e) fun x hx => ?_]
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hb
      have hu := Foam.mem_sidesAlong_self (F := F.toFoam) u
      rw [hy, Finset.mem_singleton] at hu hx
      rw [hx, ← hu, he]
    · rcases Finset.mem_insert.1 (h ▸ hx : x ∈ ({F.lowerSide G u, F.upperSide G w} : Finset _))
        with rfl | hx'
      · exact (F.stack_thickness_castAdd G u.1).trans he
      · obtain rfl := Finset.mem_singleton.1 hx'
        exact (F.stack_thickness_natAdd G w.1).trans he'

/-- The weight of an edge of the upper foam in the stack. -/
theorem edgeWeight_upperSide (u : Fin G.numTriangles × Fin 3) :
    (F.stack G).toFoam.edgeWeight N (edge (F.stack G).toFoam.vertex (F.upperSide G u)) =
      G.toFoam.edgeWeight N (edge G.vertex u) := by
  rcases F.stackSide_spec G (F.upperSide G u) with ⟨v, hv, -⟩ | ⟨v, hv, h⟩ |
    ⟨w, v, hv, -, hb, h, -, -, e, he, he'⟩
  · exact absurd hv.symm (F.lowerSide_ne_upperSide G v u)
  · obtain rfl := F.upperSide_injective G hv
    exact Foam.edgeWeight_map (F.isTransport_upper G) (F.stack_thickness_natAdd G)
      (F.isBinding_upperSide G) N u h
  · obtain rfl := F.upperSide_injective G
      (hv.resolve_left fun h => F.lowerSide_ne_upperSide G w u h.symm)
    have hnb : ¬ IsBinding G.vertex u := fun h3 => by
      unfold IsBinding at h3
      unfold IsBoundary at hb
      omega
    rw [(F.stack G).toFoam.edgeWeight_of_not_binding N (s := F.upperSide G u) (T := Γ₁.thickness e)
      (fun h3 => hnb ((F.isBinding_upperSide G u).1 h3)) fun x hx => ?_,
      G.toFoam.edgeWeight_of_not_binding N hnb (T := Γ₁.thickness e) fun x hx => ?_]
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hb
      have hu := Foam.mem_sidesAlong_self (F := G.toFoam) u
      rw [hy, Finset.mem_singleton] at hu hx
      rw [hx, ← hu, he']
    · rcases Finset.mem_insert.1 (h ▸ hx : x ∈ ({F.lowerSide G w, F.upperSide G u} : Finset _))
        with rfl | hx'
      · exact (F.stack_thickness_castAdd G w.1).trans he
      · obtain rfl := Finset.mem_singleton.1 hx'
        exact (F.stack_thickness_natAdd G u.1).trans he'

/-- Every triangle of a stack comes from one of the two foams. -/
theorem stack_cover (t : Fin (F.stack G).numTriangles) :
    t ∈ Set.range (Fin.castAdd G.numTriangles) ∨ t ∈ Set.range (Fin.natAdd F.numTriangles) := by
  change Fin (F.numTriangles + G.numTriangles) at t
  induction t using Fin.addCases with
  | left t => exact Or.inl ⟨t, rfl⟩
  | right t => exact Or.inr ⟨t, rfl⟩

/-- A triangle of the lower foam is none of the upper foam. -/
theorem castAdd_ne_natAdd (a : Fin F.numTriangles) (b : Fin G.numTriangles) :
    Fin.castAdd G.numTriangles a ≠ Fin.natAdd F.numTriangles b := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

open scoped Classical in
/-- A point of the middle plane over the web weighs as in either foam, and twice that is the sum of
the weights of the segments there. -/
theorem vertexWeight_middle (p : ℝ × ℝ) [Fintype (Γ₁.SegmentsAt p)]
    (hp : Nonempty (Γ₁.SegmentsAt p)) :
    (F.stack G).toFoam.vertexWeight N (lowerHalf (p, 1)) = F.toFoam.vertexWeight N (p, 1) ∧
      (F.stack G).toFoam.vertexWeight N (upperHalf (p, 0)) = G.toFoam.vertexWeight N (p, 0) ∧
      2 * F.toFoam.vertexWeight N (p, 1) =
        ∑ e : Γ₁.SegmentsAt p, facetWeight N (Γ₁.thickness e.1) := by
  obtain ⟨ε, ⟨hε0, hε1⟩, fanF, hfanF, hcovF⟩ := F.upper_collar
  obtain ⟨δ, ⟨hδ0, hδ1⟩, fanG, hfanG, hcovG⟩ := G.lower_collar
  obtain ⟨sF, cF, eF⟩ := exists_collarWeight fanF Γ₁.tail Γ₁.head (fun _ => Or.inl ⟨rfl, rfl⟩)
    (z := 1) (z' := 1 - ε) (by linarith) hfanF hcovF N p hp
  obtain ⟨sG, cG, eG⟩ := exists_collarWeight fanG Γ₁.head Γ₁.tail (fun _ => Or.inr ⟨rfl, rfl⟩)
    (z := 0) (z' := δ) (by linarith) hfanG hcovG N p hp
  have hn : Fintype.card (Γ₁.SegmentsAt p) - 2 ≤ 1 := by
    rcases Γ₁.card_segmentsAt hp with h | h <;> omega
  have hPG : ∑ s ∈ G.toFoam.thickAt (p, 0), G.toFoam.thinProduct s =
      ∑ s ∈ F.toFoam.thickAt (p, 1), F.toFoam.thinProduct s := by linarith
  have wF : F.toFoam.vertexWeight N (p, 1) =
      facetWeight N (Finset.univ.sup fun e : Γ₁.SegmentsAt p => Γ₁.thickness e.1) +
        ∑ s ∈ F.toFoam.thickAt (p, 1), F.toFoam.thinProduct s := by
    rw [Foam.vertexWeight_eq, Foam.topWeight_eq, sF, cF,
      max_eq_left ((min_le_right _ _).trans (by exact_mod_cast hn)), Int.ediv_one]
  have wG : G.toFoam.vertexWeight N (p, 0) = F.toFoam.vertexWeight N (p, 1) := by
    rw [wF, Foam.vertexWeight_eq, Foam.topWeight_eq, sG, cG,
      max_eq_left ((min_le_right _ _).trans (by exact_mod_cast hn)), Int.ediv_one, hPG]
  have hmid : lowerHalf (p, 1) = upperHalf (p, 0) := by simp [lowerHalf, upperHalf]
  have wS : (F.stack G).toFoam.vertexWeight N (lowerHalf (p, 1)) =
      F.toFoam.vertexWeight N (p, 1) :=
    Foam.vertexWeight_union (F' := (F.stack G).toFoam) N (F.isTransport_lower G)
      (F.isTransport_upper G) (F.stack_thickness_castAdd G) (F.stack_thickness_natAdd G)
      (F.isBinding_lowerSide G) (F.isBinding_upperSide G) (F.stack_cover G)
      (F.castAdd_ne_natAdd G) hmid (sG.trans sF.symm) hPG (cG.trans cF.symm) (cF.trans_le hn)
  exact ⟨wS, by rw [← hmid, wS, wG], by rw [wF]; exact eF⟩

/-- The degree of a stack is the sum of the degrees. -/
theorem stack_degree :
    (F.stack G).toFoam.degree N = F.toFoam.degree N + G.toFoam.degree N := by
  classical
  obtain ⟨top, htop, htop', -⟩ := F.exists_topSide
  obtain ⟨bot, hbot, hbot', -⟩ := G.exists_bottomSide
  have key := Foam.degree_union N (F' := (F.stack G).toFoam) (F.isTransport_lower G)
    (F.isTransport_upper G) (F.stack_thickness_castAdd G) (F.stack_thickness_natAdd G)
    (F.stack_cover G) (F.castAdd_ne_natAdd G) (F.edgeWeight_lowerSide G N)
    (F.edgeWeight_upperSide G N) (fun v hv => ?_) (fun v hv => ?_)
  rotate_left
  · rcases (F.mem_slab v hv).2.lt_or_eq with h | h
    · exact Foam.vertexWeight_map (F.isTransport_lower G) (F.stack_thickness_castAdd G)
        (F.isBinding_lowerSide G) N (F.isFull_lower G (F.mem_slab v hv).1 h)
    · obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
      dsimp only at hk
      subst hk
      have hp := F.nonempty_segmentsAt h
      have e : F.vertex t k = ((F.vertex t k).1, 1) := Prod.ext rfl h
      rw [e]
      exact (F.vertexWeight_middle G N _ hp).1
  · rcases (G.mem_slab v hv).1.lt_or_eq with h | h
    · exact Foam.vertexWeight_map (F.isTransport_upper G) (F.stack_thickness_natAdd G)
        (F.isBinding_upperSide G) N (F.isFull_upper G h (G.mem_slab v hv).2)
    · obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
      dsimp only at hk
      subst hk
      have hp := G.nonempty_segmentsAt_lower h.symm
      have e : G.vertex t k = ((G.vertex t k).1, 0) := Prod.ext rfl h.symm
      rw [e]
      exact (F.vertexWeight_middle G N _ hp).2.1
  -- the edges and the points that both foams have lie over the segments and ends of the web
  have htopE : ∀ e, (edge F.vertex (top e)).map lowerHalf =
      s((Γ₁.tail e, (1 / 2 : ℝ)), (Γ₁.head e, (1 / 2 : ℝ))) := fun e => by
    simp [edge, (htop e).1, (htop e).2.1, lowerHalf]
  have hbotE : ∀ e, (edge G.vertex (bot e)).map upperHalf =
      s((Γ₁.tail e, (1 / 2 : ℝ)), (Γ₁.head e, (1 / 2 : ℝ))) := fun e => by
    simp [edge, (hbot e).1, (hbot e).2.1, upperHalf, Sym2.eq_swap]
  have hMinj : Function.Injective
      fun e => s((Γ₁.tail e, (1 / 2 : ℝ)), (Γ₁.head e, (1 / 2 : ℝ))) := fun e e' h =>
    Γ₁.eq_of_ends (Sym2.map.injective (f := fun p : ℝ × ℝ => (p, (1 / 2 : ℝ)))
      (fun _ _ h => congrArg Prod.fst h) (by simpa using h))
  have hIE : (Finset.univ.image (edge F.vertex)).image (Sym2.map lowerHalf) ∩
      (Finset.univ.image (edge G.vertex)).image (Sym2.map upperHalf) =
      Finset.univ.image fun e => s((Γ₁.tail e, (1 / 2 : ℝ)), (Γ₁.head e, (1 / 2 : ℝ))) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, ⟨u, rfl⟩, rfl⟩, ⟨_, ⟨w, rfl⟩, he⟩⟩
      rw [← edge_lowerSide F G, ← edge_upperSide F G] at he
      obtain ⟨e, rfl, -⟩ := F.exists_segment_of_edge_eq G htop hbot htop' hbot' he.symm
      exact ⟨e, (htopE e).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨⟨_, ⟨top e, rfl⟩, htopE e⟩, ⟨_, ⟨bot e, rfl⟩, hbotE e⟩⟩
  set Q := Finset.univ.image Γ₁.tail ∪ Finset.univ.image Γ₁.head with hQ
  have hseg : ∀ p ∈ Q, Nonempty (Γ₁.SegmentsAt p) := fun p hp => by
    simp only [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨⟨e, Or.inl rfl⟩⟩
    · exact ⟨⟨e, Or.inr rfl⟩⟩
  have hQtop : ∀ p ∈ Q, (p, (1 : ℝ)) ∈ points F.vertex ∧ (p, (0 : ℝ)) ∈ points G.vertex :=
    fun p hp => by
    simp only [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    simp only [points, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨⟨_, _, (htop e).1⟩, ⟨_, _, (hbot e).2.1⟩⟩
    · exact ⟨⟨_, _, (htop e).2.1⟩, ⟨_, _, (hbot e).1⟩⟩
  have hIP : (points F.vertex).image lowerHalf ∩ (points G.vertex).image upperHalf =
      Q.image fun p => lowerHalf (p, 1) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, ⟨w, hw, he⟩⟩
      obtain ⟨h1, -, -⟩ := heights_of_lowerHalf_eq (F.mem_slab v hv) (G.mem_slab w hw) he.symm
      obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
      dsimp only at hk
      obtain ⟨⟨e, he'⟩⟩ := F.nonempty_segmentsAt (t := t) (k := k) (by rw [hk, h1])
      rw [hk] at he'
      refine ⟨v.1, ?_, congrArg lowerHalf (Prod.ext rfl h1.symm)⟩
      simp only [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact he'.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨_, (hQtop p hp).1, rfl⟩, ⟨_, (hQtop p hp).2, by simp [upperHalf, lowerHalf]⟩⟩
  have hWM : ∀ e, (F.stack G).toFoam.edgeWeight N
      s((Γ₁.tail e, (1 / 2 : ℝ)), (Γ₁.head e, (1 / 2 : ℝ))) = facetWeight N (Γ₁.thickness e) := by
    intro e
    have h1 : ∀ x ∈ sidesAlong F.vertex (top e), x = top e := fun x hx => by
      have hx' : edge F.vertex x = edge F.vertex (top e) := by simpa [sidesAlong] using hx
      obtain ⟨e', rfl⟩ : ∃ e', x = top e' := by
        refine htop' x ?_ ?_ <;> rcases Sym2.eq_iff.1 hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [h1, h2, (htop e).1, (htop e).2.1]
      exact congrArg top (hMinj ((htopE e').symm.trans ((congrArg _ hx').trans (htopE e))))
    rw [← htopE e, ← edge_lowerSide F G]
    refine (F.edgeWeight_lowerSide G N (top e)).trans
      (F.toFoam.edgeWeight_of_not_binding N (fun h3 => ?_) fun x hx => by
        rw [h1 x hx, (htop e).2.2])
    have h4 := Finset.card_le_one.2 fun x hx y hy => (h1 x hx).trans (h1 y hy).symm
    unfold IsBinding at h3
    omega
  have hWQ : 2 * ∑ x ∈ Q.image (fun p => lowerHalf (p, 1)),
      (F.stack G).toFoam.vertexWeight N x = 2 * ∑ e, facetWeight N (Γ₁.thickness e) := by
    rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst (lowerHalf_injective h), Finset.mul_sum,
      Finset.sum_congr rfl fun p hp =>
          show 2 * (F.stack G).toFoam.vertexWeight N (lowerHalf (p, 1)) =
        ∑ e, if Γ₁.tail e = p ∨ Γ₁.head e = p then facetWeight N (Γ₁.thickness e) else 0 by
      obtain ⟨h1, -, h3⟩ := F.vertexWeight_middle G N p (hseg p hp)
      rw [h1, h3, ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun _ => by simp) fun e => facetWeight N (Γ₁.thickness e)).symm,
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hpair : Q.filter (fun p => Γ₁.tail e = p ∨ Γ₁.head e = p) =
        {Γ₁.tail e, Γ₁.head e} := by
      ext p
      simp only [hQ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => h.2.imp Eq.symm Eq.symm, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨e, rfl⟩, Or.inl rfl⟩
      · exact ⟨Or.inr ⟨e, rfl⟩, Or.inr rfl⟩
    rw [← Finset.sum_filter, Finset.sum_const, hpair, Finset.card_pair (Γ₁.tail_ne_head e),
      nsmul_eq_mul]
    rfl
  rw [hIE, hIP, Finset.sum_image fun _ _ _ _ h => hMinj h,
    Finset.sum_congr rfl fun e _ => hWM e] at key
  linarith

end FoamBetween

end GlFoam
