/-
Foams cut along two disjoint closed sets.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Split

/-!
# Foams cut along closed sets

A foam in two disjoint closed sets, with collars over the parts of its webs in each, is the
placed union, multiplying decorations, of its parts in the two, as a foam off a plane is that of
its halves.  The sets serve for traces of unions, which may cross the plane.

* `FurtherProofs.SplitProduct.SetPiece`: the part of a web in a set.
* `FurtherProofs.SplitProduct.exists_split_of_isClosed`: **the foam is a union of two.**
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation FoamCat Set

set_option maxSynthPendingDepth 3

variable {Γ Δ Θ Γ' Δ' Θ' : PlaneWeb}

/-- The web `Γ` at the height `z` is the part of `Θ` in the set `P`. -/
structure SetPiece (P : Set Space) (z : ℝ) (Γ Θ : PlaneWeb) where
  /-- Where its segments are among those of `Θ`. -/
  edge : Fin Γ.numEdges → Fin Θ.numEdges
  /-- They start where they started. -/
  tail_eq : ∀ e, Θ.tail (edge e) = Γ.tail e
  /-- They end where they ended. -/
  head_eq : ∀ e, Θ.head (edge e) = Γ.head e
  /-- They are as thick as they were. -/
  thickness_eq : ∀ e, Θ.thickness (edge e) = Γ.thickness e
  /-- They lie in the set. -/
  inside : ∀ e, ∀ x ∈ segment ℝ (Γ.tail e) (Γ.head e), (x, z) ∈ P
  /-- All segments there are among them. -/
  cover : ∀ e', (Θ.tail e', z) ∈ P → e' ∈ range edge

variable (M : FoamBetween Θ Θ')

open Classical in
/-- The triangles with all vertices in a set. -/
noncomputable def insideSet (P : Set Space) : Finset (Fin M.numTriangles) :=
  Finset.univ.filter fun t => ∀ k, M.vertex t k ∈ P

/-- These triangles, counted. -/
noncomputable def insideIndex (P : Set Space) (i : Fin (insideSet M P).card) :
    Fin M.numTriangles :=
  ((insideSet M P).equivFin.symm i).1

theorem range_insideIndex (P : Set Space) :
    range (insideIndex M P) = {t | ∀ k, M.vertex t k ∈ P} := by
  classical
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact (Finset.mem_filter.1 ((insideSet M P).equivFin.symm i).2).2
  · intro ht
    refine ⟨(insideSet M P).equivFin ⟨t, ?_⟩, by simp [insideIndex]⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩

/-- The foam lies in the two disjoint closed sets. -/
structure LiesIn (P Q : Set Space) : Prop where
  /-- The first is closed. -/
  closed_left : IsClosed P
  /-- The second is closed. -/
  closed_right : IsClosed Q
  /-- They are disjoint. -/
  disjoint : Disjoint P Q
  /-- The foam lies in them. -/
  cover : foamSupport M ⊆ P ∪ Q

variable {M} {P Q : Set Space} (h : LiesIn M P Q)

include h

theorem LiesIn.symm : LiesIn M Q P :=
  ⟨h.closed_right, h.closed_left, h.disjoint.symm, union_comm P Q ▸ h.cover⟩

/-- A triangle with one point in one of the sets lies in it. -/
theorem LiesIn.hull_subset {t : Fin M.numTriangles} {v : Space}
    (hv : v ∈ convexHull ℝ (range (M.vertex t))) (hp : v ∈ P) :
    convexHull ℝ (range (M.vertex t)) ⊆ P := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1
    (convex_convexHull ℝ (range (M.vertex t))).isPreconnected P Q h.closed_left h.closed_right
    (fun x hx => h.cover (mem_iUnion.2 ⟨t, hx⟩))
    (by rw [h.disjoint.inter_eq, inter_empty])).resolve_right fun hQ => ?_
  exact Set.disjoint_left.1 h.disjoint hp (hQ hv)

theorem LiesIn.mem_range {t : Fin M.numTriangles} {v : Space}
    (hv : v ∈ convexHull ℝ (range (M.vertex t))) (hp : v ∈ P) : t ∈ range (insideIndex M P) := by
  rw [range_insideIndex]
  exact fun k => h.hull_subset hv hp (subset_convexHull ℝ _ ⟨k, rfl⟩)

theorem LiesIn.isPart : IsPart M.toDecoratedFoam (insideIndex M P) :=
  ⟨fun i j e => (insideSet M P).equivFin.symm.injective (Subtype.ext e), fun t k t' k' e =>
    h.mem_range (v := M.vertex t' k') (subset_convexHull ℝ _ ⟨k', rfl⟩) (by
      rw [e]
      exact (range_insideIndex M P).subset ⟨t, rfl⟩ k)⟩

/-- The triangles of a fan over a segment with an end in the set lie in it, with their centre. -/
theorem LiesIn.fan_mem {u : Fin 4 → Fin M.numTriangles} {a b : ℝ × ℝ} {z z' : ℝ}
    {r : Fin 4 → Fin 3} (hu : ∀ j k, M.vertex (u j) (k + r j) = collarFan a b z z' j k)
    (ha : (a, z) ∈ P) (j : Fin 4) :
    u j ∈ range (insideIndex M P) ∧ ((1 / 2 : ℝ) • (a + b), (z + z') / 2) ∈ P := by
  have hv : ∀ j k, collarFan a b z z' j k ∈ convexHull ℝ (range (M.vertex (u j))) := fun j k =>
    subset_convexHull ℝ _ ⟨k + r j, hu j k⟩
  have hc : ((1 / 2 : ℝ) • (a + b), (z + z') / 2) ∈ P := by
    rw [← collarFan_centre a b z z' 0]
    exact h.hull_subset (hv 0 0) ha (hv 0 2)
  exact ⟨h.mem_range (hv j 2) (by rwa [collarFan_centre]), hc⟩

/-- The part of a foam in one of the sets, between the parts of its webs there. -/
@[reducible]
noncomputable def LiesIn.between (p : SetPiece P 0 Γ Θ) (p' : SetPiece P 1 Γ' Θ') :
    FoamBetween Γ Γ' where
  toDecoratedFoam := h.isPart.foam
  embedded := h.isPart.isEmbedded M.embedded
  mem_slab v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact M.mem_slab _ (vertex_mem_points M.vertex (insideIndex M P t) k)
  lower_collar := by
    obtain ⟨ε, hε, fan, hfan, honly⟩ := M.lower_collar
    choose hth r hr using hfan
    have hin : ∀ x : Fin Γ.numEdges × Fin 4, fan (p.edge x.1, x.2) ∈ range (insideIndex M P) :=
      fun x => (h.fan_mem (hr (p.edge x.1)) (by
        rw [p.head_eq]; exact p.inside x.1 _ (right_mem_segment ℝ _ _)) x.2).1
    choose g hg using hin
    refine ⟨ε, hε, g, fun e j => ?_, fun t k hk => ?_⟩
    · refine ⟨?_, r (p.edge e) j, fun i => ?_⟩
      · show M.thickness (M.toFoam.facet (insideIndex M P (g (e, j)))) = _
        rw [hg, hth, p.thickness_eq]
      · show M.vertex (insideIndex M P (g (e, j))) _ = _
        rw [hg, hr, p.head_eq, p.tail_eq]
    · obtain ⟨⟨e', j⟩, he⟩ := honly (insideIndex M P t) k hk
      have hall := (range_insideIndex M P).subset ⟨t, rfl⟩
      have hc : ((1 / 2 : ℝ) • (Θ.head e' + Θ.tail e'), ((0 : ℝ) + ε) / 2) ∈ P := by
        rw [← collarFan_centre (Θ.head e') (Θ.tail e') 0 ε j, ← hr e' j 2, he]
        exact hall _
      have h0 : (Θ.tail e', (0 : ℝ)) ∈ P := by
        have hv : ∀ k, collarFan (Θ.head e') (Θ.tail e') 0 ε 0 k ∈
            convexHull ℝ (range (M.vertex (fan (e', 0)))) := fun k =>
          subset_convexHull ℝ _ ⟨k + r e' 0, hr e' 0 k⟩
        exact h.hull_subset (hv 2) (by rwa [collarFan_centre]) (hv 1)
      obtain ⟨e, rfl⟩ := p.cover e' h0
      exact ⟨(e, j), h.isPart.injective (by rw [hg]; exact he)⟩
  upper_collar := by
    obtain ⟨ε, hε, fan, hfan, honly⟩ := M.upper_collar
    choose hth r hr using hfan
    have hin : ∀ x : Fin Γ'.numEdges × Fin 4, fan (p'.edge x.1, x.2) ∈ range (insideIndex M P) :=
      fun x => (h.fan_mem (hr (p'.edge x.1)) (by
        rw [p'.tail_eq]; exact p'.inside x.1 _ (left_mem_segment ℝ _ _)) x.2).1
    choose g hg using hin
    refine ⟨ε, hε, g, fun e j => ?_, fun t k hk => ?_⟩
    · refine ⟨?_, r (p'.edge e) j, fun i => ?_⟩
      · show M.thickness (M.toFoam.facet (insideIndex M P (g (e, j)))) = _
        rw [hg, hth, p'.thickness_eq]
      · show M.vertex (insideIndex M P (g (e, j))) _ = _
        rw [hg, hr, p'.head_eq, p'.tail_eq]
    · obtain ⟨⟨e', j⟩, he⟩ := honly (insideIndex M P t) k hk
      have hall := (range_insideIndex M P).subset ⟨t, rfl⟩
      have hc : ((1 / 2 : ℝ) • (Θ'.tail e' + Θ'.head e'), ((1 : ℝ) + (1 - ε)) / 2) ∈ P := by
        rw [← collarFan_centre (Θ'.tail e') (Θ'.head e') 1 (1 - ε) j, ← hr e' j 2, he]
        exact hall _
      have h1 : (Θ'.tail e', (1 : ℝ)) ∈ P := by
        have hv : ∀ k, collarFan (Θ'.tail e') (Θ'.head e') 1 (1 - ε) 0 k ∈
            convexHull ℝ (range (M.vertex (fan (e', 0)))) := fun k =>
          subset_convexHull ℝ _ ⟨k + r e' 0, hr e' 0 k⟩
        exact h.hull_subset (hv 2) (by rwa [collarFan_centre]) (hv 0)
      obtain ⟨e, rfl⟩ := p'.cover e' h1
      exact ⟨(e, j), h.isPart.injective (by rw [hg]; exact he)⟩
  boundary_mem_planes s hs :=
    M.boundary_mem_planes (insideIndex M P s.1, s.2) ((h.isPart.isBoundary_iff s).2 hs)

theorem LiesIn.foamSupport_between (p : SetPiece P 0 Γ Θ) (p' : SetPiece P 1 Γ' Θ') :
    foamSupport (h.between p p') = foamSupport M ∩ P := by
  ext v
  simp only [foamSupport, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨insideIndex M P t, ht⟩, ?_⟩
    exact h.hull_subset (t := insideIndex M P t) (subset_convexHull ℝ _ ⟨0, rfl⟩)
      ((range_insideIndex M P).subset ⟨t, rfl⟩ 0) ht
  · rintro ⟨⟨t, ht⟩, hp⟩
    obtain ⟨i, rfl⟩ := h.mem_range ht hp
    exact ⟨i, ht⟩

/-- **A foam in two disjoint closed sets is the union of its parts in them.** -/
theorem exists_split_of_isClosed (p : SetPiece P 0 Γ Θ) (p' : SetPiece P 1 Γ' Θ')
    (q : SetPiece Q 0 Δ Θ) (q' : SetPiece Q 1 Δ' Θ') :
    ∃ (A : FoamBetween Γ Γ') (B : FoamBetween Δ Δ') (U : Union M.toFoam A.toFoam B.toFoam),
      U.IsPlaced ∧ U.Multiplies ∧
      foamSupport A = foamSupport M ∩ P ∧ foamSupport B = foamSupport M ∩ Q ∧
      (IsUndecorated M → IsUndecorated A ∧ IsUndecorated B) := by
  let A := h.between p p'
  let B := h.symm.between q q'
  let U : Union M.toFoam A.toFoam B.toFoam :=
    { left := insideIndex M P
      right := insideIndex M Q
      pointL := id
      pointR := id
      transL := h.isPart.isTransport
      transR := h.symm.isPart.isTransport
      thicknessL := fun _ => rfl
      thicknessR := fun _ => rfl
      cover := fun t => by
        have hv : M.vertex t 0 ∈ convexHull ℝ (range (M.vertex t)) :=
          subset_convexHull ℝ _ ⟨0, rfl⟩
        exact (h.cover (mem_iUnion.2 ⟨t, hv⟩)).imp (h.mem_range hv) (h.symm.mem_range hv)
      apart := fun v hv w hw e => by
        obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨⟨u, l⟩, -, rfl⟩ := Finset.mem_image.1 hw
        exact Set.disjoint_left.1 h.disjoint ((range_insideIndex M P).subset ⟨t, rfl⟩ k)
          (show M.vertex (insideIndex M P t) k ∈ Q by
            rw [show M.vertex (insideIndex M P t) k = M.vertex (insideIndex M Q u) l from e]
            exact (range_insideIndex M Q).subset ⟨u, rfl⟩ l) }
  refine ⟨A, B, U, ⟨rfl, rfl⟩, multiplies_of_decoration U (fun g => ?_) (fun g => ?_),
    h.foamSupport_between p p', h.symm.foamSupport_between q q',
    fun hu => ⟨fun f => hu _, fun f => hu _⟩⟩
  · induction g using Quot.ind with
    | _ t => rfl
  · induction g using Quot.ind with
    | _ t => rfl

end FurtherProofs.SplitProduct
