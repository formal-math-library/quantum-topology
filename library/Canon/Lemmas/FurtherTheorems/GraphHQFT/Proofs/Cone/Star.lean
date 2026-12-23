/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Pattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Region

/-!
# The triangles of a region at a vertex

The triangles at a vertex make a disc, whose boundary may meet itself on the region.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star`: the triangles at a vertex.
* `FurtherTheorems.GraphHQFT.Region.Star.disc`: the disc.
-/

open Function Set FieldTheoryResults.DeltaSurface
open Relation (EqvGen)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

/-- A point of a triangle is known by two of its weights. -/
theorem eq_of_apply_eq (l : Fin 3) {q q' : stdSimplex ℝ (Fin 3)}
    (h : ∀ j, q (l.succAbove j) = q' (l.succAbove j)) : q = q' := by
  refine stdSimplex.ext (funext fun r => ?_)
  rcases Fin.eq_self_or_eq_succAbove l r with hr | ⟨j, rfl⟩
  · rw [hr]
    have h₁ := q.2.2
    have h₂ := q'.2.2
    rw [Fin.sum_univ_succAbove _ l, Fin.sum_univ_two] at h₁ h₂
    have h₃ := h 0
    have h₄ := h 1
    change q l + (q (l.succAbove 0) + q (l.succAbove 1)) = 1 at h₁
    change q' l + (q' (l.succAbove 0) + q' (l.succAbove 1)) = 1 at h₂
    linarith
  · exact h j

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **The triangles of a region at a vertex** `w`, all with the corner `l` there.  Their edges at
`w` opposite the other two corners, in increasing order, are indexed by `α` and `β`. -/
structure Star (P : Region X x) (w : P.around.W) (l : Fin 3) (ι α β : Type) where
  /-- The triangles at the vertex. -/
  tri : ι → P.Index
  injective_tri : Injective tri
  face_vertex : ∀ i, P.face (tri i) (stdSimplex.vertex l) = w
  exists_tri : ∀ j m, P.face j (stdSimplex.vertex m) = w → m = l ∧ ∃ i, tri i = j
  /-- The edge of a triangle opposite the lower one of the other corners. -/
  fst : ι → α
  /-- The edge of a triangle opposite the upper one of the other corners. -/
  snd : ι → β
  surjective_fst : Surjective fst
  surjective_snd : Surjective snd
  /-- The middles of the edges. -/
  mid : α ⊕ β → P.around.W
  injective_mid : Injective mid
  face_fst : ∀ i, P.face (tri i) (sideMiddlePoint (l.succAbove 0)) = mid (.inl (fst i))
  face_snd : ∀ i, P.face (tri i) (sideMiddlePoint (l.succAbove 1)) = mid (.inr (snd i))

namespace Star

variable {P : Region X x} {w : P.around.W} {l : Fin 3} {ι α β : Type} (K : P.Star w l ι α β)

/-- The edge of a triangle at the vertex opposite another corner. -/
def edge (i : ι) : Fin 2 → α ⊕ β :=
  ![.inl (K.fst i), .inr (K.snd i)]

theorem face_edge (i : ι) (j : Fin 2) :
    P.face (K.tri i) (sideMiddlePoint (l.succAbove j)) = K.mid (K.edge i j) := by
  fin_cases j
  exacts [K.face_fst i, K.face_snd i]

theorem edge_eq_iff {i i' : ι} {j j' : Fin 2} :
    K.edge i j = K.edge i' j' → j = j' := by
  fin_cases j <;> fin_cases j' <;> simp [edge]

section Pattern

variable {n : ℕ} {e : Fin n ≃ P.Index} {positive : Fin n → Bool}
  {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)

include h in
/-- **The triangle across an edge at the vertex**. -/
theorem exists_across (i : ι) (j : Fin 2) : ∃ i', K.edge i' j = K.edge i j ∧
    mate (e.symm (K.tri i), l.succAbove j) = (e.symm (K.tri i'), l.succAbove j) := by
  set s := l.succAbove j with hs
  set b := mate (e.symm (K.tri i), s) with hb
  have key : ∀ q, P.face (K.tri i) (stdSimplex.map s.succAbove q) =
      P.face (e b.1) (stdSimplex.map b.2.succAbove q) := fun q => by
    have := congrArg Subtype.val (h.tri_edge (e.symm (K.tri i), s) q)
    simpa [rimFace] using this
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne l j).symm
  have hv := key (stdSimplex.vertex m)
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex, hm, K.face_vertex] at hv
  obtain ⟨hb', i', hi'⟩ := K.exists_tri _ _ hv.symm
  have hmid : ∀ s : Fin 3, stdSimplex.map s.succAbove stdSimplex.barycenter = sideMiddlePoint s :=
    fun s => stdSimplex.ext (funext fun r => by
      rw [sideMiddlePoint_apply]
      rcases Fin.eq_self_or_eq_succAbove s r with rfl | ⟨m, rfl⟩
      · rw [if_pos rfl]
        exact stdSimplex.map_succAbove_apply_self _ _
      · rw [if_neg (Fin.succAbove_ne _ _)]
        exact (stdSimplex.map_succAbove_apply _ _ _).trans (by simp))
  have hq := key stdSimplex.barycenter
  rw [hmid, hmid, hs, K.face_edge, ← hi'] at hq
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (hb' ▸ (Fin.succAbove_ne b.2 m).symm : b.2 ≠ l)
  rw [← hj', K.face_edge] at hq
  have e' := K.injective_mid hq
  obtain rfl := K.edge_eq_iff e'
  exact ⟨i', e'.symm, Prod.ext ((Equiv.eq_symm_apply e).2 hi'.symm) hj'.symm⟩

/-- The triangle across an edge at the vertex. -/
def across (i : ι) (j : Fin 2) : ι :=
  (K.exists_across h i j).choose

theorem edge_across (i : ι) (j : Fin 2) : K.edge (K.across h i j) j = K.edge i j :=
  (K.exists_across h i j).choose_spec.1

theorem mate_tri (i : ι) (j : Fin 2) : mate (e.symm (K.tri i), l.succAbove j) =
    (e.symm (K.tri (K.across h i j)), l.succAbove j) :=
  (K.exists_across h i j).choose_spec.2

theorem across_across (i : ι) (j : Fin 2) : K.across h (K.across h i j) j = i := by
  refine K.injective_tri (e.symm.injective (congrArg Prod.fst (?_ :
    (e.symm (K.tri (K.across h (K.across h i j) j)), l.succAbove j) =
      (e.symm (K.tri i), l.succAbove j))))
  rw [← K.mate_tri, ← K.mate_tri, h.mate_mate]

theorem across_ne (i : ι) (j : Fin 2) : K.across h i j ≠ i := fun e' =>
  h.mate_ne (e.symm (K.tri i), l.succAbove j) ((K.mate_tri h i j).trans (by rw [e']))

/-- Two triangles only are at an edge. -/
theorem eq_or_eq_across {i i' : ι} {j : Fin 2} (he : K.edge i' j = K.edge i j) :
    i' = i ∨ i' = K.across h i j := by
  have hx : (sideMiddlePoint (l.succAbove j) : stdSimplex ℝ (Fin 3)) (l.succAbove j) = 0 := by simp
  have hone : ∀ r, (sideMiddlePoint (l.succAbove j) : stdSimplex ℝ (Fin 3)) r = 0 →
      r = l.succAbove j := fun r hr => by
    by_contra hne
    rw [sideMiddlePoint_apply, if_neg hne] at hr
    norm_num at hr
  rcases eq_or_eq_mate h.mate_mate (Finset.card_le_one.2 fun r hr r' hr' =>
    (hone r (Finset.mem_filter.1 hr).2).trans (hone r' (Finset.mem_filter.1 hr').2).symm)
    (h.glued (e.symm (K.tri i), sideMiddlePoint (l.succAbove j))
      (e.symm (K.tri i'), sideMiddlePoint (l.succAbove j)) (Subtype.ext (by
        simp only [rimFace, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
        rw [K.face_edge, K.face_edge, he]))) with ⟨e', -⟩ | ⟨r, hr, e', -⟩
  · exact .inl (K.injective_tri (e.symm.injective e')).symm
  · obtain rfl := hone r hr
    rw [K.mate_tri h] at e'
    exact .inr (K.injective_tri (e.symm.injective e'))

/-- **A way across the edges through a point off the boundary of the star** stays in it. -/
theorem eqvGen_of_glued {c : ℕ} (f : ι ≃ Fin c) {m : Fin c × Fin 3 → Option (Fin c × Fin 3)}
    (hm : ∀ i j, m (f i, l.succAbove j) = some (f (K.across h i j), l.succAbove j)) {i : ι}
    {q : stdSimplex ℝ (Fin 3)} (hq : q l ≠ 0) {z : Fin n × stdSimplex ℝ (Fin 3)}
    (hg : EqvGen (EdgeStep mate) (e.symm (K.tri i), q) z) :
    ∃ i', e.symm (K.tri i') = z.1 ∧
      EqvGen (FieldTheoryResults.PinchCollar.EdgeStep m) (f i, q) (f i', z.2) := by
  classical
  let F : Fin n × stdSimplex ℝ (Fin 3) → Option (Quot (FieldTheoryResults.PinchCollar.EdgeStep m)) := fun z =>
    if hz : z.2 l ≠ 0 ∧ ∃ i, e.symm (K.tri i) = z.1 then some (Quot.mk _ (f hz.2.choose, z.2))
    else none
  have hF : ∀ {i q}, q l ≠ 0 → F (e.symm (K.tri i), q) = some (Quot.mk _ (f i, q)) :=
    fun {i q} hq => by
      have hz : q l ≠ 0 ∧ ∃ i', e.symm (K.tri i') = e.symm (K.tri i) := ⟨hq, i, rfl⟩
      refine (dif_pos hz).trans ?_
      rw [K.injective_tri (e.symm.injective hz.2.choose_spec)]
  -- a step from a point over the star
  have hstep : ∀ {z z'}, EdgeStep mate z z' → z.2 l ≠ 0 → (∃ i, e.symm (K.tri i) = z.1) →
      F z = F z' := by
    rintro ⟨_, q⟩ z' ⟨k, y, hy, rfl⟩ hq ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := k) (y := l) fun e' => hq (by
      rw [hy, e']
      exact stdSimplex.map_succAbove_apply_self _ _)
    dsimp only at hy hq ⊢
    rw [K.mate_tri h, ← hy, hF hq, hF hq]
    exact congrArg some (Quot.sound ⟨_, _, y, hm i j, hy, hy⟩)
  have hback : ∀ {z z'}, EdgeStep mate z z' → EdgeStep mate z' z := by
    rintro ⟨t, q⟩ z' ⟨k, y, hy, rfl⟩
    exact ⟨(mate (t, k)).2, y, rfl, by rw [Prod.mk.eta, h.mate_mate, ← hy]⟩
  have key : ∀ {z z'}, EqvGen (EdgeStep mate) z z' → F z = F z' := fun {z z'} hz => by
    induction hz with
    | rel z z' hz =>
      by_cases h₁ : z.2 l ≠ 0 ∧ ∃ i, e.symm (K.tri i) = z.1
      · exact hstep hz h₁.1 h₁.2
      · by_cases h₂ : z'.2 l ≠ 0 ∧ ∃ i, e.symm (K.tri i) = z'.1
        · exact (hstep (hback hz) h₂.1 h₂.2).symm
        · simp only [F, dif_neg h₁, dif_neg h₂]
    | refl z => rfl
    | symm z z' _ ih => exact ih.symm
    | trans z z' z'' _ _ ih ih' => exact ih.trans ih'
  have e' := (hF hq).symm.trans (key hg)
  by_cases hz : z.2 l ≠ 0 ∧ ∃ i, e.symm (K.tri i) = z.1
  · rw [show F z = _ from dif_pos hz] at e'
    exact ⟨_, hz.2.choose_spec, Quot.eqvGen_exact (Option.some.inj e')⟩
  · exact absurd (e'.trans (dif_neg hz)) (Option.some_ne_none _)

end Pattern

section Disc

open scoped Classical in
/-- A triangle of the disc: a point is known by its weights at the other ends of the edges at the
vertex, and by the product of both. -/
def discFace (i : ι) : C(stdSimplex ℝ (Fin 3), (α → ℝ) × (β → ℝ) × (ι → ℝ)) where
  toFun q := (Pi.single (K.fst i) (q (l.succAbove 1)), Pi.single (K.snd i) (q (l.succAbove 0)),
    Pi.single i (q (l.succAbove 0) * q (l.succAbove 1)))
  continuous_toFun := by
    have hc : ∀ r, Continuous fun q : stdSimplex ℝ (Fin 3) => q r := fun r =>
      (continuous_apply r).comp continuous_subtype_val
    exact ((continuous_single _).comp (hc _)).prodMk (((continuous_single _).comp (hc _)).prodMk
      ((continuous_single _).comp ((hc _).mul (hc _))))

/-- **The disc of the triangles at a vertex.** -/
def disc : Set ((α → ℝ) × (β → ℝ) × (ι → ℝ)) :=
  ⋃ i, range (K.discFace i)

instance [Finite ι] : CompactSpace K.disc :=
  isCompact_iff_compactSpace.1 (isCompact_iUnion fun i => isCompact_range (K.discFace i).continuous)

/-- A triangle in the disc. -/
def discTri (i : ι) : C(stdSimplex ℝ (Fin 3), K.disc) :=
  ⟨fun q => ⟨K.discFace i q, mem_iUnion.2 ⟨i, mem_range_self q⟩⟩,
    (K.discFace i).continuous.subtype_mk _⟩

theorem exists_discTri_eq (z : K.disc) : ∃ i q, K.discTri i q = z := by
  obtain ⟨i, q, h⟩ := mem_iUnion.1 z.2
  exact ⟨i, q, Subtype.ext h⟩

/-- The triangles of the disc meet along an edge at the vertex. -/
theorem discTri_eq {i i' : ι} {q : stdSimplex ℝ (Fin 3)} {j : Fin 2} (hq : q (l.succAbove j) = 0)
    (he : K.edge i' j = K.edge i j) : K.discTri i q = K.discTri i' q := by
  classical
  refine Subtype.ext ?_
  simp only [discTri, discFace, ContinuousMap.coe_mk]
  fin_cases j
  · have he : K.fst i' = K.fst i := by simpa [edge] using he
    change q (l.succAbove 0) = 0 at hq
    simp [he, hq]
  · have he : K.snd i' = K.snd i := by simpa [edge] using he
    change q (l.succAbove 1) = 0 at hq
    simp [he, hq]

/-- **Points of the disc meet** at the vertex and along the edges there only. -/
theorem discTri_eq_cases {i i' : ι} {q q' : stdSimplex ℝ (Fin 3)}
    (h : K.discTri i q = K.discTri i' q') : q = q' ∧ (q = stdSimplex.vertex l ∨ i' = i ∨
      ∃ j, q (l.succAbove j) = 0 ∧ K.edge i' j = K.edge i j) := by
  classical
  have h := congrArg Subtype.val h
  simp only [discTri, discFace, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have key : ∀ {A : Type} {a a' : A} {r r' : ℝ}, (Pi.single a r : A → ℝ) = Pi.single a' r' →
      r = r' ∧ (r = 0 ∨ a' = a) := by
    intro A a a' r r' e
    have e₁ := congrFun e a
    have e₂ := congrFun e a'
    rw [Pi.single_eq_same] at e₁ e₂
    by_cases ha : a' = a
    · subst ha
      rw [Pi.single_eq_same] at e₁
      exact ⟨e₁, .inr rfl⟩
    · rw [Pi.single_eq_of_ne' ha] at e₁
      rw [Pi.single_eq_of_ne ha] at e₂
      exact ⟨e₁.trans e₂, .inl e₁⟩
  obtain ⟨e₁, c₁⟩ := key h₁
  obtain ⟨e₂, c₂⟩ := key h₂
  obtain ⟨-, c₃⟩ := key h₃
  refine ⟨eq_of_apply_eq l fun j => ?_, ?_⟩
  · fin_cases j
    exacts [e₂, e₁]
  · by_cases hi : i' = i
    · exact .inr (.inl hi)
    have h0 : ∀ j, (stdSimplex.vertex l : stdSimplex ℝ (Fin 3)) (l.succAbove j) = 0 := fun j =>
      (congrFun (stdSimplex.vertex_coe l) _).trans (Pi.single_eq_of_ne (Fin.succAbove_ne l j) _)
    rcases mul_eq_zero.1 (c₃.resolve_right hi) with hq | hq
    · refine c₁.imp (fun hq' => eq_of_apply_eq l fun j => ?_) fun he =>
        .inr ⟨0, hq, by simp [edge, he]⟩
      fin_cases j
      exacts [hq.trans (h0 0).symm, hq'.trans (h0 1).symm]
    · refine c₂.imp (fun hq' => eq_of_apply_eq l fun j => ?_) fun he =>
        .inr ⟨1, hq, by simp [edge, he]⟩
      fin_cases j
      exacts [hq'.trans (h0 0).symm, hq.trans (h0 1).symm]

end Disc

section Marked

variable [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index} {positive : Fin n → Bool}
  {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)

/-- The gluing of the disc. -/
def discMate (a : Fin (Fintype.card ι) × Fin 3) : Option (Fin (Fintype.card ι) × Fin 3) :=
  (finSuccEquiv' l a.2).map fun j =>
    (Fintype.equivFin ι (K.across h ((Fintype.equivFin ι).symm a.1) j), a.2)

theorem discMate_self (a : Fin (Fintype.card ι)) : K.discMate h (a, l) = none := by
  simp [discMate]

theorem discMate_succAbove (i : ι) (j : Fin 2) :
    K.discMate h (Fintype.equivFin ι i, l.succAbove j) =
      some (Fintype.equivFin ι (K.across h i j), l.succAbove j) := by
  simp [discMate]

theorem exists_of_discMate {a b : Fin (Fintype.card ι) × Fin 3} (hm : K.discMate h a = some b) :
    ∃ i j, a = (Fintype.equivFin ι i, l.succAbove j) ∧
      b = (Fintype.equivFin ι (K.across h i j), l.succAbove j) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨i, rfl⟩ := (Fintype.equivFin ι).surjective a₁
  rcases Fin.eq_self_or_eq_succAbove l a₂ with rfl | ⟨j, rfl⟩
  · rw [discMate_self] at hm
    exact absurd hm.symm (Option.some_ne_none _)
  · rw [discMate_succAbove] at hm
    exact ⟨i, j, rfl, (Option.some.inj hm).symm⟩

/-- **The disc as a pattern** with the vertex as the one that moves. -/
def pattern {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i) :
    FieldTheoryResults.PinchCollar.Pattern K.disc where
  card := Fintype.card ι
  tri a := K.discTri ((Fintype.equivFin ι).symm a)
  positive a := sgn ((Fintype.equivFin ι).symm a)
  mate := K.discMate h
  mate_symm a b hm := by
    obtain ⟨i, j, rfl, rfl⟩ := K.exists_of_discMate h hm
    rw [discMate_succAbove, K.across_across]
  mate_ne a hm := by
    obtain ⟨i, j, rfl, e'⟩ := K.exists_of_discMate h hm
    exact K.across_ne h i j ((Fintype.equivFin ι).injective (congrArg Prod.fst e').symm)
  tri_edge a b hm q := by
    obtain ⟨i, j, rfl, rfl⟩ := K.exists_of_discMate h hm
    simp only [Equiv.symm_apply_apply]
    exact K.discTri_eq (stdSimplex.map_succAbove_apply_self _ _) (K.edge_across h i j)
  direction a b hm := by
    obtain ⟨i, j, rfl, rfl⟩ := K.exists_of_discMate h hm
    simp only [Equiv.symm_apply_apply, hs]
    cases sgn i <;> cases (l.succAbove j == 1) <;> rfl
  glued z z' hz := by
    obtain ⟨a, q⟩ := z
    obtain ⟨a', q'⟩ := z'
    obtain ⟨i, rfl⟩ := (Fintype.equivFin ι).surjective a
    obtain ⟨i', rfl⟩ := (Fintype.equivFin ι).surjective a'
    simp only [Equiv.symm_apply_apply] at hz
    obtain ⟨rfl, rfl | rfl | ⟨j, hq, he⟩⟩ := K.discTri_eq_cases hz
    · obtain ⟨i'', hi, hg⟩ := K.eqvGen_of_glued h _ (K.discMate_succAbove h)
        (q := stdSimplex.vertex l) (by
          rw [stdSimplex.vertex_coe, Pi.single_eq_same]
          exact one_ne_zero)
        (h.glued (e.symm (K.tri i), _) (e.symm (K.tri i'), stdSimplex.vertex l) (Subtype.ext (by
          simp only [rimFace, Equiv.apply_symm_apply, ContinuousMap.coe_mk, K.face_vertex])))
      rwa [K.injective_tri (e.symm.injective hi)] at hg
    · exact .refl _
    · rcases K.eq_or_eq_across h he with rfl | rfl
      · exact .refl _
      · obtain ⟨y, hy⟩ := stdSimplex.exists_map_succAbove_eq _ q hq
        exact .rel _ _ ⟨_, _, y, K.discMate_succAbove h i j, hy.symm, hy.symm⟩
  surjective z := by
    obtain ⟨i, q, hq⟩ := K.exists_discTri_eq z
    exact ⟨Fintype.equivFin ι i, q, by rwa [Equiv.symm_apply_apply]⟩
  corner v _ := bif v then none else some l
  corner_ne _ _ _ := nofun
  exists_corner _ := ⟨false, rfl⟩
  isSome_mate_iff a p := by
    obtain ⟨i, rfl⟩ := (Fintype.equivFin ι).surjective a
    rcases Fin.eq_self_or_eq_succAbove l p with rfl | ⟨j, rfl⟩
    · simp [discMate_self]
    · simp [discMate_succAbove, (Fin.succAbove_ne l j).symm]
  corner_mate a p b hm v r hr hp := by
    obtain ⟨i, j, e', rfl⟩ := K.exists_of_discMate h hm
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    cases v
    · obtain rfl := Option.some.inj hr
      simp [FieldTheoryResults.Orbifold.edgeTransfer]
    · exact absurd hr.symm (Option.some_ne_none _)

end Marked

end Star

end FurtherTheorems.GraphHQFT.Region

end
