/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.StripEdges
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# Plexuses with two triangles in every strip

A presentation of a graph by a plexus whose strips consist of two triangles each is one in the
normal form: one triangle is near the coupon, the other one far from it.  The faces and their
colourings are the same.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation.toStateSumPresentation`: the normal form.
* `FurtherTheory.GraphHQFT.PlexusPresentation.faceEquiv`: the faces.
* `FurtherTheory.GraphHQFT.PlexusPresentation.ofNumbers`: the colourings of the faces.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.mk_entry`: between the two triangles of a strip there
  is one face on each side.
-/

open Set

universe w' v' u

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- The vertices of two triangles in a row, if the edges at its ends have no common vertex at the
back and none in front. -/
theorem vertex_of_row {s u : T.Simplex 2} {m n : Bool} {a b : T.Simplex 1} (ha : s.face 1 = a)
    (hu : u.face 1 = s.face (bif m then 2 else 0)) (hb : u.face (bif n then 2 else 0) = b)
    (h₀ : a.vertex 0 ≠ b.vertex 0) (h₁ : a.vertex 1 ≠ b.vertex 1) :
    (⇑s.vertex = if m then ![a.vertex 0, b.vertex 1, a.vertex 1]
      else ![a.vertex 0, b.vertex 0, a.vertex 1]) ∧
    (⇑u.vertex = if m then ![a.vertex 0, b.vertex 0, b.vertex 1]
      else ![b.vertex 0, b.vertex 1, a.vertex 1]) ∧ n = !m := by
  have hf (s : T.Simplex 2) :
      ((s.face 1).vertex 0 = s.vertex 0 ∧ (s.face 1).vertex 1 = s.vertex 2) ∧
      ((s.face 0).vertex 0 = s.vertex 1 ∧ (s.face 0).vertex 1 = s.vertex 2) ∧
      (s.face 2).vertex 0 = s.vertex 0 ∧ (s.face 2).vertex 1 = s.vertex 1 := by
    simp only [Simplex.face_vertex]
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  subst ha hb
  have hv₀ := congrArg (fun e : T.Simplex 1 => e.vertex 0) hu
  have hv₁ := congrArg (fun e : T.Simplex 1 => e.vertex 1) hu
  cases m <;> cases n <;>
    simp only [hf, cond_true, cond_false, ne_eq] at h₀ h₁ hv₀ hv₁ ⊢
  · exact (h₁ hv₁.symm).elim
  · refine ⟨?_, ?_, rfl⟩ <;> ext i <;> fin_cases i <;> simp [hv₀, hv₁]
  · refine ⟨?_, ?_, rfl⟩ <;> ext i <;> fin_cases i <;> simp [hv₀, hv₁]
  · exact (h₀ hv₀.symm).elim

/-- The edges of two triangles in a row. -/
theorem IsRow.face {t : Fin 2 → T.Simplex 2 × Bool} {a b : T.Simplex 1} (h : T.IsRow t a b) :
    (t 0).1.face 1 = a ∧ (t 1).1.face 1 = (t 0).1.face (bif (t 0).2 then 2 else 0) ∧
      (t 1).1.face (bif (t 1).2 then 2 else 0) = b := by
  obtain ⟨e, rfl, rfl, he⟩ := h
  exact ⟨(he 0).1, (he 1).1.trans (he 0).2.symm, (he 1).2⟩

end TriangulationB

namespace FurtherTheory.GraphHQFT.PlexusPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : PlexusPresentation P)

/-- The edges through the middles of a coupon and of an arc have no common vertex at the back and
none in front. -/
theorem edge_vertex_ne (c : Fin P.graph.coupons) (r : Fin P.graph.arcs) (i : Fin 2) :
    (Q.edge (.inr c)).vertex i ≠ (Q.edge (.inl r)).vertex i := fun h => by
  have key {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
      P.graph.thick (.inr c) (1 / 2, 1 / 2, z) ≠ P.graph.thick (.inl r) (1 / 2, 1 / 2, z) :=
    fun h => by simpa using (RibbonGraph.eq_of_thick_eq hz hz h).1
  have hv := congrArg Q.T.vertex h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [Q.vertex_back, Q.vertex_back] at hv
    exact key (by norm_num) hv
  · rw [Q.vertex_front, Q.vertex_front] at hv
    exact key (by norm_num) hv

variable {Q} (hQ : ∀ l, Q.number l = 2)

/-- The `i`-th triangle of a strip with two triangles. -/
def entry (i : Fin 2) (l : P.graph.Leg) : Q.T.Simplex 2 × Bool :=
  Q.strip l (Fin.cast (hQ l).symm i)

theorem ofFn_strip (l : P.graph.Leg) : List.ofFn (Q.strip l) = [entry hQ 0 l, entry hQ 1 l] := by
  have key : ∀ {n : ℕ} (h : n = 2) (t : Fin n → Q.T.Simplex 2 × Bool),
      List.ofFn t = [t (Fin.cast h.symm 0), t (Fin.cast h.symm 1)] := by
    rintro n rfl t
    simp [List.ofFn_succ]
  exact key (hQ l) _

theorem vertex_entry (l : P.graph.Leg) :
    (⇑(entry hQ 0 l).1.vertex = if (entry hQ 0 l).2 then ![(Q.edge (.inr l.1)).vertex 0,
        (Q.edge (.inl l.tip.1)).vertex 1, (Q.edge (.inr l.1)).vertex 1]
      else ![(Q.edge (.inr l.1)).vertex 0, (Q.edge (.inl l.tip.1)).vertex 0,
        (Q.edge (.inr l.1)).vertex 1]) ∧
    (⇑(entry hQ 1 l).1.vertex = if (entry hQ 0 l).2 then ![(Q.edge (.inr l.1)).vertex 0,
        (Q.edge (.inl l.tip.1)).vertex 0, (Q.edge (.inl l.tip.1)).vertex 1]
      else ![(Q.edge (.inl l.tip.1)).vertex 0, (Q.edge (.inl l.tip.1)).vertex 1,
        (Q.edge (.inr l.1)).vertex 1]) ∧ (entry hQ 1 l).2 = !(entry hQ 0 l).2 := by
  have key : ∀ {n : ℕ} (h : n = 2) {t : Fin n → Q.T.Simplex 2 × Bool} {a b : Q.T.Simplex 1},
      Q.T.IsRow t a b → Q.T.IsRow (fun i => t (Fin.cast h.symm i)) a b := by
    rintro n rfl t a b h
    exact h
  obtain ⟨h₁, h₂, h₃⟩ := (key (hQ l) (Q.isRow l)).face
  exact TriangulationB.vertex_of_row h₁ h₂ h₃ (Q.edge_vertex_ne _ _ 0) (Q.edge_vertex_ne _ _ 1)

/-- **A plexus with two triangles in every strip** in the normal form. -/
def toStateSumPresentation : StateSumPresentation P where
  boundary_eq := Q.boundary_eq
  T := Q.T
  isOfClass := Q.isOfClass
  sign := Q.sign
  isFundamentalCycle := Q.isFundamentalCycle
  vertex_mem := Q.vertex_mem
  back e := (Q.edge e).vertex 0
  front e := (Q.edge e).vertex 1
  vertex_back := Q.vertex_back
  vertex_front := Q.vertex_front
  coupon_pos c q hq := ⟨Q.coupon_pos c q hq 0, Q.coupon_pos c q hq 1⟩
  rises l := (entry hQ 0 l).2
  near l := (entry hQ 0 l).1
  near_vertex l := (vertex_entry hQ l).1
  far l := (entry hQ 1 l).1
  far_vertex l := (vertex_entry hQ l).2.1
  strip_eq l := by
    rw [Q.strip_eq, ← (finCongr (hQ l).symm).surjective.iUnion_comp]
    ext w
    simp [entry]
  map := Q.map
  map_vertex := Q.map_vertex
  point := Q.point
  track := Q.track
  track_map := Q.track_map

/-- The triangles of the strips are the same. -/
theorem range_union_range : range (toStateSumPresentation hQ).near ∪
    range (toStateSumPresentation hQ).far = Q.switches := by
  ext t
  refine ⟨?_, ?_⟩
  · rintro (⟨l, rfl⟩ | ⟨l, rfl⟩)
    exacts [⟨l, _, rfl⟩, ⟨l, _, rfl⟩]
  · rintro ⟨l, i, rfl⟩
    obtain ⟨i, rfl⟩ := (finCongr (hQ l).symm).surjective i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [.inl ⟨l, rfl⟩, .inr ⟨l, rfl⟩]

/-- **The faces** are the same. -/
def faceEquiv : (toStateSumPresentation hQ).Face ≃ Q.Face :=
  Quot.congrRight fun a b => by
    unfold StateSumPresentation.Meets
    rw [range_union_range]
    rfl

/-- **Between the two triangles** of a strip there is one face on each side. -/
theorem mk_entry (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (l : P.graph.Leg) (o : Bool) :
    (Quot.mk _ (((entry hQ 0 l).1, o), if (entry hQ 0 l).2 then 2 else 0) : Q.Face) =
      Quot.mk _ (((entry hQ 1 l).1, o), 1) :=
  congrArg (faceEquiv hQ) (StateSumPresentation.mk_near (Q := toStateSumPresentation hQ) hK l o)

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

theorem isLabel_faceEquiv {r : (toStateSumPresentation hQ).Face} {a : G} :
    Q.IsLabel φ (faceEquiv hQ r) a ↔ (toStateSumPresentation hQ).IsLabel φ r a :=
  exists_congr fun s => exists_congr fun i => exists_congr fun j => and_congr_left'
    ((faceEquiv hQ).injective.eq_iff (b := Quot.mk _ ((toStateSumPresentation hQ).side s i, j)))

theorem isLabel_iff_eq_label {r : Q.Face} {a : G} : Q.IsLabel φ r a ↔ a = Q.label φ r :=
  ⟨fun h => (existsUnique_isLabel φ r).unique h (existsUnique_isLabel φ r).choose_spec.1,
    fun h => h ▸ (existsUnique_isLabel φ r).choose_spec.1⟩

variable {C : Type u} {n : G → ℕ} (I : ∀ a, Fin (n a) → C)

/-- The colourings by simple objects that are given by their numbers. -/
def ofNumbers (z : (toStateSumPresentation hQ).FaceColouring φ n) : Q.FaceColouring φ I :=
  ⟨fun r => I _ (z.colour ((faceEquiv hQ).symm r)).2, fun r => by
    have h := (isLabel_faceEquiv hQ).2 (z.isLabel ((faceEquiv hQ).symm r))
    rw [Equiv.apply_symm_apply, isLabel_iff_eq_label] at h
    exact h ▸ mem_range_self _⟩

/-- **The colourings** are the same. -/
theorem bijective_ofNumbers (hI : ∀ a, Function.Injective (I a)) :
    Function.Bijective (ofNumbers (φ := φ) hQ I) := by
  refine ⟨fun z z' h => ?_, fun c => ?_⟩
  · have hz : z.colour = z'.colour := funext fun r => by
      have h₁ := (isLabel_iff_eq_label.1 ((isLabel_faceEquiv hQ).2 (z.isLabel r))).trans
        (isLabel_iff_eq_label.1 ((isLabel_faceEquiv hQ).2 (z'.isLabel r))).symm
      have h₂ : I _ (z.colour r).2 = I _ (z'.colour r).2 := by
        have := congrFun (congrArg Subtype.val h) (faceEquiv hQ r)
        unfold ofNumbers at this
        dsimp only at this
        rwa [Equiv.symm_apply_apply] at this
      revert h₁ h₂
      generalize z.colour r = p, z'.colour r = q
      obtain ⟨a, i⟩ := p
      obtain ⟨b, j⟩ := q
      rintro (rfl : a = b) h₂
      exact congrArg _ (hI a h₂)
    cases z
    cases z'
    congr
  · choose i hi using c.2
    refine ⟨⟨fun r => ⟨_, i (faceEquiv hQ r)⟩, fun r => (isLabel_faceEquiv hQ).1
      (isLabel_iff_eq_label.2 rfl)⟩, Subtype.ext (funext fun r => ?_)⟩
    unfold ofNumbers
    dsimp only
    rw [hi, Equiv.apply_symm_apply]

end FurtherTheory.GraphHQFT.PlexusPresentation

end
