/-
The link diagram that is left of a projection of a link together with a graph without the graph.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.FurtherTheory.GraphDiagram.Flow
import Canon.Lemmas.Perm.FirstReturn
import Canon.Lemmas.Perm.InvolutionReturn

/-!
# The link of a projection of a link together with a graph

Without the graph, a regular planar projection of a link together with a graph is an oriented link
diagram.  Its crossings are those at which both strands belong to the link, and its arcs are those
of the projection, pulled straight through the crossings with the graph.  The linking matrix of this
diagram is the block of the linking matrix of the projection at the components of the link.

## Main results

* `FurtherTheory.GraphPD.exists_linkDiagram`: the link diagram and its linking matrix.
-/

open Equiv Function InvolutionPair

namespace FurtherTheory.GraphPD

variable {ι : Type*} [Finite ι] (G : GraphPD ι)

/-- The edge `i` is a component of the link: none of its darts is at a vertex of the graph. -/
def IsLinkEdge (i : ι) : Prop := ∀ p, G.edge (Sum.inr p) ≠ i

/-- The darts at the crossings of the link with itself. -/
def linkDarts : Set (Dart G.numCrossings G.numTips) :=
  {d | ∃ c i, d = Sum.inl (c, i) ∧ ∀ k, G.IsLinkEdge (G.edge (Sum.inl (c, k)))}

variable {G}

theorem inl_mem_linkDarts {c : Fin G.numCrossings} {i : ZMod 4} :
    Sum.inl (c, i) ∈ G.linkDarts ↔ ∀ k, G.IsLinkEdge (G.edge (Sum.inl (c, k))) := by
  constructor
  · rintro ⟨c', i', h, hk⟩
    obtain rfl : c = c' := congrArg Prod.fst (Sum.inl_injective h)
    exact hk
  · exact fun h => ⟨c, i, rfl, h⟩

theorem inr_notMem_linkDarts {p : Fin G.numTips} : Sum.inr p ∉ G.linkDarts := by
  rintro ⟨c, i, h, -⟩
  exact Sum.inr_ne_inl h

theorem across_mem_linkDarts {d : Dart G.numCrossings G.numTips} :
    across d ∈ G.linkDarts ↔ d ∈ G.linkDarts := by
  rcases d with ⟨c, i⟩ | p
  · exact inl_mem_linkDarts.trans inl_mem_linkDarts.symm
  · rfl

theorem isLinkEdge_of_mem {d : Dart G.numCrossings G.numTips} (h : d ∈ G.linkDarts) :
    G.IsLinkEdge (G.edge d) := by
  obtain ⟨c, i, rfl, h⟩ := h
  exact h i

theorem out_across {d : Dart G.numCrossings G.numTips} (h : G.IsLinkEdge (G.edge d)) :
    G.out (across d) = !G.out d := by
  rcases d with ⟨c, i⟩ | p
  · exact G.out_opp c i
  · exact absurd rfl (h p)

/-- A walk along a strand stays on its edge, and the strand is directed along the walk or against
it. -/
theorem edge_iterate {d : Dart G.numCrossings G.numTips} (h : G.IsLinkEdge (G.edge d)) (n : ℕ) :
    G.edge ((acrossPerm G.numCrossings G.numTips * G.arc)^[n] d) = G.edge d ∧
      G.out ((acrossPerm G.numCrossings G.numTips * G.arc)^[n] d) = G.out d := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply', ← ih.2]
    have h₁ : G.edge (G.arc ((acrossPerm G.numCrossings G.numTips * G.arc)^[n] d)) = G.edge d := by
      rw [G.edge_arc, ih.1]
    refine ⟨(G.edge_across _).trans h₁, (out_across (h₁ ▸ h)).trans ?_⟩
    rw [G.out_arc, Bool.not_not]

/-- An arc that is pulled straight is directed away from exactly one of its ends. -/
theorem out_of_arrives {d d' : Dart G.numCrossings G.numTips} (h : G.IsLinkEdge (G.edge d))
    (h' : Arrives G.arc (acrossPerm G.numCrossings G.numTips) G.linkDarts d d') :
    G.out d' = !G.out d := by
  obtain ⟨n, rfl, -, -⟩ := h'
  rw [G.out_arc, (edge_iterate h n).2]

private theorem sum_four {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- **Flows on the link** have potentials on the faces of the arcs that are pulled straight. -/
theorem exists_potential_linkDarts {r : Perm G.linkDarts}
    (hr : ∀ t : G.linkDarts,
      Arrives G.arc (acrossPerm G.numCrossings G.numTips) G.linkDarts t (r t))
    {z : G.linkDarts → ℤ} (hz : ∀ t, z (r t) = -z t)
    (hc : ∀ (c : Fin G.numCrossings) (h : ∀ i, Sum.inl (c, i) ∈ G.linkDarts),
      ∑ i, z ⟨Sum.inl (c, i), h i⟩ = 0) :
    ∃ g : Dart G.numCrossings G.numTips → ℚ, ∀ t : G.linkDarts,
      g (G.rot (r t)) = g t ∧ (z t : ℚ) = g t - g (r t) := by
  obtain ⟨w, hw, hwe, hwa⟩ := exists_extension (e := G.arc)
    (a := acrossPerm G.numCrossings G.numTips) G.arc_arc across_across
    (fun _ => across_mem_linkDarts) hr hz
  have hwp : ∀ p, w (Sum.inr p) = 0 := fun p => by
    have h := hwa (Sum.inr p) inr_notMem_linkDarts
    change w (Sum.inr p) = -w (Sum.inr p) at h
    omega
  have hwc : ∀ c, ∑ i, w (Sum.inl (c, i)) = 0 := by
    intro c
    by_cases h : ∀ i, Sum.inl (c, i) ∈ G.linkDarts
    · rw [← hc c h]
      exact Finset.sum_congr rfl fun i _ => hw ⟨_, h i⟩
    · have h' : ∀ i, w (Sum.inl (c, i + 2)) = -w (Sum.inl (c, i)) := fun i =>
        hwa (Sum.inl (c, i)) fun hi => h fun j => inl_mem_linkDarts.2 (inl_mem_linkDarts.1 hi)
      have h₂ : w (Sum.inl (c, 2)) = -w (Sum.inl (c, 0)) := h' 0
      have h₃ : w (Sum.inl (c, 3)) = -w (Sum.inl (c, 1)) := h' 1
      rw [sum_four, h₂, h₃]
      ring
  obtain ⟨g, hg, hgw⟩ := CombinatorialMapB.exists_face_potential G.rot G.arc G.arc_arc G.arc_ne
    ((isPlanar_iff_euler _ _).1 G.planar) (fun d => (w d : ℚ)) (fun d => by rw [hwe, Int.cast_neg])
    fun u hu => by
      have h₁ : ∀ c, ∑ i, u (Sum.inl (c, i)) * (w (Sum.inl (c, i)) : ℚ) = 0 := by
        intro c
        have h : ∀ i, u (Sum.inl (c, i + 1)) = u (Sum.inl (c, i)) := fun i => hu (Sum.inl (c, i))
        have e₁ : u (Sum.inl (c, 1)) = u (Sum.inl (c, 0)) := h 0
        have e₂ : u (Sum.inl (c, 2)) = u (Sum.inl (c, 1)) := h 1
        have e₃ : u (Sum.inl (c, 3)) = u (Sum.inl (c, 2)) := h 2
        have e := hwc c
        rw [sum_four] at e
        rw [sum_four, e₃, e₂, e₁, ← mul_add, ← mul_add, ← mul_add]
        exact mul_eq_zero_of_right _ (by exact_mod_cast e)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_zero fun c _ => h₁ c, zero_add]
      exact Finset.sum_eq_zero fun p _ => by rw [hwp, Int.cast_zero, mul_zero]
  have hga : ∀ d, g (G.rot d) = g (G.arc d) := fun d => by rw [← hg (G.arc d), G.arc_arc]
  -- nothing flows on the graph
  have hgraph : ∀ {d}, ¬G.IsLinkEdge (G.edge d) → w d = 0 := by
    intro d hd
    obtain ⟨p, hp⟩ := not_forall_not.1 hd
    have key : ∀ x y, Relation.EqvGen (fun x y => y = G.arc x ∨ y = across x) x y →
        ¬G.IsLinkEdge (G.edge x) → (w x = 0 ↔ w y = 0) := by
      intro x y h
      induction h with
      | rel x y h =>
        intro hx
        obtain rfl | rfl := h
        · rw [hwe, neg_eq_zero]
        · exact neg_eq_zero.symm.trans (by rw [← hwa x fun h => hx (isLinkEdge_of_mem h)]; rfl)
      | refl x => exact fun _ => Iff.rfl
      | symm x y h ih => exact fun hy => (ih ((G.edge_eq_iff x y).2 h ▸ hy)).symm
      | trans x y z h _ ih ih' =>
        exact fun hx => (ih hx).trans (ih' ((G.edge_eq_iff x y).2 h ▸ hx))
    exact (key _ _ ((G.edge_eq_iff _ _).1 hp) (hp ▸ hd)).1 (hwp p)
  refine ⟨g, fun t => ?_⟩
  obtain ⟨n, hn, hnT, hlt⟩ := hr t
  have ht := isLinkEdge_of_mem t.2
  have hwalk : ∀ k ≤ n, g ((acrossPerm G.numCrossings G.numTips * G.arc)^[k] t) = g t ∧
      w ((acrossPerm G.numCrossings G.numTips * G.arc)^[k] t) = w t := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      have hT := hlt k (by omega)
      have hd := (edge_iterate ht k).1
      rw [iterate_succ_apply']
      generalize (acrossPerm G.numCrossings G.numTips * G.arc)^[k] t = d at ih₁ ih₂ hT hd
      rw [← ih₁, ← ih₂]
      refine ⟨?_, (hwa _ hT).trans (by rw [hwe, neg_neg])⟩
      have he : G.IsLinkEdge (G.edge (G.arc d)) := by rwa [G.edge_arc, hd]
      rcases h : G.arc d with ⟨c, i⟩ | p
      · rw [h] at he hT
        -- the other strand at this crossing belongs to the graph
        have hw₀ : w (Sum.inl (c, i + 1)) = 0 := by
          refine hgraph fun h' => hT (inl_mem_linkDarts.2 fun j => ?_)
          have e₂ : ∀ j, G.edge (Sum.inl (c, j + 2)) = G.edge (Sum.inl (c, j)) := fun j =>
            G.edge_across (Sum.inl (c, j))
          have hj : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
          obtain rfl | rfl | rfl | rfl := hj i j
          exacts [he, h', e₂ i ▸ he, e₂ (i + 1) ▸ h']
        have h₁ : g (Sum.inl (c, i + 1)) = g d :=
          (hga (Sum.inl (c, i))).trans (by rw [← h, G.arc_arc])
        have h₂ : g (Sum.inl (c, i + 1)) = g (G.arc (Sum.inl (c, i + 1))) := by
          have h := hgw (Sum.inl (c, i + 1))
          rwa [hw₀, Int.cast_zero, eq_comm, sub_eq_zero] at h
        have h₃ : g (Sum.inl (c, i + 1 + 1)) = g (G.arc (Sum.inl (c, i + 1))) :=
          hga (Sum.inl (c, i + 1))
        have h₄ : (acrossPerm G.numCrossings G.numTips * G.arc) d = Sum.inl (c, i + 1 + 1) := by
          rw [Perm.mul_apply, h, add_assoc]
          rfl
        rw [h₄, h₃, ← h₂, h₁]
      · exact absurd (congrArg G.edge h).symm (he p)
  obtain ⟨h₁, h₂⟩ := hwalk n le_rfl
  rw [hn, hg, h₁, ← hw t, ← h₂, hgw, h₁]
  exact ⟨rfl, rfl⟩

/-- An oriented link diagram whose crossings are the crossings of the link with itself has the block
of the linking matrix at the components of the link. -/
theorem linkingMatrix_eq_of_crossings [DecidableEq ι] {D : Diagram.PD} {o : D.Orientation}
    {f : D.Crossing ↪ Fin G.numCrossings} {e : D.Component ≃ {i // G.IsLinkEdge i}}
    (hf : ∀ c, (∃ c', f c' = c) ↔ ∀ i, G.IsLinkEdge (G.edge (Sum.inl (c, i))))
    (hover : ∀ c, D.oddOver c = G.oddOver (f c))
    (hout : ∀ c i, o.out (c, i) = G.out (Sum.inl (f c, i)))
    (he : ∀ c i, (e (D.componentOf (c, i))).1 = G.edge (Sum.inl (f c, i))) (a b : D.Component) :
    D.linkingMatrix o a b = G.linkingMatrix (e a) (e b) := by
  have hupper : ∀ c : D.Crossing, (e ((ofLink D o).upper c)).1 = G.upper (f c) := fun c => by
    refine (he c (if D.oddOver c then 1 else 0)).trans ?_
    rw [hover]
    rfl
  have hlower : ∀ c : D.Crossing, (e ((ofLink D o).lower c)).1 = G.lower (f c) := fun c => by
    refine (he c (if D.oddOver c then 0 else 1)).trans ?_
    rw [hover]
    rfl
  have hsign : ∀ c : D.Crossing, (ofLink D o).sign c = G.sign (f c) := fun c => by
    change (if (o.out (c, 0) == o.out (c, 1)) != D.oddOver c then (1 : ℤ) else -1) = _
    rw [hover, hout, hout]
    rfl
  unfold Diagram.PD.linkingMatrix linkingMatrix
  rw [Matrix.of_apply, Matrix.of_apply]
  refine Finset.sum_nbij f (fun c hc => ?_) f.injective.injOn (fun c hc => ?_) fun c _ => hsign c
  · obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hupper c).symm, (hlower c).symm⟩
  · obtain ⟨-, hb, ha⟩ := Finset.mem_filter.1 hc
    obtain ⟨c', rfl⟩ := (hf c).2 fun i => by
      have e₂ : G.edge (Sum.inl (c, 2)) = G.edge (Sum.inl (c, 0)) := G.edge_across (Sum.inl (c, 0))
      have e₃ : G.edge (Sum.inl (c, 3)) = G.edge (Sum.inl (c, 1)) := G.edge_across (Sum.inl (c, 1))
      have h : G.IsLinkEdge (G.edge (Sum.inl (c, 0))) ∧
          G.IsLinkEdge (G.edge (Sum.inl (c, 1))) := by
        unfold upper at hb
        unfold lower at ha
        cases h : G.oddOver c <;> simp only [h] at ha hb
        exacts [⟨hb ▸ (e b).2, ha ▸ (e a).2⟩, ⟨ha ▸ (e a).2, hb ▸ (e b).2⟩]
      have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      obtain rfl | rfl | rfl | rfl := hi i
      exacts [h.1, h.2, e₂ ▸ h.1, e₃ ▸ h.2]
    exact ⟨c', Finset.mem_filter.2 ⟨Finset.mem_univ _,
      e.injective (Subtype.ext ((hupper c').trans hb)),
      e.injective (Subtype.ext ((hlower c').trans ha))⟩, rfl⟩

private theorem eqvGen_apply_iff {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (J : α ≃ β)
    (h : ∀ x y, R x y ↔ S (J x) (J y)) (x y : α) :
    Relation.EqvGen R x y ↔ Relation.EqvGen S (J x) (J y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel x y hxy => exact .rel _ _ ((h x y).1 hxy)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  · have key : ∀ s t, Relation.EqvGen S s t → Relation.EqvGen R (J.symm s) (J.symm t) := by
      intro s t hst
      induction hst with
      | rel s t hst => exact .rel _ _ ((h _ _).2 (by simpa using hst))
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using key (J x) (J y)

/-- **The link diagram without the graph.**  Leaving the graph `T` out of a regular planar
projection of a link `L` together with `T` gives an oriented diagram of `L`: its crossings `c` are
the crossings `f c` of the projection at which both strands belong to `L`, with the same upper
strand and the same directions, and its arcs are those of the projection, pulled straight through
the crossings with `T`.  Its components correspond to the edges of `L ∪ T` without ends at vertices,
and its linking matrix is the block of the linking matrix of the projection at these edges. -/
theorem exists_linkDiagram [DecidableEq ι] (G : GraphPD ι) :
    ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Crossing ↪ Fin G.numCrossings)
      (e : D.Component ≃ {i // ∀ p, G.edge (Sum.inr p) ≠ i}),
      (∀ c, c ∈ Set.range f ↔ ∀ i p, G.edge (Sum.inr p) ≠ G.edge (Sum.inl (c, i))) ∧
      (∀ c i, Arrives G.arc (acrossPerm G.numCrossings G.numTips) G.linkDarts (Sum.inl (f c, i))
        (Sum.inl (f (D.edge (c, i)).1, (D.edge (c, i)).2))) ∧
      (∀ c, D.oddOver c = G.oddOver (f c)) ∧
      (∀ c i, o.out (c, i) = G.out (Sum.inl (f c, i))) ∧
      (∀ c i, (e (D.componentOf (c, i))).1 = G.edge (Sum.inl (f c, i))) ∧
      ∀ a b, D.linkingMatrix o a b = G.linkingMatrix (e a) (e b) := by
  classical
  obtain ⟨r, hrr, hr⟩ := exists_return (e := G.arc) (a := acrossPerm G.numCrossings G.numTips)
    G.arc_arc across_across fun _ => across_mem_linkDarts
  -- the crossings and darts that are kept
  obtain ⟨m, ⟨φ⟩⟩ : ∃ m, Nonempty
      (Fin m ≃ {c : Fin G.numCrossings // ∀ i, G.IsLinkEdge (G.edge (Sum.inl (c, i)))}) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin m × ZMod 4 ≃ G.linkDarts, ∀ x, (J x).1 = Sum.inl ((φ x.1).1, x.2) := by
    refine ⟨Equiv.ofBijective (fun x => ⟨Sum.inl ((φ x.1).1, x.2), inl_mem_linkDarts.2 (φ x.1).2⟩)
      ⟨fun x y h => ?_, ?_⟩, fun _ => rfl⟩
    · have h := Sum.inl_injective (congrArg Subtype.val h)
      exact Prod.ext (φ.injective (Subtype.ext (Prod.ext_iff.1 h).1)) (Prod.ext_iff.1 h).2
    · rintro ⟨_, c, i, rfl, h⟩
      exact ⟨(φ.symm ⟨c, h⟩, i), by simp⟩
  have hlink : ∀ t : G.linkDarts, G.IsLinkEdge (G.edge t) := fun t => isLinkEdge_of_mem t.2
  have hout : ∀ t, G.out (r t) = !G.out t := fun t => out_of_arrives (hlink t) (hr t)
  -- the diagram
  obtain ⟨ed, hed⟩ : ∃ ed : Fin m × ZMod 4 → Fin m × ZMod 4, ∀ x, J (ed x) = r (J x) :=
    ⟨fun x => J.symm (r (J x)), fun x => J.apply_symm_apply _⟩
  have hee : ∀ x, ed (ed x) = x := fun x => J.injective (by rw [hed, hed, hrr])
  have hne : ∀ x, ed x ≠ x := fun x h => by
    have h := hout (J x)
    rw [← hed, ‹ed x = x›] at h
    exact Bool.not_ne_self _ h.symm
  have hflow : ∀ z : Fin m × ZMod 4 → ℤ, (∀ d, z (ed d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) →
      ∃ g : Fin m × ZMod 4 → ℚ, (∀ d, g ((ed d).1, (ed d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (ed d) := by
    intro z hz hc
    obtain ⟨g, hg⟩ := exists_potential_linkDarts hr (z := fun t => z (J.symm t))
      (fun t => by rw [← hz]; exact congrArg z (J.injective (by simp [hed])))
      fun c h => by
        have hc' := inl_mem_linkDarts.1 (h 0)
        rw [← hc (φ.symm ⟨c, hc'⟩)]
        exact Finset.sum_congr rfl fun i _ => congrArg z (J.injective (Subtype.ext (by simp [hJ])))
    refine ⟨fun x => g (J x), fun x => ?_, fun x => ?_⟩
    · have h := (hg (J x)).1
      rw [← hed, hJ] at h
      exact (congrArg g (hJ _)).trans h
    · have h := (hg (J x)).2
      rwa [← hed, J.symm_apply_apply] at h
  obtain ⟨l, ⟨ψ⟩⟩ : ∃ l, Nonempty
      (Fin l ≃ {i : {i // G.IsLinkEdge i} // ¬∃ t : G.linkDarts, G.edge t = i}) :=
    ⟨_, ⟨(Finite.equivFin _).symm⟩⟩
  let D : Diagram.PD :=
    { numCrossings := m
      edge := ed
      edge_edge := hee
      edge_ne := hne
      isOver := Diagram.PD.overOfOdd fun c => G.oddOver (φ c)
      isOver_rot := Diagram.PD.overOfOdd_rot _
      loops := l
      planar := ⟨⟨hee, Diagram.faceCount_eq_of_flows ed hee hne hflow⟩⟩ }
  let o : D.Orientation :=
    { out := fun x => G.out (J x)
      out_edge := fun x => by
        change G.out (J (ed x)) = _
        rw [hed, hout]
      out_opp := fun x => by
        rw [hJ, hJ]
        exact G.out_opp _ _
      loopDir := fun _ => true }
  -- the components
  obtain ⟨a, ha⟩ : ∃ a : Perm G.linkDarts, ∀ t : G.linkDarts, (a t).1 = across t.1 :=
    ⟨(acrossPerm _ _).subtypePerm fun _ => across_mem_linkDarts, fun _ => rfl⟩
  have haa : ∀ t, a (a t) = t := fun t => Subtype.ext (by rw [ha, ha, across_across])
  have hJa : ∀ x, J (D.opp x) = a (J x) := fun x => Subtype.ext (by
    rw [ha, hJ, hJ]
    rfl)
  have hret : Perm.IsFirstReturn (G.arc * acrossPerm G.numCrossings G.numTips) G.linkDarts
      (r * a) := by
    intro t
    obtain ⟨n, hn, -, hlt⟩ := hr (a t)
    have h : ∀ k, G.arc ((acrossPerm G.numCrossings G.numTips * G.arc)^[k] (a t)) =
        ((G.arc * acrossPerm G.numCrossings G.numTips) ^ (k + 1)) t := by
      intro k
      have h : Semiconj G.arc (acrossPerm G.numCrossings G.numTips * G.arc)
        (G.arc * acrossPerm G.numCrossings G.numTips) := fun _ => rfl
      rw [(h.iterate_right k).eq, ← Perm.iterate_eq_pow, iterate_succ_apply, ha]
      rfl
    refine ⟨n + 1, n.succ_pos, hn.trans (h n), fun j hj hjn => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [← h]
    exact hlt i (by omega)
  have hcomp : ∀ x y, D.componentSetoid x y ↔ G.edge (J x) = G.edge (J y) := by
    intro x y
    rw [G.edge_eq_iff]
    refine (eqvGen_apply_iff J (fun x y => ?_) x y).trans (hret.eqvGen_iff G.arc_arc
      (σ := acrossPerm G.numCrossings G.numTips) across_across hrr haa ha (J x) (J y))
    rw [← hed, ← hJa, J.injective.eq_iff, J.injective.eq_iff]
  have hlive : ∀ q : Quotient D.componentSetoid, ∃ i : {i : {i // G.IsLinkEdge i} //
      ∃ t : G.linkDarts, G.edge t = i}, ∀ x, Quotient.mk _ x = q → G.edge (J x) = i := by
    intro q
    induction q using Quotient.inductionOn with
    | h x => exact ⟨⟨⟨_, hlink (J x)⟩, J x, rfl⟩, fun y hy => (hcomp y x).1 (Quotient.exact hy)⟩
  choose c hc using hlive
  have hc' : Bijective c := by
    constructor
    · intro q q' h
      induction q using Quotient.inductionOn with
      | h x =>
        induction q' using Quotient.inductionOn with
        | h y => exact Quotient.sound ((hcomp x y).2 ((hc _ x rfl).trans (h ▸ (hc _ y rfl).symm)))
    · rintro ⟨i, t, ht⟩
      exact ⟨Quotient.mk _ (J.symm t), Subtype.ext (Subtype.ext
        ((hc _ (J.symm t) rfl).symm.trans (by rw [J.apply_symm_apply, ht])))⟩
  let e : D.Component ≃ {i // G.IsLinkEdge i} :=
    (Equiv.sumCongr (Equiv.ofBijective c hc') ψ).trans (Equiv.sumCompl _)
  have he : ∀ x, (e (D.componentOf x)).1 = G.edge (J x) := fun x => (hc _ x rfl).symm
  have hover : ∀ c, D.oddOver c = G.oddOver (φ c) := fun c => by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == G.oddOver (φ c)) = _
    simp
  let f : D.Crossing ↪ Fin G.numCrossings :=
    ⟨fun c => (φ c).1, fun c c' h => φ.injective (Subtype.ext h)⟩
  have hcross : ∀ c, (∃ c', f c' = c) ↔ ∀ i, G.IsLinkEdge (G.edge (Sum.inl (c, i))) := fun c =>
    ⟨fun ⟨c', h⟩ => h ▸ (φ c').2, fun h =>
      ⟨φ.symm ⟨c, h⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨c, h⟩)⟩⟩
  have hout' : ∀ c i, o.out (c, i) = G.out (Sum.inl (f c, i)) := fun c i =>
    congrArg G.out (hJ (c, i))
  have he' : ∀ c i, (e (D.componentOf (c, i))).1 = G.edge (Sum.inl (f c, i)) := fun c i =>
    (he _).trans (congrArg G.edge (hJ (c, i)))
  refine ⟨D, o, f, e, hcross, fun c i => ?_, hover, hout', he',
    linkingMatrix_eq_of_crossings hcross hover hout' he'⟩
  have h := hr (J (c, i))
  rwa [← hed, hJ, hJ] at h

end FurtherTheory.GraphPD
