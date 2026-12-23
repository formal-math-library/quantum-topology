import Canon.Jacobi.TangleInsertion
import Canon.Lemmas.Jacobi.CloseLegs
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.LineClosure
import Canon.Lemmas.Jacobi.OpenAt
import Canon.Lemmas.Jacobi.SymmetrizationInjective

/-!
# The vertex action of Vogel's `Λ` on the Mercedes-Benz diagram is injective

An element `u` of `Λ` acts on the Mercedes-Benz closed diagram `t₁` by replacing its trivalent
vertex: the three legs of `u` are attached to the Wilson loop. The map `u ↦ u · t₁` from `Λ` to
the space of closed diagrams is injective (Chmutov–Duzhin–Mostovoy, Lemma 7.4.4).

The proof follows the book. By STU at the first two legs, the difference of `u · t₁` and the
same diagram with these two legs exchanged is a closed diagram with two legs, in which the first
two legs of `u` end at a new trivalent vertex; as `u` is antisymmetric, this is `2 (u · t₁)`. A
closed diagram with two legs is the symmetrization of the open diagram with the same graph, and
the symmetrization map and the closing of the line are injective, so the class of that open
diagram is determined. Gluing its two legs gives, up to sign, the graph without legs in which the
three legs of `u` end at a new vertex, and opening this graph at the new vertex gives `6 u` back.

## Main definitions

* `Jacobi.closedToOpen k`: the linear map from closed diagrams to open diagrams that undoes the
  symmetrization and the closing of the line.
* `Jacobi.attachLoop k`: attaching the three legs of a graph to the Wilson loop.

## Main results

* `Jacobi.closedToOpen_of`: a closed diagram with at most two legs goes to the open diagram with
  the same graph.
* `Jacobi.Space.closeLegs_cls_fused`: gluing the two legs of a graph in which two of three legs
  were merged gives the closure of the graph by a new vertex, up to sign.
* `Jacobi.mercedesAct_eq_attachLoop`: the vertex action on `t₁` attaches the legs to the loop.
* `Jacobi.mercedesAct_injective`: the vertex action of `Λ` on `t₁` is injective.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

section twoLegs

/-- On the line, every ordering of the legs of a diagram with at most two legs gives the class of
the diagram: the two orderings of two legs differ by a rotation. -/
theorem TangleSpace.of_line_setLegs_of_numLegs_le_two (k : Type*) [CommRing k]
    [Invertible (2 : k)] (D : TangleDiagram Unit) (h : D.numLegs () ≤ 2) {l : List D.L}
    (hl : l.Perm (D.legs ())) :
    of k (fun _ : Unit => SiteKind.interval) (D.setLegs () l) =
      of k (fun _ : Unit => SiteKind.interval) D := by
  obtain ⟨n, hn⟩ := isRotated_of_perm_of_length_le_two hl h
  rw [← of_setLegs_rotate_line k D hl n, hn, setLegs_self]

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetrization of an open diagram with at most two legs is the diagram itself, its legs
placed on the line in their order. -/
theorem symmetrizationAt_interval_of_numLegs_le_two (D : TangleDiagram Unit)
    (h : D.numLegs () ≤ 2) :
    symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.interval)
        (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (of k (fun _ : Unit => SiteKind.asterisk) D) =
      of k (fun _ : Unit => SiteKind.interval) D := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  have h1 : symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
      (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (of k (fun _ : Unit => SiteKind.asterisk) D) =
      ((D.numLegs ()).factorial : k)⁻¹ •
        ((D.legs ()).permutations.map fun l =>
          of k (fun _ : Unit => SiteKind.interval) (D.setLegs () l)).sum :=
    lift_of _ _ _ _ _ _ D
  have h2 : (D.legs ()).permutations.map (fun l =>
      of k (fun _ : Unit => SiteKind.interval) (D.setLegs () l)) =
      (D.legs ()).permutations.map fun _ => of k (fun _ : Unit => SiteKind.interval) D :=
    List.map_congr_left fun l hl =>
      of_line_setLegs_of_numLegs_le_two k D h (List.mem_permutations.mp hl)
  rw [h1, h2, List.map_const', List.sum_replicate, List.length_permutations]
  exact factorial_inv_smul_nsmul _ _

/-- The passage from closed diagrams to open diagrams that undoes the symmetrization: the Wilson
loop is cut into a line, and the legs on the line are set free by the left inverse of the
symmetrization map. -/
def closedToOpen : ClosedSpace k →ₗ[k] OpenSpace k :=
  haveI : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  (pbwLift k () (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.interval) rfl rfl
    (fun t ht => absurd (Subsingleton.elim t ()) ht) (fun _ => by simp)).comp (lineCut k)

/-- A closed diagram with at most two legs goes to the open diagram with the same graph. -/
theorem closedToOpen_of (D : TangleDiagram Unit) (h : D.numLegs () ≤ 2) :
    closedToOpen k (of k (fun _ : Unit => SiteKind.circle) D) =
      of k (fun _ : Unit => SiteKind.asterisk) D := by
  rw [closedToOpen, LinearMap.comp_apply, lineCut_of,
    ← symmetrizationAt_interval_of_numLegs_le_two k D h]
  exact pbwLift_symmetrizationAt_of rfl rfl (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun _ => by simp) D

end twoLegs

section fused

variable {V : Type*} [DecidableEq V]

/-- A graph with three legs in which the legs `0` and `1` are merged at a new vertex has two
legs. Gluing these two gives the closure of the graph by a new vertex, with two half-edges of
that vertex exchanged: the merged graph is the closure cut open at an edge of the new vertex. -/
theorem Diagram.glue_fused_eq_close_conj (G : Diagram V (Fin 3)) (hG : G.LegsOnVertices)
    (Φ : Diagram (Option V) {l : Fin 3 // l ≠ 1})
    (h1 : ∀ x : HalfEdge V (Fin 3),
      Φ.pair (fuseEquiv (V := V) (0 : Fin 3) 1 (by decide) (Sum.inl x)) =
        fuseEquiv (0 : Fin 3) 1 (by decide) (Sum.inl (G.pair x)))
    (h2 : Φ.pair (Sum.inr ⟨0, by decide⟩) = Sum.inl (none, 0))
    (hv : Φ.GlueValid (Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ⟨2, by decide⟩))
    (e : {l : {l : Fin 3 // l ≠ 1} //
      Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ⟨2, by decide⟩ l = l} ≃ Empty) :
    (Φ.glue _ hv).relabelLegs e =
      G.close.conj (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2))) := by
  have hm0 : Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ⟨2, by decide⟩ ⟨2, by decide⟩ ≠
      ⟨2, by decide⟩ := by
    rw [Equiv.swap_apply_right]
    exact fun e => absurd (congrArg Subtype.val e) (by decide)
  have key : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
  -- the pairing of the closure, with the two half-edges exchanged
  have hCsome : ∀ (v : V) (i : Fin 3),
      (G.close.conj (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)))).pair
          (Sum.inl (some v, i)) =
        Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2))
          (closeEquiv V (G.pair (Sum.inl (v, i)))) := by
    intro v i
    rw [Diagram.conj, Diagram.map_pair]
    have h3 : (Equiv.swap (Sum.inl (none, 0) : HalfEdge (Option V) Empty)
        (Sum.inl (none, 2))).symm (Sum.inl (some v, i)) = Sum.inl (some v, i) := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [h3]
    exact congrArg _ (close_pair_apply G (Sum.inl (v, i)))
  -- the two graphs have the same edges at the half-edges of the old vertices
  have hA : ∀ (v : V) (i : Fin 3),
      ((Φ.glue _ hv).relabelLegs e).pair (Sum.inl (some v, i)) =
        (G.close.conj (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)))).pair
          (Sum.inl (some v, i)) := by
    intro v i
    rw [relabelLegs_pair_inl, hCsome]
    have hF := h1 (Sum.inl (v, i))
    rw [fuseEquiv_inl_inl] at hF
    rcases hp : G.pair (Sum.inl (v, i)) with ⟨w, j⟩ | l
    · rw [hp, fuseEquiv_inl_inl] at hF
      rw [glue_pair_inl _ hv hF]
      change Sum.inl (some w, j) = _
      exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
    · rw [hp] at hF
      rcases key l with rfl | rfl | rfl
      · rw [fuseEquiv_inl_inr_left] at hF
        rw [glue_pair_inl _ hv hF]
        change Sum.inl (none, 2) = Equiv.swap _ _ (Sum.inl (none, 0))
        rw [Equiv.swap_apply_left]
      · rw [fuseEquiv_inl_inr_right] at hF
        rw [glue_pair_inl _ hv hF]
        change Sum.inl (none, 1) = Equiv.swap _ _ (Sum.inl (none, 1))
        exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
      · rw [fuseEquiv_inl_inr_of_ne _ _ _ (by decide) (by decide)] at hF
        have h4 : Φ.pair (Sum.inr (Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1})
            ⟨2, by decide⟩ ⟨2, by decide⟩)) = Sum.inl (none, 0) := by
          rw [Equiv.swap_apply_right]
          exact h2
        rw [glue_pair_of_leg _ hv hm0 hF h4]
        change Sum.inl (none, 0) = Equiv.swap _ _ (Sum.inl (none, 2))
        rw [Equiv.swap_apply_right]
  -- a half-edge of the new vertex is joined to a half-edge of an old vertex
  have hCnone : ∀ i i' : Fin 3,
      Equiv.swap (Sum.inl (none, 0) : HalfEdge (Option V) Empty) (Sum.inl (none, 2))
        (Sum.inl (none, i')) = Sum.inl (none, i) →
      ∃ w j, (G.close.conj (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)))).pair
        (Sum.inl (none, i)) = Sum.inl (some w, j) := by
    intro i i' hi
    obtain ⟨⟨w, j⟩, hw⟩ := hG i'
    refine ⟨w, j, ?_⟩
    have h3 := close_pair_apply G (Sum.inr i')
    rw [hw] at h3
    rw [Diagram.conj, Diagram.map_pair, ← hi, Equiv.symm_apply_apply]
    change Equiv.swap _ _ (G.close.pair (closeEquiv V (Sum.inr i'))) = _
    rw [h3]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [closeEquiv]) (by simp [closeEquiv])
  ext z
  rcases z with ⟨_ | v, i⟩ | z
  · obtain ⟨w, j, hw⟩ : ∃ w j,
        (G.close.conj (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)))).pair
          (Sum.inl (none, i)) = Sum.inl (some w, j) := by
      rcases key i with rfl | rfl | rfl
      · exact hCnone 0 2 (Equiv.swap_apply_right _ _)
      · exact hCnone 1 1 (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp))
      · exact hCnone 2 0 (Equiv.swap_apply_left _ _)
    have h3 := hA w j
    rw [← hw, Diagram.pair_pair] at h3
    rw [hw, ← h3, Diagram.pair_pair]
    exact hw
  · exact hA v i
  · exact z.elim

variable (k : Type*) [CommRing k] [Fintype V]

/-- Closing up the two legs of a graph with three legs in which the legs `0` and `1` are merged
at a new vertex gives the closure of the graph by a new vertex, up to sign. -/
theorem Space.closeLegs_cls_fused (G : Diagram V (Fin 3)) (hG : G.LegsOnVertices)
    (Φ : Diagram (Option V) {l : Fin 3 // l ≠ 1})
    (h1 : ∀ x : HalfEdge V (Fin 3),
      Φ.pair (fuseEquiv (V := V) (0 : Fin 3) 1 (by decide) (Sum.inl x)) =
        fuseEquiv (0 : Fin 3) 1 (by decide) (Sum.inl (G.pair x)))
    (h2 : Φ.pair (Sum.inr ⟨0, by decide⟩) = Sum.inl (none, 0)) :
    Space.closeLegs k {l : Fin 3 // l ≠ 1} (Φ.cls k) = - G.close.cls k := by
  have hab : (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ≠ ⟨2, by decide⟩ :=
    fun e => absurd (congrArg Subtype.val e) (by decide)
  have hall : ∀ l : {l : Fin 3 // l ≠ 1}, l = ⟨0, by decide⟩ ∨ l = ⟨2, by decide⟩ := by decide
  have hm : (∀ l, Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ⟨2, by decide⟩
      (Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ⟨2, by decide⟩ l) = l) ∧
      ∀ l, Equiv.swap (⟨0, by decide⟩ : {l : Fin 3 // l ≠ 1}) ⟨2, by decide⟩ l ≠ l := by
    refine ⟨Equiv.swap_apply_self _ _, fun l => ?_⟩
    rcases hall l with rfl | rfl
    · rw [Equiv.swap_apply_left]
      exact hab.symm
    · rw [Equiv.swap_apply_right]
      exact hab
  rw [Space.closeLegs_of_pair k hab hall, Space.closeAlong, dif_pos hm, LinearMap.comp_apply,
    Space.contract_cls, one_pow, one_smul, Space.relabelLegs_cls,
    Diagram.glue_fused_eq_close_conj G hG Φ h1 h2, Diagram.cls_swap_slots _ _ (by decide)]

end fused

section mercedes

variable (k : Type*) [CommRing k]

/-- Attaching the three legs of a graph to the Wilson loop, in the order `0, 1, 2` along its
orientation, as a linear map from the space of graphs with three legs to the space of closed
diagrams: the Mercedes-Benz diagram with the graph in place of its vertex. A graph with a
trivalent vertex that is joined to no leg goes to zero. -/
def attachLoop : Space k (Fin 3) →ₗ[k] ClosedSpace k :=
  ofGraph (fun _ : Unit => SiteKind.circle) mercedesDiagram

variable {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V (Fin 3))

/-- The Mercedes-Benz diagram with the graph `G` in place of its vertex, and its first two legs
merged at a new vertex: a diagram with two legs. -/
abbrev fusedMercedes (h : G.LegLinked) : TangleDiagram Unit :=
  (mercedesDiagram.withGraph G h).fuse (0 : Fin 3) (1 : Fin 3) (show (0 : Fin 3) ≠ 1 by decide)

/-- The merged diagram has two legs. -/
theorem numLegs_fusedMercedes (h : G.LegLinked) : (fusedMercedes G h).numLegs () = 2 := rfl

/-- Closing up the two legs of the merged diagram gives the closure of the graph by a new
vertex, up to sign. -/
theorem closeLegs_of_fusedMercedes (hG : G.LegsOnVertices) (h : G.LegLinked) :
    OpenSpace.closeLegs k (of k (fun _ : Unit => SiteKind.asterisk) (fusedMercedes G h)) =
      - G.close.cls k := by
  rw [OpenSpace.closeLegs_of]
  exact Space.closeLegs_cls_fused k G hG (fusedMercedes G h).graph
    (fun x => fuse_pair_emb (mercedesDiagram.withGraph G h) _ x)
    (fuse_pair_leg (mercedesDiagram.withGraph G h) _)

/-- STU on the Wilson loop: the merged diagram is the difference of the two diagrams in which
the first two legs of the graph are attached to the loop in the two orders. -/
theorem of_fusedMercedes (h : G.LegLinked) :
    of k (fun _ : Unit => SiteKind.circle) (fusedMercedes G h) =
      attachLoop k (G.cls k) -
        attachLoop k (Space.relabelLegs k (Equiv.swap (0 : Fin 3) 1) (G.cls k)) := by
  have hstu := of_stu (k := k) (κ := fun _ : Unit => SiteKind.circle)
    (mercedesDiagram.withGraph G h) (s := ()) (l₁ := []) (l₂ := [(2 : Fin 3)])
    (p := (0 : Fin 3)) (q := (1 : Fin 3)) (show (0 : Fin 3) ≠ 1 by decide) (Or.inr rfl) rfl
  have h1 : attachLoop k (G.cls k) =
      of k (fun _ : Unit => SiteKind.circle) (mercedesDiagram.withGraph G h) :=
    ofGraph_cls _ mercedesDiagram G h
  have h2 : attachLoop k (Space.relabelLegs k (Equiv.swap (0 : Fin 3) 1) (G.cls k)) =
      of k (fun _ : Unit => SiteKind.circle)
        ((mercedesDiagram.withGraph G h).permLegs (Equiv.swap (0 : Fin 3) (1 : Fin 3))) :=
    (ofGraph_relabelLegs (D := mercedesDiagram.permLegs (Equiv.swap (0 : Fin 3) (1 : Fin 3)))
      (E := mercedesDiagram) (fun _ : Unit => SiteKind.circle) (Equiv.swap (0 : Fin 3) (1 : Fin 3))
      (fun _ => SiteKind.SameLegs.of_eq _ (show ([0, 1, 2] : List (Fin 3)) =
        List.map (Equiv.swap (0 : Fin 3) 1) (List.map (Equiv.swap (0 : Fin 3) 1) [0, 1, 2])
        by decide)) (G.cls k)).trans
      (ofGraph_cls _ (mercedesDiagram.permLegs (Equiv.swap (0 : Fin 3) (1 : Fin 3))) G h)
  rw [h1, h2]
  exact hstu

end mercedes

/-- The vertex action on the Mercedes-Benz diagram attaches the three legs of an element of `Λ`
to the Wilson loop. -/
theorem mercedesAct_eq_attachLoop (u : Lambda) : mercedesAct u = attachLoop ℚ (Lambda.val u) := by
  have h : mercedesAct u = TangleSpace.ofGraph (fun _ : Unit => SiteKind.circle) mercedesDiagram
      (mercedesDiagram.graph.insertAt ℚ (0 : Fin 1) (Lambda.val u)) := rfl
  have h2 : mercedesDiagram.graph.insertAt ℚ (0 : Fin 1) (Lambda.val u) = Lambda.val u :=
    Diagram.tripod_insertAt (Lambda.val_mem_conn u)
  rw [h2] at h
  exact h

/-- The closed diagram with two legs that STU yields from an element of the connected part
attached to the Wilson loop determines, by cutting the loop, freeing the legs and gluing them,
the closure of that element by a new vertex. -/
theorem closeLegs_closedToOpen_attachLoop {x : Space ℚ (Fin 3)}
    (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    OpenSpace.closeLegs ℚ (closedToOpen ℚ (attachLoop ℚ x)) -
      OpenSpace.closeLegs ℚ (closedToOpen ℚ (attachLoop ℚ
        (Space.relabelLegs ℚ (Equiv.swap (0 : Fin 3) 1) x))) = - closeMap ℚ x := by
  refine Submodule.span_induction
    (p := fun x _ => OpenSpace.closeLegs ℚ (closedToOpen ℚ (attachLoop ℚ x)) -
      OpenSpace.closeLegs ℚ (closedToOpen ℚ (attachLoop ℚ
        (Space.relabelLegs ℚ (Equiv.swap (0 : Fin 3) 1) x))) = - closeMap ℚ x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨n, G, hG, rfl⟩
    have hl : G.LegLinked := hG.legLinked (0 : Fin 3)
    rw [← Diagram.cls_fin, ← map_sub, ← map_sub, ← of_fusedMercedes ℚ G hl,
      closedToOpen_of ℚ _ (numLegs_fusedMercedes G hl).le,
      closeLegs_of_fusedMercedes ℚ G hG.legsOnVertices hl, closeMap_cls]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add]
    rw [add_sub_add_comm, hx, hy, neg_add]
  · intro r x _ hx
    simp only [map_smul]
    rw [← smul_sub, hx, smul_neg]

/-- **The vertex action of `Λ` on the Mercedes-Benz diagram is injective**: an element `u` of
Vogel's `Λ` with `u · t₁ = 0` in the space of closed diagrams is zero
(Chmutov–Duzhin–Mostovoy, Lemma 7.4.4). -/
theorem mercedesAct_injective : Function.Injective mercedesAct := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  refine (injective_iff_map_eq_zero mercedesAct).mpr fun u hu => ?_
  have h1 := closeLegs_closedToOpen_attachLoop (Lambda.val_mem_conn u)
  rw [Lambda.relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.neg_smul, one_smul, map_neg,
    ← mercedesAct_eq_attachLoop, hu, neg_zero, sub_self] at h1
  have h2 : closeMap ℚ (Lambda.val u) = 0 := neg_eq_zero.mp h1.symm
  have h3 := openMap_closeMap (R := ℚ) (Lambda.val_mem_conn u)
  rw [h2, map_zero, altLegs_of_sign (fun σ => Lambda.relabelLegs_val u σ)] at h3
  have h4 : Lambda.val u = 0 := by
    rcases smul_eq_zero.mp h3.symm with h | h
    · norm_num at h
    · exact h
  exact Lambda.val_injective (h4.trans (map_zero Lambda.val).symm)

end Jacobi
