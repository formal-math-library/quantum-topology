/-
The configurations of a plaquette and those of its patch.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Double.Operators
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.PatchVertices
import Canon.Lemmas.HigherFusion.WalkerWang.TermCommute
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Locality

/-!
# The configurations of a plaquette and those of its patch

The configurations of the sites of a plaquette that are admissible at the nodes of its loop are
told apart by the patch, and the plaquette operator of the patch does not lead out of them.

## Main results

* `HigherFusion.WalkerWang.plaquetteVertices_plaquetteLoop`: the loop passes the vertices of the
  cycle of the patch and no others.
* `HigherFusion.WalkerWang.patchConfig_injOn`: admissible configurations with one image are equal.
* `HigherFusion.WalkerWang.exists_patchConfig_eq_of_entries_ne_zero`: what the operator of the
  patch makes of the image of a configuration is the image of an admissible configuration.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.Doubling FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P : Plaquette}

/-- The loop of a plaquette passes exactly the vertices of the cycle of its patch. -/
theorem plaquetteVertices_plaquetteLoop (P : Plaquette)
    (v : Bool × Fin (loopLength S P)) :
    v ∈ (plaquetteLoop S P).plaquetteVertices () ↔ v.1 = false := by
  classical
  set L := plaquetteLoop S P
  simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact (Patch.onSide_point (visitOri S P) (fun i => S.route (visit S P i)) x).1
  · obtain ⟨s, i⟩ := v
    intro hs
    obtain rfl : s = false := hs
    have hpos : 0 < (Patch.prism (visitOri S P)).sidePoints L.mid L.corner (false, i, 0) false
        true := by
      change 0 < (Patch.prism (visitOri S P)).sidePoints Patch.midCount
        (Patch.cornerCount (visitOri S P) fun i => S.route (visit S P i)) (false, i, 0) false true
      rw [Patch.sidePoints_eq]
      simp [Patch.onSide]
    obtain ⟨⟨⟩, ⟨n, hn | hn⟩, -⟩ := L.cover ⟨(false, i, 0), false, true, ⟨0, hpos⟩⟩
    · exact ⟨_, L.mem_loop_iff_iterate.2 ⟨n, hn⟩, rfl⟩
    · exact ⟨_, L.mem_loop_iff_iterate.2 ⟨n, hn⟩, L.chord_vert _⟩

/-- The loop of a plaquette runs along the edges of the cycle of its patch only. -/
theorem edge_ne_of_mem_plaquetteLoop (P : Plaquette) (e : Patch.Edge (loopLength S P))
    (he : ∀ i, e ≠ Sum.inl (false, i)) :
    ∀ x ∈ (plaquetteLoop S P).loop (), x.2.1 = false →
      (Patch.prism (visitOri S P)).edge x.1 ≠ e := by
  intro x _ hx hxe
  obtain ⟨hcyc, hon⟩ := Patch.onSide_point (visitOri S P) (fun i => S.route (visit S P i)) x
  obtain ⟨⟨s, i, k⟩, c, t, l⟩ := x
  obtain rfl : c = false := hx
  obtain rfl : s = false := hcyc
  simp only [Patch.onSide, Bool.and_eq_true, decide_eq_true_eq] at hon
  fin_cases k <;> simp [-finRotate_apply, -finRotate_symm_apply, Patch.prism, Patch.edgeOf] at hxe hon
  · exact he _ hxe.symm
  · exact he _ hxe.symm

/-- A configuration of the patch shows at the tail of an edge the label of that edge. -/
theorem dartLabel_patchConfig_tail (P : Plaquette)
    (c : ∀ x : plaquetteSites S P, Fin (localDim T x)) (e : Patch.Edge (loopLength S P)) :
    T.dartLabel (Patch.prism (visitOri S P)) (patchConfig S T P c) ((patchBranching S P).1 e) =
      patchLabel S T P c e := by
  simp only [FusionTheory.dartLabel, patchConfig, (patchBranching S P).2.1 e]
  simp

/-- The edge of a leg is no edge of the loop. -/
theorem endEdge_leg_ne_forth (P : Plaquette) (i j : Fin (loopLength S P)) :
    endEdge (visit S P i).node (S.leg (visit S P i)) ≠
      endEdge (visit S P j).node (visit S P j).forth := by
  intro h
  obtain ⟨hl, hb, hf⟩ := (S.leg_iff P i _).1 rfl
  rcases eq_visit_of_endEdge_eq P hl h with ⟨hx, he⟩ | ⟨hx, he⟩ <;>
    obtain rfl := visit_node_injective (S := S) P hx
  exacts [hf he, hb he]

/-- Two visits with the same edge ahead are one visit. -/
theorem eq_of_endEdge_forth_eq (P : Plaquette) {i j : Fin (loopLength S P)}
    (h : endEdge (visit S P i).node (visit S P i).forth =
      endEdge (visit S P j).node (visit S P j).forth) : i = j := by
  rcases eq_visit_of_endEdge_eq P (visit_mem_ends P i).2.1 h with ⟨hx, -⟩ | ⟨hx, he⟩ <;>
    obtain rfl := visit_node_injective (S := S) P hx
  · rfl
  · exact absurd he (visit_mem_ends P _).2.2.symm

/-- Sites of a plaquette: the nodes of its visits, their edges ahead and the edges of the legs. -/
theorem mem_plaquetteSites_cases {P : Plaquette} {y : Site} (hy : y ∈ plaquetteSites S P) :
    (∃ i, y = Sum.inr (visit S P i).node) ∨
      (∃ i, y = Sum.inl (endEdge (visit S P i).node (visit S P i).forth)) ∨
        ∃ i, y = Sum.inl (endEdge (visit S P i).node (S.leg (visit S P i))) := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hy
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact Or.inl ⟨i, rfl⟩
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨j, rfl⟩ := exists_slotEnd P i he
  fin_cases j
  · refine Or.inr (Or.inl ⟨(finRotate _).symm i, congrArg Sum.inl ?_⟩)
    have hj := (joins_visit (S := S) P ((finRotate _).symm i)).1
    rw [Equiv.apply_symm_apply] at hj
    exact hj.symm
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- The value of the patch at a vertex of the cycle. -/
theorem patchConfig_vertex (P : Plaquette) (c : ∀ x : plaquetteSites S P, Fin (localDim T x))
    (i : Fin (loopLength S P)) {s : Σ a b c, T.V a b c}
    (hs : nodeState T c (visit S P i).node = some s) :
    patchConfig S T P c (Sum.inr (false, i)) =
      if h : 1 < Fintype.card (T.V s.1 s.2.1 s.2.2.1) then some ⟨s, h⟩ else none := by
  simp only [patchConfig, hs]
  rfl

/-- **The patch tells admissible configurations apart.** -/
theorem patchConfig_injOn (P : Plaquette) {c c' : ∀ x : plaquetteSites S P, Fin (localDim T x)}
    (hc : ∀ i, IsAdmissibleAt S T c (visit S P i).node)
    (hc' : ∀ i, IsAdmissibleAt S T c' (visit S P i).node)
    (h : patchConfig S T P c = patchConfig S T P c') : c = c' := by
  classical
  have hlab : ∀ e, patchLabel S T P c e = patchLabel S T P c' e := fun e => by
    rw [← dartLabel_patchConfig_tail, ← dartLabel_patchConfig_tail, h]
  funext ⟨y, hy⟩
  rcases mem_plaquetteSites_cases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨j, hj, -⟩ := exists_root_slot (S := S) P i
    obtain ⟨s, hs, hs'⟩ := (isAdmissibleAt_iff_stateLabels P c i hj).1 (hc i)
    obtain ⟨t, ht, ht'⟩ := (isAdmissibleAt_iff_stateLabels P c' i hj).1 (hc' i)
    rw [h, ← ht'] at hs'
    have hst : s = t := by
      have hv := congrFun h (Sum.inr (false, i))
      rw [patchConfig_vertex P c i hs, patchConfig_vertex P c' i ht] at hv
      obtain ⟨a, b, e, ψ⟩ := s
      obtain ⟨a', b', e', ψ'⟩ := t
      simp only [Prod.mk.injEq] at hs'
      obtain ⟨rfl, rfl, rfl⟩ := hs'
      by_cases h1 : 1 < Fintype.card (T.V a b e)
      · rw [dif_pos h1, dif_pos h1] at hv
        exact congrArg Subtype.val (Option.some_injective _ hv)
      · have : Subsingleton (T.V a b e) := Fintype.card_le_one_iff_subsingleton.1 (not_lt.1 h1)
        rw [Subsingleton.elim ψ ψ']
    rw [nodeState, dif_pos hy] at hs ht
    exact (Fintype.equivFin _).symm.injective
      (Option.some_injective _ (hs.trans ((congrArg some hst).trans ht.symm)))
  · exact apply_eq_of_flowLabel_eq (S := S) hy (hlab (Sum.inl (false, i)))
  · exact apply_eq_of_flowLabel_eq (S := S) hy (hlab (Sum.inr i))

/-- The states at the sites of a plaquette with new labels along the loop and new splittings at its
nodes, and the old labels on the legs. -/
noncomputable def relabelledState (P : Plaquette) (lab : Fin (loopLength S P) → M)
    (x : Fin (loopLength S P) → Σ a b c, T.V a b c) : ∀ y : Site, SiteState T y → SiteState T y
  | Sum.inl e, old =>
    open scoped Classical in
    if hi : ∃ i, e = endEdge (visit S P i).node (visit S P i).forth then
      (if S.forward e then lab hi.choose else T.dual (lab hi.choose))
    else old
  | Sum.inr y, old =>
    open scoped Classical in
    if hi : ∃ i, y = (visit S P i).node then x hi.choose else old

/-- An edge ahead of a visit gets the new label. -/
theorem relabelledState_inl (P : Plaquette) (lab : Fin (loopLength S P) → M)
    (x : Fin (loopLength S P) → Σ a b c, T.V a b c) (e : Edge) (old : M)
    (i : Fin (loopLength S P)) (hi : e = endEdge (visit S P i).node (visit S P i).forth) :
    relabelledState P lab x (Sum.inl e) old =
      if S.forward e then lab i else T.dual (lab i) := by
  classical
  have h : ∃ k, e = endEdge (visit S P k).node (visit S P k).forth := ⟨i, hi⟩
  exact (dif_pos h).trans
    (by rw [show h.choose = i from eq_of_endEdge_forth_eq P (h.choose_spec.symm.trans hi)]; rfl)

/-- The edge of a leg keeps its label. -/
theorem relabelledState_leg (P : Plaquette) (lab : Fin (loopLength S P) → M)
    (x : Fin (loopLength S P) → Σ a b c, T.V a b c) (i : Fin (loopLength S P)) (old : M) :
    relabelledState P lab x (Sum.inl (endEdge (visit S P i).node (S.leg (visit S P i)))) old =
      old := by
  classical
  exact dif_neg fun ⟨k, hk⟩ => endEdge_leg_ne_forth P i k hk

/-- The node of a visit gets the new splitting. -/
theorem relabelledState_inr (P : Plaquette) (lab : Fin (loopLength S P) → M)
    (x : Fin (loopLength S P) → Σ a b c, T.V a b c) (i : Fin (loopLength S P))
    (old : SiteState T (Sum.inr (visit S P i).node)) :
    relabelledState P lab x (Sum.inr (visit S P i).node) old = x i := by
  classical
  have h : ∃ k, (visit S P i).node = (visit S P k).node := ⟨i, rfl⟩
  exact (dif_pos h).trans (congrArg x (visit_node_injective (S := S) P h.choose_spec).symm)

/-- The label of an edge in terms of its state. -/
theorem flowLabel_of_stateOn {X : Finset Site} (m : ∀ y : X, Fin (localDim T y)) {e : Edge}
    (he : Sum.inl e ∈ X) {v : M} (h : stateOn T m (Sum.inl e) he = v) :
    flowLabel S T m e = if S.forward e then v else T.dual v := by
  subst h
  exact dif_pos he

/-- The state of a node in terms of its site. -/
theorem nodeState_of_stateOn {X : Finset Site} (m : ∀ y : X, Fin (localDim T y)) {y : Node}
    (hy : Sum.inr y ∈ X) {v : Σ a b c, T.V a b c} (h : stateOn T m (Sum.inr y) hy = v) :
    nodeState T m y = some v := by
  subst h
  exact dif_pos hy

/-- The edges at the node of a visit are sites of the plaquette. -/
theorem endEdge_mem_plaquetteSites (P : Plaquette) (i : Fin (loopLength S P)) {e : End}
    (he : e ∈ S.ends (visit S P i).node) :
    Sum.inl (endEdge (visit S P i).node e) ∈ plaquetteSites S P :=
  Finset.mem_biUnion.2
    ⟨i, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)⟩

/-- The node of a visit is a site of the plaquette. -/
theorem node_mem_plaquetteSites (P : Plaquette) (i : Fin (loopLength S P)) :
    Sum.inr (visit S P i).node ∈ plaquetteSites S P :=
  Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩

/-- On sites that hold the nodes of a loop and their edges a configuration can be given any labels
along the loop and any splittings at its nodes, keeping the labels of the legs. -/
theorem exists_relabelled_on (P : Plaquette) {X : Finset Site}
    (hX : ∀ i : Fin (loopLength S P), ∀ e ∈ S.ends (visit S P i).node,
      Sum.inl (endEdge (visit S P i).node e) ∈ X)
    (hX' : ∀ i : Fin (loopLength S P), Sum.inr (visit S P i).node ∈ X)
    (c : ∀ x : X, Fin (localDim T x))
    (lab : Fin (loopLength S P) → M) (x : Fin (loopLength S P) → Σ a b c, T.V a b c) :
    ∃ m : ∀ x : X, Fin (localDim T x),
      (∀ i, flowLabel S T m (endEdge (visit S P i).node (visit S P i).forth) = lab i) ∧
      (∀ i, flowLabel S T m (endEdge (visit S P i).node (S.leg (visit S P i))) =
        flowLabel S T c (endEdge (visit S P i).node (S.leg (visit S P i)))) ∧
      ∀ i, nodeState T m (visit S P i).node = some (x i) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ∀ y : X, Fin (localDim T y), ∀ (y : Site) (hy : y ∈ X),
      stateOn T m y hy = relabelledState P lab x y (stateOn T c y hy) :=
    ⟨fun y => Fintype.equivFin (SiteState T y) (relabelledState P lab x y (stateOn T c y y.2)),
      fun y hy => Equiv.symm_apply_apply _ _⟩
  refine ⟨m, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have he := hX i _ (visit_mem_ends P i).2.1
    rw [flowLabel_of_stateOn m he ((hm _ he).trans (relabelledState_inl P lab x _ _ i rfl))]
    split_ifs <;> simp [FusionTheory.dual_dual]
  · have he := hX i _ ((S.leg_iff P i _).1 rfl).1
    rw [flowLabel_of_stateOn m he ((hm _ he).trans (relabelledState_leg P lab x i _)),
      flowLabel_of_stateOn c he rfl]
  · exact nodeState_of_stateOn m (hX' i) ((hm _ _).trans (relabelledState_inr P lab x i _))

/-- **The operator of the patch stays among the configurations of the plaquette.** -/
theorem exists_patchConfig_eq_of_entries_ne_zero (P : Plaquette)
    {c : ∀ x : plaquetteSites S P, Fin (localDim T x)}
    {d : (y : Patch.Edge (loopLength S P) ⊕ (Bool × Fin (loopLength S P))) →
      T.SiteBasis (Patch.prism (visitOri S P)) y}
    (h : entries ((plaquetteLoop S P).plaquetteOp T (mirrorBraiding B) (patchBranching S P) ())
      d (patchConfig S T P c) ≠ 0) :
    ∃ m : ∀ x : plaquetteSites S P, Fin (localDim T x),
      (∀ i, IsAdmissibleAt S T m (visit S P i).node) ∧ patchConfig S T P m = d := by
  classical
  obtain ⟨hedge, hvert, hadm⟩ :=
    conditions_of_plaquetteOp_ne_zero (plaquetteLoop S P) (mirrorBraiding B) _ h
  -- the configuration is admissible on the cycle
  have hd : ∀ i, T.IsAdmissibleAt (Patch.prism (visitOri S P)) (patchBranching S P).1 d (false, i) := fun i =>
    (isAdmissibleAt_iff_of_plaquetteOp_ne_zero (plaquetteLoop S P) (mirrorBraiding B) (patchBranching S P) h _).2
      (hadm (false, i) ((plaquetteVertices_plaquetteLoop P (false, i)).2 rfl))
  have hstate : ∀ i, ∃ (j : Fin 3) (x : Σ a b c, T.V a b c),
      (Patch.prism (visitOri S P)).IsRoot (patchBranching S P).1 (false, i, j) ∧
        T.IsStateAt (Patch.prism (visitOri S P)) (patchBranching S P).1 d (false, i, j) x := fun i => by
    obtain ⟨j, hj, -⟩ := exists_root_slot (S := S) P i
    obtain ⟨x, hx⟩ := hd i (false, i, j) rfl (Or.inl hj)
    exact ⟨j, x, hj, hx⟩
  choose j x hroot hx using hstate
  -- the configuration of the plaquette: the labels of `d` on the loop, those of `c` elsewhere
  obtain ⟨m, hforth, hleg, hnode⟩ := exists_relabelled_on P
    (fun i _ => endEdge_mem_plaquetteSites P i) (node_mem_plaquetteSites P) c
    (fun i => T.dartLabel (Patch.prism (visitOri S P)) d ((patchBranching S P).1 (Sum.inl (false, i)))) x
  -- its image is `d`
  have heq : patchConfig S T P m = d := by
    have hlab : ∀ e, T.dartLabel (Patch.prism (visitOri S P)) (patchConfig S T P m) ((patchBranching S P).1 e) =
        T.dartLabel (Patch.prism (visitOri S P)) d ((patchBranching S P).1 e) := by
      intro e
      rw [dartLabel_patchConfig_tail]
      rcases e with ⟨_ | _, i⟩ | i
      · exact hforth i
      · rw [patchLabel, hedge _ (edge_ne_of_mem_plaquetteLoop P _ (by simp)),
          dartLabel_patchConfig_tail]
        rfl
      · rw [patchLabel, hleg,
          hedge _ (edge_ne_of_mem_plaquetteLoop P _ (by simp)), dartLabel_patchConfig_tail]
        rfl
    funext y
    rcases y with e | ⟨_ | _, i⟩
    · refine Subtype.ext (funext ?_)
      rintro ⟨r, rfl⟩
      change T.dartLabel (Patch.prism (visitOri S P)) (patchConfig S T P m) r = T.dartLabel (Patch.prism (visitOri S P)) d r
      exact dartLabel_eq_of_dir T (patchBranching S P) r (hlab _)
    · rw [patchConfig_vertex P m i (hnode i)]
      have hv := (hx i).2
      change Option.elim (d (Sum.inr (false, i))) _ _ at hv
      cases hd' : d (Sum.inr (false, i)) with
      | none =>
        rw [hd'] at hv
        exact dif_neg (by simp only [Option.elim] at hv; omega)
      | some z =>
        rw [hd'] at hv
        obtain ⟨z, hz⟩ := z
        obtain rfl : z = x i := hv
        exact dif_pos hz
    · rw [hvert (true, i) fun hmem =>
        Bool.noConfusion ((plaquetteVertices_plaquetteLoop P _).1 hmem)]
      rfl
  refine ⟨m, fun i => (isAdmissibleAt_iff_stateLabels P m i (hroot i)).2 ⟨x i, hnode i, ?_⟩, heq⟩
  rw [heq]
  exact (hx i).1

end HigherFusion.WalkerWang
