/-
The toric code plaquette term at configurations of labellings of the example lattice.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.BasisState
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Semions
import Canon.Lemmas.HigherFusion.WalkerWang.LatticeEnds
import Canon.Lemmas.HigherFusion.WalkerWang.LoopEdges
import Canon.Lemmas.HigherFusion.WalkerWang.ToricPatch

/-!
# The plaquette term of the toric code at a labelling

A labelling of the edges of the example lattice by signs gives a configuration.  The plaquette term
of the toric code takes it, where it is closed on the loop, to the average over the two charges of
the configurations with the labels multiplied along the loop by the charge.

## Main definitions

* `HigherFusion.WalkerWang.toricConfig`: the configuration of a labelling.
* `HigherFusion.WalkerWang.loopFlip`: a sign on the edges of a loop.

## Main results

* `HigherFusion.WalkerWang.prod_loopFlip`: a flipped loop is closed at every node.
* `HigherFusion.WalkerWang.plaquetteTerm_toric_apply`: the column of the plaquette term.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

/-- The configuration of a labelling, in the theory of the toric code charges: it has the same
labels and splittings as that of the semions. -/
noncomputable def toricConfig (lab : Edge → ℤˣ) (X : Finset Site) :
    ∀ y : X, Fin (localDim (signTheory false) y) :=
  semionConfig lab X

/-- The labels of the configuration of a labelling. -/
theorem flowLabel_toricConfig (lab : Edge → ℤˣ) {X : Finset Site} (e : Edge)
    (h : Sum.inl e ∈ X) :
    flowLabel exampleLattice (signTheory false) (toricConfig lab X) e = lab e :=
  flowLabel_semionConfig lab e h

/-- A labelling is closed at a node when the labels of its three edges multiply to one. -/
def IsClosedAt (lab : Edge → ℤˣ) (x : Node) : Prop :=
  ∏ e ∈ exampleLattice.ends x, lab (endEdge x e) = 1

/-- Every node of the example has three ends. -/
theorem card_ends_exampleLattice (x : Node) : (exampleLattice.ends x).card = 3 :=
  exampleLattice.card_ends x

/-- A configuration of a labelling is admissible at a node exactly when it is closed there. -/
theorem isAdmissibleAt_toricConfig (lab : Edge → ℤˣ) {X : Finset Site} (x : Node)
    (hX : nodeSites exampleLattice x ⊆ X) :
    IsAdmissibleAt exampleLattice (signTheory false) (toricConfig lab X) x ↔ IsClosedAt lab x := by
  classical
  refine Iff.trans (isAdmissibleAt_semionConfig lab x hX) ?_
  obtain ⟨hE, -, -⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
    ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
  have hc := card_ends_exampleLattice x
  simp only [IsClosedAt, ends_exampleLattice] at hc ⊢
  rw [hE] at hc ⊢
  generalize orderedEnds (decide (x.1.2.2 = 0)) x.2 = t at hc ⊢
  obtain ⟨r, a, b⟩ := t
  have h₁ : r ≠ a ∧ r ≠ b ∧ a ≠ b := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
      simp only [Finset.insert_eq_of_mem, Finset.mem_insert, Finset.mem_singleton, true_or,
        or_true] at hc <;>
      exact absurd hc ((Finset.card_le_two).trans_lt (by norm_num : 2 < 3)).ne
  rw [Finset.prod_insert (by simp [h₁]), Finset.prod_insert (by simp [h₁]), Finset.prod_singleton]
  generalize lab (endEdge x r) = u
  generalize lab (endEdge x a) = v
  generalize lab (endEdge x b) = w
  revert u v w
  decide

/-- The ends at a visit of the example: back, forth and the leg. -/
theorem ends_visit (P : Plaquette) (i : Fin (loopLength exampleLattice P)) :
    let v := visit exampleLattice P i
    exampleLattice.ends v.node = {v.back, v.forth, exampleLattice.leg v} ∧
      exampleLattice.leg v ≠ v.back ∧ exampleLattice.leg v ≠ v.forth := by
  classical
  intro v
  obtain ⟨hb, hf, hbf⟩ := visit_mem_ends (S := exampleLattice) P i
  have hex : ∃ e ∈ exampleLattice.ends v.node, e ≠ v.back ∧ e ≠ v.forth := by
    by_contra h
    push Not at h
    have hsub : exampleLattice.ends v.node ⊆ {v.back, v.forth} := fun e he => by
      by_cases he' : e = v.back
      · simp [he']
      · simp [h e he he']
    have := Finset.card_le_card hsub
    rw [card_ends_exampleLattice] at this
    exact absurd (this.trans Finset.card_le_two) (by norm_num)
  have hl : exampleLattice.leg v = hex.choose := by
    rw [HalfSpaceLattice.leg, dif_pos hex]
  obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
  rw [hl]
  refine ⟨(Finset.eq_of_subset_of_card_le ?_ ?_).symm, h₂, h₃⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hb, hf, h₁⟩
  · rw [card_ends_exampleLattice, Finset.card_insert_of_notMem, Finset.card_pair h₃.symm]
    simp [show v.back ≠ v.forth from hbf, h₂.symm]

/-- The edge of a leg is no edge of the loop. -/
theorem endEdge_leg_ne (P : Plaquette) (i j : Fin (loopLength exampleLattice P)) :
    endEdge (visit exampleLattice P i).node (exampleLattice.leg (visit exampleLattice P i)) ≠
      endEdge (visit exampleLattice P j).node (visit exampleLattice P j).forth := by
  intro h
  obtain ⟨hends, hb, hf⟩ := ends_visit P i
  have hm : exampleLattice.leg (visit exampleLattice P i) ∈
      exampleLattice.ends (visit exampleLattice P i).node := by
    rw [hends]; simp
  rcases eq_visit_of_endEdge_eq P hm h with ⟨hx, he⟩ | ⟨hx, he⟩
  · obtain rfl := visit_node_injective (S := exampleLattice) P hx
    exact hf he
  · obtain rfl := visit_node_injective (S := exampleLattice) P hx
    exact hb he

open scoped Classical in
/-- The sign `t` on the edges of the loop of a plaquette and `1` elsewhere. -/
noncomputable def loopFlip (P : Plaquette) (t : ℤˣ) (e : Edge) : ℤˣ :=
  if ∃ i, e = endEdge (visit exampleLattice P i).node (visit exampleLattice P i).forth then t
  else 1

/-- A loop has the sign at the edge into a visit. -/
theorem loopFlip_back (P : Plaquette) (t : ℤˣ) (i : Fin (loopLength exampleLattice P)) :
    loopFlip P t (endEdge (visit exampleLattice P i).node (visit exampleLattice P i).back) = t := by
  have h := (joins_visit (S := exampleLattice) P ((finRotate _).symm i)).1
  rw [Equiv.apply_symm_apply] at h
  exact if_pos ⟨_, h.symm⟩

/-- A loop has no sign at the edge of a leg. -/
theorem loopFlip_leg (P : Plaquette) (t : ℤˣ) (i : Fin (loopLength exampleLattice P)) :
    loopFlip P t (endEdge (visit exampleLattice P i).node
      (exampleLattice.leg (visit exampleLattice P i))) = 1 :=
  if_neg fun ⟨j, h⟩ => endEdge_leg_ne P i j h

/-- A sign on a loop is closed at every node. -/
theorem prod_loopFlip (P : Plaquette) (t : ℤˣ) (x : Node) : IsClosedAt (loopFlip P t) x := by
  classical
  unfold IsClosedAt
  by_cases h : ∃ i, (visit exampleLattice P i).node = x
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨hends, hb, hf⟩ := ends_visit P i
    rw [hends, Finset.prod_insert (by simp [hb.symm, (visit_mem_ends P i).2.2]),
      Finset.prod_insert (by simp [hf.symm]), Finset.prod_singleton, loopFlip_back, loopFlip_leg,
      show loopFlip P t _ = t from if_pos ⟨i, rfl⟩, mul_one, Int.units_mul_self]
  · refine Finset.prod_eq_one fun e he => if_neg fun ⟨i, hi⟩ => h ?_
    rcases eq_visit_of_endEdge_eq P he hi with ⟨hx, -⟩ | ⟨hx, -⟩
    exacts [⟨i, hx.symm⟩, ⟨_, hx.symm⟩]

/-- Products of labellings closed at a node are closed there. -/
theorem IsClosedAt.mul {lab lab' : Edge → ℤˣ} {x : Node} (h : IsClosedAt lab x)
    (h' : IsClosedAt lab' x) : IsClosedAt (lab * lab') x := by
  simp only [IsClosedAt, Pi.mul_apply, Finset.prod_mul_distrib] at h h' ⊢
  rw [h, h', mul_one]

/-- A configuration on a volume admissible at a node holds there what a labelling of its edge
labels holds. -/
theorem stateOn_node_eq {X : Finset Site} (c : ∀ y : X, Fin (localDim (signTheory false) y))
    (lab : Edge → ℤˣ) {x : Node} (hX : nodeSites exampleLattice x ⊆ X)
    (hc : IsAdmissibleAt exampleLattice (signTheory false) c x) (hlab : IsClosedAt lab x)
    (he : ∀ e ∈ exampleLattice.ends x, flowLabel exampleLattice (signTheory false) c (endEdge x e) =
      lab (endEdge x e)) :
    nodeState (signTheory false) c x = nodeState (signTheory false) (toricConfig lab X) x := by
  classical
  obtain ⟨s, hs, hs'⟩ := hc
  obtain ⟨s₀, hs₀, hs₀'⟩ := (isAdmissibleAt_toricConfig lab x hX).2 hlab
  obtain ⟨hE, ho, huniq⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
    ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
  rw [hs, hs₀]
  set t := orderedEnds (decide (x.1.2.2 = 0)) x.2
  have hends : exampleLattice.ends x = {t.1, t.2.1, t.2.2} := (ends_exampleLattice x).trans hE
  have hm : t.1 ∈ exampleLattice.ends x ∧ t.2.1 ∈ exampleLattice.ends x ∧
      t.2.2 ∈ exampleLattice.ends x := by simp [hends]
  have hq : exampleLattice.IsCounterclockwise (exampleLattice.endVec t.1)
      (exampleLattice.endVec t.2.1) (exampleLattice.endVec t.2.2) ∧
      exampleLattice.leaves t.2.1 = exampleLattice.leaves t.2.2 ∧
        exampleLattice.leaves t.1 ≠ exampleLattice.leaves t.2.1 := by
    have hd := (huniq t.1 (by simp [hE]) t.2.1 (by simp [hE]) t.2.2 (by simp [hE])).1
    simp only [exampleLattice, endVec_latticeAlong, leaves_latticeAlong, isCounterclockwise_iff hd]
    simpa [inOrder, and_assoc] using ho
  have h₁ := hs' t.1 t.2.1 t.2.2 hm.1 hm.2.1 hm.2.2 hq.1 hq.2.1 hq.2.2
  have h₂ := hs₀' t.1 t.2.1 t.2.2 hm.1 hm.2.1 hm.2.2 hq.1 hq.2.1 hq.2.2
  have hl : ∀ e ∈ exampleLattice.ends x,
      flowLabel exampleLattice (signTheory false) (toricConfig lab X) (endEdge x e) =
        lab (endEdge x e) := fun e h => flowLabel_toricConfig lab _
    (hX (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  rw [he _ hm.1, he _ hm.2.1, he _ hm.2.2] at h₁
  rw [hl _ hm.1, hl _ hm.2.1, hl _ hm.2.2, ← h₁] at h₂
  obtain ⟨a, b, c, v⟩ := s
  obtain ⟨a', b', c', v'⟩ := s₀
  simp only [Prod.mk.injEq] at h₂
  obtain ⟨rfl, rfl, rfl⟩ := h₂
  obtain rfl : v = v' := Subsingleton.elim (α := PLift _) v v'
  rfl

variable {P : Plaquette}

/-- The labels of the patch at a labelling. -/
theorem patchLabel_toricConfig (lab : Edge → ℤˣ) (i : Fin (loopLength exampleLattice P)) :
    let ℓ := patchLabel exampleLattice (signTheory false) P
      (toricConfig lab (plaquetteSites exampleLattice P))
    let v := visit exampleLattice P i
    ℓ (Sum.inl (false, i)) = lab (endEdge v.node v.forth) ∧
      ℓ (Sum.inr i) = lab (endEdge v.node (exampleLattice.leg v)) ∧
      ℓ (Sum.inl (false, (finRotate _).symm i)) = lab (endEdge v.node v.back) := by
  intro ℓ v
  obtain ⟨hb, hf, -⟩ := visit_mem_ends (S := exampleLattice) P i
  have hl : exampleLattice.leg v ∈ exampleLattice.ends v.node := by
    rw [(ends_visit P i).1]; simp [v]
  have hm : ∀ e ∈ exampleLattice.ends v.node,
      flowLabel exampleLattice (signTheory false)
        (toricConfig lab (plaquetteSites exampleLattice P)) (endEdge v.node e) =
          lab (endEdge v.node e) := fun e he =>
    flowLabel_toricConfig lab _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)⟩)
  refine ⟨hm _ hf, hm _ hl, ?_⟩
  have h := (joins_visit (S := exampleLattice) P ((finRotate _).symm i)).1
  rw [Equiv.apply_symm_apply] at h
  change flowLabel exampleLattice _ _ (endEdge (visit exampleLattice P _).node
    (visit exampleLattice P _).forth) = _
  rw [h]
  exact hm _ hb

/-- The toric code's mirror braiding is its braiding. -/
theorem mirrorBraiding_signBraiding_false :
    mirrorBraiding (signBraiding false) = signBraiding false := by
  have h : (mirrorBraiding (signBraiding false)).R = (signBraiding false).R := by
    funext a b c
    ext i j
    rw [mirror_R_signBraiding, signBraiding_R]
    exact map_one _
  revert h
  generalize mirrorBraiding (signBraiding false) = B
  generalize signBraiding false = B'
  intro h
  cases B; cases B'; cases h; rfl

/-- The configuration of the patch at a configuration of the theory of the toric code charges is
given by its labels. -/
theorem patchConfig_toric (c : ∀ x : plaquetteSites exampleLattice P,
    Fin (localDim (signTheory false) x)) :
    patchConfig exampleLattice (signTheory false) P c =
      signConfig false (patchLabel exampleLattice (signTheory false) P c) := by
  classical
  funext y
  rcases y with e | ⟨_ | _, i⟩
  · refine Subtype.ext (funext fun d => ?_)
    simp only [patchConfig, signConfig,
      show ∀ u : ℤˣ, (signTheory false).dual u = u from fun u => Int.units_inv_eq_self u, ite_self]
  · simp only [patchConfig, signConfig]
    split
    · refine dif_neg ?_
      exact not_lt.2 (Fintype.card_le_one_iff_subsingleton.2
        (inferInstanceAs (Subsingleton (PLift _))))
    · rfl
  · rfl

variable (P)

/-- A configuration that is admissible on the loop is given there by the labels of the patch. -/
theorem eq_toricConfig_of_patchLabel (lab' : Edge → ℤˣ)
    (a : ∀ x : plaquetteSites exampleLattice P, Fin (localDim (signTheory false) x))
    (hA : ∀ i, IsAdmissibleAt exampleLattice (signTheory false) a (visit exampleLattice P i).node)
    (hlab : ∀ i, IsClosedAt lab' (visit exampleLattice P i).node)
    (h : patchLabel exampleLattice (signTheory false) P a =
      patchLabel exampleLattice (signTheory false) P (toricConfig lab' _)) :
    a = toricConfig lab' _ := by
  have hlabels : ∀ i e, e ∈ exampleLattice.ends (visit exampleLattice P i).node →
      flowLabel exampleLattice (signTheory false) a (endEdge (visit exampleLattice P i).node e) =
        lab' (endEdge (visit exampleLattice P i).node e) := by
    intro i e he
    rw [(ends_visit P i).1] at he
    obtain ⟨h₁, h₂, h₃⟩ := patchLabel_toricConfig (P := P) lab' i
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [← h₃, ← congrFun h]
      have hj := (joins_visit (S := exampleLattice) P ((finRotate _).symm i)).1
      rw [Equiv.apply_symm_apply] at hj
      exact congrArg _ hj.symm
    · rw [← h₁, ← congrFun h]
      rfl
    · rw [← h₂, ← congrFun h]
      rfl
  funext ⟨y, hy⟩
  obtain ⟨i, -, hyi⟩ := Finset.mem_biUnion.1 hy
  simp only [nodeSites, Finset.mem_insert, Finset.mem_image] at hyi
  rcases hyi with rfl | ⟨e, he, rfl⟩
  · have hst := stateOn_node_eq a lab' (Finset.subset_biUnion_of_mem
      (fun j => nodeSites exampleLattice (visit exampleLattice P j).node) (Finset.mem_univ i))
      (hA i) (hlab i) (hlabels i)
    rw [nodeState, dif_pos hy, nodeState, dif_pos hy] at hst
    exact (Fintype.equivFin _).symm.injective (Option.some.inj hst)
  · have h₀ := (hlabels i e he).trans (flowLabel_toricConfig lab' _ hy).symm
    have hfwd : exampleLattice.forward (endEdge (visit exampleLattice P i).node e) = true := rfl
    rw [flowLabel, flowLabel, dif_pos hy, dif_pos hy] at h₀
    exact (Fintype.equivFin _).symm.injective
      ((if_pos hfwd).symm.trans (h₀.trans (if_pos hfwd)))

/-- **A column of the plaquette term of the toric code.** -/
theorem plaquetteTerm_toric_apply (lab : Edge → ℤˣ)
    (hlab : ∀ i, IsClosedAt lab (visit exampleLattice P i).node)
    (a : ∀ x : plaquetteSites exampleLattice P, Fin (localDim (signTheory false) x)) :
    opMatrix (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) a
        (toricConfig lab _) =
      2⁻¹ * ∑ s : ℤˣ, if a = toricConfig (lab * loopFlip P s) _ then 1 else 0 := by
  classical
  set cyc := fun i => lab (endEdge (visit exampleLattice P i).node (visit exampleLattice P i).forth)
  set leg := fun i => lab (endEdge (visit exampleLattice P i).node
    (exampleLattice.leg (visit exampleLattice P i)))
  have hsub : ∀ i, nodeSites exampleLattice (visit exampleLattice P i).node ⊆
      plaquetteSites exampleLattice P := fun i =>
    Finset.subset_biUnion_of_mem
      (fun j => nodeSites exampleLattice (visit exampleLattice P j).node) (Finset.mem_univ i)
  have hadm : ∀ i, IsAdmissibleAt exampleLattice (signTheory false) (toricConfig lab _)
      (visit exampleLattice P i).node := fun i =>
    (isAdmissibleAt_toricConfig lab _ (hsub i)).2 (hlab i)
  have hc : patchLabel exampleLattice (signTheory false) P (toricConfig lab _) =
      prismLabels cyc leg := funext fun e => by
    rcases e with ⟨_ | _, i⟩ | i
    exacts [(patchLabel_toricConfig lab i).1, rfl, (patchLabel_toricConfig lab i).2.1]
  have hbal : ∀ i, cyc ((finRotate _).symm i) * cyc i * leg i = 1 := fun i => by
    obtain ⟨hends, hb, hf⟩ := ends_visit P i
    have h := hlab i
    rw [IsClosedAt, hends, Finset.prod_insert (by simp [hb.symm, (visit_mem_ends P i).2.2]),
      Finset.prod_insert (by simp [hf.symm]), Finset.prod_singleton] at h
    have hj := (joins_visit (S := exampleLattice) P ((finRotate _).symm i)).1
    rw [Equiv.apply_symm_apply] at hj
    simp only [cyc, leg, hj]
    rw [mul_assoc]
    exact h
  have hcol : ∀ s, loopEntries (plaquetteLoop exampleLattice P) (signTheory false)
      (signBraiding false) (patchBranching exampleLattice P) () s
      (patchConfig exampleLattice (signTheory false) P a)
      (patchConfig exampleLattice (signTheory false) P (toricConfig lab _)) =
      if patchLabel exampleLattice (signTheory false) P a = prismLabels (fun i => s * cyc i) leg
        then 1 else 0 := fun s => by
    rw [patchConfig_toric, patchConfig_toric, hc]
    exact loopEntries_prismLabels _ _ _ s cyc leg hbal _
  rw [opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    mirrorBraiding_signBraiding_false]
  have hentries : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      ((plaquetteLoop exampleLattice P).plaquetteOp (signTheory false) (signBraiding false)
        (patchBranching exampleLattice P) ()) =
      plaquetteEntries (plaquetteLoop exampleLattice P) (signTheory false) (signBraiding false)
        (patchBranching exampleLattice P) () :=
    rfl
  rw [hentries, plaquetteEntries_apply]
  simp only [qdim_signTheory, Complex.ofReal_one, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_units_int, nsmul_eq_mul, hcol]
  by_cases hA : ∀ i, IsAdmissibleAt exampleLattice (signTheory false) a
      (visit exampleLattice P i).node
  · rw [if_pos fun i => ⟨hA i, hadm i⟩]
    rw [show (((2 : ℕ) : ℝ) : ℂ) = 2 by norm_num]
    refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
    set lab' := lab * loopFlip P s with hlab'
    have hc' : prismLabels (fun i => s * cyc i) leg =
        patchLabel exampleLattice (signTheory false) P (toricConfig lab' _) := funext fun e => by
      rcases e with ⟨_ | _, i⟩ | i
      · rw [(patchLabel_toricConfig lab' i).1, hlab', Pi.mul_apply,
          show loopFlip P s _ = s from if_pos ⟨i, rfl⟩, mul_comm]
        rfl
      · rfl
      · rw [(patchLabel_toricConfig lab' i).2.1, hlab', Pi.mul_apply, loopFlip_leg, mul_one]
        rfl
    refine if_congr ⟨fun h => ?_, fun h => by rw [hc', h]⟩ rfl rfl
    rw [hc'] at h
    exact eq_toricConfig_of_patchLabel P lab' a hA
      (fun i => (hlab i).mul (prod_loopFlip P _ _)) h
  · rw [if_neg fun h => hA fun i => (h i).1]
    rw [Finset.sum_eq_zero fun s _ => if_neg ?_, mul_zero]
    rintro rfl
    exact hA fun i => (isAdmissibleAt_toricConfig _ _ (hsub i)).2
      ((hlab i).mul (prod_loopFlip P _ _))

end HigherFusion.WalkerWang
