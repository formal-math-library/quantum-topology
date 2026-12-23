import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Canon.Lemmas.Links3.Proofs.GaussDiagram.RealizableWord
import Canon.Lemmas.Links3.Proofs.GaussDiagram.SignedWordTriangle
import Canon.Lemmas.Links3.Proofs.Virtual.DiagramOfGauss
import Canon.Published3.Diagram.AbstractLinkKinds
import Canon.Published3.GaussDiagram.PlanarityConditions
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The shadows of signed Gauss words

A signed Gauss word without its upper strands is a shadow: a pairing of the positions, and the sense
in which the strands cross at each crossing.  The tabulation of the small knots lists the shadows
and drops those that cannot come from a curve in the plane.

## Main results

* `Published3.Links.SignedWord.pairing_eq`: the pairing of the positions.
* `Published3.Links.SignedWord.isShadowPairing_iff`: the pairings that satisfy Gauss's condition.
* `Published3.Links.SignedWord.isBalanced_iff`: the shadows whose loops meet zero times.
* `Published3.Links.SignedWord.shadowFaces_eq_numBoundary`: the faces of a shadow.
* `Published3.Links.SignedWord.isPlanarShadow_iff_isPlanar`: the planar shadows.
-/

open GaussDiagramB VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

noncomputable section

namespace Published3.Links.SignedWord

variable {W : VolumeConjecture.Expansion.SignedWord}

/-- **The pairing of the positions.**  The pairing of a valid word lists the partners of the points
of its based Gauss diagram. -/
theorem pairing_eq (h : W.Valid) :
    W.pairing = List.ofFn fun i => ((based h).partner i : ℕ) := by
  refine List.ext_getElem (by simp [length_pairing, h.length_word, based]) fun k hk hk' => ?_
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0]
  obtain ⟨v, hv⟩ := h.exists_position_eq (k := k) (by rwa [length_pairing, h.length_word] at hk)
  subst hv
  rw [h.getD_pairing]
  exact congrArg (fun u => W.position (endFlip _ u)) ((visitAt h).apply_symm_apply v).symm

/-- The point after a given one, round the circle. -/
theorem val_finRotate {m : ℕ} (i : Fin m) : (finRotate m i : ℕ) = (i + 1) % m := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- **Gauss's condition.**  The pairings that the tabulation lists are those that satisfy Gauss's
condition and have no kink: the two passages of a double point do not follow each other. -/
theorem isShadowPairing_iff {n : ℕ} {p : List ℕ} :
    IsShadowPairing n p ↔ ∃ f : Fin (2 * n) → Fin (2 * n),
      IsGaussPairing f ∧ (∀ i, f i ≠ finRotate (2 * n) i) ∧
        p = List.ofFn fun i => (f i : ℕ) := by
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨fun i => ⟨p.getD i 0, (h i i.2).1⟩, ⟨fun i => Fin.ext (h i i.2).2.1,
      fun i => (h i i.2).2.2.1⟩, fun i e => (h i i.2).2.2.2.2 ?_,
      List.ext_getElem (by simpa using hl) fun k hk _ => ?_⟩
    · rw [← val_finRotate, ← e]
    · rw [List.getElem_ofFn]
      exact (List.getD_eq_getElem _ _ hk).symm
  · rintro ⟨f, ⟨h₁, h₂⟩, h₃, rfl⟩
    refine ⟨List.length_ofFn, fun k hk => ?_⟩
    have hf (i : Fin (2 * n)) : (List.ofFn fun i => (f i : ℕ)).getD i 0 = f i := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [hf ⟨k, hk⟩, hf, h₁]
    refine ⟨(f _).isLt, rfl, h₂ _, fun e => h₃ (f ⟨k, hk⟩) ?_, fun e => h₃ ⟨k, hk⟩ ?_⟩
    · rw [h₁, Fin.ext_iff, val_finRotate, e]
    · rw [Fin.ext_iff, val_finRotate, e]

/-- The partner of a position. -/
theorem getD_pairing_eq (h : W.Valid) (i : Fin (2 * (based h).arrows)) :
    W.pairing.getD i 0 = (based h).partner i := by
  rw [pairing_eq h, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The sign with which the knot is crossed at a position, read off the senses. -/
theorem crossedFrom_based (h : W.Valid) (i : Fin (2 * (based h).arrows)) :
    (if (decide ((i : ℕ) < W.pairing.getD i 0) ==
        W.senses.getD (chordIndex W.pairing i) false) = true then 1 else -1) =
      GaussDiagram.crossedFrom (based h) i := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (visitAt h).symm.surjective i
  change (if (decide (W.position (a, b) < W.pairing.getD (W.position (a, b)) 0) ==
    W.senses.getD (chordIndex W.pairing (W.position (a, b))) false) = true then 1 else -1) = _
  rw [h.getD_pairing, h.getD_senses]
  simp only [GaussDiagram.crossedFrom, based, Equiv.apply_symm_apply]
  generalize W.signs[a] = s
  by_cases hlt : W.position (a, b) < W.position (a, !b) <;> cases s <;> cases b <;> simp_all

/-- The crossings of a loop with itself do not change its intersection number with the other loop at
a crossing. -/
theorem sum_crossedFrom (D : BasedGaussDiagram) (i : Fin (2 * D.arrows)) :
    ∑ j ∈ Finset.Ioo i (D.partner i), GaussDiagram.crossedFrom D j =
      ∑ j ∈ (Finset.Ioo i (D.partner i)).filter (D.partner · ∉ Finset.Ioo i (D.partner i)),
        GaussDiagram.crossedFrom D j := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (D.partner · ∈ Finset.Ioo i (D.partner i)),
    add_eq_right]
  refine Finset.sum_involution (fun j _ => D.partner j) (fun j _ => ?_) (fun j _ _ e => ?_)
    (fun j hj => ?_) fun j _ => D.partner_partner j
  · simp only [GaussDiagram.crossedFrom, D.isHead_partner, D.sign_partner]
    cases D.isHead j <;> simp
  · simpa [e] using D.isHead_partner j
  · rw [Finset.mem_filter] at hj ⊢
    rw [D.partner_partner]
    exact hj.symm

/-- **The crossings between two loops.**  The count of the crossings between the two loops at a
crossing is the algebraic intersection number of the loops. -/
theorem loopSum_eq (h : W.Valid) (i : Fin (2 * (based h).arrows)) :
    loopSum W.pairing W.senses i =
      ∑ j ∈ Finset.Ioo i ((based h).partner i), GaussDiagram.crossedFrom (based h) j := by
  have hl : W.pairing.length = 2 * W.size := W.length_pairing.trans h.length_word
  have hP (j : Fin (2 * (based h).arrows)) :
      j ∈ (Finset.Ioo i ((based h).partner i)).filter
          ((based h).partner · ∉ Finset.Ioo i ((based h).partner i)) ↔
        (j : ℕ) ∈ ((List.range (2 * W.size)).filter fun k : ℕ =>
          decide (i < k ∧ k < W.pairing.getD i 0) && decide (W.pairing.getD k 0 < i ∨
            W.pairing.getD i 0 < W.pairing.getD k 0)).toFinset := by
    simp only [Finset.mem_filter, Finset.mem_Ioo, List.mem_toFinset, List.mem_filter,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    rw [getD_pairing_eq h, getD_pairing_eq h]
    have h₀ : (j : ℕ) < 2 * W.size := j.isLt
    have h₁ (e : (based h).partner j = i) : j = (based h).partner i := by
      rw [← e, (based h).partner_partner]
    have h₂ (e : (based h).partner j = (based h).partner i) : j = i := by
      rw [← (based h).partner_partner j, e, (based h).partner_partner]
    simp only [Fin.lt_def, Fin.ext_iff] at h₁ h₂ ⊢
    omega
  rw [sum_crossedFrom, loopSum, hl, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  refine (Finset.sum_nbij Fin.val (fun j => (hP j).1) Fin.val_injective.injOn
    (fun k hk => ?_) fun j _ => (crossedFrom_based h j).symm).symm
  have hk' : k < 2 * W.size :=
    List.mem_range.1 (List.mem_of_mem_filter (List.mem_toFinset.1 (Finset.mem_coe.1 hk)))
  exact ⟨⟨k, hk'⟩, (hP ⟨k, hk'⟩).2 hk, rfl⟩

/-- The shadow of a valid word is balanced exactly when its based Gauss diagram is. -/
theorem isBalanced_pairing_iff (h : W.Valid) :
    IsBalanced W.pairing W.senses ↔ GaussDiagram.IsBalanced (based h) := by
  have hl : W.pairing.length = 2 * W.size := W.length_pairing.trans h.length_word
  constructor
  · intro hb i
    rw [← loopSum_eq h i]
    rcases lt_or_ge i ((based h).partner i) with hi | hi
    · exact hb i (i.isLt.trans_eq hl.symm) (by rwa [getD_pairing_eq h])
    · rw [loopSum_eq h i, Finset.Ioo_eq_empty hi.not_gt, Finset.sum_empty]
  · intro hb k hk _
    exact (loopSum_eq h ⟨k, hl ▸ hk⟩).trans (hb _)

variable {n : ℕ} {p : List ℕ} {t o : List Bool}

/-- **Balanced shadows.**  A shadow is balanced exactly when the based Gauss diagram is that it
gives with any choice of the upper strands. -/
theorem isBalanced_iff (hp : IsPairing n p) (ht : t.length = n) (ho : o.length = n) :
    IsBalanced p t ↔ GaussDiagram.IsBalanced (based (hp.valid_ofShadow ht ho)) := by
  rw [← isBalanced_pairing_iff, hp.pairing_ofShadow ht ho, hp.senses_ofShadow ht ho]

/-! ### Faces -/

/-- The ribbon graph of an abstract link diagram: the crossings are the vertices, the arcs are the
edges, and the ends of arcs at a crossing are ordered counterclockwise. -/
def ribbonGraph (A : AbstractLinkDiagram) :
    Combinatorics.RibbonGraph (Fin A.numCrossings) (Fin A.numCrossings × ZMod 4) where
  vert := Prod.fst
  flip := A.edge
  flip_flip := A.edge_edge
  flip_ne := A.edge_ne
  next := Diagram.quarterTurn _
  vert_next _ := rfl
  exists_pow_next_eq x y h := by
    have hk (k : ℕ) : (Diagram.quarterTurn A.numCrossings ^ k) x = (x.1, x.2 + k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
        rfl
    refine ⟨(y.2 - x.2).val, (hk _).trans (Prod.ext h ?_)⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- The boundary circles of the ribbon graph of a diagram are the faces of the diagram. -/
theorem numBoundary_ribbonGraph (A : AbstractLinkDiagram) :
    (ribbonGraph A).numBoundary Set.univ = Diagram.faceCount A.edge A.edge_edge := by
  have hf : (ribbonGraph A).flipOn Set.univ = Function.Involutive.toPerm A.edge A.edge_edge :=
    Equiv.ext fun x => if_pos (Set.mem_univ _)
  have hv : Set.range (ribbonGraph A).vert = Set.univ := Set.range_eq_univ.2 fun c => ⟨(c, 0), rfl⟩
  rw [Combinatorics.RibbonGraph.numBoundary, hf, hv, Set.compl_univ, Set.ncard_empty, add_zero]
  exact (Diagram.numCycles_eq_natCard_sameCycle _).symm

/-- The code of a Gauss diagram has as many faces as its virtual link diagram, and is planar when
this diagram is. -/
theorem faces_toLinkDiagram {A : LinkGaussDiagram} {G : Canon.GaussDiagram}
    (h : GaussDiagrams.linkGaussEquiv A = G) :
    G.toLinkDiagram.numFaces = Diagram.faceCount (GaussDiagram.toLinkDiagram A).edge
        (GaussDiagram.toLinkDiagram A).edge_edge ∧
      (G.toLinkDiagram.IsPlanar ↔ (GaussDiagram.toLinkDiagram A).IsPlanar) := by
  subst h
  have key {m : ℕ} {f g : Fin m × ZMod 4 → Fin m × ZMod 4} (hf hg) (e : f = g) :
      Diagram.faceCount f hf = Diagram.faceCount g hg ∧
        (Diagram.IsPlanarPairing f ↔ Diagram.IsPlanarPairing g) := by
    subst e
    exact ⟨rfl, Iff.rfl⟩
  rw [Canon.UnorientedDiagram.numFaces_eq_faceCount,
    Canon.UnorientedDiagram.isPlanar_iff_isPlanarPairing]
  exact key _ _ (funext (GaussDiagrams.edge_toLinkDiagram A))

/-- **Faces of a shadow.**  The count of the faces of a shadow is the number of boundary circles of
the ribbon graph of the virtual link diagram that it gives with any choice of the upper strands. -/
theorem shadowFaces_eq_numBoundary (hp : IsPairing n p) (ht : t.length = n) (ho : o.length = n) :
    shadowFaces p t =
      (ribbonGraph (GaussDiagram.toLinkDiagram
        (linkGauss (ofShadow p t o))).toAbstractLinkDiagram).numBoundary Set.univ := by
  have h := (hp.valid_ofShadow ht ho).numFaces_diagram
  rw [hp.pairing_ofShadow ht ho, hp.senses_ofShadow ht ho] at h
  rw [numBoundary_ribbonGraph, ← h]
  exact (faces_toLinkDiagram (GaussDiagrams.linkGaussEquiv.apply_symm_apply _)).1

/-- **Planar shadows.**  A shadow with at least one crossing is planar exactly when the virtual link
diagram is that it gives with any choice of the upper strands. -/
theorem isPlanarShadow_iff_isPlanar (hp : IsPairing n p) (h0 : n ≠ 0) (ht : t.length = n)
    (ho : o.length = n) :
    IsPlanarShadow p t ↔ (GaussDiagram.toLinkDiagram (linkGauss (ofShadow p t o))).IsPlanar := by
  have h := isPlanar_diagram_iff (hp.valid_ofShadow ht ho)
    (by rw [IsPairing.size_ofShadow ht ho]; omega)
  rw [hp.pairing_ofShadow ht ho, hp.senses_ofShadow ht ho] at h
  exact h.symm.trans (faces_toLinkDiagram (GaussDiagrams.linkGaussEquiv.apply_symm_apply _)).2

end Published3.Links.SignedWord
