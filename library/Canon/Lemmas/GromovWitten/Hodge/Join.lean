/-
Joining the last two marked points of a stable curve.
-/
import Canon.Lemmas.GromovWitten.Hodge.Gluing
import Canon.Lemmas.GromovWitten.Hodge.NearLimit
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps

/-!
# Joining two marked points

The non-separating gluing of a stable curve joins its last two marked points to a node.  The glued
curve has the same normalisation and the same special points, so isomorphisms of curves, and maps by
which curves converge, are such for the glued curves.

## Main definitions

* `GromovWitten.joinMarks`: the glued curve.

## Main results

* `GromovWitten.glueNonsepMap_mk`: its class is the value of the gluing map.
* `StableMappingClass.Moduli.IsNodalIso.joinMarks`, `GromovWitten.IsNearLimit.joinMarks`:
  isomorphisms and convergence of the glued curves.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The labels of the special points after joining the last two marks, as labels before. -/
def joinLabel (m n : ℕ) : (Fin (m + 1) × Bool) ⊕ Fin n → (Fin m × Bool) ⊕ Fin (n + 2) :=
  Sum.elim (fun p => p.1.cases (.inr (if p.2 then Fin.last (n + 1) else (Fin.last n).castSucc))
    fun k => .inl (k, p.2)) fun j => .inr j.castSucc.castSucc

/-- Joining keeps the special points. -/
theorem joinLabel_bijective (m n : ℕ) : Bijective (joinLabel m n) := by
  constructor
  · rintro (⟨k, b⟩ | i) (⟨l, c⟩ | j) h
    · induction k using Fin.cases <;> induction l using Fin.cases <;> revert h <;> cases b <;>
        cases c <;> simp [joinLabel, Fin.ext_iff]
    · induction k using Fin.cases <;> revert h <;> cases b <;> simp [joinLabel, Fin.ext_iff] <;>
        omega
    · induction l using Fin.cases <;> revert h <;> cases c <;> simp [joinLabel, Fin.ext_iff] <;>
        omega
    · simpa [joinLabel] using h
  · rintro (⟨k, b⟩ | i)
    · exact ⟨.inl (k.succ, b), rfl⟩
    · induction i using Fin.lastCases with
      | last => exact ⟨.inl (0, true), rfl⟩
      | cast i =>
        induction i using Fin.lastCases with
        | last => exact ⟨.inl (0, false), rfl⟩
        | cast i => exact ⟨.inr i, rfl⟩

/-- The nodes after joining the last two marks. -/
abbrev joinNode (C : StableNodalCurve g (n + 2)) : Fin (C.nodes + 1) → C.carrier × C.carrier :=
  Fin.cons (C.mark (Fin.last n).castSucc, C.mark (Fin.last (n + 1))) C.node

/-- The branches of the nodes after joining. -/
theorem branch_joinNode (C : StableNodalCurve g (n + 2)) (p : Fin (C.nodes + 1) × Bool) :
    (if p.2 then (joinNode C p.1).2 else (joinNode C p.1).1) =
      specialPoint C (joinLabel C.nodes n (.inl p)) := by
  obtain ⟨k, b⟩ := p
  induction k using Fin.cases <;> cases b <;> rfl

/-- The branches of the nodes after joining are different. -/
private theorem injective_branch_joinNode (C : StableNodalCurve g (n + 2)) :
    Injective fun p : Fin (C.nodes + 1) × Bool =>
      if p.2 then (joinNode C p.1).2 else (joinNode C p.1).1 := by
  simp only [branch_joinNode]
  exact (specialPoint_injective C).comp ((joinLabel_bijective _ _).1.comp Sum.inl_injective)

/-- No mark is joined that keeps its label. -/
private theorem mark_ne_joinNode (C : StableNodalCurve g (n + 2)) (i : Fin n)
    (p : Fin (C.nodes + 1) × Bool) : C.mark i.castSucc.castSucc ≠
      if p.2 then (joinNode C p.1).2 else (joinNode C p.1).1 := by
  rw [branch_joinNode]
  exact fun h => Sum.inr_ne_inl ((joinLabel_bijective _ _).1 (specialPoint_injective C
    (a₁ := joinLabel C.nodes n (.inr i)) h))

/-- The marks that keep their labels are different. -/
private theorem injective_mark_castSucc (C : StableNodalCurve g (n + 2)) :
    Injective fun j : Fin n => C.mark j.castSucc.castSucc :=
  C.injective_mark.comp ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))

/-- Joining keeps the special points. -/
private theorem range_mark_union (C : StableNodalCurve g (n + 2)) :
    (range fun j : Fin n => C.mark j.castSucc.castSucc) ∪
      (range fun p : Fin (C.nodes + 1) × Bool =>
        if p.2 then (joinNode C p.1).2 else (joinNode C p.1).1) = range C.mark ∪ C.branchSet := by
  simp only [branch_joinNode]
  rw [union_comm, union_comm (range C.mark), ← range_specialPoint,
    ← (joinLabel_bijective C.nodes n).2.range_comp (specialPoint C)]
  exact (Sum.range_eq (specialPoint C ∘ joinLabel C.nodes n)).symm

/-- The stable curve in which the last two marked points are joined to a node, on the same
normalisation. -/
@[reducible]
def joinMarks (C : StableNodalCurve g (n + 2)) : StableNodalCurve (g + 1) n where
  carrier := C.carrier
  compactSpace := C.compactSpace
  nodes := C.nodes + 1
  node := joinNode C
  mark j := C.mark j.castSucc.castSucc
  injective_branch := injective_branch_joinNode C
  injective_mark := injective_mark_castSucc C
  mark_ne_branch := mark_ne_joinNode C
  connected := by
    have := C.connected
    let f : (Quot fun x y => ∃ k, C.node k = (x, y)) →
        Quot fun x y => ∃ k, joinNode C k = (x, y) :=
      Quot.map id fun x y ⟨k, hk⟩ => ⟨k.succ, hk⟩
    exact (show Surjective f from Quot.ind fun x => ⟨Quot.mk _ x, rfl⟩).connectedSpace
      (continuous_quot_lift _ continuous_quot_mk)
  genus_eq := by linarith [C.genus_eq]
  stable x _ := by
    have h := three_le_genus_add_ncard C x
    rw [← range_mark_union, ncard_special_inter (injective_mark_castSucc C)
      (injective_branch_joinNode C) (mark_ne_joinNode C)] at h
    omega

variable (C : StableNodalCurve g (n + 2))

/-- The special points of the glued curve are those of the curve. -/
theorem specialPoint_joinMarks :
    specialPoint (joinMarks C) = specialPoint C ∘ joinLabel C.nodes n := by
  funext s
  obtain p | j := s
  exacts [branch_joinNode C p, rfl]

/-- The special points of the glued curve are those of the curve. -/
theorem range_specialPoint_joinMarks :
    range (specialPoint (joinMarks C)) = range (specialPoint C) := by
  rw [specialPoint_joinMarks, (joinLabel_bijective C.nodes n).2.range_comp]

/-- The special points of the glued curve are those of the curve. -/
theorem special_joinMarks : (joinMarks C).branchSet ∪ range (joinMarks C).mark =
    C.branchSet ∪ range C.mark := by
  rw [← range_specialPoint, ← range_specialPoint, range_specialPoint_joinMarks]

/-- The nodes of the glued curve. -/
theorem nodePairs_joinMarks : (joinMarks C).nodePairs =
    insert s(C.mark (Fin.last n).castSucc, C.mark (Fin.last (n + 1))) C.nodePairs := by
  ext z
  simp only [StableNodalCurve.nodePairs, mem_range, mem_insert_iff, Fin.exists_fin_succ]
  rw [eq_comm]
  rfl

/-- The identity shows the glued curve as a gluing. -/
theorem isGluingMap_joinMarks : RiemannSurface.IsGluingMap (ι := Unit) (joinMarks C) (fun _ => C)
    {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)} fun _ => id where
  mdifferentiable _ := mdifferentiable_id
  isOpenEmbedding _ := .id
  bijective := by
    refine ⟨?_, fun x => ⟨⟨(), x⟩, rfl⟩⟩
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ (rfl : x = y)
    rfl
  nodePairs_eq := by
    rw [nodePairs_joinMarks, image_singleton, Sym2.map_mk, iUnion_const, Sym2.map_id, image_id,
      union_singleton]
    rfl

/-- **The glued curve is the non-separating gluing.** -/
theorem isGluing_joinMarks : (joinMarks C).IsGluing (ι := Unit) (fun _ => C)
    {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
    fun j => ⟨(), j.castSucc.castSucc⟩ :=
  have h := isGluingMap_joinMarks C
  ⟨(isGluingPattern_nonsep (rfl : g + 1 = g + 1)).covers, fun _ => id,
    fun v => ⟨h.mdifferentiable v, h.isOpenEmbedding v⟩, h.bijective, h.nodePairs_eq, fun _ => rfl⟩

/-- The value of the gluing map at the class of a curve is the class of the glued curve. -/
theorem glueNonsepMap_mk :
    glueNonsepMap rfl (.mk C) = StableNodalCurve.Moduli.mk (joinMarks C) :=
  glueNonsepMap_eq rfl (isGluing_joinMarks C)

variable {C} {D : StableNodalCurve g (n + 2)}

/-- An isomorphism of curves is one of the glued curves. -/
theorem _root_.StableMappingClass.Moduli.IsNodalIso.joinMarks
    {e : RiemannSurface.Biholomorph C.carrier D.carrier} (h : IsNodalIso C D e) :
    IsNodalIso (joinMarks C) (joinMarks D) e := by
  refine ⟨?_, fun i => h.2 _⟩
  rw [nodePairs_joinMarks, nodePairs_joinMarks, image_insert_eq, h.1, Sym2.map_mk, h.2, h.2]

/-- A marked disc is one of the glued curve. -/
theorem _root_.StableMappingClass.Moduli.IsMarkedDisc.joinMarks {A N : Set C.carrier}
    {p : C.carrier} (h : IsMarkedDisc C A p N) : IsMarkedDisc (joinMarks C) A p N := by
  rw [IsMarkedDisc, special_joinMarks]
  exact h

/-- A neck is one of the glued curve. -/
theorem _root_.StableMappingClass.Moduli.IsNeck.joinMarks {A B N : Set C.carrier}
    (h : IsNeck C A B N) : IsNeck (joinMarks C) A B N := by
  rw [IsNeck, special_joinMarks]
  refine h.imp_right ?_
  rintro ⟨p, q, P, Q, hpq, hPQ, hN, hP, hQ⟩
  exact ⟨p, q, P, Q, nodePairs_joinMarks C ▸ Or.inr hpq, hPQ, hN, hP.joinMarks, hQ.joinMarks⟩

/-- **A map by which a curve is nearly within another is one for the glued curves.** -/
theorem _root_.StableMappingClass.Moduli.IsNearlyWithinBy.joinMarks {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {m : ℕ} {z : (Fin m × Bool) ⊕ Fin (n + 2) → OpenPartialHomeomorph X ℂ}
    {r ε : ℝ} {h : X → C.carrier} (H : IsNearlyWithinBy z r ε C h) :
    IsNearlyWithinBy (z ∘ joinLabel m n) r ε (joinMarks C) h := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcover⟩ := H
  have hcore : core (z ∘ joinLabel m n) r = core z r := by
    ext x
    exact ((joinLabel_bijective m n).2.forall
      (p := fun s => x ∉ (z s).symm '' Metric.ball 0 r)).symm
  rw [IsNearlyWithinBy, hcore, special_joinMarks]
  have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
  have hcc := hdisj (i := .inr (Fin.last n).castSucc) (j := .inr (Fin.last (n + 1)))
    fun h => hne (Sum.inr_injective h)
  refine ⟨U, Fin.cons (cap (Fin.last n).castSucc ∪ cap (Fin.last (n + 1))) neck,
    fun j => cap j.castSucc.castSucc, hU, hKU, hh, hinj, hdil, hfree, fun k => ?_,
    fun j => ⟨(hcap _).1.joinMarks, (hcap _).2⟩, ?_, ?_⟩
  · induction k using Fin.cases with
    | zero =>
      refine ⟨.inr ⟨_, _, _, _, ?_, hcc, rfl, (hcap _).1.joinMarks, (hcap _).1.joinMarks⟩, ?_⟩
      · rw [nodePairs_joinMarks]
        exact mem_insert _ _
      · rw [Fin.cons_zero, union_inter_distrib_right, (hcap _).2, (hcap _).2]
        rfl
    | succ k => exact ⟨(hneck k).1.joinMarks, (hneck k).2⟩
  · have h0 : ∀ s, s ≠ .inr (Fin.last n).castSucc → s ≠ .inr (Fin.last (n + 1)) → Disjoint
        (cap (Fin.last n).castSucc ∪ cap (Fin.last (n + 1))) (Sum.elim neck cap s) := fun s h h' =>
      disjoint_union_left.2 ⟨hdisj h.symm, hdisj h'.symm⟩
    have h1 : ∀ j : Fin n, Disjoint (cap (Fin.last n).castSucc ∪ cap (Fin.last (n + 1)))
        (cap j.castSucc.castSucc) := fun j => h0 (.inr _)
      (fun h => by simp [Fin.ext_iff, j.2.ne] at h) fun h => by
        have := congrArg Fin.val (Sum.inr_injective h)
        simp at this
        omega
    rintro (k | i) (l | j) hij
    · induction k using Fin.cases <;> induction l using Fin.cases
      exacts [(hij rfl).elim, h0 (.inl _) Sum.inl_ne_inr Sum.inl_ne_inr,
        (h0 (.inl _) Sum.inl_ne_inr Sum.inl_ne_inr).symm,
        hdisj fun h => hij (congrArg (Sum.inl ∘ Fin.succ) (Sum.inl_injective h))]
    · induction k using Fin.cases
      exacts [h1 j, hdisj Sum.inl_ne_inr]
    · induction l using Fin.cases
      exacts [(h1 i).symm, hdisj Sum.inr_ne_inl]
    · exact hdisj (i := .inr _) (j := .inr _) fun h => hij (by simpa using h)
  · refine eq_univ_of_forall fun y => ?_
    obtain (hy | hy) | hy := hcover.symm.subset (mem_univ y)
    · exact .inl (.inl hy)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact .inl (.inr (mem_iUnion.2 ⟨k.succ, hk⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      induction i using Fin.lastCases with
      | last => exact .inl (.inr (mem_iUnion.2 ⟨0, .inr hi⟩))
      | cast i =>
        induction i using Fin.lastCases with
        | last => exact .inl (.inr (mem_iUnion.2 ⟨0, .inl hi⟩))
        | cast i => exact .inr (mem_iUnion.2 ⟨i, hi⟩)

/-- **The glued curves of converging curves converge** by the same maps. -/
theorem IsNearLimit.joinMarks {D : ℕ → StableNodalCurve g (n + 2)}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) :
    IsNearLimit (joinMarks C) (fun k => joinMarks (D k)) h := by
  obtain ⟨z, hz, hev⟩ := H
  refine ⟨z ∘ joinLabel C.nodes n, ⟨fun s => ?_, fun s t hst => hz.2 fun h => hst
    ((joinLabel_bijective C.nodes n).1 h)⟩, fun r hr ε hε => (hev r hr ε hε).mono fun k hk =>
      hk.joinMarks⟩
  rw [specialPoint_joinMarks]
  exact hz.1 _

end GromovWitten
