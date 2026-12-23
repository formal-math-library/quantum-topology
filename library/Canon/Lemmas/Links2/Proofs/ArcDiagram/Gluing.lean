import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.Links2.Proofs.ArcDiagram.Wiring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GluedClasses

/-!
# Filling the holes of an arc diagram

In the proofs the holes of a code of an arc diagram are filled with pairings, and the arcs inside
and outside a hole are joined at its marked points into paths and loops. Officially wiring diagrams
are placed into the holes of a wiring diagram, `BarNatan.ArcDiagram.subst`. The results agree.

## Main results

* `pair_subst`: the paths through the holes join the same points.
* `loopEquiv`: the loops are the same.
* `wiring_comp`: the wiring diagram of a composite code is the composite wiring diagram.
-/

namespace Published2.Links.ArcDiagram

open BarNatan Canon.ArcCode Function Sum

/-- Two involutions, carried along a bijection, have the same curves. -/
theorem generatedSetoid_iff_curveSetoid {Z Z' : Type*} (φ : Z ≃ Z') {f g : Z → Z} {a b : Z' → Z'}
    (ha : Involutive a) (hb : Involutive b) (hf : ∀ x, φ (f x) = a (φ x))
    (hg : ∀ x, φ (g x) = b (φ x)) {x y : Z} :
    Canon.generatedSetoid f g x y ↔ (curveSetoid ha hb).r (φ x) (φ y) := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact hf x ▸ (curveSetoid ha hb).symm (curveSetoid_arc ha hb (φ x))
      · exact hg x ▸ (curveSetoid ha hb).symm (curveSetoid_seam ha hb (φ x))
    | refl x => exact (curveSetoid ha hb).refl _
    | symm _ _ _ ih => exact (curveSetoid ha hb).symm ih
    | trans _ _ _ _ _ ih ih' => exact (curveSetoid ha hb).trans ih ih'
  · intro h
    have key := apply_eq_of_curveSetoid ha hb
      (fun w => Quotient.mk (Canon.generatedSetoid f g) (φ.symm w))
      (fun w => by
        obtain ⟨x, rfl⟩ := φ.surjective w
        rw [← hf, φ.symm_apply_apply, φ.symm_apply_apply]
        exact Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl))))
      (fun w => by
        obtain ⟨x, rfl⟩ := φ.surjective w
        rw [← hg, φ.symm_apply_apply, φ.symm_apply_apply]
        exact Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl)))) h
    rw [φ.symm_apply_apply, φ.symm_apply_apply] at key
    exact Quotient.exact key

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : Fin d → Type*} {κ : Fin d → Type*}
  {ls : ∀ i, κ i → ℕ} (α : ∀ i, A i ≃ Σ j, Fin (ls i j))

/-- The points of a piece that fills a hole, as the marked points of a wiring diagram. -/
def pieceEquiv (i : Fin d) : A i ⊕ Fin (k i) ≃ ArcEnd (κ i) (ls i) (k i) :=
  (Equiv.sumComm _ _).trans ((Equiv.refl _).sumCongr (α i))

variable (k l) in
/-- The points of the pieces and of the diagram, as marked points of wiring diagrams. -/
def glueEquiv : GluePlace k l A ≃ ArcDiagram.SubstEnd (Fin d) k l κ ls :=
  (Equiv.sumComm _ _).trans ((pointEquiv k l).sumCongr (Equiv.sigmaCongrRight (pieceEquiv α)))

variable (l) in
/-- The points that remain after filling the holes, as the marked points of a wiring diagram. -/
def remainingEquiv : Remaining l A ≃ ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) l :=
  (Equiv.sumComm _ _).trans ((Equiv.refl _).sumCongr
    ((Equiv.sigmaCongrRight α).trans (Equiv.sigmaAssoc fun i j => Fin (ls i j)).symm))

/-- Steps across the boundary of a hole agree. -/
theorem glueEquiv_glueSwap (x : GluePlace k l A) :
    glueEquiv k l α (glueSwap x) = ArcDiagram.substSeam (glueEquiv k l α x) := by
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o <;> rfl

/-- The remaining points agree. -/
theorem glueEquiv_remainingIncl (x : Remaining l A) :
    glueEquiv k l α (remainingIncl k x) = ArcDiagram.substIncl (remainingEquiv l α x) := by
  rcases x with ⟨i, a⟩ | o <;> rfl

variable {α} (D : Canon.ArcCode k l) {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))}
  {E : ∀ i, ArcDiagram (κ i) (ls i) (k i)}
  (hE : ∀ i x, pieceEquiv α i (e i x) = (E i).pair (pieceEquiv α i x))

include hE in
/-- Steps along the arcs agree. -/
theorem glueEquiv_glueArc (x : GluePlace k l A) :
    glueEquiv k l α (D.glueArc e x) = ArcDiagram.substArc (wiring D) E (glueEquiv k l α x) := by
  rcases x with ⟨i, x⟩ | x
  · exact congrArg (fun y => (inr ⟨i, y⟩ : ArcDiagram.SubstEnd (Fin d) k l κ ls)) (hE i x)
  · exact congrArg inl (pointEquiv_arc D x)

include hE in
/-- Two points lie on one path or loop exactly when they do so in the wiring diagrams. -/
theorem glueSetoid_iff {x y : GluePlace k l A} :
    D.glueSetoid e x y ↔ (curveSetoid (ArcDiagram.substArc_involutive (wiring D) E)
      ArcDiagram.substSeam_involutive).r (glueEquiv k l α x) (glueEquiv k l α y) :=
  generatedSetoid_iff_curveSetoid _ _ _ (glueEquiv_glueArc D hE) (glueEquiv_glueSwap α)

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] (he : ∀ i x, e i (e i x) = x) (hne : ∀ i x, e i x ≠ x)

include hE in
/-- **The paths through the holes join the same points** as the arcs of the wiring diagram that is
obtained by placing wiring diagrams into the holes. -/
theorem pair_subst (x : Remaining l A) : ((wiring D).subst E).pair (remainingEquiv l α x) =
    remainingEquiv l α (D.pathPartner he hne x) := by
  obtain ⟨y, hy⟩ := (remainingEquiv l α).surjective
    (((wiring D).subst E).pair (remainingEquiv l α x))
  rw [← hy, (D.pathPartner_eq_iff he hne).2 ⟨?_, (D.mem_glueClass_iff he).2
    ((glueSetoid_iff D hE).2 ?_)⟩]
  · rintro rfl
    exact ((wiring D).subst E).pair_ne _ hy.symm
  · rw [glueEquiv_remainingIncl, glueEquiv_remainingIncl, hy, ArcDiagram.substIncl_subst_pair]
    let S := curveSetoid (ArcDiagram.substArc_involutive (wiring D) E)
      ArcDiagram.substSeam_involutive
    have hS := apply_through_eq (fun w => Quotient.mk S w)
      (fun w _ => Quotient.sound (S.trans (curveSetoid_arc _ _ _) (curveSetoid_seam _ _ _)))
    exact S.symm (Quotient.exact ((hS _).trans (Quotient.sound (curveSetoid_arc _ _ _))))

/-- **The loops through the holes are the closed curves** that appear when wiring diagrams are
placed into the holes. -/
noncomputable def loopEquiv : {S // S ∈ D.loops e} ≃ ArcDiagram.SubstLoop (wiring D) E :=
  .ofBijective (fun S => ⟨Quotient.mk _ (glueEquiv k l α (D.loops_nonempty he S.2).choose),
    fun z hz h => by
      obtain ⟨x, rfl⟩ := (glueEquiv k l α).surjective z
      rw [← glueEquiv_glueSwap, (glueEquiv k l α).apply_eq_iff_eq, glueSwap_eq_self_iff] at h
      obtain ⟨a, rfl⟩ := h
      exact (Finset.mem_filter.1 S.2).2 a ((D.mem_loop_iff he S.2
        (D.loops_nonempty he S.2).choose_spec).2 (.symm _ _ ((glueSetoid_iff D hE).2
          (Quotient.exact hz))))⟩) <| by
    refine ⟨fun S S' h => Subtype.ext (Finset.ext fun x => ?_), fun c => ?_⟩
    · have h1 := (glueSetoid_iff D hE).2 (Quotient.exact (congrArg Subtype.val h))
      rw [D.mem_loop_iff he S.2 (D.loops_nonempty he S.2).choose_spec,
        D.mem_loop_iff he S'.2 (D.loops_nonempty he S'.2).choose_spec]
      exact ⟨.trans _ _ _ (.symm _ _ h1), .trans _ _ _ h1⟩
    · obtain ⟨c, hc⟩ := c
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      obtain ⟨x, rfl⟩ := (glueEquiv k l α).surjective z
      have hS : D.glueClass e x ∈ D.loops e := by
        refine (D.exists_glueSetoid_or_mem_loops he x).resolve_left fun ⟨a, ha⟩ => ?_
        refine hc _ (Quotient.sound ((glueSetoid_iff D hE).1 (.symm _ _ ha))) ?_
        rw [glueEquiv_remainingIncl, ArcDiagram.substSeam_substIncl]
      exact ⟨⟨_, hS⟩, Subtype.ext (Quotient.sound ((glueSetoid_iff D hE).1 (.symm _ _
        ((D.mem_glueClass_iff he).1 (D.loops_nonempty he hS).choose_spec))))⟩

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The closed curve of a loop passes through the points of the loop. -/
theorem loopEquiv_val (S : {S // S ∈ D.loops e}) {x : GluePlace k l A} (hx : x ∈ S.1) :
    (loopEquiv D hE he S).1 = Quotient.mk _ (glueEquiv k l α x) :=
  Quotient.sound ((glueSetoid_iff D hE).1
    ((D.mem_loop_iff he S.2 (D.loops_nonempty he S.2).choose_spec).1 hx))

section Composite

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} (C : ∀ i, Canon.ArcCode (k' i) (k i))

/-- The arcs of the codes that are placed into the holes are those of their wiring diagrams. -/
theorem pieceEquiv_arc (i : Fin d) (x : (Σ j, Fin (k' i j)) ⊕ Fin (k i)) :
    pieceEquiv (fun i => Equiv.refl (Σ j, Fin (k' i j))) i ((C i).arc x) =
      (wiring (C i)).pair (pieceEquiv (fun i => Equiv.refl (Σ j, Fin (k' i j))) i x) := by
  have h : pieceEquiv (k := k) (fun i => Equiv.refl (Σ j, Fin (k' i j))) i =
      pointEquiv (k' i) (k i) := Equiv.ext fun x => by rcases x with x | x <;> rfl
  rw [h]
  exact pointEquiv_arc (C i) x

/-- The remaining points of a composite code are those of the composite wiring diagram. -/
theorem reindexEndSymm_compPointEquiv (x : Remaining l fun i => Σ j, Fin (k' i j)) :
    ArcDiagram.reindexEndSymm (ks := fun x => k' x.1 x.2) finSigmaFinEquiv
        (pointEquiv (compHoles k') l (compPointEquiv k' l x)) =
      remainingEquiv l (fun i => Equiv.refl (Σ j, Fin (k' i j))) x := by
  obtain ⟨x, rfl⟩ := (compPointEquiv k' l).symm.surjective x
  rw [Equiv.apply_symm_apply]
  rcases x with ⟨p, r⟩ | o <;> rfl

/-- **Composites agree**: the wiring diagram of the code obtained by placing codes into the holes of
a code is obtained by placing the wiring diagrams into the holes of the wiring diagram. -/
theorem wiring_comp : wiring (D.comp C) =
    ((wiring D).subst fun i => wiring (C i)).reindex finSigmaFinEquiv := by
  refine ArcDiagram.ext (fun x => ?_) (congrArg (D.numFreeCircles +
    ∑ i, (C i).numFreeCircles + ·) ?_)
  · obtain ⟨x, rfl⟩ := (pointEquiv (compHoles k') l).surjective x
    obtain ⟨y, rfl⟩ := (compPointEquiv k' l).surjective x
    rw [← pointEquiv_arc]
    show _ = ArcDiagram.reindexEnd finSigmaFinEquiv (((wiring D).subst _).pair
      (ArcDiagram.reindexEndSymm finSigmaFinEquiv _))
    rw [reindexEndSymm_compPointEquiv, pair_subst D (pieceEquiv_arc C) (fun i => (C i).arc_arc)
      fun i => (C i).arc_ne, ← reindexEndSymm_compPointEquiv, ArcDiagram.reindexEnd_reindexEndSymm]
    exact congrArg _ (D.compArc_apply C y)
  · rw [← Fintype.card_congr (loopEquiv D (pieceEquiv_arc C) fun i => (C i).arc_arc),
      Fintype.card_coe]

end Composite

end Published2.Links.ArcDiagram
