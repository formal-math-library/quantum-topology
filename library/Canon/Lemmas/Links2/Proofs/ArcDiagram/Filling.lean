import Canon.BarNatan.TangleComposite
import Canon.Lemmas.Links2.Proofs.ArcDiagram.Oriented
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DiagramAction

/-!
# Placing tangle diagrams into the holes of a planar arc diagram

In the proofs an oriented tangle in a based disk is a tangle diagram up to Reidemeister moves of its
code, and an oriented planar arc diagram sends tangles to a tangle by filling its holes. Officially
oriented tangle diagrams are placed into the holes, `BarNatan.OrientedPlanarArcCode.composite`.

## Main definitions and results

* `isIso_tangleCode_composite`: the code of a composite diagram is the filled code.
* `tangle`, `tangle_surjective`: the tangle of the proofs that an official diagram draws.
* `act_tangle`: the operations on tangles agree.
-/

namespace Published2.Links.ArcDiagram

open BarNatan Canon Canon.ArcCode Function Sum TangleCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (T : ∀ i, OrientedTangleDiagram (ss i))

/-- The slots of the crossings of a tangle diagram as marked points of its wiring diagram. -/
def slotEquiv (i : Fin d) :
    Fin (T i).numCrossings × Fin 4 ≃ Σ _c : Fin (T i).numCrossings, Fin 4 where
  toFun x := ⟨x.1, underIn (T i) x.1 + x.2⟩
  invFun x := (x.1, x.2 - underIn (T i) x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- The edges of the codes placed into the holes are the arcs of the wiring diagrams. -/
theorem pieceEquiv_edge (i : Fin d)
    (x : (Fin (T i).numCrossings × Fin 4) ⊕ Fin (ss i).length) :
    pieceEquiv (k := fun i => (ss i).length) (slotEquiv T) i ((tangleCode (T i)).edge x) =
      (T i).arcs.pair (pieceEquiv (k := fun i => (ss i).length) (slotEquiv T) i x) := by
  have h : pieceEquiv (k := fun i => (ss i).length) (slotEquiv T) i = place (underIn (T i)) :=
    Equiv.ext fun x => by rcases x with x | x <;> rfl
  rw [h]
  exact place_edge_wireCode (T i).arcs (underIn (T i)) x

variable (D : OrientedPlanarArcCode (Fin d) ss s) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
  (C : Canon.ArcCode (fun i => (ss i).length) s.length)

/-- The remaining points of a filled code are the marked points of the composite diagram. -/
theorem reindexEndSymm_place
    (x : Remaining s.length fun i => Fin (T i).numCrossings × Fin 4) :
    ArcDiagram.reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv
        (place (underIn (D.composite T J ν hJ)) (fillPlaceEquiv _ s.length x)) =
      remainingEquiv s.length (slotEquiv T) x := by
  obtain ⟨x, rfl⟩ := (fillPlaceEquiv _ s.length).symm.surjective x
  rw [Equiv.apply_symm_apply]
  rcases x with ⟨c, i⟩ | o <;> rfl

variable {C}

/-- **The code of a composite diagram is the filled code**: placing tangle diagrams into the holes
of an oriented planar arc diagram and filling the holes of its code with their codes give the same
tangle diagram. -/
theorem isIso_tangleCode_composite (h : D.toPlanarArcCode.toArcDiagram = wiring C)
    (hC : C.IsDirected (fun i => (ss i).get) s.get) :
    (tangleCode (D.composite T J ν hJ)).IsIso
      (C.orientedFill hC (fun i => tangleCode (T i)) fun _ => rfl) := by
  refine ⟨?_, rfl, Equiv.refl _, fun c => rfl, fun x => ?_⟩
  · show (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops = _
    rw [h]
    refine congrArg (C.numFreeCircles + ∑ i, (T i).arcs.loops + ·) ?_
    rw [← Fintype.card_congr
      (loopEquiv C (pieceEquiv_edge T) fun i => (tangleCode (T i)).edge_edge), Fintype.card_coe]
    rfl
  · have hid : ∀ z : (Fin (∑ i, (T i).numCrossings) × Fin 4) ⊕ Fin s.length,
        Sum.map (Prod.map (Equiv.refl _) id) id z = z := by
      rintro (⟨c, s⟩ | i) <;> rfl
    obtain ⟨y, rfl⟩ := (fillPlaceEquiv (fun i => (T i).numCrossings) s.length).surjective x
    refine (hid _).trans (Eq.trans ?_ ((C.fillEdge_apply (fun i =>
      (tangleCode (T i)).toUnorientedVirtualTangleDiagram) y).symm.trans
        (congrArg (C.fillEdge _) (hid _).symm)))
    refine (place (underIn (D.composite T J ν hJ))).injective
      ((place_edge_wireCode _ _ _).trans ?_)
    show ArcDiagram.reindexEnd (ks := fun _ => 4) finSigmaFinEquiv
      ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (ArcDiagram.reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv
          (place (underIn (D.composite T J ν hJ)) (fillPlaceEquiv _ s.length y)))) = _
    rw [reindexEndSymm_place, h, pair_subst C (pieceEquiv_edge T)
      (fun i => (tangleCode (T i)).edge_edge) fun i => (tangleCode (T i)).edge_ne,
      ← reindexEndSymm_place T D J ν hJ]
    exact ArcDiagram.reindexEnd_reindexEndSymm _ _

/-- Every planar code is the code of a diagram with labelled crossings. -/
theorem exists_code_eq {n : ℕ} {C : VirtualTangleDiagram n} (hC : C.IsPlanar) :
    ∃ X : VirtualTangleDiagram.LabelledDiagram C.isInward, X.code = C := by
  obtain ⟨C, ε, t, h⟩ := C
  obtain ⟨c, D, rfl⟩ : ∃ (c : ℕ) (D : Canon.ArcCode (fun _ : Fin c => 4) n), D.toTangleCode = C :=
    ⟨_, exists_toTangleCode_eq hC⟩
  have key : ∀ x, Sum.elim (fun y => ![false, ε y.1, true, !ε y.1] y.2) t
      (crossingPointEquiv c n x) = Sum.elim (fun y => !crossingString ε y.1 y.2) t x := by
    rintro (⟨i, j⟩ | o)
    · have hj : ∀ (b : Bool) (j : Fin 4), (![false, b, true, !b] : Fin 4 → Bool) j =
          !(![true, !b, false, b] : Fin 4 → Bool) j := by decide
      exact hj (ε i) j
    · rfl
  have hD : D.IsDirected (crossingString ε) t := fun x => by
    rw [← key, ← key, ← toTangleCode_edge]
    exact h _
  obtain ⟨r⟩ := RegionTree.exists_regionTree D.arc.injective (turn (fun _ : Fin c => 4) n).injective
    (EmptyComponent (fun _ : Fin c => 4) n) D.numFreeCircles
  exact ⟨⟨⟨c, ε⟩, .ofRegions D hD r⟩, rfl⟩

/-- The code of an oriented tangle diagram is planar. -/
theorem isPlanar_tangleCode (T : OrientedTangleDiagram s) : (tangleCode T).IsPlanar :=
  (exists_tangleCode_eq_iff.1 ⟨T, rfl⟩).1

/-- The tangle of the proofs that an oriented tangle diagram draws. -/
noncomputable def tangle (T : OrientedTangleDiagram s) : VirtualTangleDiagram.OfString s.get :=
  Quotient.mk _ (exists_code_eq (isPlanar_tangleCode T)).choose

/-- An oriented tangle diagram draws the tangle of a diagram with labelled crossings exactly when
their codes differ by Reidemeister moves. -/
theorem tangle_eq_mk_iff {T : OrientedTangleDiagram s}
    {X : VirtualTangleDiagram.LabelledDiagram s.get} :
    tangle T = Quotient.mk _ X ↔ (tangleCode T).MoveEquiv X.code := by
  rw [← show (exists_code_eq (isPlanar_tangleCode T)).choose.code = tangleCode T from
    (exists_code_eq (isPlanar_tangleCode T)).choose_spec]
  exact Quotient.eq (r := VirtualTangleDiagram.tangleSetoid s.get)

/-- Every tangle of the proofs is drawn by an oriented tangle diagram. -/
theorem tangle_surjective : Surjective (tangle (s := s)) := by
  intro x
  obtain ⟨X, rfl⟩ := Quotient.exists_rep x
  obtain ⟨T, hT⟩ := exists_tangleCode_eq_iff.2 ⟨X.isPlanar_code, X.isInward_code⟩
  exact ⟨T, tangle_eq_mk_iff.2 (hT ▸ .refl _)⟩

/-- **The operations on tangles agree**: an oriented planar arc diagram sends the tangles drawn by
given diagrams to the tangle drawn by the official composite diagram. This covers all tangles, by
`tangle_surjective`, and all oriented planar arc diagrams, which all have an official record. -/
theorem act_tangle {C : Canon.OrientedPlanarArcDiagram (fun i => (ss i).get) s.get}
    (h : OrientedPlanarArcDiagram.mk D = orientedPlanarArcDiagram C) :
    C.act (fun i => tangle (T i)) = tangle (D.composite T J ν hJ) := by
  have hX : ∀ i, ∃ X : VirtualTangleDiagram.LabelledDiagram (ss i).get,
      tangle (T i) = Quotient.mk _ X ∧ (tangleCode (T i)).IsIso X.code := fun i =>
    ⟨_, rfl, (exists_code_eq (isPlanar_tangleCode (T i))).choose_spec.symm ▸
      VirtualTangleDiagram.isIso_refl _⟩
  choose X hT hX using hX
  refine ((congrArg C.act (funext hT)).trans (C.act_mk X)).trans (tangle_eq_mk_iff.2 ?_).symm
  rw [C.code_actLabelled]
  have hw := (congrArg OrientedPlanarArcDiagram.toArcDiagram h).trans
    (toArcDiagram_orientedPlanarArcDiagram C)
  exact .rel _ _ (.inl ((isIso_tangleCode_composite T D J ν hJ hw C.isDirected).trans
    (C.toArcCode.orientedFill_isIso C.isDirected _ _ hX)))

end Published2.Links.ArcDiagram
