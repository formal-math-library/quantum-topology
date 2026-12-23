/-
Gluing the legs of an open diagram: the two notions agree.
-/
import Canon.Lemmas.Jacobi.GlueReach
import Canon.Lemmas.Links2.Proofs.Jacobi.Matching
import Canon.Other.Proofs.FiniteType.Wheeling.LegGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.InvolutionStages
import Canon.Published2.JacobiDiagram.GlueLegs

/-!
# Gluing all legs of an open diagram

The proofs glue every leg of an open diagram `W` to a leg of another diagram `D`, by
`Canon.FiniteType.JacobiDiagram.glueLegs`.  Officially two graphs are glued along the legs whose
names they share.  Here the legs of `D` get the names of the legs of `W` that are glued to them, and
then the two glued graphs are the same.

## Main statements

* `Published2.Links.Jacobi.graph_glueLegs`: the glued graphs.
* `Published2.Links.Jacobi.site_freeTips`: the free legs keep their colours, and the points on the
  skeleton their places.
-/

noncomputable section

open Function Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

section Chains

variable {V L α : Type*} [DecidableEq V] [DecidableEq L] [Fintype L] [Fintype α] [DecidableEq α]
  {G : Diagram V L} {μ : L → L} {ι g : Equiv.Perm α}

/-- The official chains of glued edges end where those of the proofs do, when the half-edges of a
graph are the points of an involution. -/
theorem apply_glueEnd (hv : G.GlueValid μ) (hι : Involutive ι) (hg : Involutive g)
    (S : HalfEdge V L ≃ α) (hp : ∀ x, S (G.pair x) = ι (S x))
    (hm : ∀ x, S (Diagram.legMap μ x) = g (S x)) {x : HalfEdge V L} (hx : Diagram.legMap μ x = x) :
    S (G.glueEnd μ x) = glueEnd hι hg ⟨S x, by rw [← hm, hx]⟩ := by
  obtain ⟨h₁, -, h₂⟩ := hv x hx
  have key : GlueConn ι g (S x) (S (G.glueEnd μ x)) := by
    refine Relation.ReflTransGen.lift S (fun a b h => ?_) _ _ (Diagram.reach_glueEnd G μ x)
    rcases h with rfl | rfl
    · exact .inl (hp a)
    · exact .inr (hm a)
  refine ((GlueConn.eq_or_eq_glueEnd hι hg (a := ⟨S x, by rw [← hm, hx]⟩) key ?_).resolve_left
    (S.injective.ne h₂))
  rw [← hm, h₁]

/-- The edges of a graph whose half-edges are renamed twice. -/
theorem map_map_pair {V V' V'' L L' L'' : Type*} (G : Diagram V L)
    (e : HalfEdge V L ≃ HalfEdge V' L') (e' : HalfEdge V' L' ≃ HalfEdge V'' L'')
    (x : HalfEdge V L) : ((G.map e).map e').pair (e' (e x)) = e' (e (G.pair x)) := by
  simp

end Chains

variable {X : Skeleton} {C C' : Type} (W : JacobiDiagram (Skeleton.circles 0) C')
  (D : JacobiDiagram X C) (s : Fin W.numLegs ↪ Fin D.numLegs)

/-- An open diagram has no univalent vertices but its legs. -/
def openTips : Tip W ≃ Fin W.numLegs ⊕ Empty :=
  (Equiv.emptySum (Σ x : (Skeleton.circles 0).Component, Fin (W.numPoints x)) _).trans
    (Equiv.sumEmpty _ _).symm

/-- The univalent vertices of `D` to which no leg of `W` is glued. -/
def FreeTip : Type := {t : Tip D // t ∉ Set.range fun j => (.inr (s j) : Tip D)}

/-- Equality of such vertices can be decided. -/
instance : DecidableEq (FreeTip W D s) :=
  inferInstanceAs (DecidableEq {t : Tip D // t ∉ Set.range fun j => (.inr (s j) : Tip D)})

/-- There are finitely many such vertices. -/
instance : Fintype (FreeTip W D s) :=
  inferInstanceAs (Fintype {t : Tip D // t ∉ Set.range fun j => (.inr (s j) : Tip D)})

/-- The univalent vertices of `D`: the ones glued to a leg of `W` get the name of this leg. -/
def splitTips : Tip D ≃ Fin W.numLegs ⊕ FreeTip W D s :=
  open Classical in
  (((Equiv.ofInjective (fun j => (.inr (s j) : Tip D))
    (Sum.inr_injective.comp s.injective)).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range fun j => (.inr (s j) : Tip D)))).symm

/-- The univalent vertices of the glued diagram are those of `D` that are not glued. -/
def freeTips : FreeTip W D s ≃ Tip (glueLegs W D s) where
  toFun
    | ⟨.inl p, _⟩ => .inl p
    | ⟨.inr b, h⟩ => .inr (((freeLegs W D s).orderIsoOfFin rfl).symm ⟨b, Finset.mem_filter.2
        ⟨Finset.mem_univ b, fun ⟨j, hj⟩ => h ⟨j, congrArg Sum.inr hj⟩⟩⟩)
  invFun
    | .inl p => ⟨.inl p, fun ⟨_, h⟩ => nomatch h⟩
    | .inr j => ⟨.inr ((freeLegs W D s).orderIsoOfFin rfl j).1, fun ⟨i, hi⟩ =>
        (Finset.mem_filter.1 ((freeLegs W D s).orderIsoOfFin rfl j).2).2 ⟨i, Sum.inr_injective hi⟩⟩
  left_inv := by
    rintro ⟨p | b, h⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (congrArg Subtype.val
        (((freeLegs W D s).orderIsoOfFin rfl).apply_symm_apply _)))
  right_inv := by
    rintro (p | j)
    · rfl
    · exact congrArg Sum.inr (OrderIso.symm_apply_apply _ j)

/-- The univalent vertex of `D` that has the name of a leg of `W` is glued to this leg. -/
theorem splitTips_symm_inl (j : Fin W.numLegs) : (splitTips W D s).symm (.inl j) = .inr (s j) :=
  rfl

/-- The other univalent vertices of `D` keep their names. -/
theorem splitTips_symm_inr (t : FreeTip W D s) : (splitTips W D s).symm (.inr t) = t.1 :=
  rfl

/-- The half-edges of the two graphs with named legs are the ends of the two diagrams. -/
def namedEnds : HalfEdge (Fin W.numVertices ⊕ Fin D.numVertices)
    ((Fin W.numLegs ⊕ Empty) ⊕ (Fin W.numLegs ⊕ FreeTip W D s)) ≃ W.Ends ⊕ D.Ends :=
  (Diagram.sumEquiv _ _ _ _).symm.trans
    ((Diagram.legEquiv _ (openTips W)).symm.sumCongr (Diagram.legEquiv _ (splitTips W D s)).symm)

/-- The edges of the two graphs are the edges of the two diagrams. -/
theorem namedEnds_pair (x) : namedEnds W D s ((Published2.JacobiDiagram.disjointUnion
      ((graph W).relabelLegs (openTips W)) ((graph D).relabelLegs (splitTips W D s))).pair x) =
    arcs W D (namedEnds W D s x) := by
  obtain ⟨x | x, rfl⟩ := (Diagram.sumEquiv _ _ _ _).surjective x
  · have h := Diagram.sum_pair_inl ((graph W).relabelLegs (openTips W))
      ((graph D).relabelLegs (splitTips W D s)) x
    rw [Published2.JacobiDiagram.disjointUnion, h]
    simp [namedEnds, arcs_apply, Diagram.relabelLegs, graph]
  · have h := Diagram.sum_pair_inr ((graph W).relabelLegs (openTips W))
      ((graph D).relabelLegs (splitTips W D s)) x
    rw [Published2.JacobiDiagram.disjointUnion, h]
    simp [namedEnds, arcs_apply, Diagram.relabelLegs, graph]

/-- The same pairs of legs are glued. -/
theorem namedEnds_legMap (x) :
    namedEnds W D s (Diagram.legMap (Published2.JacobiDiagram.exchangeShared _ _ _) x) =
      gluing W D s (namedEnds W D s x) := by
  have key : ∀ j : Fin W.numLegs, namedEnds W D s (.inr (.inr (.inl j))) =
      gluing W D s (namedEnds W D s (.inr (.inl (.inl j)))) := fun j =>
    congrArg (fun t : Tip D => (.inr (.inr t) : W.Ends ⊕ D.Ends)) (splitTips_symm_inl W D s j)
  rcases x with ⟨v | v, i⟩ | (j | e) | j | ⟨t, ht⟩
  · rfl
  · rfl
  · exact key j
  · exact e.elim
  · exact (gluing_involutive W D s _).symm.trans (congrArg (gluing W D s) (key j).symm)
  · have h : namedEnds W D s (.inr (.inr (.inr ⟨t, ht⟩))) = .inr (.inr t) :=
      congrArg (fun t : Tip D => (.inr (.inr t) : W.Ends ⊕ D.Ends))
        (splitTips_symm_inr W D s ⟨t, ht⟩)
    refine h.trans ((?_ : _ = gluing W D s (.inr (.inr t))).trans (congrArg _ h.symm))
    rcases t with p | b
    · rfl
    · rw [gluing_apply, gluingMap, dif_neg fun ⟨j, hj⟩ => ht ⟨j, congrArg Sum.inr hj⟩]

/-- The univalent vertices of the glued diagram keep their places on the skeleton and their
colours. -/
theorem site_freeTips (t : FreeTip W D s) :
    site (glueLegs W D s) (freeTips W D s t) = site D t.1 := by
  obtain ⟨p | b, h⟩ := t
  · rfl
  · exact congrArg (fun b => (.inr (D.colour b) : X.Component ⊕ C)) (congrArg Subtype.val
      (((freeLegs W D s).orderIsoOfFin rfl).apply_symm_apply _))

/-- The half-edges of the official glued graph are the ends of the glued diagram. -/
def gluedHalfEdges : HalfEdge (Fin W.numVertices ⊕ Fin D.numVertices)
      {l // Published2.JacobiDiagram.exchangeShared (Fin W.numLegs) Empty (FreeTip W D s) l = l} ≃
    (glueLegs W D s).Ends :=
  (Diagram.legEquiv _ (Published2.JacobiDiagram.unsharedEquiv _ _ _)).trans
    (halfEdgeEquiv finSumFinEquiv ((Equiv.emptySum Empty _).trans (freeTips W D s)))

/-- A half-edge of the glued graph goes to the end with the same name. -/
theorem freeEnds_gluedHalfEdges (c) :
    ((freeEnds W D s (gluedHalfEdges W D s c)).1 : W.Ends ⊕ D.Ends) =
      namedEnds W D s (Diagram.glueIncl _ c) := by
  rcases c with ⟨v | v, i⟩ | ⟨(j | e) | j | t, h⟩
  · change (freeEnds W D s (.inl (Fin.castAdd D.numVertices v, i))).1 = .inl (.inl (v, i))
    simp [freeEnds]
  · change (freeEnds W D s (.inl (Fin.natAdd W.numVertices v, i))).1 = .inr (.inl (v, i))
    simp [freeEnds]
  · cases h
  · exact e.elim
  · cases h
  · refine Eq.trans ?_ (congrArg (fun t : Tip D => (.inr (.inr t) : W.Ends ⊕ D.Ends))
      (splitTips_symm_inr W D s t)).symm
    obtain ⟨p | b, ht⟩ := t
    · rfl
    · exact congrArg (fun b => (.inr (legEnd b) : W.Ends ⊕ D.Ends)) (congrArg Subtype.val
        (((freeLegs W D s).orderIsoOfFin rfl).apply_symm_apply _))

/-- **Gluing all legs of an open diagram agrees with gluing along shared legs**: for every open
diagram `W`, every diagram `D` and every injection `s` of the legs of `W` into the legs of `D`, the
graph of `Canon.FiniteType.JacobiDiagram.glueLegs W D s` is the official graph that arises from the
graphs of `W` and `D` when the leg `s j` of `D` gets the name of the leg `j` of `W`. -/
theorem graph_glueLegs :
    graph (glueLegs W D s) =
      (Published2.JacobiDiagram.glueLegs ((graph W).relabelLegs (openTips W))
        ((graph D).relabelLegs (splitTips W D s))).map
        (halfEdgeEquiv finSumFinEquiv ((Equiv.emptySum Empty _).trans (freeTips W D s))) := by
  refine Diagram.ext fun a => ?_
  obtain ⟨c, rfl⟩ := (gluedHalfEdges W D s).surjective a
  refine (freeEnds W D s).injective (Subtype.ext ?_)
  let U := Published2.JacobiDiagram.disjointUnion ((graph W).relabelLegs (openTips W))
    ((graph D).relabelLegs (splitTips W D s))
  have hμ := Published2.JacobiDiagram.exchangeShared_involutive (Fin W.numLegs) Empty
    (FreeTip W D s)
  have hv := U.glueValid_of_involutive hμ
  have h₁ : (((U.glue _ hv).relabelLegs (Published2.JacobiDiagram.unsharedEquiv _ _ _)).map
      (halfEdgeEquiv finSumFinEquiv ((Equiv.emptySum Empty _).trans (freeTips W D s)))).pair
        (gluedHalfEdges W D s c) = gluedHalfEdges W D s ((U.glue _ hv).pair c) :=
    map_map_pair _ _ _ c
  refine Eq.trans ?_ (congrArg (fun a => ((freeEnds W D s a).1 : W.Ends ⊕ D.Ends)) h₁).symm
  rw [freeEnds_gluedHalfEdges, Diagram.glueIncl_glue_pair,
    apply_glueEnd hv (arcs_involutive W D) (gluing_involutive W D s) (namedEnds W D s)
      (namedEnds_pair W D s) (namedEnds_legMap W D s) (Diagram.legMap_glueIncl _ c)]
  refine (congrArg Subtype.val (Equiv.apply_symm_apply (freeEnds W D s) _)).trans ?_
  exact congrArg (fun a => (glueEnd (arcs_involutive W D) (gluing_involutive W D s) a).1)
    (Subtype.ext (freeEnds_gluedHalfEdges W D s c))

end Published2.Links.Jacobi

end
