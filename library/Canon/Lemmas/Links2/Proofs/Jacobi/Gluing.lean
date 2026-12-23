/-
Gluing an open diagram to another one.
-/
import Canon.Lemmas.Jacobi.GlueReach
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Other.Proofs.FiniteType.Wheeling.DiagrammaticOperator
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.Presentation

/-!
# Gluing an open diagram to the legs of another one

The proofs glue all legs of an open diagram to legs of one colour of another diagram, in all ways
that leave no closed component, and add up the results. The official operator `Jacobi.diffOp` does
the same with official diagrams. Here the two are compared. Legs are glued by following chains of
edges, so the main point is that the chains of both sides correspond.

## Main statements

* `Published2.Links.Jacobi.glueAdmissible_iff`: the same ways of gluing count.
* `Published2.Links.Jacobi.nonempty_matching_glueLegs`: the glued diagrams are the same.
* `Published2.Links.Jacobi.tangleSpaceEquiv_gluingSum`: the sums of all gluings agree.
* `Published2.Links.Jacobi.tangleSpaceEquiv_diagrammaticOperator_eq_diffOp`: the operators on the
  spaces of diagrams agree.
* `Published2.Links.Jacobi.diagrammaticOperator_eq_zero`: a diagram with a closed component acts
  by zero.
-/

noncomputable section

open Function Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

section

variable {X : Skeleton} {C C' : Type} {U : TangleDiagram Unit} {T : TangleDiagram (X.Component ⊕ C)}
  {W : JacobiDiagram (Skeleton.circles 0) C'} {D : JacobiDiagram X C}
  (n : Matching (U.embedSites (isPartialInv_equiv openSites)) (W.mapColour fun _ => ()))
  (m : Matching T D) {φ : U.L ↪ T.L} {s : Fin W.numLegs ↪ Fin D.numLegs}

/-- The half-edges of the two official diagrams are the ends of the two numbered ones. -/
def sumEnds : HalfEdge (U.V ⊕ T.V) (U.L ⊕ T.L) ≃ W.Ends ⊕ D.Ends :=
  (Diagram.sumEquiv U.V T.V U.L T.L).symm.trans
    ((halfEdgeEquiv n.vertex n.leg).sumCongr (halfEdgeEquiv m.vertex m.leg))

/-- A half-edge of one of the two diagrams goes to the end with the same name. -/
theorem sumEnds_sumEquiv (x : HalfEdge U.V U.L ⊕ HalfEdge T.V T.L) :
    sumEnds n m (Diagram.sumEquiv U.V T.V U.L T.L x) =
      x.map (halfEdgeEquiv n.vertex n.leg) (halfEdgeEquiv m.vertex m.leg) :=
  congrArg (Equiv.sumCongr _ _) (Equiv.symm_apply_apply _ x)

/-- The edges are the same. -/
theorem sumEnds_pair (x : HalfEdge (U.V ⊕ T.V) (U.L ⊕ T.L)) :
    sumEnds n m ((U.graph.sum T.graph).pair x) = arcs W D (sumEnds n m x) := by
  obtain ⟨x | x, rfl⟩ := (Diagram.sumEquiv U.V T.V U.L T.L).surjective x
  · rw [Diagram.sum_pair_inl, sumEnds_sumEquiv, sumEnds_sumEquiv]
    exact congrArg Sum.inl (n.mate_apply x).symm
  · rw [Diagram.sum_pair_inr, sumEnds_sumEquiv, sumEnds_sumEquiv]
    exact congrArg Sum.inr (m.mate_apply x).symm

/-- The same legs are glued to each other. -/
theorem sumEnds_legMap (h : ∀ l j, n.leg l = .inr j → m.leg (φ l) = .inr (s j))
    (x : HalfEdge (U.V ⊕ T.V) (U.L ⊕ T.L)) :
    sumEnds n m (Diagram.legMap (Diagram.matching φ) x) = gluing W D s (sumEnds n m x) := by
  have key : ∀ l : U.L, sumEnds n m (.inr (.inr (φ l))) =
      gluing W D s (sumEnds n m (.inr (.inl l))) := fun l => by
    rcases hl : n.leg l with ⟨x | x, -⟩ | j
    · exact x.elim0
    · exact x.elim0
    · exact (congrArg (fun a => (.inr (.inr a) : W.Ends ⊕ D.Ends)) (h l j hl)).trans
        (congrArg (fun a => gluing W D s (.inl (.inr a))) hl).symm
  rcases x with ⟨v | v, i⟩ | l | l
  · rfl
  · rfl
  · exact key l
  · by_cases hl : ∃ l', φ l' = l
    · obtain ⟨l, rfl⟩ := hl
      rw [Diagram.legMap_inr, Diagram.matching_inr_apply, key]
      exact (gluing_involutive W D s _).symm
    · rw [Diagram.legMap_inr, Diagram.matching_inr_of_not_exists φ hl]
      have hb : ∀ b, m.leg l = .inr b → b ∉ Set.range s := by
        rintro _ hb ⟨j, rfl⟩
        exact hl ⟨_, m.leg.injective ((h _ j (n.leg.apply_symm_apply (.inr j))).trans hb.symm)⟩
      change (.inr (.inr (m.leg l)) : W.Ends ⊕ D.Ends) = gluingMap W D s (.inr (.inr (m.leg l)))
      rcases hl : m.leg l with p | b
      · rfl
      · rw [gluingMap, dif_neg (hb b hl)]

/-- The half-edges that are not glued. -/
def unglued {V L : Type*} (μ : L → L) :
    HalfEdge V {l : L // μ l = l} ≃ {x : HalfEdge V L // Diagram.legMap μ x = x} where
  toFun a := ⟨Diagram.glueIncl μ a, Diagram.legMap_glueIncl μ a⟩
  invFun x := Diagram.glueRestrict μ x.1 x.2
  left_inv _ := Diagram.glueIncl_injective μ (Diagram.glueIncl_glueRestrict μ _ _)
  right_inv _ := Subtype.ext (Diagram.glueIncl_glueRestrict μ _ _)

variable (h : ∀ l j, n.leg l = .inr j → m.leg (φ l) = .inr (s j))

include h in
/-- The chains of glued edges are the same. -/
theorem glueConn_sumEnds_iff {x y : HalfEdge (U.V ⊕ T.V) (U.L ⊕ T.L)} :
    GlueConn (arcs W D) (gluing W D s) (sumEnds n m x) (sumEnds n m y) ↔
      (U.graph.sum T.graph).Reach (Diagram.matching φ) x y := by
  have key : ∀ a b, GlueStep (arcs W D) (gluing W D s) (sumEnds n m a) (sumEnds n m b) ↔
      b = (U.graph.sum T.graph).pair a ∨ b = Diagram.legMap (Diagram.matching φ) a := fun a b => by
    rw [GlueStep, ← sumEnds_pair, ← sumEnds_legMap n m h, (sumEnds n m).injective.eq_iff,
      (sumEnds n m).injective.eq_iff]
  refine ⟨fun hxy => ?_, Relation.ReflTransGen.lift _ (fun a b => (key a b).2) x y⟩
  have := Relation.ReflTransGen.lift (p := fun a b => b = (U.graph.sum T.graph).pair a ∨
    b = Diagram.legMap (Diagram.matching φ) a) (sumEnds n m).symm (fun a b hab => (key _ _).1 (by
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])) _ _ hxy
  rwa [Function.onFun, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

/-- The half-edges of the glued official diagram are the ends of the glued numbered diagram. -/
def gluedEnds : HalfEdge (U.V ⊕ T.V) {x : U.L ⊕ T.L // Diagram.matching φ x = x} ≃
    (glueLegs W D s).Ends :=
  ((unglued (Diagram.matching φ)).trans ((sumEnds n m).subtypeEquiv fun x => by
    rw [← sumEnds_legMap n m h, (sumEnds n m).injective.eq_iff])).trans (freeEnds W D s).symm

/-- The edges of the glued diagrams are the same. -/
theorem mate_gluedEnds (hv : (U.graph.sum T.graph).GlueValid (Diagram.matching φ))
    (a : HalfEdge (U.V ⊕ T.V) {x : U.L ⊕ T.L // Diagram.matching φ x = x}) :
    (glueLegs W D s).mate (gluedEnds n m h a) =
      gluedEnds n m h (((U.graph.sum T.graph).glue (Diagram.matching φ) hv).pair a) := by
  refine congrArg (freeEnds W D s).symm (Subtype.ext ?_)
  refine (congrArg (fun b => (glueArcs (arcs_involutive W D) (gluing_involutive W D s) b :
    W.Ends ⊕ D.Ends)) (Equiv.apply_symm_apply (freeEnds W D s) _)).trans ?_
  refine Eq.trans ?_ (congrArg (sumEnds n m) (Diagram.glueIncl_glue_pair _ hv a)).symm
  have hx := Diagram.legMap_glueIncl (Diagram.matching φ) a
  obtain ⟨h₁, -, h₂⟩ := hv _ hx
  have key := fun b => GlueConn.eq_or_eq_glueEnd (arcs_involutive W D) (gluing_involutive W D s)
    (a := b) (b := sumEnds n m ((U.graph.sum T.graph).glueEnd (Diagram.matching φ)
      (Diagram.glueIncl (Diagram.matching φ) a)))
  refine ((key _ ((glueConn_sumEnds_iff n m h).2 (Diagram.reach_glueEnd _ _ _)) ?_).resolve_left
    ((sumEnds n m).injective.ne h₂)).symm
  rw [← sumEnds_legMap n m h, h₁]

/-- The trivalent vertices of the glued diagram are those of both diagrams. -/
def gluedVertices : U.V ⊕ T.V ≃ Fin (glueLegs W D s).numVertices :=
  (n.vertex.sumCongr m.vertex).trans finSumFinEquiv

/-- The half-edges at a trivalent vertex stay there, in the same order. -/
theorem gluedEnds_inl (v : U.V ⊕ T.V) (i : Fin 3) :
    gluedEnds n m h (.inl (v, i)) = .inl (gluedVertices n m v, i) := by
  rcases v with v | v
  · rfl
  · rfl

include n m h in
/-- The official condition for gluing is that of the proofs. -/
theorem glueAdmissible_iff : U.GlueAdmissible T φ ↔ IsGluingWithLegs W D s := by
  have hv := TangleDiagram.glueValid_matching U T φ
  obtain ⟨g, hg⟩ := exists_eq_halfEdgeEquiv (gluedEnds n m h) (gluedVertices n m)
    (gluedEnds_inl n m h)
  have h₂ := hasNoClosedComponent_iff_linked (D := glueLegs W D s)
    (G := (U.graph.sum T.graph).glue (Diagram.matching φ) hv) (gluedVertices n m) g fun a => by
      rw [← hg, ← hg]
      exact mate_gluedEnds n m h hv a
  have h₁ : (U.graph.sum T.graph).GlueProper (Diagram.matching φ) ↔
      ∀ a, gluing W D s a ≠ a → ∃ b, gluing W D s b = b ∧
        Relation.ReflTransGen (fun p q ↦ q = arcs W D p ∨ q = gluing W D s p) b a := by
    rw [Diagram.glueProper_iff_reach _ (Diagram.matching_matching φ)]
    refine ⟨fun H a ha => ?_, fun H l => ?_⟩
    · obtain ⟨⟨v, i⟩ | l, rfl⟩ := (sumEnds n m).surjective a
      · exact absurd (sumEnds_legMap n m h _).symm ha
      · obtain ⟨y, hy, hly⟩ := H l
        exact ⟨sumEnds n m y, by rw [← sumEnds_legMap n m h, hy],
          GlueConn.symm (arcs_involutive W D) (gluing_involutive W D s)
            ((glueConn_sumEnds_iff n m h).2 hly)⟩
    · by_cases hl : Diagram.legMap (Diagram.matching φ) (.inr l) =
          (.inr l : HalfEdge (U.V ⊕ T.V) _)
      · exact ⟨_, hl, .refl _ _ _⟩
      · obtain ⟨b, hb, hbl⟩ := H (sumEnds n m (.inr l)) fun e => hl ((sumEnds n m).injective (by
          rw [sumEnds_legMap n m h, e]))
        obtain ⟨y, rfl⟩ := (sumEnds n m).surjective b
        exact ⟨y, (sumEnds n m).injective (by rw [sumEnds_legMap n m h, hb]),
          (glueConn_sumEnds_iff n m h).1 (GlueConn.symm (arcs_involutive W D)
            (gluing_involutive W D s) hbl)⟩
  exact ⟨fun ⟨_, hp, hl⟩ => ⟨h₁.1 hp, h₂.2 hl⟩, fun ⟨hp, hl⟩ => ⟨hv, h₁.2 hp, h₂.1 hl⟩⟩

end

variable {C C' : Type} {U : TangleDiagram Unit}
  {T : TangleDiagram ((Skeleton.circles 0).Component ⊕ C)}
  {W : JacobiDiagram (Skeleton.circles 0) C'} {D : JacobiDiagram (Skeleton.circles 0) C}
  (n : Matching (U.embedSites (isPartialInv_equiv openSites)) (W.mapColour fun _ => ()))
  (m : Matching T D) {φ : U.L ↪ T.L} {s : Fin W.numLegs ↪ Fin D.numLegs}
  (h : ∀ l j, n.leg l = .inr j → m.leg (φ l) = .inr (s j))

include n m h in
/-- The glued diagrams are the same. -/
theorem nonempty_matching_glueLegs (hφ : U.GlueAdmissible T φ) :
    Nonempty (Matching (U.glueInto T φ hφ) (glueLegs W D s)) := by
  refine Matching.nonempty_of_equiv (gluedEnds n m h) (gluedVertices n m) (gluedEnds_inl n m h)
    (mate_gluedEnds n m h hφ.1) (fun x => x.elim (·.elim0) (·.elim0)) fun c l hl => ?_
  obtain ⟨l', hl', e⟩ := List.mem_filterMap.1 hl
  obtain ⟨j, hj, hc⟩ := m.exists_leg_eq_inr hl'
  have hμ : Diagram.matching φ (.inr l') = .inr l' := by
    by_contra hμ
    rw [dif_neg hμ] at e
    cases e
  rw [dif_pos hμ] at e
  cases e
  have hs : j ∈ freeLegs W D s := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨i, hi⟩ => by
    have hl := h _ i (n.leg.apply_symm_apply (.inr i))
    rw [hi, ← hj, m.leg.injective.eq_iff] at hl
    rw [← hl] at hμ
    cases (Diagram.matching_inr_apply φ _).symm.trans hμ⟩
  refine ⟨((freeLegs W D s).orderIsoOfFin rfl).symm ⟨j, hs⟩, (freeEnds W D s).injective
    (((freeEnds W D s).apply_symm_apply _).trans (Subtype.ext ?_)), ?_⟩
  · refine (congrArg (fun a => (.inr (.inr a) : W.Ends ⊕ D.Ends)) hj).trans ?_
    exact congrArg (fun j => (.inr (legEnd j) : W.Ends ⊕ D.Ends)) (congrArg Subtype.val
      (((freeLegs W D s).orderIsoOfFin rfl).apply_symm_apply ⟨j, hs⟩)).symm
  · exact (congrArg (fun j => D.colour j.1)
      (((freeLegs W D s).orderIsoOfFin rfl).apply_symm_apply ⟨j, hs⟩)).trans hc

/-- The legs of an open diagram have numbers. -/
def legNumber : U.L ≃ Fin W.numLegs :=
  n.leg.trans (Equiv.emptySum (Σ x : (Skeleton.circles 0).Component, Fin (W.numPoints x)) _)

/-- A leg of an open diagram goes to the leg with its number. -/
theorem leg_eq_inr (l : U.L) : n.leg l = .inr (legNumber n l) :=
  ((Equiv.emptySum (Σ x : (Skeleton.circles 0).Component, Fin (W.numPoints x)) _).symm_apply_apply
    (n.leg l)).symm

/-- The legs to which the legs of an open diagram are glued. -/
def glueTargets (s : Fin W.numLegs ↪ Fin D.numLegs) : U.L ↪ T.L :=
  (legNumber n).toEmbedding.trans (s.trans (Function.Embedding.inr.trans m.leg.symm.toEmbedding))

/-- Corresponding legs are glued to corresponding legs. -/
theorem leg_glueTargets (l : U.L) (j : Fin W.numLegs) (h : n.leg l = .inr j) :
    m.leg (glueTargets n m s l) = .inr (s j) := by
  rw [leg_eq_inr] at h
  cases h
  exact m.leg.apply_symm_apply _

variable (R : Type*) [CommRing R] [DecidableEq C] (y : C)

include n m in
/-- The sums of all gluings that count agree. -/
theorem tangleSpaceEquiv_gluingSum :
    tangleSpaceEquiv R (Skeleton.circles 0) C (gluingSum R W y D) = U.diffOp R _ (.inr y) T := by
  classical
  rw [gluingSum, map_sum, TangleDiagram.diffOp]
  refine Fintype.sum_of_injective (fun s => glueTargets n m s.1) (fun s s' h => ?_) _ _
    (fun φ hφ => ?_) fun s => ?_
  · refine Subtype.ext (DFunLike.ext _ _ fun j => ?_)
    have := DFunLike.congr_fun h ((legNumber n).symm j)
    simpa [glueTargets] using this
  · refine dif_neg fun h => hφ ?_
    choose f hf hy using fun j => m.exists_leg_eq_inr (h.1 ((legNumber n).symm j))
    refine ⟨⟨⟨f, fun i j e => ?_⟩, hy⟩, DFunLike.ext _ _ fun l => ?_⟩
    · have := (hf i).trans ((congrArg Sum.inr e).trans (hf j).symm)
      simpa using this
    · refine m.leg.injective ((leg_glueTargets n m l _ (leg_eq_inr n l)).trans ?_)
      refine (hf _).symm.trans ?_
      rw [Equiv.symm_apply_apply]
  · have hs := leg_glueTargets n m (s := s.1)
    have hy : ∀ l, glueTargets n m s.1 l ∈ T.legs (.inr y) := fun l =>
      m.mem_legs.2 (by rw [hs l _ (leg_eq_inr n l)]; exact congrArg Sum.inr (s.2 _))
    by_cases h : IsGluingWithLegs W D s.1
    · have h' := (glueAdmissible_iff n m hs).2 h
      obtain ⟨m'⟩ := nonempty_matching_glueLegs n m hs h'
      rw [gluingTerm_of h, dif_pos ⟨hy, h'⟩, tangleSpaceEquiv_mk R m']
    · rw [gluingTerm_of_not h, map_zero, dif_neg fun h' => h ((glueAdmissible_iff n m hs).1 h'.2)]

omit m in
include n in
/-- An open diagram acts by the official operator of the same diagram. -/
theorem tangleSpaceEquiv_diagrammaticOperator [Invertible (2 : R)] (hy) (x : OpenJacobiSpace R C) :
    tangleSpaceEquiv R (Skeleton.circles 0) C (diagrammaticOperator R W y x) =
      diffOp R (.inr y) hy (TangleSpace.of R _ U)
        (tangleSpaceEquiv R (Skeleton.circles 0) C x) := by
  have key : (tangleSpaceEquiv R (Skeleton.circles 0) C).toLinearMap ∘ₗ
      diagrammaticOperator R W y = diffOp R (.inr y) hy (TangleSpace.of R _ U) ∘ₗ
        (tangleSpaceEquiv R (Skeleton.circles 0) C).toLinearMap := by
    refine JacobiModule.linearMap_ext fun D h => ?_
    have h₀ : diagrammaticOperator R W y (JacobiModule.mk D h) = gluingSum R W y D :=
      diagrammaticOperator_mk R D h
    have h₁ := tangleSpaceEquiv_gluingSum n (matchingToTangle D h) R y
    have h₂ := tangleSpaceEquiv_mk R (matchingToTangle D h) h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h₀, h₁, h₂, diffOp_of_of]
  exact LinearMap.congr_fun key x

omit [DecidableEq C] in
/-- A diagram with a closed component has no gluing that counts. -/
theorem hasNoClosedComponent_of_isGluingWithLegs (h : IsGluingWithLegs W D s) :
    W.HasNoClosedComponent := by
  refine hasNoClosedComponent_iff.2 fun a => ?_
  obtain ⟨b, hb, -, hab⟩ := (isGluingWithLegs_iff s).1 h (.inl a)
  suffices ∀ u, GlueReach (arcs W D) (gluing W D s) (pairVertex W D) u b →
      ∀ a, u = .inl a → W.ReachesBoundary a from this _ hab a rfl
  intro u hu
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rintro a rfl
    obtain ⟨c, rfl⟩ := isBoundary_iff.1 hb
    exact reachesBoundary_inr _
  | head huv _ ih =>
    rintro a rfl
    rcases a with a | c
    · rcases huv with (rfl | rfl) | hv
      · exact .of_reach (reach_mate _) (ih _ rfl)
      · exact ih _ rfl
      · cases hv with
        | inl hv => exact .of_reach (.single (.inr hv)) (ih _ rfl)
    · exact reachesBoundary_inr _

omit m n in
/-- **The operators of an open diagram agree.** The colours of its legs do not matter. -/
theorem tangleSpaceEquiv_diagrammaticOperator_eq_diffOp [Invertible (2 : R)]
    (hW : W.HasNoClosedComponent) (hy) (x : OpenJacobiSpace R C) :
    tangleSpaceEquiv R (Skeleton.circles 0) C (diagrammaticOperator R W y x) =
      diffOp R (.inr y) hy
        (openSpaceEquiv R (JacobiModule.mk (W.mapColour fun _ => ()) hW))
        (tangleSpaceEquiv R (Skeleton.circles 0) C x) := by
  obtain ⟨U, ⟨n⟩⟩ := exists_matching_embedSites openSites (W.mapColour fun _ => ()) hW
  rw [openSpaceEquiv_mk R n hW]
  exact tangleSpaceEquiv_diagrammaticOperator n R y hy x

omit m n in
/-- A diagram with a closed component acts by zero. -/
theorem diagrammaticOperator_eq_zero (hW : ¬W.HasNoClosedComponent) :
    diagrammaticOperator R W y = 0 := by
  refine JacobiModule.linearMap_ext fun D h => (diagrammaticOperator_mk R D h).trans ?_
  exact Finset.sum_eq_zero fun s _ => gluingTerm_of_not fun h =>
    hW (hasNoClosedComponent_of_isGluingWithLegs h)

end Published2.Links.Jacobi
