import Canon.Lemmas.InfinityCat.CommutativeModules.EdgeExtension

/-!
# The projection of modules to algebras and pointed finite sets

Transport edges fill the horns over their image, lift every edge of algebras and pointed sets,
and compose; so they are coCartesian and the projection is a coCartesian fibration (Lurie,
*Higher algebra*, Theorem 3.4.4.3).  The properties of admissible extensions, the existence of
transports on semi-inert maps and their composition are hypotheses here.

## Main results

* `InfinityCat.commutativeModules.isCoCartesianFibration_proj_of_transports`
* `InfinityCat.commutativeModules.isCoCartesianEdge_of_isTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SemiInertOver

variable {C : SSet.{u}}

variable (σ : ComposableArrows FinPtd.{u} 2) in
/-- The face of a family over two steps. -/
abbrev faceFamily (i : Fin 3) (G : nerve (SemiInertOver σ) ⟶ C) :
    nerve (SemiInertOver ((SimplexCategory.δ i).toOrderHom.monotone.functor ⋙ σ)) ⟶ C :=
  nerveMap (reindex σ (SimplexCategory.δ i).toOrderHom) ≫ G

end SemiInertOver

namespace commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}


/-- Whether an edge is a transport can be tested on any chain equal to its own. -/
theorem isTransport_toNerve_iff (e : (commutativeModules q) _⦋1⦌)
    {σ : ComposableArrows FinPtd.{u} 1}
    (h : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm σ) :
    LabelledSemiInert.IsTransport q (CommutativeModuleSimplex.toNerve e h) ↔
      LabelledSemiInert.IsTransport q (edgeFamily q e) := by
  obtain rfl : edgeChain e = σ :=
    (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv.apply_symm_apply _)
  rw [edgeFamily_eq_toNerve]

/-- The hypotheses on a symmetric monoidal infinity-category under which transports of modules
exist and compose. -/
structure HasTransports (q : C ⟶ NFin.{u}) : Prop where
  /-- Admissible maps are right Kan extensions from the pure part. -/
  isRightKanExtension : ∀ (σ : ComposableArrows FinPtd.{u} 1)
    (F : nerve (LabelledSemiInert σ) ⟶ C), LabelledSemiInert.IsAdmissible q F →
      KanExtension.IsRightKanExtension q LabelledSemiInert.IsPure F ∧
        KanExtension.IsRightKanExtension q
          (fun a : ObjectProperty.FullSubcategory LabelledSemiInert.IsInitialPart ↦
            LabelledSemiInert.IsPure a.obj) (nerveMap (ObjectProperty.ι _) ≫ F)
  /-- Admissible extensions exist. -/
  exists_admissible : ∀ (σ : ComposableArrows FinPtd.{u} 1) (G : nerve (SemiInertOver σ) ⟶ C),
    SemiInertOver.IsInertPreserving σ q G →
      ∃ F, LabelledSemiInert.IsAdmissible q F ∧
        nerveMap (LabelledSemiInert.ofSemiInert σ) ≫ F = G
  /-- Transports exist. -/
  exists_transport : ∀ (σ : ComposableArrows FinPtd.{u} 1)
    (H : nerve (SemiInertOver.InitialPart σ) ⟶ C),
    H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ →
    (∀ (a b : SemiInertOver.InitialPart σ) (g : a ⟶ b),
      SemiInertOver.lev a.obj = SemiInertOver.lev b.obj → FinPtd.IsInert g.hom.hom.right →
        IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) →
      ∃ G : nerve (SemiInertOver σ) ⟶ C, SemiInertOver.IsInertPreserving σ q G ∧
        LabelledSemiInert.IsTransport q G ∧ nerveMap (ObjectProperty.ι _) ≫ G = H
  /-- Transports compose. -/
  isTransport_comp : ∀ (σ : ComposableArrows FinPtd.{u} 2) (G : nerve (SemiInertOver σ) ⟶ C),
    SemiInertOver.IsInertPreserving σ q G →
      LabelledSemiInert.IsTransport q (SemiInertOver.faceFamily σ 2 G) →
      LabelledSemiInert.IsTransport q (SemiInertOver.faceFamily σ 0 G) →
      LabelledSemiInert.IsTransport q (SemiInertOver.faceFamily σ 1 G)

variable (h : HasTransports q) [InnerFibration q]
include h

/-- Transports lift edges of algebras and pointed finite sets. -/
theorem exists_lift_isTransport (x : (commutativeModules q) _⦋0⦌)
    (f : ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}) _⦋1⦌)
    (hf : ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}).δ 1 f = (proj q).app _ x) :
    ∃ e : (commutativeModules q) _⦋1⦌, (commutativeModules q).δ 1 e = x ∧ (proj q).app _ e = f ∧
      LabelledSemiInert.IsTransport q (edgeFamily q e) := by
  obtain ⟨e, hx, ha, he, ht⟩ := exists_edge_of_extension x f.1 f.2 (congrArg Prod.fst hf)
    (congrArg Prod.snd hf) fun H hq hi _ ↦ h.exists_transport _ H hq hi
  exact ⟨e, hx, Prod.ext ha ((congrArg SSet.yonedaEquiv he).trans
    (SSet.yonedaEquiv.apply_symm_apply _)), (isTransport_toNerve_iff e he).1 ht⟩

omit [InnerFibration q] in
/-- Transports compose along triangles. -/
theorem isTransport_of_triangle (t : (commutativeModules q) _⦋2⦌)
    (h₂ : LabelledSemiInert.IsTransport q (edgeFamily q ((commutativeModules q).δ 2 t)))
    (h₀ : LabelledSemiInert.IsTransport q (edgeFamily q ((commutativeModules q).δ 0 t))) :
    LabelledSemiInert.IsTransport q (edgeFamily q ((commutativeModules q).δ 1 t)) := by
  let σ : ComposableArrows FinPtd.{u} 2 := (toFinPointed q).app _ t
  have ht : CommutativeModuleSimplex.chain t = SSet.yonedaEquiv.symm σ :=
    (SSet.yonedaEquiv.symm_apply_apply (CommutativeModuleSimplex.chain t)).symm
  have hi : ∀ i : Fin 3,
      LabelledSemiInert.IsTransport q (edgeFamily q ((commutativeModules q).δ i t)) ↔
        LabelledSemiInert.IsTransport q
          (SemiInertOver.faceFamily σ i (CommutativeModuleSimplex.toNerve t ht)) := fun i ↦ by
    refine (isTransport_toNerve_iff _
      (CommutativeModuleSimplex.chain_map t ht (SimplexCategory.δ i))).symm.trans (iff_of_eq ?_)
    exact congrArg (LabelledSemiInert.IsTransport q)
      (CommutativeModuleSimplex.toNerve_map t ht (SimplexCategory.δ i))
  exact (hi 1).2 (h.isTransport_comp σ _ (CommutativeModuleSimplex.isInertPreserving_toNerve t ht)
    ((hi 2).1 h₂) ((hi 0).1 h₀))

/-- Transport edges fill horns. -/
theorem fillsHornsOverEdge (e : (commutativeModules q) _⦋1⦌)
    (he : LabelledSemiInert.IsTransport q (edgeFamily q e)) : FillsHornsOverEdge (proj q) e :=
  fillsHornsOverEdge_of_isTransport e (h.isRightKanExtension _) (h.exists_admissible _) he

/-- Transport edges are coCartesian. -/
theorem isCoCartesianEdge_of_isTransport (e : (commutativeModules q) _⦋1⦌)
    (he : LabelledSemiInert.IsTransport q (edgeFamily q e)) : IsCoCartesianEdge (proj q) e :=
  isCoCartesianEdge_of_locally (innerFibration_proj q) (fillsHornsOverEdge h)
    (exists_lift_isTransport h) (isTransport_of_triangle h) he

/-- **The projection is a coCartesian fibration.** -/
theorem isCoCartesianFibration_proj_of_transports : IsCoCartesianFibration (proj q) :=
  isCoCartesianFibration_of_locally (innerFibration_proj q) (fillsHornsOverEdge h)
    (exists_lift_isTransport h) (isTransport_of_triangle h)

end commutativeModules

end InfinityCat
