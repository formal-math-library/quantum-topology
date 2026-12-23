import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Stability is invariant under equivalences

A quasicategory equivalent to a stable one is stable.  An equivalence preserves colimits and so
pushout squares and initial objects; applied to its inverse and to the opposites, it preserves and
reflects pushout squares, pullback squares and zero objects.  A square with a prescribed upper edge
is obtained by lifting an invertible edge along the restriction to that edge.

## Main results

* `InfinityCat.IsEquivalence.isPushoutSquare_comp_iff`,
  `InfinityCat.IsEquivalence.isPullbackSquare_comp_iff`: equivalences preserve and reflect
  pushout and pullback squares.
* `InfinityCat.isStableCategory_of_isEquivalence`: invariance of stability.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

variable {A B K : SSet.{u}}

/-- Naturally equivalent maps are joined by an invertible edge of the maps. -/
theorem AreNaturallyEquivalent.exists_invertible_edge [Quasicategory B] {f g : K ⟶ B}
    (h : AreNaturallyEquivalent f g) :
    ∃ e : Edge (X := (ihom K).obj B) (diagramVertex f) (diagramVertex g),
      ((ihom K).obj B).IsInvertibleEdge e.edge := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨Edge.mk (yonedaEquiv (curry H)) ?_ ?_, hH.isInvertibleEdge_curry⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, SSet.KanHomotopy.whiskerLeft_δ_one,
      Category.assoc, h₀]
    rfl
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, SSet.KanHomotopy.whiskerLeft_δ_zero,
      Category.assoc, h₁]
    rfl

/-- A square naturally equivalent to a pushout square is one. -/
theorem AreNaturallyEquivalent.isPushoutSquare [Quasicategory B]
    {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B} (e : AreNaturallyEquivalent z z')
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨a, ha⟩ := e.exists_invertible_edge
  exact isPushoutSquare_of_invertible a ha h

/-- A square whose restriction along a monomorphism is naturally equivalent to `p` is pointwise
isomorphic to one with restriction `p`, which is a pushout when the given square is. -/
theorem exists_square_restriction_eq [Quasicategory B] {L : SSet.{u}}
    (j : L ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) [Mono j] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B) {p : L ⟶ B}
    (h : AreNaturallyEquivalent (j ≫ z) p) :
    ∃ z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B, j ≫ z' = p ∧
      (∀ k, Nonempty (hoObj (z.app _ k) ≅ hoObj (z'.app _ k))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) := by
  obtain ⟨e, ⟨I⟩⟩ := h.exists_invertible_edge
  obtain ⟨w, E, ⟨J⟩, hE⟩ := (isIsofibration_pre (Y := B) j).2.2.2 (diagramVertex z) _
    (e.ofEq (pre_app_diagramVertex j z).symm rfl) ⟨I.ofEq rfl⟩
  refine ⟨homOfVertex w, ?_, fun k => ?_, fun h => ?_⟩
  · have h : ((pre j).app B).app _ w = diagramVertex p :=
      (E.map ((pre j).app B)).tgt_eq.symm.trans
        ((congrArg (((ihom L).obj B).δ 0) hE).trans e.tgt_eq)
    rw [← homOfVertex_pre_app_vertex, h, homOfVertex_diagramVertex_eq]
  · have : IsIso (Truncated.HomotopyCategory.homMk (E.map (SSet.evalAt B k)).toTruncated) :=
      isIso_homMk_of_invStruct (J.map _)
    exact ⟨eqToIso (congrArg hoObj (evalAt_app_diagramVertex z k).symm) ≪≫
      @asIso _ _ _ _ _ this ≪≫ eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app w k))⟩
  · refine isPushoutSquare_of_invertible (z' := z)
      (J.inv.ofEq (diagramVertex_homOfVertex_eq w).symm rfl) ?_ h
    exact ⟨({ inv := E, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩

variable [Quasicategory A] [Quasicategory B] {F : A ⟶ B}

/-- An equivalence preserves pushout squares. -/
theorem IsEquivalence.isPushoutSquare_comp (hF : IsEquivalence F)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) := by
  rw [isPushoutSquare_iff_isColimitCocone, NatTrans.comp_app_apply, ← Category.assoc]
  exact (preservesSmallColimits_iff _).1 hF.preservesSmallColimits.{u} (Λ[2, 0] : SSet.{u})
    (fun n => inferInstance) _ _ ((isPushoutSquare_iff_isColimitCocone _).1 h)

/-- An equivalence preserves and reflects pushout squares. -/
theorem IsEquivalence.isPushoutSquare_comp_iff (hF : IsEquivalence F)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ F))
        ((unitSquareTriangle 1 0).map (z ≫ F)) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  refine ⟨fun h => ?_, hF.isPushoutSquare_comp⟩
  obtain ⟨-, -, G, h₁, h₂⟩ := id hF
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩
  have e := h₁.comp_left z
  rw [Category.comp_id, ← Category.assoc] at e
  exact e.isPushoutSquare (hG.isPushoutSquare_comp h)

/-- An equivalence preserves and reflects pullback squares. -/
theorem IsEquivalence.isPullbackSquare_comp_iff (hF : IsEquivalence F)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ F))
        ((unitSquareTriangle 1 0).map (z ≫ F)) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  rw [isPullbackSquare_iff_opSquare, isPullbackSquare_iff_opSquare, ← opSquare_comp]
  exact hF.op.isPushoutSquare_comp_iff _

/-- An equivalence carries zero objects to zero objects. -/
theorem IsEquivalence.isZeroVertex_app (hF : IsEquivalence F) {v : A _⦋0⦌}
    (hv : IsZeroVertex A v) : IsZeroVertex B (F.app _ v) := by
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  exact ⟨isHomInitial_app_of_preservesSmallColimits hF.preservesSmallColimits.{u} hv.1,
    (isHomTerminal_iff_isHomInitial_op B _).2 (isHomInitial_app_of_preservesSmallColimits
      hF.op.preservesSmallColimits.{u} ((isHomTerminal_iff_isHomInitial_op A v).1 hv.2))⟩

/-- Across an equivalence with a stable source every edge extends to a null pushout square. -/
theorem IsEquivalence.exists_nullPushout (hF : IsEquivalence F) (hA : IsStableCategory A)
    {x'' x : B _⦋0⦌} (g : Edge x'' x) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B,
      z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex B (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨-, -, G, -, h₂⟩ := id hF
  obtain ⟨z, hz, hz₀, hpo⟩ := InfinityCat.exists_nullPushout hA (g.map G)
  let j : Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] := yonedaEquiv.symm (unitSquareEdge 0 0 1 0).edge
  have hj : j ≫ fst _ _ = 𝟙 _ := by
    refine yonedaEquiv.injective ?_
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    fin_cases l <;> rfl
  have : Mono j := (SplitMono.mk (fst _ _) hj).mono
  let p : Δ[1] ⟶ B := yonedaEquiv.symm g.edge
  have hjz : j ≫ z ≫ F = p ≫ G ≫ F := by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ F) (yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact hz
  have e : AreNaturallyEquivalent (j ≫ z ≫ F) p := by
    have := h₂.comp_left p
    rwa [Category.comp_id, ← hjz] at this
  obtain ⟨z', hz', hk, hpo'⟩ := exists_square_restriction_eq j (z ≫ F) e
  refine ⟨z', ?_, ?_, hpo' (hF.isPushoutSquare_comp hpo)⟩
  · have := congrArg yonedaEquiv hz'
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · exact isZeroVertex_of_iso (hk _).some (hF.isZeroVertex_app hz₀)

/-- **A quasicategory equivalent to a stable one is stable.** -/
theorem isStableCategory_of_isEquivalence (hF : IsEquivalence F) (hA : IsStableCategory A) :
    IsStableCategory B := by
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨v, hv⟩ := hA.exists_zero
  refine isStableCategory_of_squares ⟨_, hF.isZeroVertex_app hv⟩ (fun {x y} f => ?_)
    (fun {x'' x} g => hF.exists_nullPushout hA g) fun z hz => ?_
  · obtain ⟨w, hw, hw₀, hpo⟩ := hF.op.exists_nullPushout (isStableCategory_op hA) (opEdge f)
    obtain ⟨z, rfl⟩ : ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B, opSquare z = w :=
      ⟨opSquare w ≫ opFunctorCompOpFunctorIso.hom.app B, by
        ext d ⟨s, t⟩
        refine congrArg (w.app d) (Prod.ext ?_ ?_) <;>
        · refine SSet.stdSimplex.ext _ _ fun l => ?_
          exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
    refine ⟨z, opObjEquiv.symm.injective ?_, isZeroVertex_opSquare.1 hw₀,
      (isPullbackSquare_iff_opSquare z).2 hpo⟩
    rw [← opSquare_app_upperEdge]
    exact hw
  · obtain ⟨-, -, G, h₁, h₂⟩ := id hF
    have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩
    rw [← hG.isPullbackSquare_comp_iff, ← hG.isPushoutSquare_comp_iff]
    exact isPullbackSquare_iff_isPushoutSquare hA (z ≫ G) (hG.isZeroVertex_app hz)

end InfinityCat

end
