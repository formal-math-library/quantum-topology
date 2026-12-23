import Canon.Lemmas.LanglandsTheory.Family.CrossingUniversal
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionValues

/-!
# The value of a transport at a point

At a point over the part at the start of an output, the value of the edge of a transport to the end
is the move of the level at the point followed by the section on the path at level one.  The second
edge is coCartesian over a constant algebra.

## Main results

* `LanglandsTheory.evalEdge_valueEdge`: the value is the section on the path.
* `LanglandsTheory.exists_evalEdge_triangle`: the factorisation.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 1}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)
  {K : SSet.{u + 1}} {b : K ⟶ DGAlgebra k}

/-- A point of the space of a part lies over its operation. -/
theorem app_snd_partSpace (x : SubOperation π σ) (z : (partSpace ω x) _⦋0⦌) :
    ω.app _ ((pullback.snd _ ω).app _ z) =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj x)) :
      Δ[0] ⟶ nerve (Operation π))) (g := ω)) (op ⦋0⦌)) z).symm.trans
    (ComposableArrows.ext₀ rfl)

omit [CharZero k] in
/-- The value at a point of an edge of sections is its family there. -/
theorem evalEdge_edge_eq {x y : (sectionsOn (moduleFamilyProj k) b) _⦋0⦌} (θ : SSet.Edge x y)
    (v : K _⦋0⦌) :
    (evalEdge θ v).edge = (edgeFamily θ.edge).app _
      ((K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌) :=
  (coCartesianSectionsEval_app_one v θ.edge).trans
    (congrArg (fun y => (familiesMap (moduleFamilyProj k) (b ▷ NFin.{u + 1})).app (op ⦋1⦌)
        ((K.σ 0 v, y) : (K ⊗ (sectionsOn (moduleFamilyProj k) b : SSet.{u + 1})) _⦋1⦌))
      (Eq.symm (Equiv.apply_symm_apply SSet.yonedaEquiv θ.edge)))

omit [CharZero k] in
/-- The value at a point of the edge of a transport is the section on its path. -/
theorem evalEdge_valueEdge {x y : SubOperation π σ} {g : x ⟶ y} (T : PartTransport ω β g)
    (f : K ⟶ partSpace ω x) (hf : f ≫ partSpace.base ω β x = b) (v : K _⦋0⦌) :
    (evalEdge ((T.valueEdge hs).map (sectionsPullback (moduleFamilyProj k) f hf)) v).edge =
      s.app _ ((partsPoints (partEdge g) T.path T.path_toOperation).app _
        ((f.app _ (K.σ 0 v), SSet.yonedaEquiv (𝟙 Δ[1])) : (partSpace ω x ⊗ Δ[1]) _⦋1⦌)) := by
  exact (evalEdge_edge_eq _ v).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((edgeFamily_sectionsPullback f hf (T.valueEdge hs).edge).trans
      (congrArg (f ▷ Δ[1] ≫ ·) (edgeFamily_valueEdge hs T))) (op ⦋1⦌)) _)

omit [CharZero k] in
include hs in
/-- **The value of a transport at a point**: the move of the level followed by an edge that is
coCartesian over a constant algebra. -/
theorem exists_evalEdge_triangle {r : Fin (π.obj (σ.obj 1)).card}
    (T : PartTransport ω β (pushHom r)) (f : K ⟶ partSpace ω (startPart r))
    (hf : f ≫ partSpace.base ω β (startPart r) = b) (v : K _⦋0⦌) :
    ∃ (ha : ω.app _ ((pullback.snd _ ω).app _ (f.app _ v)) =
        ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))
      (t : (moduleFamily k) _⦋2⦌),
      (moduleFamily k).δ 2 t =
          s.app _ (moveEdge le_rfl (Fin.zero_le 1) le_rfl r _ ha).edge ∧
      (moduleFamily k).δ 1 t =
          (evalEdge ((T.valueEdge hs).map (sectionsPullback (moduleFamilyProj k) f hf)) v).edge ∧
      IsCoCartesianEdge (moduleFamilyProj k) ((moduleFamily k).δ 0 t) ∧
      (moduleFamilyToAlgebra k).app _ ((moduleFamily k).δ 0 t) =
        (DGAlgebra k).σ 0 (b.app _ v) := by
  let V := partSpace ω (startPart r)
  let z : V _⦋0⦌ := f.app _ v
  let a : W _⦋0⦌ := (pullback.snd _ ω).app _ z
  have ha := app_snd_partSpace (startPart r) z
  let q : (V ⊗ Δ[1]) _⦋1⦌ := (V.σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1]))
  let w : W _⦋1⦌ := T.path.app _ q
  have hw : ω.app _ w = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app T.path_toOperation (op ⦋1⦌)) q).trans ?_
    refine (congrArg ((nerveMap (SubOperation.toOperation σ)).app _)
      ((SSet.yonedaEquiv_comp _ (partEdge (pushHom r))).symm.trans
        ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
          (Equiv.apply_symm_apply _ _)))).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hwa : W.δ 1 w = a := by
    refine (SSet.δ_naturality_apply T.path 1 q).symm.trans ?_
    refine Eq.trans (congrArg (T.path.app _) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app T.ι₀_path (op ⦋0⦌)) z)
    refine Prod.ext (SSet.δ_comp_σ_succ_apply (S := V) (i := (0 : Fin 1)) z) ?_
    exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have hwz : ω.app _ (W.δ 0 w) =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)) := by
    rw [SSet.δ_naturality_apply, hw]
    exact ComposableArrows.ext₀ rfl
  have hend : (SubOperation.toOperation σ).map (endHom r) =
      (SubOperation.toOperation σ).map (pushHom r) := Operation.Hom.ext rfl rfl
  let m := moveEdge le_rfl (Fin.zero_le 1) le_rfl r a ha
  obtain ⟨g, hg, hgw⟩ := exists_edge (endHom r) w
    (hw.trans (congrArg ComposableArrows.mk₁ hend.symm))
    (pointOf (raisedPart r) a ha) (pointOf (endPart r) _ hwz)
    (hwa.trans (val_pointOf (raisedPart r) a ha).symm) (val_pointOf (endPart r) _ hwz).symm
  obtain ⟨h, hh, hhw⟩ := exists_edge (pushHom r) w hw
    (pointOf (startPart r) a ha) (pointOf (endPart r) _ hwz)
    (hwa.trans (val_pointOf (startPart r) a ha).symm) (val_pointOf (endPart r) _ hwz).symm
  obtain ⟨S⟩ : Nonempty (SSet.Edge.CompStruct m g h) := by
    refine nonempty_compStruct (moveHom σ le_rfl (Fin.zero_le 1) le_rfl r) (endHom r) (W.σ 0 w) ?_
      (fst_moveEdge ..) hg
      (hh.trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)))
      ?_ ?_ ?_
    · refine (SSet.σ_naturality_apply ω 0 w).trans ((congrArg _ hw).trans ?_)
      exact (σ₀_mk₁ rfl _).trans (congrArg₂
        (fun u u' => ComposableArrows.mk₂ (X₁ := (SubOperation.toOperation σ).obj (startPart r))
          u u')
        (toOperation_moveHom σ le_rfl (Fin.zero_le 1) le_rfl r) hend).symm
    · exact ((SSet.δ_comp_σ_of_gt_apply (S := W) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
        w).trans (congrArg _ hwa)).trans (snd_moveEdge ..).symm
    · exact (SSet.δ_comp_σ_self_apply (S := W) (0 : Fin 2) w).trans hgw.symm
    · exact (SSet.δ_comp_σ_succ_apply (S := W) (0 : Fin 2) w).trans hhw.symm
  refine ⟨ha, (S.map s).simplex, (S.map s).d₂, (S.map s).d₁.trans ?_, ?_, ?_⟩
  · have hp : h.edge = (partsPoints (partEdge (pushHom r)) T.path T.path_toOperation).app _ q := by
      refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
      · refine hh.trans (Eq.symm ?_)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
          partsPoints (partEdge (pushHom r)) T.path T.path_toOperation ≫ _ = _)
            (op ⦋1⦌)) q).trans ?_
        exact (SSet.yonedaEquiv_comp _ (partEdge (pushHom r))).symm.trans
          ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))
      · exact hhw.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
          partsPoints (partEdge (pushHom r)) T.path T.path_toOperation ≫ _ = _) (op ⦋1⦌)) q).symm
    refine Eq.trans ?_ (evalEdge_valueEdge hs T f hf v).symm
    exact congrArg (s.app _) (hp.trans (congrArg
      (fun y => (partsPoints (partEdge (pushHom r)) T.path T.path_toOperation).app _
        ((y, SSet.yonedaEquiv (𝟙 Δ[1])) : (V ⊗ Δ[1]) _⦋1⦌)) (SSet.σ_naturality_apply f 0 v).symm))
  · rw [(S.map s).d₀]
    exact hs.2 _ ((congrArg SubOperation.IsLevelEdge hg).mpr rfl)
  · rw [(S.map s).d₀]
    have hbase : s ≫ moduleFamilyToAlgebra k = pullback.snd _ _ ≫ β := by
      rw [show moduleFamilyToAlgebra k = moduleFamilyProj k ≫ fst _ _ from (lift_fst _ _).symm,
        reassoc_of% hs.1, partPoints.base, lift_fst]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋1⦌)) g.edge).trans ?_
    refine (congrArg (β.app _) hgw).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app T.path_base (op ⦋1⦌)) q).trans ?_
    refine (SSet.σ_naturality_apply (partSpace.base ω β (startPart r)) 0 z).trans ?_
    exact congrArg ((DGAlgebra k).σ 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) v)

end LanglandsTheory

end
