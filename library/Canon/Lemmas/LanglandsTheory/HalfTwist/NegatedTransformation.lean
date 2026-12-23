import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.DGModule.ConstantNegation
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegationFamily

/-!
# Negatives of transformations between functors to quasi-coherent sheaves

A transformation between functors to the quasi-coherent sheaves on a prestack has a negative, with
the same ends.  If an invertible transformation is homotopic to its negative then on each value of
the functors the identity is homotopic to minus the identity.  That is not so for the pushforwards
along a map whose source has a point over the field.

## Main definitions and results

* `LanglandsTheory.SignTwist.negTransformation α`: the negative of `α`.
* `LanglandsTheory.SignTwist.isInvertibleTransformation_negTransformation`: it is invertible with `α`.
* `LanglandsTheory.SignTwist.twoCell_negTransformation_ne`: an invertible transformation to a
  pushforward is not homotopic to its negative.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack SSet
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory.SignTwist

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- Constant signs are one. -/
theorem signOf_const {A : SSet.{u + 1}} {d : SimplexCategoryᵒᵖ} (a : A.obj d)
    (x : (nerve Signs.{u}) _⦋0⦌) (i j : ULift.{u} (Fin (d.unop.len + 1))) (h : i ≤ j) :
    signOf (signsAt (SSet.const x) a) h = 1 :=
  congrArg ULift.down ((show ComposableArrows Signs.{u} 0 from x).map_id 0)

/-- Two negations cancel. -/
theorem lift_fst_negFamily : lift (fst _ _) (negFamily Y) ≫ negFamily Y = snd _ _ := by
  refine qcoh_hom_ext ?_
  have h := nfin_crossing_qcohFamily Y
  have e : ((dgPoints Y : SSet.{u + 1}) ◁ lift (fst _ _) (negFamily Y)) ≫
      (dgPoints Y : SSet.{u + 1}) ◁ snd (Δ[1] : SSet.{u + 1}) (QCoh Y : SSet.{u + 1}) ≫
        qcohFamily Y = negModules Y := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, whiskerLeft_negFamily]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_negFamily, negModules,
    ← comp_twist _ _ _ _ (by rw [e, negModules, twist_comp_nFin])]
  refine (twist_congr (hs' := twist_comp_nFin _ h _) e rfl).trans ?_
  refine (twist_twist _ h _ _ (SSet.const (nerveEquiv.symm (SingleObj.star _)))
    fun {d} z i j hij => ?_).trans ?_
  · exact (signOf_const z _ i j hij).trans (Int.units_mul_self _).symm
  · ext d a
    exact twist_app_of_forall _ _ _ a fun i j h => signOf_const a _ i j h

section Maps

variable {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- The interval, as its own simplex. -/
abbrev interval : (Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  SSet.yonedaEquiv (𝟙 Δ[1])

/-- At constant parameters negation does nothing. -/
theorem negFamily_app_σ (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (s : (QCoh Y : SSet.{u + 1}) _⦋1⦌) :
    (negFamily Y).app _ ((Δ[1] : SSet.{u + 1}).σ 0 t, s) = s := by
  refine Eq.trans (congrArg (fun f => (negFamily Y).app _ ((Δ[1] : SSet.{u + 1}).map f t, s)) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_const_negFamily Y t) (op ⦋1⦌)) s)
  exact congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- Negation does nothing to single sheaves. -/
theorem negFamily_app_vertex (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (negFamily Y).app _ (t, s) = s := by
  refine Eq.trans (congrArg (fun t => (negFamily Y).app _ (t, s)) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_const_negFamily Y t) (op ⦋0⦌)) s)
  exact (SSet.const_app_vertex t s).symm

/-- The negative of a map of sheaves. -/
def negMap (f : Edge x y) : Edge x y :=
  Edge.mk ((negFamily Y).app _ (interval, f.edge))
    ((SSet.δ_naturality_apply (negFamily Y) (1 : Fin 2) _).symm.trans
      ((negFamily_app_vertex _ _).trans f.src_eq))
    ((SSet.δ_naturality_apply (negFamily Y) (0 : Fin 2) _).symm.trans
      ((negFamily_app_vertex _ _).trans f.tgt_eq))

/-- The negative of a map is the map followed by the negative of the identity. -/
theorem homMk_comp_negMap_id (f : Edge x y) :
    homMk f.toTruncated ≫ homMk (negMap (Edge.id y)).toTruncated =
      homMk (negMap f).toTruncated := by
  have := quasicategory_qcoh Y
  refine (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk
    ((negFamily Y).app _ ((Δ[1] : SSet.{u + 1}).σ 0 interval,
      (QCoh Y : SSet.{u + 1}).σ 1 f.edge)) ?_ ?_ ?_⟩
  · refine (SSet.δ_naturality_apply (negFamily Y) (2 : Fin 3) _).symm.trans
      (Eq.trans (congrArg ((negFamily Y).app _) (Prod.ext ?_ ?_)) (negFamily_app_σ
        ((Δ[1] : SSet.{u + 1}).δ 1 interval) f.edge))
    · exact SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) interval
    · exact SSet.δ_comp_σ_succ_apply (1 : Fin 2) f.edge
  · refine (SSet.δ_naturality_apply (negFamily Y) (0 : Fin 3) _).symm.trans
      (congrArg ((negFamily Y).app _) (Prod.ext ?_ (Eq.trans ?_
        (congrArg ((QCoh Y : SSet.{u + 1}).σ 0) f.tgt_eq))))
    · exact SSet.δ_comp_σ_self_apply (0 : Fin 2) interval
    · exact SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) f.edge
  · refine (SSet.δ_naturality_apply (negFamily Y) (1 : Fin 3) _).symm.trans
      (congrArg ((negFamily Y).app _) (Prod.ext ?_ ?_))
    · exact SSet.δ_comp_σ_succ_apply (0 : Fin 2) interval
    · exact SSet.δ_comp_σ_self_apply (1 : Fin 2) f.edge

/-- The negative of a map is the negative of the identity followed by the map. -/
theorem negMap_id_comp_homMk (f : Edge x y) :
    homMk (negMap (Edge.id x)).toTruncated ≫ homMk f.toTruncated =
      homMk (negMap f).toTruncated := by
  have := quasicategory_qcoh Y
  refine (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk
    ((negFamily Y).app _ ((Δ[1] : SSet.{u + 1}).σ 1 interval,
      (QCoh Y : SSet.{u + 1}).σ 0 f.edge)) ?_ ?_ ?_⟩
  · refine (SSet.δ_naturality_apply (negFamily Y) (2 : Fin 3) _).symm.trans
      (congrArg ((negFamily Y).app _) (Prod.ext ?_ (Eq.trans ?_
        (congrArg ((QCoh Y : SSet.{u + 1}).σ 0) f.src_eq))))
    · exact SSet.δ_comp_σ_succ_apply (1 : Fin 2) interval
    · exact SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) f.edge
  · refine (SSet.δ_naturality_apply (negFamily Y) (0 : Fin 3) _).symm.trans
      (Eq.trans (congrArg ((negFamily Y).app _) (Prod.ext ?_ ?_)) (negFamily_app_σ
        ((Δ[1] : SSet.{u + 1}).δ 0 interval) f.edge))
    · exact SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) interval
    · exact SSet.δ_comp_σ_self_apply (0 : Fin 2) f.edge
  · refine (SSet.δ_naturality_apply (negFamily Y) (1 : Fin 3) _).symm.trans
      (congrArg ((negFamily Y).app _) (Prod.ext ?_ ?_))
    · exact SSet.δ_comp_σ_self_apply (1 : Fin 2) interval
    · exact SSet.δ_comp_σ_succ_apply (0 : Fin 2) f.edge

/-- Two negatives of a map cancel. -/
theorem negMap_negMap (f : Edge x y) : negMap (negMap f) = f := by
  let z : ((Δ[1] : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1})).obj (op ⦋1⦌) := (interval, f.edge)
  exact Edge.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (lift_fst_negFamily (Y := Y)) (op ⦋1⦌)) z)

/-- The negative of an isomorphism is one. -/
theorem isIso_homMk_negMap (f : Edge x y) [IsIso (homMk f.toTruncated)] :
    IsIso (homMk (negMap f).toTruncated) := by
  have h : homMk (negMap (Edge.id y)).toTruncated ≫ homMk (negMap (Edge.id y)).toTruncated =
      𝟙 _ := by
    rw [homMk_comp_negMap_id, negMap_negMap]
    exact Truncated.HomotopyCategory.homMk_id _
  have : IsIso (homMk (negMap (Edge.id y)).toTruncated) := ⟨_, h, h⟩
  rw [← homMk_comp_negMap_id]
  infer_instance

end Maps

section Values

variable {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ v = algebraVertex R)

/-- A map out of a product, restricted to a vertex of the first factor. -/
theorem app_lift_const_comp {A L M : SSet.{u + 1}} (F : A ⊗ L ⟶ M) (a : A _⦋0⦌)
    {d : SimplexCategoryᵒᵖ} (s : L.obj d) :
    (lift (SSet.const a) (𝟙 L) ≫ F).app d s = F.app d ((SSet.const a : L ⟶ A).app d s, s) :=
  rfl

/-- The value of sheaves at a dg point, read in the family of all sheaves. -/
theorem pointValue_app_incl {d : SimplexCategoryᵒᵖ} (s : (QCoh Y : SSet.{u + 1}).obj d) :
    (moduleCategoryIncl R).app d ((pointValue hR).app d s) =
      (qcohFamily Y).app d ((SSet.const v : (QCoh Y : SSet.{u + 1}) ⟶ _).app d s, s) := by
  rw [← app_lift_const_comp, ← pointValue_incl hR]
  rfl

/-- The value of a single sheaf at a dg point. -/
theorem pointValue_app_incl_vertex (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (moduleCategoryIncl R).app _ ((pointValue hR).app _ x) = (qcohFamily Y).app _ (v, x) :=
  (pointValue_app_incl hR x).trans
    (congrArg (fun w => (qcohFamily Y).app _ (w, x)) (SSet.const_app_vertex v x))

/-- The value of the structure sheaf at a dg point is the algebra. -/
theorem pointValue_app_structureSheaf :
    (pointValue hR).app _ (structureSheaf Y) = moduleObject R (SemifreeModule.unit R.1.obj) := by
  refine Subtype.ext (Subtype.ext ((pointValue_app_incl_vertex hR _).trans (Eq.trans ?_
    (((evaluation_eq_section Y v (structureSheaf Y).1).symm.trans
      (evaluation_structureSheaf Y v)).trans ?_))))
  · exact (congrArg (fun w => (qcohFamily Y).app _ (v, w)) (SSet.const_app_vertex _ v).symm).trans
      (congrArg (fun s => s.app (op ⦋0⦌) v) (sectionMap_eq_qcohFamily (structureSheaf Y))).symm
  · rw [hR, unitSection_algebraVertex]
    rfl

/-- The value of minus the identity at a dg point is minus the identity. -/
theorem pointValue_app_negMap_id (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (moduleCategoryIncl R).app _ ((pointValue hR).app _ (negMap (Edge.id x)).edge) =
      SemifreeTuple.negEdge (((qcohFamily Y).app _ (v, x)).obj ⟨⟨0⟩⟩) := by
  refine (pointValue_app_incl hR _).trans (Eq.trans ?_ (qcohFamily_negFamily Y x v))
  refine congrArg (fun w => (qcohFamily Y).app _ (w, (negMap (Edge.id x)).edge)) ?_
  exact congrArg (fun f => (dgPoints Y : SSet.{u + 1}).map f v)
    (congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- If minus the identity of a sheaf is homotopic to the identity at a dg point then the value of
the sheaf there is zero. -/
theorem homId_eq_zero_of_homMk_negMap_id {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {P : SemifreeModule R.1.obj} (hP : (pointValue hR).app _ x = moduleObject R P)
    (h : homMk ((negMap (Edge.id x)).map (pointValue hR)).toTruncated = 𝟙 _) :
    DGModule.homId P.toDGModule = 0 := by
  have key : ∀ (z : (moduleCategory R) _⦋0⦌) (e : Edge z z), z = moduleObject R P →
      (moduleCategoryIncl R).app _ e.edge =
        SemifreeTuple.negEdge (((moduleCategoryIncl R).app _ z).obj ⟨⟨0⟩⟩) →
      homMk e.toTruncated = 𝟙 _ → DGModule.homId P.toDGModule = 0 := by
    rintro _ e rfl he h
    refine homId_eq_zero_of_isNegationEdge ((isNegationEdge_iff_homMk
      (Edge.id (moduleObject R P))).2 ((Truncated.HomotopyCategory.homMk_id _).trans
        (h.symm.trans ?_)))
    exact congrArg homMk (Truncated.Edge.ext (Subtype.ext (Subtype.ext
      (he.trans (negEdge_eq_chainMapEdge R P)))))
  exact key _ ((negMap (Edge.id x)).map (pointValue hR)) hP ((pointValue_app_negMap_id hR x).trans
    (congrArg (fun m : (moduleFamily k) _⦋0⦌ => SemifreeTuple.negEdge (m.obj ⟨⟨0⟩⟩))
      (pointValue_app_incl_vertex hR x).symm)) h

end Values

section Transformations

attribute [local instance] TwoCells.homCategoryQCat

/-- The negative of a transformation between functors to sheaves. -/
def negTransformation {K : SSet.{u + 1}} (α : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) :
    K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}) :=
  lift (snd _ _) α ≫ negFamily Y

theorem ι₀_negTransformation {K : SSet.{u + 1}} (α : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) :
    ι₀ ≫ negTransformation α = ι₀ ≫ α := by
  have e : ι₀ ≫ lift (snd _ _) α =
      (ι₀ ≫ α) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    rw [comp_lift, comp_lift, SSet.comp_const, Category.comp_id, ι₀_snd]
  rw [negTransformation, ← Category.assoc, e, Category.assoc, lift_const_negFamily,
    Category.comp_id]

theorem ι₁_negTransformation {K : SSet.{u + 1}} (α : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) :
    ι₁ ≫ negTransformation α = ι₁ ≫ α := by
  have e : ι₁ ≫ lift (snd _ _) α =
      (ι₁ ≫ α) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    rw [comp_lift, comp_lift, SSet.comp_const, Category.comp_id, ι₁_snd]
  rw [negTransformation, ← Category.assoc, e, Category.assoc, lift_const_negFamily,
    Category.comp_id]

variable {K : SSet.QCat.{u + 1}} {hQ : Quasicategory (QCoh Y : SSet.{u + 1})}
  {F G : K ⟶ ⟨(QCoh Y : SSet.{u + 1}), hQ⟩} {α : K.obj ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
  {h₀ : ι₀ ≫ α = F.hom} {h₁ : ι₁ ≫ α = G.hom}

/-- Equal 2-cells have equal components in the homotopy category. -/
theorem homMk_componentEdge_eq {L : SSet.QCat.{u + 1}} {F G : K ⟶ L} {α β : K.obj ⊗ Δ[1] ⟶ L.obj}
    {h₀ : ι₀ ≫ α = F.hom} {h₁ : ι₁ ≫ α = G.hom} {h₀' : ι₀ ≫ β = F.hom} {h₁' : ι₁ ≫ β = G.hom}
    (h : TwoCells.twoCell α h₀ h₁ = TwoCells.twoCell β h₀' h₁') (c : K.obj _⦋0⦌) :
    homMk (TwoCells.componentEdge α h₀ h₁ c).toTruncated =
      homMk (TwoCells.componentEdge β h₀' h₁' c).toTruncated := by
  obtain ⟨σ, h₂, h₀'', h₁''⟩ := (TwoCells.twoCell_comp_twoCell_iff α (fst K.obj Δ[1] ≫ G.hom) β
    h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) h₀' h₁').1 (by
      rw [TwoCells.twoCell_fst, Category.comp_id, h])
  obtain ⟨s⟩ := TwoCells.nonempty_compStruct_componentEdge (a₀ := h₀) (a₁ := h₁)
    (b₀ := ι₀_fst_assoc _ _) (b₁ := ι₁_fst_assoc _ _) (c₀ := h₀') (c₁ := h₁') h₂ h₀'' h₁'' c
  have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  rw [TwoCells.componentEdge_fst] at e
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm.trans e

/-- The negative of an invertible transformation is invertible. -/
theorem isInvertibleTransformation_negTransformation (h₀ : ι₀ ≫ α = F.hom) (h₁ : ι₁ ≫ α = G.hom)
    (hα : IsInvertibleTransformation α) : IsInvertibleTransformation (negTransformation α) :=
  (TwoCells.isInvertibleTransformation_iff_isIso (f := F) (g := G) _
    ((ι₀_negTransformation α).trans h₀) ((ι₁_negTransformation α).trans h₁)).2 fun c => by
    have := (TwoCells.isInvertibleTransformation_iff_isIso (f := F) (g := G) α h₀ h₁).1 hα c
    exact isIso_homMk_negMap (TwoCells.componentEdge (f := F) (g := G) α h₀ h₁ c)

/-- If an invertible transformation is homotopic to its negative then on each value of the functors
minus the identity is homotopic to the identity. -/
theorem homMk_negMap_id_eq_id (hα : IsInvertibleTransformation α)
    (h : TwoCells.twoCell (f := F) (g := G) (negTransformation α)
      ((ι₀_negTransformation α).trans h₀) ((ι₁_negTransformation α).trans h₁) =
        TwoCells.twoCell (f := F) (g := G) α h₀ h₁) (c : K.obj _⦋0⦌) :
    homMk (negMap (Edge.id (G.hom.app _ c))).toTruncated = 𝟙 _ := by
  have hc : homMk (negMap (TwoCells.componentEdge (f := F) (g := G) α h₀ h₁ c)).toTruncated = _ :=
    (congrArg (fun e : Edge _ _ => homMk e.toTruncated) (Edge.ext rfl)).trans
      (homMk_componentEdge_eq h c)
  have hi := (TwoCells.isInvertibleTransformation_iff_isIso (f := F) (g := G) α h₀ h₁).1 hα c
  exact (cancel_epi (homMk (TwoCells.componentEdge (f := F) (g := G) α h₀ h₁ c).toTruncated)).1
    ((homMk_comp_negMap_id _).trans (hc.trans (Category.comp_id _).symm))

end Transformations

section Field

attribute [local instance] TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [Algebra ℚ k] {X Y : Prestack k} {h : X ⟶ Y}
  {qX : Quasicategory (QCoh X : SSet.{u + 1})} {qY : Quasicategory (QCoh Y : SSet.{u + 1})}
  {F G : (⟨(QCoh X : SSet.{u + 1}), qX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), qY⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback h)) G)
  (p : Prestack.point k ⟶ X)

include adj p

/-- If the source of a map has a point then on some pushforward minus the identity is not homotopic
to the identity. -/
theorem exists_homMk_negMap_id_ne :
    ∃ c, homMk (negMap (Edge.id (G.hom.app _ c))).toTruncated ≠ 𝟙 _ := by
  by_contra! hG
  let O := structureSheaf Y
  let A := adj.homotopyCategoryAdjunction
  let v : (dgPoints X : SSet.{u + 1}) _⦋0⦌ := (dgPointsMap p).app _
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  have hv : (dgPoints.algebra X).app _ v = algebraVertex (groundSemifree k) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra p) _) _
  have hw : (dgPoints.algebra Y).app _ ((dgPointsMap h).app _ v) =
      algebraVertex (groundSemifree k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra h) _) v).trans hv
  have hη : homMk (negMap (Edge.id O)).toTruncated ≫ A.unit.app (hoObj O) =
      A.unit.app (hoObj O) := by
    obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq (A.unit.app (hoObj O))
    rw [← hu]
    exact (negMap_id_comp_homMk u).trans ((homMk_comp_negMap_id u).symm.trans
      ((congrArg (_ ≫ ·) (hG _)).trans (Category.comp_id _)))
  have hL : (HoCat.functor (ObjectProperty.homMk (underlyingPullback h) :
      (⟨(QCoh Y : SSet.{u + 1}), qY⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh X : SSet.{u + 1}), qX⟩)).map
        (homMk (negMap (Edge.id O)).toTruncated) = 𝟙 _ := by
    have t := A.left_triangle_components (hoObj O)
    rw [← t, ← hη, Functor.map_comp, Category.assoc]
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) t.symm)
  have key : ∀ m : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k),
      m = pointValue hw → homMk ((negMap (Edge.id O)).map m).toTruncated = 𝟙 _ →
        homMk ((negMap (Edge.id O)).map (pointValue hw)).toTruncated = 𝟙 _ := by
    rintro _ rfl e
    exact e
  obtain ⟨b, hb, hdb⟩ := (SemifreeModule.homologyVanishes_unit_iff _).1
    (homologyVanishes_of_homId_eq_zero (homId_eq_zero_of_homMk_negMap_id hw
      (pointValue_app_structureSheaf hw) (key _ (underlyingPullback_comp_pointValue h hv rfl hw)
        ((congrArg (SSet.Truncated.mapHomotopyCategory
          ((truncation 2).map (pointValue hv))).map hL).trans (CategoryTheory.Functor.map_id _ _))))
      0) 1 (SetLike.one_mem_graded _) (DGAlgCat.d_unit _)
  exact zero_ne_one (α := k) ((map_zero _).symm.trans
    ((congrArg _ (eq_zero_of_mem_groundDeg k one_ne_zero hb).symm).trans hdb))

/-- **An invertible transformation to a pushforward is not homotopic to its negative**, if the
source of the map has a point. -/
theorem twoCell_negTransformation_ne {α : (QCoh X : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
    (hα : IsInvertibleTransformation α) {h₀ : ι₀ ≫ α = F.hom} {h₁ : ι₁ ≫ α = G.hom} {h₀' h₁'} :
    TwoCells.twoCell (f := F) (g := G) (negTransformation α) h₀' h₁' ≠
      TwoCells.twoCell (f := F) (g := G) α h₀ h₁ := fun e =>
  let ⟨c, hc⟩ := exists_homMk_negMap_id_ne adj p
  hc (homMk_negMap_id_eq_id hα e c)

end Field

end LanglandsTheory.SignTwist

end
