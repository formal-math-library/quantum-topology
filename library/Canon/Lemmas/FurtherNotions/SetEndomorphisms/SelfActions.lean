/-
An action on an algebra over the little cubes is an action on it as a module over itself.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFinalVertex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LittleCubesModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictToConstants

/-!
# Actions on an algebra over the little cubes as module over itself

## Main results

* `FurtherNotions.SetEndomorphisms.exists_selfAction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology FieldTheoryResults.DefectTriple

noncomputable section

namespace FurtherNotions.SetEndomorphisms

/-- A relative section has the given values on the part. -/
theorem comp_relativeSections_vertex {A W S V : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S}
    {P : (W ⟶ V) → Prop} {m : A ⟶ W} {B : A ⟶ V}
    (y : (relativeSections q v P m B : SSet.{u}) _⦋0⦌) :
    m ≫ lift (𝟙 W) (SSet.const y) ≫ uncurry (relativeSections q v P m B).ι = B := by
  have h : lift m (SSet.const y) = lift (𝟙 A) (SSet.const y) ≫ m ▷ _ := by
    rw [lift_whiskerRight, Category.id_comp]
  rw [comp_lift_assoc, Category.comp_id, comp_const, h, Category.assoc,
    whiskerRight_uncurry_relativeSections, lift_fst_assoc, Category.id_comp]

/-- A line at an object goes to the line at its image. -/
theorem lift_const_tensorHom {A A' L L' : SSet.{u}} (f : A ⟶ A') (g : L ⟶ L') {c : A _⦋0⦌}
    {c' : A' _⦋0⦌} (hc : f.app _ c = c') :
    lift (SSet.const c) (𝟙 L) ≫ (f ⊗ₘ g) = g ≫ lift (SSet.const c') (𝟙 L') := by
  rw [lift_map, comp_lift, Category.id_comp, Category.comp_id, const_comp, comp_const, hc]

/-- A line at an object of the second variable goes to the line at its image. -/
theorem lift_id_const_tensorHom {A A' L L' : SSet.{u}} (f : A ⟶ A') (g : L ⟶ L') {c : L _⦋0⦌}
    {c' : L' _⦋0⦌} (hc : g.app _ c = c') :
    lift (𝟙 A) (SSet.const c) ≫ (f ⊗ₘ g) = f ≫ lift (𝟙 A') (SSet.const c') := by
  rw [lift_map, comp_lift, Category.id_comp, Category.comp_id, const_comp, comp_const, hc]

/-- The identity of an object is a constant arrow. -/
theorem cellArrows_identityArrow {D : SSet.{u}} (X : D _⦋0⦌) :
    (Squares.cellArrows (𝟙 D) (SSet.const X)).app (op ⦋0⦌) (identityArrow X) =
      (arrowsFrom.idArrow (𝟙 D)).app (op ⦋0⦌) X := by
  have h : (Squares.cellSquare (F := 𝟙 D) (SSet.const X : (Δ[0] : SSet.{u}) ⟶ D)
      (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) (identityArrow X)).arrow =
        SSet.const X ≫ arrowsFrom.idArrow (𝟙 D) := by
    refine arrowsFrom.hom_ext ?_ ?_
    · rw [Squares.Square.arrow, arrowsFrom.mk_base, Category.assoc, arrowsFrom.idArrow_base,
        Category.comp_id]
      exact SSet.comp_const _ _
    · rw [Squares.Square.arrow, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp,
        arrowsFrom.homotopy_idArrow, whiskerRight_fst_assoc, Category.comp_id, SSet.comp_const]
      exact (congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
  refine (congrArg SSet.yonedaEquiv h).trans ?_
  rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

variable {d : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌}
  (F : (algebraActions (cubeFamilies.proj.{u} d) q B : SSet.{u}) _⦋0⦌)

/-- An action on an algebra restricted to the small families and the little cubes. -/
theorem exists_constantAction :
    ∃ g : (constantActions (cubeFamilies.proj.{u} d) q (singleCubes.{u} d).ι
        ((homVertexEquiv _ V).symm B.1) : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ V).symm g.1 = ((smallInclusion ≫ nerveMap splitInclusion) ⊗ₘ
        (singleCubes.{u} d).ι) ≫ (homVertexEquiv _ V).symm F.1 := by
  have hq : (homVertexEquiv _ V).symm F.1 ≫ q =
      smashProj moduleEnvelope (cubeFamilies.proj.{u} d) := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 F.2.1.1,
      Equiv.symm_apply_apply]
  have hm : moduleInclusion (cubeFamilies.{u} d : SSet.{u}) ≫ (homVertexEquiv _ V).symm F.1 =
      (homVertexEquiv _ V).symm B.1 := by
    rw [← homVertexEquiv_symm_pre_app, (vertex_mem_fibre_iff _ _ _).1 F.2.2]
  refine ⟨⟨_, homVertexEquiv_mem_relativeSections _ ?_ ?_ ?_⟩, Equiv.symm_apply_apply _ _⟩
  · rw [Category.assoc, hq]
    rfl
  · rw [← hm, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    rfl
  · exact ⟨fun e l hl he => (vertex_mem_fullSubcomplex_iff _).1 F.2.1.2 _ _ he hl,
      fun _ _ _ hl => hl.elim⟩

/-- **An action on an algebra over the little cubes acts on it as a module over itself.** -/
theorem exists_selfAction [IsSymmetricMonoidal q] (X : (singleCubes.{u} d : SSet.{u}) _⦋0⦌) :
    ∃ z : (selfActions (singleCubesProj.{u} d) q
        ((singleCubes.{u} d).ι ≫ (homVertexEquiv _ V).symm B.1) X : SSet.{u}) _⦋0⦌,
      lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ V).symm z.1 =
        pointedModules.ι ≫ lift moduleOperad.ι (SSet.const ((singleCubes.{u} d).ι.app _ X)) ≫
          (homVertexEquiv _ V).symm F.1 := by
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory (singleCubes.{u} d : SSet.{u}) := quasicategory_fullSubcomplex _
  have hp := (isCoCartesianFibration_cubeFamilies.{u} d).1
  have hB : IsSymMonFunctor (cubeFamilies.proj.{u} d) q ((homVertexEquiv _ V).symm B.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 B.2.2
  obtain ⟨g, hg⟩ := exists_constantAction F
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono
    (rlp_restrictToConstants (q := q) (t := (singleCubes.{u} d).ι) hp fun _ he => hB.2 _ he)
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _) (SSet.const g)
    (Subcomplex.isInitialBot.hom_ext _ _)
  let y := l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let Y := lift (𝟙 _) (SSet.const y) ≫ uncurry (arrowActions _ q (singleCubes.{u} d).ι _).ι
  have hY : nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 _) ≫ Y =
      (homVertexEquiv _ V).symm g.1 := by
    have hy : (restrictToConstants _ q (singleCubes.{u} d).ι _).app (op ⦋0⦌) y = g :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) _).trans
        (InfinityCat.const_app_vertex (X := (Δ[0] : SSet.{u})) g _)
    refine Eq.trans ?_ ((homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (constantActions _ q (singleCubes.{u} d).ι _).ι g).symm)
    rw [← hy, ← const_comp, ← lift_whiskerLeft_assoc, whiskerLeft_restrictToConstants,
      lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]
  obtain ⟨hYP, hYq⟩ := relativeSections_vertex y
  have hYm : lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 _) ≫ Y =
      (arrowsFrom.π (𝟙 _) ≫ (singleCubes.{u} d).ι) ≫ (homVertexEquiv _ V).symm B.1 :=
    comp_relativeSections_vertex y
  let P : ((pointedModules.{u} : SSet.{u}) ⊗
      altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ (singleCubes.{u} d : SSet.{u})) ⟶ V) → Prop :=
    fun g => (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver (singleCubesProj.{u} d) ((altSlice.forget _).app _ l) →
          IsInertEdgeOver q (g.app _ (e, l))) ∧
      ∀ w : (pointedModules.{u} : SSet.{u}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
        IsCoCartesianEdge q (g.app _ ((pointedModules : SSet.{u}).σ 0 w, l))
  let Z := (pointedToSmall ⊗ₘ Squares.cellArrows (𝟙 _) (SSet.const X)) ≫ Y
  have hZ : Z ≫ q = smashProj (pointedModules.ι ≫ moduleOperad.proj)
      (altSlice.forget _ ≫ singleCubesProj.{u} d) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hYq).trans ?_)
    refine Eq.trans ?_ (congrArg (fun φ => smashProj (pointedModules.ι ≫ moduleOperad.proj)
      (φ ≫ singleCubesProj.{u} d)) (Squares.cellArrows_π (F := 𝟙 _) (SSet.const X)))
    rfl
  obtain ⟨h₁, h₂⟩ := isPointedAction_cellArrows hp (SSet.const X) hYP
  have hz := homVertexEquiv_mem_relativeSections (P := P)
    (m := lift (SSet.const pointedModules.module) (𝟙 _))
    (B := altSlice.forget _ ≫ (singleCubes.{u} d).ι ≫ (homVertexEquiv _ V).symm B.1)
    Z hZ ?_ ⟨fun e l he hl => ⟨?_, ?_⟩, fun w hw l => ?_⟩
  · refine ⟨⟨_, hz⟩, ?_⟩
    refine (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ Z)).trans ?_
    have e : lift (𝟙 _) (SSet.const (identityArrow X)) ≫
        (pointedToSmall ⊗ₘ Squares.cellArrows (𝟙 _) (SSet.const X)) =
          (pointedToSmall ≫ lift (𝟙 _) (SSet.const X)) ≫
            nerve SmallFamily.{u} ◁ arrowsFrom.idArrow (𝟙 _) := by
      refine (lift_id_const_tensorHom _ _ (cellArrows_identityArrow X)).trans ?_
      rw [Category.assoc, lift_whiskerLeft, const_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y) e).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hY.trans hg)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (homVertexEquiv _ V).symm F.1) ?_).trans (Category.assoc _ _ _))
    rw [Category.assoc, lift_map, const_comp]
    rfl
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y) (lift_const_tensorHom pointedToSmall
      (Squares.cellArrows (𝟙 _) (SSet.const X)) (ComposableArrows.ext₀ rfl))).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hYm).trans ?_)
    exact congrArg (· ≫ (singleCubes.{u} d).ι ≫ (homVertexEquiv _ V).symm B.1)
      (Squares.cellArrows_π (F := 𝟙 _) (SSet.const X))
  · exact (congrArg (fun f => NFin.IsInertEdge (f.app (op ⦋1⦌) (e, l))) hZ).mpr
      (isInertEdge_smashProj _ _ he.1 hl.1)
  · exact h₁ (pointedToSmall.app _ e) l ((isInertEdgeOver_singleCubes_iff _).1 hl)
      ((isInertEdgeOver_moduleOperad_iff e.1).1 he)
  · exact (congrArg (fun v => IsCoCartesianEdge q (Y.app _ ((nerve SmallFamily.{u}).σ 0 v,
      (Squares.cellArrows (𝟙 _) (SSet.const X)).app _ l))) (nerveEquiv.symm_apply_apply _)).mp
        (h₂ (nerveEquiv (pointedToSmall.app _ w)) (fun i hi => (hw ▸ hi : i ∈ (∅ : Set _))) l
          trivial)

end FurtherNotions.SetEndomorphisms

end
