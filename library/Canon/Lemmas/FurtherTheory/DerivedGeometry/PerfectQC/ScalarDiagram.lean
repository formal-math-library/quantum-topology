import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.EventualColimit
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.ScalarEnd
import Mathlib.CategoryTheory.SingleObj

/-!
# Sequences of scalars on the structure sheaf

A sequence `e` of scalars with `e j * e i = e i` for `i < j` gives a cocone of structure sheaves
under the natural numbers, with transition maps and legs the multiplications by the `e i`.

## Main results

* `DerivedGeometry.FurtherTheory.stepsWeight`, `DerivedGeometry.FurtherTheory.scalarCylinder`.
* `DerivedGeometry.FurtherTheory.exists_scalarCocone`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.RelativeLocalization InfinityCat.MarkedPair DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k]

/-- Multiplication by one is the identity. -/
theorem scalarEnd_one {n : ℕ} (ι : Fin n → Type u) :
    scalarEnd (k := k) ι 1 = 𝟙 (freeTuples ι) :=
  NatTrans.ext (funext fun B => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m =>
    ModuleTuple.Hom.ext (DegreeZero.hom_ext rfl) rfl fun _ _ => Finsupp.ext fun _ =>
      (congrArg (· * _) (map_one (algebraMap k (B.obj m)))).trans (one_mul _))))

variable (k) in
/-- The scalars act on the free module of rank one over every simplicial algebra. -/
def scalarAction : SimplicialObject (CommAlgCat.{u} k) × SingleObj k ⥤ SimplicialModuleTuple k where
  obj x := (freeTuples fun _ : Fin 1 => PUnit.{u + 1}).obj x.1
  map {x y} f := (freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map f.1 ≫
    (scalarEnd (fun _ : Fin 1 => PUnit.{u + 1}) (f.2 : k)).app y.1
  map_id x := by
    change (freeTuples _).map (𝟙 x.1) ≫ (scalarEnd _ (1 : k)).app x.1 = _
    rw [scalarEnd_one, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
  map_comp {x y z} f g := by
    change (freeTuples _).map (f.1 ≫ g.1) ≫ (scalarEnd _ (g.2 * f.2 : k)).app z.1 = _
    rw [mul_comm, ← scalarEnd_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
      Category.assoc, Category.assoc, ← NatTrans.naturality_assoc]

/-- The scalars act over the algebras. -/
theorem scalarAction_comp_toSimplicialAlgebra :
    scalarAction k ⋙ toSimplicialAlgebra k = CategoryTheory.Prod.fst _ _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Eq.trans (NatTrans.ext (funext fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)))
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The scalars keep the position. -/
theorem scalarAction_comp_toPositions :
    scalarAction k ⋙ toPositions k = (Functor.const _).obj (FinPtd.of.{u + 1} 1) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl

/-- Multiplications by one do nothing to the free modules. -/
theorem prod'_comp_scalarAction {A : Type*} [Category* A]
    (σ : A ⥤ SimplicialObject (CommAlgCat.{u} k)) (w : A ⥤ SingleObj k)
    (hw : ∀ {a b : A} (f : a ⟶ b), (w.map f : k) = 1) :
    σ.prod' w ⋙ scalarAction k = σ ⋙ freeTuples fun _ : Fin 1 => PUnit.{u + 1} :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change (freeTuples _).map (σ.map f) ≫ (scalarEnd _ (w.map f : k)).app (σ.obj b) = _
    rw [hw f, scalarEnd_one, NatTrans.id_app, Category.comp_id]
    rfl

variable (e : ℕ → k) (he : ∀ i j, i < j → e j * e i = e i)

open Classical in
/-- The multiplier from one place of the cocone to another: one along the apex and along
identities, and the scalar of the source otherwise. -/
def stepsMultiplier (a b : Fin 2 × Steps.{u}) : k :=
  if a.1 = 1 ∨ a = b then 1 else e a.2.down

/-- The multipliers compose, as a functor to the multiplicative monoid of the scalars. -/
def stepsWeight : Fin 2 × Steps.{u} ⥤ SingleObj k where
  obj _ := SingleObj.star k
  map {a b} _ := stepsMultiplier e a b
  map_id a := if_pos (Or.inr rfl)
  map_comp {a b c} f g := by
    change stepsMultiplier e a c = stepsMultiplier e b c * stepsMultiplier e a b
    obtain ⟨fa, fb⟩ : a.1 ≤ b.1 ∧ a.2 ≤ b.2 := ⟨leOfHom f.1, leOfHom f.2⟩
    obtain ⟨ga, gb⟩ : b.1 ≤ c.1 ∧ b.2 ≤ c.2 := ⟨leOfHom g.1, leOfHom g.2⟩
    by_cases hab : a = b
    · subst hab
      rw [stepsMultiplier, stepsMultiplier, if_pos (Or.inr (rfl : a = a)), mul_one]
    by_cases ha : a.1 = 1
    · have hb : b.1 = 1 := le_antisymm (Fin.le_last _) (ha ▸ fa)
      simp only [stepsMultiplier, if_pos (Or.inl ha), if_pos (Or.inl hb), mul_one]
    have hac : a ≠ c := fun h => hab (Prod.ext (le_antisymm fa (h ▸ ga))
      (le_antisymm fb (h ▸ gb)))
    simp only [stepsMultiplier, if_neg (not_or.2 ⟨ha, hab⟩), if_neg (not_or.2 ⟨ha, hac⟩)]
    by_cases hb : b.1 = 1 ∨ b = c
    · rw [if_pos hb, one_mul]
    rw [if_neg hb]
    refine (he _ _ ?_).symm
    have h₁ : a.1 = b.1 := by
      have := (not_or.1 hb).1
      revert this ha
      generalize a.1 = x, b.1 = y
      decide +revert
    exact lt_of_le_of_ne fb fun h => hab (Prod.ext h₁ (ULift.ext _ _ h))

/-- The cylinder of the scalars over every simplicial algebra. -/
def scalarCylinder : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
    (nerve Steps.{u} ⊗ Δ[1]) ⟶ (nerve (SimplicialModuleTuple k) : SSet.{u + 1}) where
  app _ := ↾fun z => Functor.prod' z.1
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv z.2.2)).toFunctor.prod' z.2.1 ⋙
      stepsWeight e he) ⋙ scalarAction k
  naturality _ _ _ := rfl

/-- The cylinder lies over the algebras, at one position. -/
theorem scalarCylinder_comp_proj :
    scalarCylinder e he ≫ proj k = lift (fst _ _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (scalarCylinder e he ≫ ·)
      (lift_fst (nerveMap (toSimplicialAlgebra k)) (toNFin k))).trans
        (Eq.trans ?_ (lift_fst _ _).symm))
    ext d z
    exact congrArg (fun G => Functor.prod' z.1
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv z.2.2)).toFunctor.prod' z.2.1 ⋙
        stepsWeight e he) ⋙ G) scalarAction_comp_toSimplicialAlgebra
  · refine (Category.assoc _ _ _).trans ((congrArg (scalarCylinder e he ≫ ·)
      (lift_snd (nerveMap (toSimplicialAlgebra k)) (toNFin k))).trans
        (Eq.trans ?_ (lift_snd _ _).symm))
    ext d z
    exact congrArg (fun G => Functor.prod' z.1
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv z.2.2)).toFunctor.prod' z.2.1 ⋙
        stepsWeight e he) ⋙ G) scalarAction_comp_toPositions

/-- Where all multipliers are one, the cylinder is the section of free modules. -/
theorem scalarCylinder_app_eq {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}).obj d)
    (τ : (nerve Steps.{u} ⊗ Δ[1] : SSet.{u + 1}).obj d)
    (h : ∀ i j : Fin (d.unop.len + 1), stdSimplex.asOrderHom τ.2 i = 1 ∨
      ((stdSimplex.asOrderHom τ.2 i = stdSimplex.asOrderHom τ.2 j) ∧ τ.1.obj i = τ.1.obj j)) :
    (scalarCylinder e he).app d (σ, τ) =
      (nerveMap (freeTuples fun _ : Fin 1 => PUnit.{u + 1})).app d σ :=
  prod'_comp_scalarAction σ _ fun {a b} _ => if_pos ((h a b).imp_right fun hh => Prod.ext hh.1 hh.2)

/-- The leg at a step multiplies by the scalar of the step. -/
theorem scalarCylinder_app_leg (B : SimplicialObject (CommAlgCat.{u} k)) (i : Steps.{u}) :
    (scalarCylinder e he).app (op ⦋1⦌)
        ((nerve (SimplicialObject (CommAlgCat.{u} k))).σ 0 (nerveEquiv.symm B),
          (nerve Steps.{u}).σ 0 (nerveEquiv.symm i), stdSimplex.objEquiv.symm (𝟙 _)) =
      ComposableArrows.mk₁
        ((scalarEnd (fun _ : Fin 1 => PUnit.{u + 1}) (e i.down)).app B) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (freeTuples _).map (𝟙 B) ≫
    (scalarEnd _ (stepsMultiplier e ((0 : Fin 2), i) ((1 : Fin 2), i))).app B = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, stepsMultiplier, if_neg (by simp)]
  rfl

include he in
/-- **The cocone of the structure sheaves under the scalars.**  Its apex and values are the
structure sheaf, and its legs have the scalars as values. -/
theorem exists_scalarCocone (Y : Prestack k) :
    ∃ h : nerve Steps.{u} ⊗ Δ[1] ⟶ (Prestack.QC Y : SSet.{u + 1}),
      ι₁ ≫ h = SSet.const (freeSheaf PUnit.{u + 1} Y) ∧
      (∀ i : Steps.{u}, (ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm i) = freeSheaf PUnit.{u + 1} Y) ∧
      ∀ (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
        (B : SimplicialObject (CommAlgCat.{u} k)),
        (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B →
        ∀ i : Steps.{u},
          SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm i)) (𝟙 Δ[1]) ≫
              lift (SSet.const y) (𝟙 _) ≫ (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ◁ h ≫
                MarkedPair.sectionFamily (simplicialModuleFamilyProj k)
                  (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) =
            (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
              (ComposableArrows.mk₁
                ((scalarEnd (fun _ : Fin 1 => PUnit.{u + 1}) (e i.down)).app B)) := by
  let g := Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}
  let l : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) ⊗ (nerve Steps.{u} ⊗ Δ[1]) ⟶
      simplicialModuleFamily k :=
    Prestack.simplicialPointsOf.algebra Y ▷ _ ≫ scalarCylinder e he ≫
      relativeLocalization.unit (proj k) (quasiIsoEdges k)
  obtain ⟨h, hh⟩ := exists_hom_sectionsAt (q := simplicialModuleFamilyProj k) (g := g)
    (t := NFin.pt.{u + 1} 1) l (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (scalarCylinder e he ≫ ·) unit_comp_proj))).trans ?_)
      rw [scalarCylinder_comp_proj]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [g])
    fun a z => by
      refine (congrArg (IsCoCartesianEdge _) ?_).mpr
        (isCoCartesianEdge_freeSection (fun _ : Fin 1 => PUnit.{u + 1})
          ((Prestack.simplicialPointsOf.algebra Y).app _ a))
      exact congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
        (scalarCylinder_app_eq e he _ _ fun _ _ =>
          Or.inr ⟨congrArg (stdSimplex.asOrderHom z.2) (Subsingleton.elim (α := Fin 1) _ _),
            congrArg z.1.obj (Subsingleton.elim (α := Fin 1) _ _)⟩)
  have hO : ∀ (Z : SSet.{u + 1}) (b : Z ⟶ nerve Steps.{u} ⊗ Δ[1]),
      (∀ d (w : Z.obj d) (i j : Fin (d.unop.len + 1)),
        stdSimplex.asOrderHom (b.app d w).2 i = 1 ∨
          ((stdSimplex.asOrderHom (b.app d w).2 i = stdSimplex.asOrderHom (b.app d w).2 j) ∧
            (b.app d w).1.obj i = (b.app d w).1.obj j)) →
      b ≫ h = SSet.const (freeSheaf PUnit.{u + 1} Y) := fun Z b hb => by
    refine sectionsAt_hom_ext ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh]
    have hc : (SSet.const (freeSheaf PUnit.{u + 1} Y) : Z ⟶ (Prestack.QC Y : SSet.{u + 1})) ≫
        (Prestack.QC Y).ι = stdSimplex.isTerminalObj₀.from Z ≫
          freeSheaves (fun _ : Fin 1 => PUnit.{u + 1}) Y := by
      rw [SSet.const_comp]
      refine Eq.trans ?_ (congrArg (stdSimplex.isTerminalObj₀.from Z ≫ ·)
        ((Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans
          (SSet.yonedaEquiv_symm_eq_const _))).symm
      exact (comp_const _ _).symm
    refine Eq.trans ?_ ((congrArg MonoidalClosed.uncurry (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Prestack.QCTensor Y).ι ≫ fst _ _) hc.symm)).trans
        (Category.assoc _ _ _))).trans (MonoidalClosed.uncurry_natural_left _ _))
    refine Eq.trans ?_ (((MonoidalClosed.uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·)
      (exists_freeSheaves (fun _ : Fin 1 => PUnit.{u + 1}) Y).choose_spec.1).trans
        (whiskerLeft_fst_assoc _ _ _)))).symm
    ext d ⟨a, w⟩
    exact congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app d)
      (scalarCylinder_app_eq e he _ _ (hb d w))
  refine ⟨h, hO _ ι₁ fun d w i j => Or.inl rfl, fun i => ?_, fun y B hy i => ?_⟩
  · refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv (hO _ (SSet.const (nerveEquiv.symm i) ≫ ι₀)
      fun d w a b => Or.inr ⟨rfl, rfl⟩)).trans (SSet.yonedaEquiv_const _))
    exact ((SSet.yonedaEquiv_const _).symm.trans
      (congrArg SSet.yonedaEquiv (SSet.const_comp _ _).symm)).trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm)
  · refine Eq.trans (congrArg SSet.yonedaEquiv (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hh))) ?_
    change (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
      ((scalarCylinder e he).app (op ⦋1⦌) _) = _
    refine congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)) ?_
    refine Eq.trans (congrArg₂ (fun v w => (scalarCylinder e he).app (op ⦋1⦌) (v, w)) ?_ ?_)
      (scalarCylinder_app_leg e he B i)
    · exact (congrArg ((Prestack.simplicialPointsOf.algebra Y).app (op ⦋1⦌))
        (InfinityCat.const_app_edge (Y := nerve Steps.{u} ⊗ Δ[1]) y
          ((SSet.const (nerveEquiv.symm i) : Δ[1] ⟶ nerve Steps.{u}).app (op ⦋1⦌)
              (stdSimplex.objEquiv.symm (𝟙 _)), stdSimplex.objEquiv.symm (𝟙 _)))).trans
          ((σ_naturality_apply (Prestack.simplicialPointsOf.algebra Y) 0 y).trans
            (congrArg ((nerve (SimplicialObject (CommAlgCat.{u} k))).σ 0) hy))
    · exact congrArg (fun v => ((v, stdSimplex.objEquiv.symm (𝟙 _)) :
          (nerve Steps.{u} ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌))
        (InfinityCat.const_app_edge (X := nerve Steps.{u}) (Y := Δ[1]) (nerveEquiv.symm i)
          (stdSimplex.objEquiv.symm (𝟙 _)))

end DerivedGeometry.FurtherTheory

end
