import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeHomotopy
import Canon.Lemmas.InfinityCat.SectionKan.FreeInitial
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionKan.Sections
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Components of maps of sections

An edge of sections that is degenerate on the index category of a cone whose images at both ends
are colimit cones over `p` is invertible at the apex.  The reflection of a stage to its end moves
a section along its values at the maps to time `1`.

## Main results

* `InfinityCat.SectionKan.isInvertibleEdge_evalVertex_apex`
* `InfinityCat.SectionKan.evalVertex_stageReflection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SectionKan

variable {X : SSet.{u}}

/-- **An edge of sections that is degenerate below a colimit cone is invertible at its apex**
when it runs between colimit cones. -/
theorem isInvertibleEdge_evalVertex_apex {D L K : Type u} [Category.{0} D] [Category.{0} L]
    [Category.{0} K] {p : X ⟶ nerve D} (hp : IsCoCartesianFibration p)
    (Γ : Join K (Fin 1) ⥤ L) {u : nerve L ⟶ nerve D}
    {Z : ((ihom (nerve L)).obj X).Subcomplex} (hZ : Z ≤ sections p u)
    {x y : (Z : SSet.{u}) _⦋0⦌} (ε : Edge x y)
    (hx : NerveCone.IsColimitOver p (nerveMap Γ ≫ (homVertexEquiv _ X).symm x.1))
    (hy : NerveCone.IsColimitOver p (nerveMap Γ ≫ (homVertexEquiv _ X).symm y.1))
    (hdeg : ∀ k : K, ∃ x₀ : X _⦋0⦌, (evalVertex X (nerveEquiv.symm (Γ.obj (.left k)) :
      (nerve L) _⦋0⦌)).app _ ε.edge.1 = (Edge.id x₀).edge) :
    X.IsInvertibleEdge ((evalVertex X (nerveEquiv.symm (Γ.obj (.right 0)) :
      (nerve L) _⦋0⦌)).app _ ε.edge.1) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  let e := SSet.yonedaEquiv.symm ε.edge ≫ Z.ι
  let H : nerve L ⊗ Δ[1] ⟶ X := MonoidalClosed.uncurry e
  have hend : ∀ v, SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H) =
      (evalVertex X v).app _ ε.edge.1 := fun v ↦ by
    rw [← comp_evalVertex, Category.assoc, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl
  have h₀ : ι₀ ≫ H = (homVertexEquiv _ X).symm x.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry e (stdSimplex.obj₀Equiv.symm 0)).symm.trans
      (congrArg (homVertexEquiv _ X).symm (congrArg Subtype.val
        ((SSet.yonedaEquiv_symm_app_vertex_zero ε.edge).trans ε.src_eq)))
  have h₁ : ι₁ ≫ H = (homVertexEquiv _ X).symm y.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry e (stdSimplex.obj₀Equiv.symm 1)).symm.trans
      (congrArg (homVertexEquiv _ X).symm (congrArg Subtype.val
        ((SSet.yonedaEquiv_symm_app_vertex_one ε.edge).trans ε.tgt_eq)))
  have hapex := NerveCone.isCoCartesianEdge_component_apex hp Γ H (h₀.symm ▸ hx) (h₁.symm ▸ hy)
    fun k ↦ by
      obtain ⟨x₀, hx₀⟩ := hdeg k
      refine (congrArg (IsCoCartesianEdge p) ((hend _).trans hx₀)).mpr ?_
      exact isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId x₀).ofEq rfl⟩
  let o : (nerve L) _⦋0⦌ := nerveEquiv.symm (Γ.obj (.right 0))
  let val : (Z : SSet.{u}) ⟶ (fibre p (u.app _ o) : SSet.{u}) :=
    Subcomplex.lift (Z.ι ≫ evalVertex X o) (range_evalVertex_le p u o hZ)
  have h := Straightening.isInvertibleEdge_fibre hp (val.app _ ε.edge)
    ((congrArg (IsCoCartesianEdge p) (hend o)).mp hapex)
  exact (isInvertibleEdge_iff_edge _).1 (h.map (fibre p (u.app _ o)).ι)

variable {B : Type u} [Category.{0} B] {O : B → Prop} {W : MorphismProperty B}
  [W.IsMultiplicative]

/-- The reflection to time `1` moves a section along its values at the maps to time `1`. -/
theorem evalVertex_stageReflection {Z : ((ihom (nerve (Stage O W))).obj X).Subcomplex}
    (T : (Z : SSet.{u}) ⊗ Δ[1] ⟶ Z)
    (hT : MonoidalClosed.uncurry (T ≫ Z.ι) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
          HigherCat.nerveHomotopyMap (Stage.toTop O W)) (snd _ _ ≫ fst _ _) ≫
        MonoidalClosed.uncurry Z.ι)
    (m : (Z : SSet.{u}) _⦋0⦌) (a : Stage O W) :
    (T ≫ Z.ι ≫ evalVertex X (nerveEquiv.symm a : (nerve (Stage O W)) _⦋0⦌)).app (op ⦋1⦌)
        (((Z : SSet.{u}).σ 0 m, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) :
          ((Z : SSet.{u}) ⊗ Δ[1]) _⦋1⦌) =
      ((homVertexEquiv _ X).symm m.1).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Stage.toTop O W).app a)) := by
  refine (congrArg (fun φ : (Z : SSet.{u}) ⊗ Δ[1] ⟶ X ↦ φ.app (op ⦋1⦌) _)
    ((Category.assoc _ _ _).symm.trans ((comp_evalVertex (T ≫ Z.ι) _).trans
      (congrArg (_ ≫ ·) hT)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ : nerve (Stage O W) ⟶ X ↦ φ.app (op ⦋1⦌) _)
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry Z.ι m)).symm
  refine congrArg ((MonoidalClosed.uncurry Z.ι).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm)
    exact (congrArg ((Stage.toTop O W).app a ≫ ·)
      ((Stage.proj O W ⋙ Stage.top O W).map_id a)).trans (Category.comp_id _)
  · exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ (Z : SSet.{u}).map ψ.op m)
      (Subsingleton.elim _ _)

end InfinityCat.SectionKan
