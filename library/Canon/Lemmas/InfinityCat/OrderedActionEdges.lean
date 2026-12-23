import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OrderedActionModules
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues

/-!
# Edges between the modules of an ordered monoid

For algebras `a ≤ b` and modules `x ≤ y` over them, the modules of `x` and of `y` are joined by
an edge in the infinity-category of all modules, and a map into that infinity-category is
determined by its values on vertices.

## Main results

* `InfinityCat.OrderedAction.hom_ext_over`: maps to ordered elements over the base agreeing on
  vertices are equal.
* `InfinityCat.OrderedAction.modules_hom_ext`: maps into the modules agreeing on vertices are
  equal.
* `InfinityCat.OrderedAction.moduleEdgeMap`: the edge from the module of `x` to that of `y`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace OrderedAction

open MonoidBar

section Elements

variable {B : Type u} [Category.{0} B] {F : B ⥤ PartOrd.{u}} {Y : SSet.{u}}

/-- Maps to the nerve of ordered elements with the same composite to the base that agree on
vertices are equal. -/
theorem hom_ext_over {φ φ' : Y ⟶ nerve (OrderedElements F)}
    (hπ : φ ≫ nerveMap (OrderedElements.π F) = φ' ≫ nerveMap (OrderedElements.π F))
    (h : ∀ y : Y _⦋0⦌, φ.app (op ⦋0⦌) y = φ'.app (op ⦋0⦌) y) : φ = φ' := by
  ext Δ σ
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ d => ?_
  have hσ : φ.app (op ⦋d⦌) σ ⋙ OrderedElements.π F = φ'.app (op ⦋d⦌) σ ⋙ OrderedElements.π F :=
    congrFun (congrArg (fun ψ : Y ⟶ nerve B => ⇑(ψ.app (op ⦋d⦌))) hπ) σ
  have hobj : ∀ i, (φ.app (op ⦋d⦌) σ).obj i = (φ'.app (op ⦋d⦌) σ).obj i := fun i =>
    congrArg (fun s : ComposableArrows (OrderedElements F) 0 => s.obj 0)
      ((NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ).symm.trans
        ((h _).trans (NatTrans.naturality_apply φ' (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ)))
  refine CategoryTheory.Functor.ext hobj fun i j f => (OrderedElements.π F).map_injective ?_
  have hm := Functor.congr_hom hσ f
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  exact hm

end Elements

variable {G X : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- Maps into the modules that agree on vertices are equal. -/
theorem modules_hom_ext {Y : SSet.{u}}
    {g g' : Y ⟶ (leftModules (orderedBarProj G) (proj G X) : SSet.{u})}
    (h : ∀ y : Y _⦋0⦌, g.app (op ⦋0⦌) y = g'.app (op ⦋0⦌) y) : g = g' := by
  let S := leftModules (orderedBarProj G) (proj G X)
  refine (cancel_mono S.ι).1 (MonoidalClosed.uncurry_injective (hom_ext_over ?_ fun z => ?_))
  · have hle : ∀ k : Y ⟶ (S : SSet.{u}),
        (k ≫ S.ι) ≫ (ihom (NDelta.{u} 1)).map (proj G X ≫ orderedBarProj G) =
          SSet.const (homVertexEquiv _ _ (𝟙 (NDelta.{u} 1))) := fun k => by
      have hS : S ≤ fibre ((ihom (NDelta.{u} 1)).map (proj G X ≫ orderedBarProj G))
          (homVertexEquiv _ _ (𝟙 (NDelta.{u} 1))) := inf_le_left
      rw [← Subcomplex.homOfLE_ι hS, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
        comp_const]
    refine (MonoidalClosed.uncurry_natural_right (g ≫ S.ι)
      (proj G X ≫ orderedBarProj G)).symm.trans (Eq.trans ?_
        (MonoidalClosed.uncurry_natural_right (g' ≫ S.ι) (proj G X ≫ orderedBarProj G)))
    exact congrArg MonoidalClosed.uncurry ((hle g).trans (hle g').symm)
  · obtain ⟨n, y⟩ := z
    have hv : ∀ k : Y ⟶ (ihom (NDelta.{u} 1)).obj (nerve (OrderedElements (actFunctor G X))),
        (MonoidalClosed.uncurry k).app (op ⦋0⦌) (n, y) =
          ((homVertexEquiv _ _).symm (k.app (op ⦋0⦌) y)).app (op ⦋0⦌) n := fun k => by
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg ((MonoidalClosed.uncurry k).app (op ⦋0⦌))
        (Prod.ext rfl (const_app_vertex y n).symm)
    refine (hv _).trans (Eq.trans ?_ (hv _).symm)
    exact congrArg (fun v => ((homVertexEquiv _ _).symm (S.ι.app (op ⦋0⦌) v)).app (op ⦋0⦌) n) (h y)

variable {a b : G} {x y : X} (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (hx : a • x ≤ x)
  (h₁' : 1 ≤ b) (h₂' : b * b ≤ b) (hy : b • y ≤ y)

/-- The transformation between the module functors of `x ≤ y` over `a ≤ b`. -/
def moduleTrans (hab : a ≤ b) (hxy : x ≤ y) :
    moduleFunctor a h₁ h₂ x hx ⟶ moduleFunctor b h₁' h₂' y hy where
  app c := ⟨𝟙 c, by
    refine le_trans (le_of_eq (actMap_id (G := G) (X := X) _)) ?_
    exact ⟨fun _ => hab, hxy⟩⟩
  naturality c c' f := Subtype.ext ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The transformation lies over the identity of the base. -/
theorem nerveHomotopy_moduleTrans_comp (hab : a ≤ b) (hxy : x ≤ y) :
    nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy) ≫
        nerveMap (OrderedElements.π (actFunctor G X)) =
      fst (nerve (DeltaN.{u} 1)ᵒᵖ) Δ[1] := by
  have hT : transformationFunctor (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy) ⋙
      OrderedElements.π (actFunctor G X) = CategoryTheory.Prod.snd (Fin 2) (DeltaN.{u} 1)ᵒᵖ := by
    refine CategoryTheory.Functor.hext (fun ⟨i, c⟩ => ?_) (fun ⟨i, c⟩ ⟨j, d⟩ f => ?_)
    · fin_cases i <;> rfl
    · obtain ⟨f₁, f₂⟩ := f
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (Category.id_comp f₂)
      · exact heq_of_eq (Category.id_comp f₂)
      · exact absurd (Fin.le_def.1 f₁.le) (Nat.not_succ_le_zero 0)
      · exact heq_of_eq (Category.id_comp f₂)
  ext Δ σ
  exact congrArg (fun T => (SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod'
    σ.1 ⋙ T) hT

/-- The transpose of a first projection is constant at the identity. -/
theorem curry_fst {N K : SSet.{u}} :
    MonoidalClosed.curry (fst N K) = SSet.const (homVertexEquiv N N (𝟙 N)) := by
  have h : (fst N Δ[0] : N ⊗ Δ[0] ⟶ N) ≫ 𝟙 N = fst N Δ[0] := Category.comp_id _
  rw [homVertexEquiv_eq_yonedaEquiv, h]
  have e : fst N K = N ◁ (stdSimplex.isTerminalObj₀.from K) ≫ fst N Δ[0] :=
    (whiskerLeft_fst _ _).symm
  rw [e, MonoidalClosed.curry_natural_left]
  have hc : MonoidalClosed.curry (fst N Δ[0]) =
      SSet.const (yonedaEquiv (MonoidalClosed.curry (fst N Δ[0]))) :=
    yonedaEquiv.injective (yonedaEquiv_const _).symm
  conv_lhs => rw [hc]
  rw [comp_const]

/-- The values on vertices of a transpose. -/
theorem homVertexEquiv_symm_curry {N K T : SSet.{u}} (P : N ⊗ K ⟶ T) (z : K _⦋0⦌) :
    (homVertexEquiv N T).symm ((MonoidalClosed.curry P).app (op ⦋0⦌) z) =
      lift (𝟙 N) (SSet.const z) ≫ P := by
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]

/-- The map from the interval into the modules from the module of `x` to that of `y`. -/
noncomputable def moduleEdgeMap (hab : a ≤ b) (hxy : x ≤ y) :
    (Δ[1] : SSet.{u}) ⟶ (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry (nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy)))
    (le_inf
      (range_le_fibre _ _ _ ((MonoidalClosed.curry_natural_right
          (nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy))
          (proj G X ≫ orderedBarProj G)).symm.trans
        ((congrArg MonoidalClosed.curry
          (nerveHomotopy_moduleTrans_comp h₁ h₂ hx h₁' h₂' hy hab hxy)).trans curry_fst)))
      (range_le_fullSubcomplex _ fun v => by
        refine (congrArg (IsLeftModule (orderedBarProj G) (proj G X))
          (homVertexEquiv_symm_curry
            (nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy)) v)).mpr ?_
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        fin_cases i
        · exact (congrArg (IsLeftModule (orderedBarProj G) (proj G X))
            (ι₀_nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy))).mpr
              (isLeftModule_moduleFunctor a h₁ h₂ x hx)
        · exact (congrArg (IsLeftModule (orderedBarProj G) (proj G X))
            (ι₁_nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy))).mpr
              (isLeftModule_moduleFunctor b h₁' h₂' y hy)))

/-- The edge starts at the module of `x`. -/
theorem moduleEdgeMap_zero (hab : a ≤ b) (hxy : x ≤ y) :
    (moduleEdgeMap h₁ h₂ hx h₁' h₂' hy hab hxy).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      moduleVertex a h₁ h₂ x hx := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  refine (homVertexEquiv_symm_curry
    (nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy)) _).trans ?_
  exact (ι₀_nerveHomotopy _).trans ((homVertexEquiv _ _).symm_apply_apply _).symm

/-- The edge ends at the module of `y`. -/
theorem moduleEdgeMap_one (hab : a ≤ b) (hxy : x ≤ y) :
    (moduleEdgeMap h₁ h₂ hx h₁' h₂' hy hab hxy).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      moduleVertex b h₁' h₂' y hy := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  refine (homVertexEquiv_symm_curry
    (nerveHomotopy (moduleTrans h₁ h₂ hx h₁' h₂' hy hab hxy)) _).trans ?_
  exact (ι₁_nerveHomotopy _).trans ((homVertexEquiv _ _).symm_apply_apply _).symm

end OrderedAction

end InfinityCat
