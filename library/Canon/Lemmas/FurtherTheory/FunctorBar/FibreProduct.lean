import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.FunctorBar.CylinderEdges
import Canon.Lemmas.FurtherTheory.FunctorBar.IntervalEdge
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.RightSelfTensored

/-!
# Every fibre product is a two-sided bar construction

Two maps out of `A` make their targets tensored over `A`, one from the right and one from the left;
their two-sided bar construction is the fibre product of the two over `A`.  Every map `r : M ⟶ A`
arises so, up to a trivial fibration: take the mapping cylinder of `r`, over the edge of `N(Δᵒᵖ)`
from `[1]` to `[0]` that forgets the marked object.  So every fibre product `M ×_A N` is such a bar
construction.

## Main results

* `FurtherTheory.MappingCylinder.exists_rightModuleOfFunctor`,
  `FurtherTheory.MappingCylinder.exists_leftModuleOfFunctor`: every map to `A` is tensored over `A`
  through a map out of `A`.
* `FurtherTheory.MappingCylinder.exists_bar`: every `M ×_A N` is a bar construction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheory.MappingCylinder

/-- The edge of the interval is coCartesian over every edge of `N(Δᵒᵖ)` from `[1]` to `[0]`. -/
theorem isCoCartesianEdge_nDelta {f : (NDelta.{u} 1) _⦋1⦌}
    (h₁ : (NDelta.{u} 1).δ 1 f = NDelta.pt fun _ => ⦋1⦌)
    (h₀ : (NDelta.{u} 1).δ 0 f = NDelta.pt fun _ => ⦋0⦌) :
    IsCoCartesianEdge (yonedaEquiv.symm f) unit := by
  have : (NDelta.{u} 1).IsStrictSegal := inferInstanceAs (nerve (DeltaN.{u} 1)ᵒᵖ).IsStrictSegal
  refine isCoCartesianEdge_interval f (fun e he₁ he₀ => ?_) fun t ht ht' => ?_
  · obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (Edge.mk (X := nerve (DeltaN.{u} 1)ᵒᵖ) e
      (he₁.trans h₀) (he₀.trans h₀))
    have hφ' : φ = 𝟙 _ := Quiver.Hom.unop_inj (funext fun k =>
      SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [h₀]
    exact (congrArg Edge.edge hφ).symm.trans ((congrArg ComposableArrows.mk₁ hφ').trans
      (nerve.σ_zero_nerveEquiv_symm _).symm)
  · let e₀₁ : (nerve (DeltaN.{u} 1)ᵒᵖ).Edge (NDelta.pt fun _ => ⦋1⦌) (NDelta.pt fun _ => ⦋0⦌) :=
      Edge.mk f h₁ h₀
    let e₁₂ : (nerve (DeltaN.{u} 1)ᵒᵖ).Edge (NDelta.pt fun _ => ⦋0⦌) (NDelta.pt fun _ => ⦋1⦌) :=
      Edge.mk ((NDelta.{u} 1).δ 0 t)
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans
          ((congrArg ((NDelta.{u} 1).δ 0) ht).trans h₀))
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm.trans
          ((congrArg ((NDelta.{u} 1).δ 0) ht').trans
            ((δ_comp_σ_self_apply (0 : Fin 1) _).trans h₁)))
    have c : Edge.CompStruct e₀₁ e₁₂ (Edge.id _) := Edge.CompStruct.mk t ht rfl
      (ht'.trans (congrArg _ h₁))
    have hc : ((nerve.homEquiv e₁₂).unop 0 : ⦋1⦌ ⟶ ⦋0⦌) ≫
        ((nerve.homEquiv e₀₁).unop 0 : ⦋0⦌ ⟶ ⦋1⦌) = 𝟙 _ :=
      congrFun (congrArg Quiver.Hom.unop ((nerve.homEquiv_comp c).trans (nerve.homEquiv_id _))) 0
    have h (i : Fin 2) : ((nerve.homEquiv e₀₁).unop 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom 0 = i :=
      (congrArg _ (Subsingleton.elim (α := Fin 1) _ _)).trans
        (congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom i) hc)
    exact absurd ((h 0).symm.trans (h 1)) (zero_ne_one (α := Fin 2))

/-- The edge over `[0]` of a family of edges that forget a marked object goes from `[1]` to
`[0]`. -/
theorem ends_of_marked {μ : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)}
    {a : NDelta.{u} 1 ⟶ NDelta.{u} 1} (h₁ : μ ≫ arrowEnd _ 1 = 𝟙 _) (h₀ : μ ≫ arrowEnd _ 0 = a)
    (ha : a.app _ (NDelta.pt fun _ => ⦋0⦌) = NDelta.pt fun _ => ⦋1⦌) :
    (NDelta.{u} 1).δ 1 (ihomEdge (μ.app _ (NDelta.pt fun _ => ⦋0⦌))) = NDelta.pt (fun _ => ⦋1⦌) ∧
      (NDelta.{u} 1).δ 0 (ihomEdge (μ.app _ (NDelta.pt fun _ => ⦋0⦌))) =
        NDelta.pt fun _ => ⦋0⦌ := by
  constructor
  · rw [ihomEdge_δ_one_eq, ← ha, ← h₀]
    rfl
  · rw [ihomEdge_δ_zero_eq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _

/-- The objects `[1]` and `[0]` of `N(Δᵒᵖ)` are different. -/
theorem pt_one_ne_pt_zero :
    (NDelta.pt fun _ => ⦋1⦌ : (NDelta.{u} 1) _⦋0⦌) ≠ NDelta.pt fun _ => ⦋0⦌ := fun h =>
  one_ne_zero (congrArg (fun X : (DeltaN.{u} 1)ᵒᵖ => (X.unop.shape 0).len)
    (nerveEquiv.symm.injective h))

variable {A M N : SSet.{u}}

/-- **Every map is a right action through a map.**  For every map `r : M ⟶ A` out of a
quasicategory there are `q : B ⟶ N(Δᵒᵖ)` and `f : A ⟶ B` such that `B`, as tensored from the right
over `A` through `f`, is trivially fibred over `M`, over `A`. -/
theorem exists_rightModuleOfFunctor [Quasicategory M] (r : M ⟶ A) :
    ∃ (B : SSet.{u}) (q : B ⟶ NDelta.{u} 1) (f : A ⟶ B) (w : rightModuleOfFunctor q f ⟶ M),
      trivialFibrations w ∧ w ≫ r = rightModuleOfFunctor.toAlgebra q f := by
  obtain ⟨h₁, h₀⟩ := ends_of_marked NDelta.markedFirstArrow_arrowEnd_one.{u}
    NDelta.markedFirstArrow_arrowEnd_zero (nerveMap_app_mk₀ _ _)
  refine ⟨cylinder r, toInterval r ≫ yonedaEquiv.symm _, bottom r, exists_trivialFibration r
    (by rw [h₁, h₀]; exact pt_one_ne_pt_zero) (isCoCartesianEdge_nDelta h₁ h₀) (by rw [h₀]) rfl
      fun k => ⟨fun h => ?_, fun h => rightSelfTensored.range_le k h.1 h.2⟩⟩
  obtain ⟨k', rfl⟩ : ∃ k', k' ≫ (rightSelfTensored _).ι = k := ⟨_, Subcomplex.lift_ι k h⟩
  refine ⟨?_, fun y => rightSelfTensored.isCoCartesianEdge_vertex (k'.app _ y)⟩
  rw [Category.assoc, rightSelfTensored.ι_map]
  simp only [rightSelfTensored.toBase, rightSelfTensored.toOperad, Category.assoc]

/-- **Every map is a left action through a map.**  For every map `l : N ⟶ A` out of a quasicategory
there are `q : C ⟶ N(Δᵒᵖ)` and `g : A ⟶ C` such that `C`, as tensored from the left over `A` through
`g`, is trivially fibred over `N`, over `A`. -/
theorem exists_leftModuleOfFunctor [Quasicategory N] (l : N ⟶ A) :
    ∃ (C : SSet.{u}) (q : C ⟶ NDelta.{u} 1) (g : A ⟶ C) (w : leftModuleOfFunctor q g ⟶ N),
      trivialFibrations w ∧ w ≫ l = leftModuleOfFunctor.toAlgebra q g := by
  obtain ⟨h₁, h₀⟩ := ends_of_marked NDelta.markedArrow_arrowEnd_one.{u}
    NDelta.markedArrow_arrowEnd_zero (nerveMap_app_mk₀ _ _)
  refine ⟨cylinder l, toInterval l ≫ yonedaEquiv.symm _, bottom l, exists_trivialFibration l
    (by rw [h₁, h₀]; exact pt_one_ne_pt_zero) (isCoCartesianEdge_nDelta h₁ h₀) (by rw [h₀]) rfl
      fun k => ⟨fun h => ?_, fun h => selfTensored.range_le k h.1 h.2⟩⟩
  obtain ⟨k', rfl⟩ : ∃ k', k' ≫ (selfTensored _).ι = k := ⟨_, Subcomplex.lift_ι k h⟩
  refine ⟨?_, fun y => selfTensored.isCoCartesianEdge_vertex (k'.app _ y)⟩
  rw [Category.assoc, selfTensored.ι_map]
  simp only [selfTensored.toBase, selfTensored.toOperad, Category.assoc]

/-- **Every fibre product is a two-sided bar construction.**  For all maps `r : M ⟶ A` and
`l : N ⟶ A` out of quasicategories, the two-sided bar construction of some maps out of `A` is
trivially fibred over `M ×_A N`, over `A`. -/
theorem exists_bar [Quasicategory M] [Quasicategory N] (r : M ⟶ A) (l : N ⟶ A) :
    ∃ (B C : SSet.{u}) (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1) (f : A ⟶ B) (g : A ⟶ C)
      (w : pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ⟶
        pullback r l), trivialFibrations w ∧
          w ≫ pullback.fst r l ≫ r = pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra qB f := by
  obtain ⟨B, qB, f, u, hu, hur⟩ := exists_rightModuleOfFunctor r
  obtain ⟨C, qC, g, v, hv, hvl⟩ := exists_leftModuleOfFunctor l
  refine ⟨B, C, qB, qC, f, g, pullback.map _ _ _ _ u v (𝟙 A) (by rw [hur, Category.comp_id])
    (by rw [hvl, Category.comp_id]), ?_, ?_⟩
  · exact MorphismProperty.pullbackMap (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      hu hv hur.symm hvl.symm
  · rw [pullback.lift_fst_assoc, Category.assoc, hur]

end FurtherTheory.MappingCylinder
