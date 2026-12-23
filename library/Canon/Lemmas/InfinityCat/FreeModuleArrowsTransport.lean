import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.InfinityCat.ModuleUnit.PairLifts
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Free arrows into isomorphic left modules

In the restriction of a module along the cut functor, an arrow that differs from a free one by
an invertible map of left modules is free.

See more: Lurie, *Higher algebra*, Proposition 4.2.4.2.

## Main results

* `InfinityCat.IsFreeArrow.of_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)

namespace InfinityCat

variable {V M T : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {v : NDelta.{u} 1 ⊗ T ⟶ commutativeModuleRestriction s}

/-- An arrow of the module that is a free one followed by an invertible map of left modules is
free. -/
theorem IsFreeArrow.of_isInvertibleEdge (h : IsCommutativeModule q s r) [Quasicategory M]
    (hv : v ≫ pullback.snd s NMarked.cut.{u} = fst _ _)
    {x x' : (commutativeModuleRestriction s) _⦋0⦌} {y y' : T _⦋0⦌}
    {e : Edge x (v.app _ (atOrdinal T 0 y))} {e' : Edge x' (v.app _ (atOrdinal T 0 y'))}
    (he : IsFreeArrow (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) v y e)
    (he' : (pullback.snd s NMarked.cut.{u}).app _ e'.edge =
      (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    (φ : Edge y y') (hφ : IsInvertibleEdge φ)
    (hx : (restrictionFst s).app _ x' = (restrictionFst s).app _ x)
    (hc : HomotopyCategory.homMk (e.map (restrictionFst s)).toTruncated ≫
        HomotopyCategory.homMk (((pairEdge (Edge.id (NDelta.pt fun _ => ⦋0⦌)) φ).map v).map
          (restrictionFst s)).toTruncated =
      HomotopyCategory.homMk ((e'.map (restrictionFst s)).ofEq hx rfl).toTruncated) :
    IsFreeArrow (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) v y' e' := by
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨W, ε, π, α, hεs, hεi, hπ, hπb, hα, hl, hf⟩ := he.exists_edges h hv
  let g : ∀ k : (NDelta.{u} 1) _⦋0⦌,
      Edge ((restrictionFst s).app _ (v.app _ (k, y))) ((restrictionFst s).app _ (v.app _ (k, y'))) :=
    fun k => ((pairEdge (Edge.id k) φ).map v).map (restrictionFst s)
  have hgi : ∀ k, IsInvertibleEdge (g k) := fun k =>
    isInvertibleEdge_of_edge_eq (f := φ.map (lift (SSet.const k) (𝟙 T) ≫ v ≫ restrictionFst s))
      (congrArg (fun a => (restrictionFst s).app (op ⦋1⦌) (v.app (op ⦋1⦌) a))
        (Prod.ext ((SSet.const_app_one_eq_σ k φ.edge).trans (Edge.id_edge k).symm) rfl))
      (hφ.map _)
  have hsnd : ∀ {n : ℕ} (z : (NDelta.{u} 1 ⊗ T) _⦋n⦌),
      (pullback.snd s NMarked.cut.{u}).app _ (v.app _ z) = z.1 := fun z =>
    congrArg (fun ψ : NDelta.{u} 1 ⊗ T ⟶ NDelta.{u} 1 => ψ.app _ z) hv
  have hgs : ∀ k, s.app _ (g k).edge =
      (NMarked Unit).σ 0 (s.app _ ((restrictionFst s).app _ (v.app _ (k, y)))) := fun k => by
    refine (restriction_condition _).trans ((congrArg (NMarked.cut.{u}.app _) (hsnd _)).trans ?_)
    refine ((congrArg (NMarked.cut.{u}.app _) (Edge.id_edge k)).trans
      (σ_naturality_apply _ 0 k)).trans (congrArg _ ?_)
    exact ((restriction_condition _).trans (congrArg (NMarked.cut.{u}.app _) (hsnd (k, y)))).symm
  let k₁ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋1⦌
  let k₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  obtain ⟨ε', hε'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε.toTruncated ≫
    HomotopyCategory.homMk (g k₁).toTruncated)
  obtain ⟨α', hα'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk α.toTruncated ≫
    HomotopyCategory.homMk (g k₀).toTruncated)
  let π' : Edge W ((restrictionFst s).app _ x') := π.ofEq rfl hx.symm
  refine isFreeArrow_of_edges h hv he' ε' π' α' ?_ ?_ ?_ hπb ?_ ?_ ?_
  · exact ((app_edge_eq_of_degenerate s hε'.symm).1 (hgs _)).trans hεs
  · refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    have j₁ := (isInvertibleEdge_iff_isIso_class _).1 hεi
    have j₂ := (isInvertibleEdge_iff_isIso_class _).1 ((hgi k₁).map r)
    have hr : (HomotopyAction.toBaseHo r).map (HomotopyCategory.homMk ε'.toTruncated) =
        HomotopyCategory.homMk (ε.map r).toTruncated ≫
          HomotopyCategory.homMk ((g k₁).map r).toTruncated :=
      (congrArg (HomotopyAction.toBaseHo r).map hε').trans (Functor.map_comp _ _ _)
    change IsIso ((HomotopyAction.toBaseHo r).map (HomotopyCategory.homMk ε'.toTruncated))
    rw [hr]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ j₁ j₂
  · exact hπ
  · exact IsCoCartesianEdge.comp_of_homMk_eq hs hα'.symm hα
      (isCoCartesianEdge_of_isInvertibleEdge hs _ ((isInvertibleEdge_iff_edge _).1 (hgi _)))
  · rw [hε', Category.assoc]
    refine (congrArg (_ ≫ ·) (homMk_square (v ≫ restrictionFst s)
      (NDelta.lastVertexEdge 1) φ).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) hc).trans (homMk_comp_eq_of_edge_eq rfl rfl rfl rfl rfl)
  · rw [hε', hα', Category.assoc]
    refine (congrArg (_ ≫ ·) (homMk_square (v ≫ restrictionFst s)
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) φ).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hf)

end InfinityCat
