import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.Descent.RightDescent
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunction
import Canon.Lemmas.InfinityCat.RelativeNerveCone
import Canon.Lemmas.InfinityCat.RelativeNerveConeValue

/-!
# Right adjoints of cones on relative nerves

A cone `α_i : C ⟶ G i` on a diagram of quasicategories gives a map over the indices from `C × N I`
to the relative nerve of `G`.  It preserves coCartesian edges, so it has a right adjoint over the
indices as soon as every `α_i` has a right adjoint (Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `InfinityCat.isCoCartesianFibration_snd`, `InfinityCat.isInvertibleEdge_fst_of_isCoCartesianEdge`:
  the constant family is coCartesian, and its coCartesian edges are the invertible ones.
* `InfinityCat.exists_adjunction_relativeNerveCone`: the right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open Export (RelativeNerveSimplex relativeNerve)
open Monadicity

variable {I : Type u} [SmallCategory I] {G : I ⥤ SSet.{u}} {C : SSet.{u}} [Quasicategory C]

/-- An edge of a product whose first component is invertible is coCartesian for the second
projection. -/
theorem isCoCartesianEdge_snd_of_invertible {S : SSet.{u}} {e : (C ⊗ S : SSet.{u}) _⦋1⦌}
    (he : C.IsInvertibleEdge e.1) : IsCoCartesianEdge (snd C S) e := by
  intro n σ₀ τ h hd
  obtain ⟨σ, hσ, -⟩ := isCoCartesianEdge_of_invertible he n (σ₀ ≫ fst C S)
    (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (congrArg Prod.fst hd)
  refine ⟨lift σ τ, ?_, lift_snd _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hσ]
  · rw [Category.assoc, lift_snd, h]

/-- The constant family over a simplicial set is a coCartesian fibration. -/
theorem isCoCartesianFibration_snd (C S : SSet.{u}) [Quasicategory C] :
    IsCoCartesianFibration (snd C S) := by
  refine ⟨innerFibration_snd C S, fun x f hf => ⟨(C.σ 0 x.1, f), ?_, rfl, ?_⟩⟩
  · exact Prod.ext (δ_comp_σ_succ_apply (i := 0) x.1) hf
  · obtain ⟨J⟩ : C.IsInvertibleEdge (C.σ 0 x.1) := ⟨(Edge.InvStruct.invStructId x.1).ofEq rfl⟩
    exact isCoCartesianEdge_snd_of_invertible ⟨J⟩

/-- The coCartesian edges of a constant family have invertible first component. -/
theorem isInvertibleEdge_fst_of_isCoCartesianEdge {S : SSet.{u}} {e : (C ⊗ S : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (snd C S) e) : C.IsInvertibleEdge e.1 := by
  have := HomInitial.quasicategory_point.{u}
  have h : IsCoCartesianEdge (stdSimplex.isTerminalObj₀.from C) e.1 := fun n σ₀ τ _ hd => by
    let ρ : ⦋n + 2⦌ ⟶ ⦋1⦌ := SimplexCategory.mkHom
      ⟨fun i => if i = 0 then 0 else 1, fun i j hij => by
        dsimp only
        split_ifs with hi hj
        · exact le_rfl
        · exact Fin.zero_le _
        · subst j
          exact absurd (Fin.le_zero_iff.1 hij) hi
        · exact le_rfl⟩
    obtain ⟨σ, hσ, -⟩ := he n (lift σ₀ (Λ[n + 2, 0].ι ≫ SSet.stdSimplex.map ρ ≫
        SSet.yonedaEquiv.symm e.2))
      (SSet.stdSimplex.map ρ ≫ SSet.yonedaEquiv.symm e.2) (lift_snd _ _) (Prod.ext hd (by
        change S.map (stdSimplex.objEquiv
          ((SSet.stdSimplex.map ρ).app _ (hornInitialEdge.{u} n).1)).op e.2 = e.2
        rw [show stdSimplex.objEquiv ((SSet.stdSimplex.map ρ).app _ (hornInitialEdge.{u} n).1) =
          𝟙 ⦋1⦌ from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
            fin_cases i <;> rfl)), op_id, Functor.map_id_apply]))
    exact ⟨σ ≫ fst C S, by rw [reassoc_of% hσ, lift_fst],
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact h.isInvertibleEdge_of_base ((quasicategory_iff_of_isTerminal
    (stdSimplex.isTerminalObj₀.from C) stdSimplex.isTerminalObj₀).1 inferInstance) (Edge.mk' e.1)
    ⟨(Edge.InvStruct.invStructId (stdSimplex.obj₀Equiv.symm 0)).ofEq
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))⟩

/-- The map of a cone preserves coCartesian edges. -/
theorem isCoCartesianEdge_relativeNerveCone (hG : ∀ i, Quasicategory (G.obj i))
    (α : (Functor.const I).obj C ⟶ G) {e : (C ⊗ nerve I : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (snd C (nerve I)) e) :
    IsCoCartesianEdge (relativeNerve.proj G) ((relativeNerveCone α).app _ e) := by
  refine isCoCartesianEdge_proj hG _ ?_
  obtain ⟨J⟩ := isInvertibleEdge_fst_of_isCoCartesianEdge he
  refine SSet.JoyalHorn.nonempty_invStruct_of_edge_eq ?_
    ⟨J.map (α.app ((show ComposableArrows I 1 from e.2).obj (Fin.last 1)))⟩
  change (α.app _).app _ e.1 = (G.map (𝟙 _)).app _ ((α.app _).app _ (C.map (𝟙 _) e.1))
  rw [G.map_id, Functor.map_id_apply]
  rfl

/-- **The right adjoint of a cone**, over the indices. -/
theorem exists_adjunction_relativeNerveCone (hG : ∀ i, Quasicategory (G.obj i))
    (α : (Functor.const I).obj C ⟶ G) [Quasicategory (C ⊗ nerve I : SSet.{u})]
    [Quasicategory (relativeNerve G)]
    (hα : ∀ i, ∃ g : (⟨G.obj i, hG i⟩ : SSet.QCat.{u}) ⟶ ⟨C, inferInstance⟩,
      Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (α.app i) : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨G.obj i, hG i⟩)
        g)) :
    ∃ (g : (⟨relativeNerve G, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨C ⊗ nerve I, inferInstance⟩)
      (_ : g.hom ≫ snd C (nerve I) = relativeNerve.proj G)
      (adj : InfinityCat.Adjunction (ObjectProperty.homMk (relativeNerveCone α)) g),
      adj.unit ≫ snd C (nerve I) = fst _ _ ≫ snd C (nerve I) ∧
        adj.counit ≫ relativeNerve.proj G = fst _ _ ≫ relativeNerve.proj G := by
  let F : (⟨C ⊗ nerve I, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨relativeNerve G, inferInstance⟩ :=
    ObjectProperty.homMk (relativeNerveCone α)
  have hF : F.hom ≫ relativeNerve.proj G = snd C (nerve I) := relativeNerveCone_proj α
  have hproj : IsCoCartesianFibration (relativeNerve.proj G) :=
    Category.comp_id (relativeNerve.proj G) ▸ isCoCartesianFibration_proj_comp (F := G) hG (𝟙 _)
  obtain ⟨g, hg, adj, hu, hc, -⟩ := exists_adjunction_of_fibres F hF
    (isCoCartesianFibration_snd C (nerve I)) hproj
    (fun e he => isCoCartesianEdge_relativeNerveCone hG α he) (by
    intro s
    obtain ⟨i, rfl⟩ : ∃ i, objVertex i = s :=
      ⟨nerveEquiv s, nerveEquiv.symm_apply_apply s⟩
    let vG : G.obj i ≅ (fibre (relativeNerve.proj G) (objVertex i) : SSet.{u}) :=
      fibreValueIso G (𝟙 _) i
    let vC : C ≅ (fibre (snd C (nerve I)) (objVertex i) : SSet.{u}) :=
      { hom := Subcomplex.lift (lift (𝟙 C) (SSet.const (objVertex i)))
          (range_le_fibre _ _ _ (lift_snd _ _))
        inv := (fibre (snd C (nerve I)) (objVertex i)).ι ≫ fst C (nerve I)
        hom_inv_id := by rw [Subcomplex.lift_ι_assoc, lift_fst]
        inv_hom_id := by
          rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, Subcomplex.lift_ι,
            Category.id_comp]
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · simp
          · simp [fibre_ι_comp, comp_const] }
    have := innerFibration_snd C (nerve I)
    have := hproj.1
    have hqC := quasicategory_fibre (snd C (nerve I)) (objVertex i)
    have hqG := quasicategory_fibre (relativeNerve.proj G) (objVertex i)
    obtain ⟨r, ⟨a⟩⟩ := hα i
    let QC : SSet.QCat.{u} := ⟨C, inferInstance⟩
    let QG : SSet.QCat.{u} := ⟨G.obj i, hG i⟩
    let FC : SSet.QCat.{u} := ⟨(fibre (snd C (nerve I)) (objVertex i) : SSet.{u}), hqC⟩
    let FG : SSet.QCat.{u} := ⟨(fibre (relativeNerve.proj G) (objVertex i) : SSet.{u}), hqG⟩
    let iC : FC ⟶ QC := ObjectProperty.homMk vC.inv
    let iC' : QC ⟶ FC := ObjectProperty.homMk vC.hom
    let iG : QG ⟶ FG := ObjectProperty.homMk vG.hom
    let iG' : FG ⟶ QG := ObjectProperty.homMk vG.inv
    obtain ⟨a₁⟩ := InfinityCat.Adjunction.nonempty_comp
      (InfinityCat.Adjunction.ofIso iC iC' vC.inv_hom_id vC.hom_inv_id) a
    obtain ⟨a₂⟩ := InfinityCat.Adjunction.nonempty_comp a₁
      (InfinityCat.Adjunction.ofIso iG iG' vG.hom_inv_id vG.inv_hom_id)
    have e : (ObjectProperty.homMk (fibreMap F.hom hF (objVertex i)) : FC ⟶ FG) =
        (iC ≫ (ObjectProperty.homMk (α.app i) : QC ⟶ QG)) ≫ iG := by
      refine ObjectProperty.hom_ext _
        ((Iso.cancel_iso_hom_left vC _ _).1 ((cancel_mono (Subcomplex.ι _)).1 ?_))
      change (vC.hom ≫ fibreMap F.hom hF _) ≫ _ = (vC.hom ≫ (vC.inv ≫ α.app i) ≫ vG.hom) ≫ _
      rw [Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
        Category.assoc]
      refine (lift_relativeNerveCone α i).trans ?_
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact congrArg (α.app i ≫ ·) (show valueIncl G i = vG.hom ≫ _ from rfl)
    exact ⟨hqC, hqG, _, ⟨e ▸ a₂⟩⟩)
  exact ⟨g, hg, adj, hu, hc⟩

end InfinityCat
