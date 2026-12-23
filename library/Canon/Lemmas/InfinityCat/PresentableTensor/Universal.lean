import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.PresentableTensor.Bilinear

/-!
# Universal maps of two variables from generating parts

A map `i : J ⟶ C` generates `C` when, for every cocomplete target, the colimit preserving maps
out of `C` are determined on `J`.  Let `i` and `i'` generate `C` and `D` and let `k : J ⊗ J' ⟶ T`
generate `T`.  If for every cocomplete target the maps on `J ⊗ J'` that extend along `k` are
those that extend to maps `C ⊗ D ⟶ E` preserving colimits in each variable, then there is a map
`b : C ⊗ D ⟶ T` of that kind through which all others factor uniquely: restriction along `b` is
an equivalence of the quasicategories of such maps.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17.

## Main definitions

* `InfinityCat.IsGenerating i`: colimit preserving maps to cocomplete targets are determined on
  the source of `i`.

## Main results

* `InfinityCat.hasColimitsOfShape_fullSubcomplex`: full parts closed under colimits have them.
* `InfinityCat.exists_universal_separatelyCocontinuous`: the universal map.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {C D E J J' K T X : SSet.{u}}

/-- A full part closed under the colimits of a shape has the colimits of that shape. -/
theorem hasColimitsOfShape_fullSubcomplex (hX : HasColimitsOfShape K X) {P : Set (X _⦋0⦌)}
    (hP : ∀ (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), IsColimitCocone h x →
      (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P) :
    HasColimitsOfShape K (fullSubcomplex X P : SSet.{u}) := by
  intro q
  obtain ⟨c, y, hc₀, hc⟩ := hX (q ≫ (fullSubcomplex X P).ι)
  have hq : ∀ k, (ι₀ ≫ c).app _ k ∈ P := fun k => hc₀ ▸
    (vertex_mem_fullSubcomplex_iff _).1 (q.app _ k).2
  have hy : y ∈ P := hP c y hc hq
  have hcP : ∀ z : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌, c.app _ z ∈ P := by
    rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact hq k
    · exact ((congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) k) hc.1).trans
        (SSet.const_app_vertex _ _)).symm ▸ hy
  refine ⟨Subcomplex.lift c (range_le_fullSubcomplex c hcP),
    ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, ?_,
    isColimitCocone_of_comp_fullSubcomplex_ι _ _ hc⟩
  rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι, hc₀]

/-- The map `i : J ⟶ C` generates `C` when for every cocomplete quasicategory `E` the colimit
preserving maps `C ⟶ E` are determined on `J`. -/
def IsGenerating (i : J ⟶ C) : Prop :=
  ∀ (E : SSet.{u}) [Quasicategory E],
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      IsDeterminedOn i (cocontinuousMaps.{w} C E)

variable [Quasicategory C] [Quasicategory D]

/-- Maps preserving colimits in each variable are determined on products of generating parts. -/
theorem IsGenerating.isDeterminedOn_tensor {i : J ⟶ C} {i' : J' ⟶ D} (hi : IsGenerating.{w} i)
    (hi' : IsGenerating.{w} i') (E : SSet.{u}) [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsDeterminedOn (i ⊗ₘ i') (separatelyCocontinuousMaps.{w} C D E) :=
  isDeterminedOn_separatelyCocontinuousMaps hE i i' (hi' E hE) (hi _ fun K hK =>
    hasColimitsOfShape_fullSubcomplex (hasColimitsOfShape_functors (hE K hK))
      (cocontinuousMaps_closed hE K hK))

omit [Quasicategory C] [Quasicategory D] in
/-- A map that preserves colimits in each variable, followed by a colimit preserving map,
preserves them. -/
theorem separatelyCocontinuousMaps_comp {G : C ⊗ D ⟶ T} {H : T ⟶ E}
    (hG : diagramVertex G ∈ separatelyCocontinuousMaps.{w} C D T)
    (hH : PreservesSmallColimits.{w} H) :
    diagramVertex (G ≫ H) ∈ separatelyCocontinuousMaps.{w} C D E := by
  simp only [separatelyCocontinuousMaps, Set.mem_ofPred_eq,
    SSet.homOfVertex_diagramVertex_eq] at hG ⊢
  exact ⟨fun d => Category.assoc (lift (𝟙 C) (SSet.const d)) G H ▸
      PresentableObj.preservesSmallColimits_comp (hG.1 d) hH,
    fun c => Category.assoc (lift (SSet.const c) (𝟙 D)) G H ▸
      PresentableObj.preservesSmallColimits_comp (hG.2 c) hH⟩

/-- **The universal map of two variables.**  If `k : J ⊗ J' ⟶ T` generates `T` and has the same
extendable maps as the separately colimit preserving maps out of `C ⊗ D`, some map
`b : C ⊗ D ⟶ T` preserving colimits in each variable restricts to `k`, and restriction along it
is an equivalence for every cocomplete target. -/
theorem exists_universal_separatelyCocontinuous [Quasicategory T] {i : J ⟶ C} {i' : J' ⟶ D}
    {k : J ⊗ J' ⟶ T} (hi : IsGenerating.{w} i) (hi' : IsGenerating.{w} i')
    (hk : IsGenerating.{w} k)
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        extendableMaps k (cocontinuousMaps.{w} T E) =
          extendableMaps (i ⊗ₘ i') (separatelyCocontinuousMaps.{w} C D E)) :
    ∃ b : C ⊗ D ⟶ T, diagramVertex b ∈ separatelyCocontinuousMaps.{w} C D T ∧
      NatEquiv k ((i ⊗ₘ i') ≫ b) ∧
      ∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∃ r : (fullSubcomplex _ (cocontinuousMaps.{w} T E) : SSet.{u}) ⟶
            (fullSubcomplex _ (separatelyCocontinuousMaps.{w} C D E) : SSet.{u}),
          r ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (pre b).app E ∧
            IsEquivalence r := by
  have hmem : diagramVertex k ∈ extendableMaps k (cocontinuousMaps.{w} T T) := by
    refine mem_extendableMaps_iff.2 ⟨diagramVertex (𝟙 T), ?_, ?_⟩
    · simp only [cocontinuousMaps, Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]
      exact PresentableObj.preservesSmallColimits_id T
    · rw [SSet.homOfVertex_diagramVertex_eq, SSet.homOfVertex_diagramVertex_eq, Category.comp_id]
      exact ⟨Iso.refl _⟩
  rw [hext T hT] at hmem
  obtain ⟨x, hx, hxk⟩ := mem_extendableMaps_iff.1 hmem
  rw [SSet.homOfVertex_diagramVertex_eq] at hxk
  refine ⟨homOfVertex x, (SSet.diagramVertex_homOfVertex_eq x).symm ▸ hx, natEquiv_symm hxk,
    fun E _ hE => ?_⟩
  refine IsDeterminedOn.exists_isEquivalence_restriction (natEquiv_symm hxk) (hk E hE)
    (hi.isDeterminedOn_tensor hi' E hE) (fun y hy => ?_) (hext E hE).ge
  rw [← SSet.diagramVertex_homOfVertex_eq y, SSet.pre_app_diagramVertex]
  exact separatelyCocontinuousMaps_comp ((SSet.diagramVertex_homOfVertex_eq x).symm ▸ hx) hy

end InfinityCat
