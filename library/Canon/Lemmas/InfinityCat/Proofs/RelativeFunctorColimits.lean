import Canon.Lemmas.InfinityCat.Proofs.RelativeFunctorLocalization
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits

/-!
# Colimits along functors that give the same localization

A cocone under a diagram that inverts a class of arrows extends to the localization at the class.
So along a functor that is a weak equivalence on all levels of the classification diagrams colimit
cocones under such diagrams are kept and reflected, in every quasicategory.

## Main results

* `InfinityCat.LocalizationExistence.LiftsInverting.exists_cocone`
* `InfinityCat.isColimitCocone_whiskerRight_iff_of_chainsMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

/-- A cocone under a diagram that inverts a class of edges extends to the localization. -/
theorem LocalizationExistence.LiftsInverting.exists_cocone {X L E : SSet.{u}} [Quasicategory E]
    {S : X _⦋1⦌ → Prop} {i : X ⟶ L} (hi : LiftsInverting S i) (hi' : InvertsEdges S i)
    {c : X ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
    (hx : ι₁ ≫ c = SSet.const x) (hS : InvertsEdges S (ι₀ ≫ c)) :
    ∃ b : L ⊗ Δ[1] ⟶ E, i ▷ Δ[1] ≫ b = c ∧ ι₁ ≫ b = SSet.const x := by
  have hempty : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => by
    exact z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  obtain ⟨u⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u})) ((ihom L).obj E)
  obtain ⟨g, -, hg⟩ := hi E 0 u (SSet.yonedaEquiv.symm (diagramVertex (ι₀ ≫ c))) (by ext)
    fun k => by
      rw [SSet.yonedaEquiv_symm_zero, const_app_vertex, homOfVertex_diagramVertex_eq]
      exact hS
  let P := (pre i).app E
  have hw : P.app _ (SSet.yonedaEquiv g) = diagramVertex (ι₀ ≫ c) :=
    (SSet.yonedaEquiv_comp g _).symm.trans ((congrArg SSet.yonedaEquiv hg).trans
      (Equiv.apply_symm_apply _ _))
  have hw' : P.app _ (diagramVertex (SSet.const x : L ⟶ E)) = diagramVertex (ι₁ ≫ c) :=
    (pre_app_diagramVertex i _).trans (by rw [comp_const, hx])
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one (SSet.yonedaEquiv g)
    (diagramVertex (SSet.const x : L ⟶ E))
  let e := KanHomotopy.homotopyEdge (SSet.Homotopy.ofCylinder c rfl rfl)
  have huv : σ ≫ P = ∂Δ[1].ι ≫ SSet.yonedaEquiv.symm e.edge := by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun j => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    fin_cases j
    · exact e.tgt_eq.trans (hw'.symm.trans (congrArg (P.app _) hσ₁.symm))
    · exact e.src_eq.trans (hw.symm.trans (congrArg (P.app _) hσ₀.symm))
  obtain ⟨τ, hτ, hτc⟩ := hi E 1 σ _ huv fun k => by
    obtain ⟨z, rfl⟩ := (boundary_ι_app_bijective one_pos).2 k
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app huv (op ⦋0⦌)) z
    refine (congrArg (fun y => InvertsEdges S (homOfVertex y)) h).mp ?_
    change InvertsEdges S (homOfVertex (P.app _ (σ.app _ z)))
    rw [homOfVertex_pre_app_vertex]
    exact fun a ha => isInvertibleEdge_app (homOfVertex (σ.app _ z)) (hi' a ha)
  refine ⟨uncurry τ, ?_, ?_⟩
  · rw [← uncurry_pre_app, hτc]
    exact (congrArg uncurry (Equiv.symm_apply_apply _ _)).trans (uncurry_curry _)
  · have h := ((boundary_ι_comp_eq_iff σ τ).1 hτ) 0
    rw [yonedaEquiv_zero, NatTrans.comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex] at h
    have h' : stdSimplex.δ 0 ≫ τ = SSet.yonedaEquiv.symm (diagramVertex (SSet.const x : L ⟶ E)) :=
      SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply]
        exact (stdSimplex.yonedaEquiv_δ_comp _ _).trans (h.trans hσ₁))
    rw [KanHomotopy.ι₁_eq, Category.assoc, ← uncurry_natural_left, h', diagramVertex,
      Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

variable {D D' : Type u} [SmallCategory D] [SmallCategory D'] {W : MorphismProperty D}
  [W.IsMultiplicative] {W' : MorphismProperty D'} [W'.IsMultiplicative] {j : D ⥤ D'}
  {hj : W ≤ W'.inverseImage j} {V : SSet.{u}} [Quasicategory V]

/-- Along a functor that is a weak equivalence on all levels, a cocone under a diagram that inverts
the class is a colimit cocone if and only if its restriction is one. -/
theorem isColimitCocone_whiskerRight_iff_of_chainsMap
    (hweq : ∀ m, Canon.IsWeakEquivalence ((chainsMap (W := W) (W' := W') j hj).app m))
    {c : nerve D' ⊗ Δ[1] ⟶ V} {x : V _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x)
    (hc : InvertsEdges (nerveEdges W') (ι₀ ≫ c)) :
    IsColimitCocone (nerveMap j ▷ Δ[1] ≫ c) x ↔ IsColimitCocone c x := by
  obtain ⟨L, i, hL, hS, hi⟩ := exists_liftsInverting (nerveEdges W')
  have hi' := isLocalizationAt_of_liftsInverting i hS hi
  obtain ⟨b, rfl, hb⟩ := hi.exists_cocone hS hx hc
  rw [← comp_whiskerRight_assoc,
    FurtherNotions.GluedExcision.isColimitCocone_whiskerRight_iff_of_isLocalizationAt hi' hb,
    FurtherNotions.GluedExcision.isColimitCocone_whiskerRight_iff_of_isLocalizationAt
      (isLocalizationAt_of_chainsMap hweq hi') hb]

end InfinityCat
