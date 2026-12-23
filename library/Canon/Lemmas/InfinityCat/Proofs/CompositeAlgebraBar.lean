import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.EquivalentCones
import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraColimits
import Canon.Lemmas.FurtherNotions.CompositeChains.BarAdjoint
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape

/-!
# Composites of bimodules as colimits of bar constructions, in families

A composite algebra of shape `[2]` consists of two bimodules over a common algebra and their
relative tensor product, the colimit of the two-sided bar construction.  In a family of such
algebras this is natural: the relative tensor products of the members are the colimit of the bar
constructions, as functors on the base of the family.

## Main results

* `InfinityCat.isColimitCocone_of_factorsThrough_barCone`: a single algebra.
* `InfinityCat.exists_barCocone`: a family of algebras.
* `InfinityCat.exists_barCocone_composites`: the family of all composite algebras of shape `[2]`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open ComparisonTheorems.CompositeAlgebra FurtherNotions.CompositeChains

noncomputable section

namespace InfinityCat

variable {C T : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- The words `(0, 1, …, 1, 2)` of the two-sided bar construction. -/
abbrev barWords : NDelta.{u} 1 ⟶ NDelta.over.{u} DeltaN.two :=
  nerveMap DeltaN.barOver.op

/-- The cone on the words `(0, 1, …, 1, 2)` with the word `(0, 2)` as cone point. -/
abbrev barCone : NDelta.{u} 1 ⊗ Δ[1] ⟶ NDelta.over.{u} DeltaN.two :=
  nerveMap barActCell.op ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone endPoints)

/-- The cone begins with the words `(0, 1, …, 1, 2)`. -/
theorem ι₀_barCone : ι₀ ≫ barCone.{u} = barWords :=
  (ι₀_comp_assoc _ _).trans (congrArg (nerveMap barActCell.op ≫ ·) (ι₀_nerveCocone _))

/-- The cone ends with the word `(0, 2)`. -/
theorem ι₁_barCone : ι₁ ≫ barCone.{u} = SSet.const (corollaVertex endPoints).1 :=
  (ι₁_comp_assoc _ _).trans ((congrArg (nerveMap barActCell.op ≫ ·) (ι₁_nerveCocone _)).trans
    (comp_const _ _))

/-- The value of a composite algebra at `(0, 2)` is the colimit of the bar construction. -/
theorem isColimitCocone_of_factorsThrough_barCone {M : NDelta.over.{u} DeltaN.two ⟶ C}
    (hM : DeltaAlg.IsComposite p DeltaN.two M)
    {h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (H : FactorsThrough p (barCone ≫ M) h)
    (hx : ι₁ ≫ h = SSet.const x) : IsColimitCocone h x := by
  have hp := hM.1.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨G, h', x', h₁, h₂, h₀, hx'⟩ := hM.2.2.2 endPoints
  have H' := FactorsThrough.whiskerRight (nerveMap barActCell.op) ⟨G, h₁, h₂, h₀⟩
  rw [← Category.assoc] at H'
  exact FurtherNotions.GluedExcision.isColimitCocone_of_areNaturallyEquivalent
    (FoundationalLemmas.isColimitCocone_const_of_isSifted isSifted_nDelta_one) hx
    ((FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
      isCofinal_nerveMap_barActCell hx'.1).2 hx')
    ((H.isUnderlyingPushforward_cylinder hp.1).areNaturallyEquivalent hp
      (H'.isUnderlyingPushforward_cylinder hp.1))

/-- **Relative tensor products are colimits of bar constructions, naturally.**  For a family `Φ` of
composite algebras of shape `[2]` with base `T`, let `D` consist of the values at `(0, 1, …, 1, 2)`,
pushed forward to the underlying infinity-category, and `F` of the values at `(0, 2)`.  Then `F` is
the colimit of `D`, naturally on `T`. -/
theorem exists_barCocone (hp : IsDeltaMonoidal 1 p) {Φ : NDelta.over.{u} DeltaN.two ⊗ T ⟶ C}
    (hΦ : Φ ≫ p = fst _ _ ≫ NDelta.overProj.{u} DeltaN.two)
    (hM : ∀ t : T _⦋0⦌, DeltaAlg.IsComposite p DeltaN.two (lift (𝟙 _) (SSet.const t) ≫ Φ))
    {D : NDelta.{u} 1 ⊗ T ⟶ (deltaUnderlying 1 p : SSet.{u})}
    (hD : IsUnderlyingPushforward p (barWords ▷ T ≫ Φ) D)
    {F : T ⟶ (deltaUnderlying 1 p : SSet.{u})}
    (hF : F ≫ (deltaUnderlying 1 p).ι =
      lift (SSet.const (corollaVertex endPoints).1) (𝟙 T) ≫ Φ) :
    ∃ h : (NDelta.{u} 1 ⊗ T) ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}),
      ι₀ ≫ h = D ∧ ι₁ ≫ h = snd _ _ ≫ F ∧
        ∀ t, IsColimitCocone (lift (𝟙 _) (SSet.const t) ▷ Δ[1] ≫ h) (F.app _ t) := by
  have hc := hp.isCoCartesianFibration
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : (NDelta.{u} 1).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  obtain ⟨G, hG, h₀, h₁⟩ := hD
  -- the values on the cone
  let g : (NDelta.{u} 1 ⊗ T) ⊗ Δ[1] ⟶ C :=
    lift (fst _ _ ▷ Δ[1] ≫ barCone) (fst _ _ ≫ snd _ _) ≫ Φ
  have g₀ : ι₀ ≫ g = barWords ▷ T ≫ Φ := by
    rw [← ι₀_barCone, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    simp only [Category.assoc, lift_fst, whiskerRight_fst, ι₀_comp_assoc]
  have g₁ : ι₁ ≫ g = snd _ _ ≫ F ≫ (deltaUnderlying 1 p).ι := by
    rw [hF, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    simp only [Category.assoc, lift_fst, ι₁_comp_assoc, ι₁_barCone, comp_const]
  have gp : ι₁ ≫ g ≫ p = SSet.const (NDelta.corolla 1) := by
    rw [← Category.assoc, g₁, Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  have hGp : ι₁ ≫ G ≫ p = SSet.const (NDelta.corolla 1) := by
    rw [← Category.assoc, h₁, Category.assoc, fibre_ι_comp, comp_const]
  have hact (y : ((NDelta.{u} 1 ⊗ T) ⊗ Δ[1] : SSet.{u}) _⦋1⦌) :
      NDelta.IsActiveEdge ((g ≫ p).app _ y) := by
    rw [Category.assoc, hΦ, lift_fst_assoc]
    exact isActive_cocone_map endPoints _
  have hGg : G ≫ p = g ≫ p := by
    have hz : ι₀ ≫ G ≫ p = ι₀ ≫ g ≫ p := by
      rw [← Category.assoc, h₀, ← g₀, Category.assoc]
    refine cylinder_hom_ext hz (hGp.trans gp.symm) fun k => ?_
    rw [← component_eq_app_σ, ← component_eq_app_σ]
    refine activeEdge_ext ((congrArg NDelta.IsActiveEdge (component_comp _ p k).symm).mp (hG k).2)
      ((congrArg NDelta.IsActiveEdge (component_eq_app_σ _ _)).mpr (hact _)) ?_ ?_ ?_
    · rw [δ_one_component, δ_one_component, hz]
    · rw [δ_zero_component, hGp, const_app_vertex]
    · rw [δ_zero_component, gp, const_app_vertex]
  obtain ⟨E, h, e₁, e₂, e₀⟩ : ∃ (E : (NDelta.{u} 1 ⊗ T) ⊗ Δ[2] ⟶ C)
      (h : (NDelta.{u} 1 ⊗ T) ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      (NDelta.{u} 1 ⊗ T) ◁ stdSimplex.δ 1 ≫ E = g ∧ (NDelta.{u} 1 ⊗ T) ◁ stdSimplex.δ 2 ≫ E = G ∧
        (NDelta.{u} 1 ⊗ T) ◁ stdSimplex.δ 0 ≫ E = h ≫ (deltaUnderlying 1 p).ι :=
    exists_coCartesianFactorisation hc.1 (h₀.trans g₀.symm) hGg gp fun k => (hG k).1
  have hh : ι₁ ≫ h = snd _ _ ≫ F := by
    rw [← cancel_mono (deltaUnderlying 1 p).ι, Category.assoc, ← e₀, ← Category.assoc,
      ι₁_whiskerLeft_δ_zero, Category.assoc, e₁, g₁, Category.assoc]
  refine ⟨h, ?_, hh, fun t => isColimitCocone_of_factorsThrough_barCone (hM t)
    ((congrArg (FactorsThrough p · _) ?_).mp (FactorsThrough.whiskerRight
      (lift (𝟙 (NDelta.{u} 1)) (SSet.const t)) ⟨E, e₁, e₂ ▸ hG, e₀⟩)) ?_⟩
  · rw [← cancel_mono (deltaUnderlying 1 p).ι, Category.assoc, ← e₀, ← Category.assoc,
      ι₀_whiskerLeft_δ_zero, Category.assoc, e₂, h₁]
  · rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    simp only [Category.assoc, lift_fst, Category.comp_id, ← comp_whiskerRight_assoc,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  · rw [ι₁_comp_assoc, hh, lift_snd_assoc, const_comp]

variable (p) in
/-- The values of the composite algebras of shape `[2]`. -/
abbrev compositesEval : NDelta.over.{u} DeltaN.two ⊗
    (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) DeltaN.two : SSet.{u}) ⟶ C :=
  MonoidalClosed.uncurry (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) DeltaN.two).ι

/-- **The relative tensor product is a colimit of functors** on the infinity-category of all
composite algebras of shape `[2]`. -/
theorem exists_barCocone_composites (hp : IsDeltaMonoidal 1 p) :
    ∃ H : (HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) DeltaN.two : SSet.{u}) ⊗
        (NDelta.{u} 1 ⊗ Δ[1]) ⟶ (deltaUnderlying 1 p : SSet.{u}),
      IsUnderlyingPushforward p (lift (snd _ _ ≫ barWords) (fst _ _) ≫ compositesEval p)
          (_ ◁ ι₀ ≫ H) ∧
        _ ◁ ι₁ ≫ H = fst _ _ ≫ compositeValue p DeltaN.two (corollaVertex endPoints).1 ∧
          ∀ M, IsColimitCocone (lift (SSet.const M) (𝟙 _) ≫ H)
            ((compositeValue p DeltaN.two (corollaVertex endPoints).1).app _ M) := by
  let A : SSet.{u} := HigherCat.Bridge.predAlg p (DeltaAlg.IsComposite p) DeltaN.two
  have hΦ : compositesEval p ≫ p = fst _ _ ≫ NDelta.overProj.{u} DeltaN.two :=
    uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)
  obtain ⟨D, hD⟩ := exists_isUnderlyingPushforward hp.isCoCartesianFibration
    (F := barWords ▷ A ≫ compositesEval p) fun y => by
      rw [Category.assoc, hΦ, whiskerRight_fst_assoc, ← ι₀_barCone]
      exact isActive_cocone_map endPoints _
  obtain ⟨h, rfl, h₁, hh⟩ := exists_barCocone hp hΦ (fun M => by
      rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (vertex_mem_fullSubcomplex_iff _).1 M.2.2) hD
    (F := compositeValue p DeltaN.two (corollaVertex endPoints).1)
    (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun t => rfl))
  let σ : A ⊗ (NDelta.{u} 1 ⊗ Δ[1]) ⟶ (NDelta.{u} 1 ⊗ A) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  have e₀ : (β_ A (NDelta.{u} 1)).hom ≫ ι₀ = A ◁ ι₀ ≫ σ := rfl
  have e₁ : (β_ A (NDelta.{u} 1)).hom ≫ ι₁ = A ◁ ι₁ ≫ σ := rfl
  have eM (M : A _⦋0⦌) : lift (𝟙 (NDelta.{u} 1)) (SSet.const M) ▷ Δ[1] =
    lift (SSet.const M) (𝟙 _) ≫ σ := rfl
  refine ⟨σ ≫ h, ?_, ?_, fun M => ?_⟩
  · rw [← reassoc_of% e₀]
    exact hD.comp (β_ A (NDelta.{u} 1)).hom
  · rw [← reassoc_of% e₁, h₁]
    rfl
  · rw [← reassoc_of% eM]
    exact hh M

end InfinityCat

end
