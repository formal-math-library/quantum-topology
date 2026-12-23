import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorFamily
import Canon.Lemmas.FurtherTheory.IntegralTransform.Unique
import Canon.Lemmas.FurtherTheory.IntegralTransform.ValueInvariance

/-!
# Invariance of integral transforms

Between monoidal infinity-categories a map that is naturally equivalent to an integral transform is
one.  As integral transforms are unique, they are the maps naturally equivalent to any one of them.

## Main results

* `isIntegralTransform_of_areNaturallyEquivalent`: **invariance**.
* `isIntegralTransform_iff_areNaturallyEquivalent`: the integral transforms, given one of them.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor
open MonoidalClosed (uncurry)

namespace FurtherTheory.IntegralTransform

/-- A natural equivalence of families of linear functors is one of their values, over `A`. -/
theorem exists_equivalence_values {A M N K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {r' : N ⟶ A} {Φ Φ' : K ⟶ cocontinuousLinearFunctors.{w} p r r'}
    (e : AreNaturallyEquivalent Φ Φ') :
    ∃ Θ : (M ⊗ K) ⊗ Δ[1] ⟶ N, ι₀ ≫ Θ = uncurry (Φ ≫ Subcomplex.ι _) ∧
      ι₁ ≫ Θ = uncurry (Φ' ≫ Subcomplex.ι _) ∧ Θ ≫ r' = fst _ _ ≫ fst _ _ ≫ r ∧
      IsInvertibleTransformation Θ := by
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := e
  have hend : ∀ i : Δ[1] _⦋0⦌, lift (𝟙 (M ⊗ K)) (SSet.const i) ≫ (α_ M K Δ[1]).hom =
      M ◁ lift (𝟙 K) (SSet.const i) := fun i => by ext m x <;> rfl
  refine ⟨(α_ _ _ _).hom ≫ uncurry (θ ≫ Subcomplex.ι _), ?_, ?_, ?_, fun z => ?_⟩
  · rw [ι₀, reassoc_of% hend, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    exact congrArg (fun F => uncurry (F ≫ Subcomplex.ι _)) θ₀
  · rw [ι₁, reassoc_of% hend, ← MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    exact congrArg (fun F => uncurry (F ≫ Subcomplex.ι _)) θ₁
  · have h : uncurry (θ ≫ Subcomplex.ι _) ≫ r' = fst _ _ ≫ r :=
      uncurry_sections_comp (θ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
    rw [Category.assoc, h, associator_hom_fst_assoc]
  · let ev : (cocontinuousLinearFunctors.{w} p r r' : SSet.{u}) ⟶ N :=
      lift (SSet.const z.1) (𝟙 _) ≫ uncurry (Subcomplex.ι _)
    refine isInvertibleEdge_of_edge_eq ?_ ((hθ z.2).map ev)
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    have h : lift (SSet.const z) (𝟙 Δ[1]) ≫ (α_ M K Δ[1]).hom ≫ M ◁ θ =
        (lift (SSet.const z.2) (𝟙 Δ[1]) ≫ θ) ≫ lift (SSet.const z.1) (𝟙 _) := by
      ext m x <;> rfl
    rw [MonoidalClosed.uncurry_natural_left, reassoc_of% h, Category.assoc]

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E} {h : hC ≫ qE = qC}

/-- **Invariance.**  A map naturally equivalent to an integral transform is one. -/
theorem isIntegralTransform_of_areNaturallyEquivalent (hp : IsCoCartesianFibration p)
    (hqC : IsCoCartesianFibration qC) (hqE : IsCoCartesianFibration qE)
    {Φ Φ' : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ) (e : AreNaturallyEquivalent Φ' Φ) :
    IsIntegralTransform p qB f g hB hC h Φ' := by
  obtain ⟨hf, hg, hhB, hhC, hfg, ε, hε₀, hε₁, hεo, hεv⟩ := hΦ
  obtain ⟨Θ, Θ₀, Θ₁, hΘ, hΘi⟩ := exists_equivalence_values (p := p) e
  have := hqE.1
  have := hqC.1
  have := (isIsofibration_toAlgebra (f := g ≫ hC) hp hqE).2.2.1
  have hgE := isMonoidalFunctor_comp hg hhC
  obtain ⟨φ, hφ, hφa⟩ := hhC.exists_moduleMap g
  let d : transformData qB f hB qE ⟶ leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) :=
    pullback.fst _ _
  let a : transformData qB f hB qE ⟶ A := d ≫ fst _ _ ≫ toAlgebra qB f
  obtain ⟨β, hβ, hβε⟩ : ∃ β : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (g ≫ hC),
      β ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ a ∧ β ≫ pullback.snd _ _ = ε :=
    ⟨pullback.lift (fst _ _ ≫ a) ε (by
      rw [hεo, output_toOperad hfg]
      simp only [a, d, Category.assoc]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hαβ : ι₁ ≫ d ▷ Δ[1] ≫ Θ ≫ φ = ι₀ ≫ β := by
    refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qE).ι).1 ?_)
    · change (ι₁ ≫ d ▷ Δ[1] ≫ Θ ≫ φ) ≫ toAlgebra qE (g ≫ hC) = (ι₀ ≫ β) ≫ toAlgebra qE (g ≫ hC)
      simp only [Category.assoc, hφ, hΘ, hβ, ι₀_fst_assoc, ι₁_comp_assoc, ι₁_fst_assoc, a]
    · change (ι₁ ≫ d ▷ Δ[1] ≫ Θ ≫ φ) ≫ arrow qE (g ≫ hC) = _
      simp only [Category.assoc, hφa, reassoc_of% hβε, hε₀, ι₁_comp_assoc, reassoc_of% Θ₁]
      rfl
  obtain ⟨σ, σ₂, σ₀, hσ⟩ := exists_prism_over (q := toAlgebra qE (g ≫ hC)) (d ▷ Δ[1] ≫ Θ ≫ φ) β hαβ
    (fst _ _ ≫ a)
    (by
      rw [whiskerLeft_fst_assoc]
      simp only [Category.assoc, hφ, hΘ, whiskerRight_fst_assoc, a])
    (by rw [whiskerLeft_fst_assoc, hβ])
  have hσ₀ : ι₀ ≫ transformData qB f hB qE ◁ stdSimplex.δ 1 ≫ σ =
      d ≫ uncurry (Φ' ≫ Subcomplex.ι _) ≫ φ := by
    have h : ι₀ ≫ transformData qB f hB qE ◁ stdSimplex.δ (1 : Fin 3) =
        ι₀ ≫ transformData qB f hB qE ◁ stdSimplex.δ (2 : Fin 3) := by
      rw [ι₀, lift_whiskerLeft, lift_whiskerLeft, const_comp, const_comp]
      exact congrArg (fun x => lift _ (SSet.const x)) (SSet.stdSimplex.ext _ _ fun i => rfl)
    rw [reassoc_of% h, σ₂, ι₀_comp_assoc, reassoc_of% Θ₀]
  have hσ₁ : ι₁ ≫ transformData qB f hB qE ◁ stdSimplex.δ 1 ≫ σ = ι₁ ≫ β := by
    have h : ι₁ ≫ transformData qB f hB qE ◁ stdSimplex.δ (1 : Fin 3) =
        ι₁ ≫ transformData qB f hB qE ◁ stdSimplex.δ (0 : Fin 3) := by
      rw [ι₁, lift_whiskerLeft, lift_whiskerLeft, const_comp, const_comp]
      exact congrArg (fun x => lift _ (SSet.const x)) (SSet.stdSimplex.ext _ _ fun i => rfl)
    rw [reassoc_of% h, σ₀]
  have hs : pullback.snd _ _ ≫ selfTensored.toOperad qE = toAlgebra qE (g ≫ hC) ≫ g ≫ hC :=
    pullback.condition.symm
  refine ⟨hf, hg, hhB, hhC, hfg, _ ◁ stdSimplex.δ 1 ≫ σ ≫ pullback.snd _ _, ?_, ?_, ?_,
    fun z hz => ?_⟩
  · simp only [Category.assoc, reassoc_of% hσ₀]
    exact congrArg (d ≫ uncurry (Φ' ≫ Subcomplex.ι _) ≫ ·) hφa
  · rw [reassoc_of% hσ₁, hβε, hε₁]
  · rw [Category.assoc, Category.assoc, hs, reassoc_of% hσ, whiskerLeft_fst_assoc,
      output_toOperad hfg]
    simp only [a, d, Category.assoc]
  -- the triangle of the component at `z`
  have hb : pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toBase qE = a ≫ p := by
    rw [output_toBase hf.1 hhB.1]
    simp only [a, d, Category.assoc]
  have ha : p.app _ (a.app _ z) = NDelta.pt fun _ => ⦋0⦌ :=
    (congrArg (fun F => F.app (op ⦋0⦌) z) hb).symm.trans hz
  have hpt : (p ≫ NDelta.addMarked.{u}).app (op ⦋0⦌) (a.app _ z) = NDelta.corolla 1 := by
    rw [NatTrans.comp_app_apply, ha, LanglandsTheory.RankOne.addMarked_app_pt]
    rfl
  obtain ⟨τ, hτz⟩ : ∃ τ : Δ[2] ⟶ leftModuleOfFunctor qE (g ≫ hC),
      τ = lift (SSet.const z) (𝟙 _) ≫ σ := ⟨_, rfl⟩
  have hτ : ∀ i : Fin 3, stdSimplex.δ i ≫ τ =
      lift (SSet.const z) (𝟙 _) ≫ transformData qB f hB qE ◁ stdSimplex.δ i ≫ σ := fun i => by
    rw [hτz, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, comp_const,
      Category.comp_id]
  have hτA : τ ≫ toAlgebra qE (g ≫ hC) = SSet.const (a.app _ z) := by
    rw [hτz, Category.assoc, hσ, lift_fst_assoc, const_comp]
  refine isRightAdjointValue_of_square (hεv z hz)
    (lift (SSet.const (d.app _ z)) (𝟙 Δ[1]) ≫ Θ ≫ source qC g)
    (squareToTopTriangle ≫ τ ≫ source qE (g ≫ hC))
    ((τ ≫ source qE (g ≫ hC)).app _ (stdSimplex.obj₀Equiv.symm 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, ModuleAlong.source_comp hg.1, Category.assoc,
      reassoc_of% hΘ, lift_fst_assoc, ← hpt]
    simp only [← Category.assoc, const_comp]
    rfl
  · rw [Category.assoc, Category.assoc, ModuleAlong.source_comp hgE.1, Category.assoc,
      reassoc_of% hτA, const_comp, comp_const, hpt]
  · have h : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareToTopTriangle =
        stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    rw [reassoc_of% h, reassoc_of% hτ, reassoc_of% σ₂, moduleMap_source hφa,
      lift_whiskerRight_assoc, const_comp]
    simp only [Category.assoc]
  · have h : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareToTopTriangle =
        SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    rw [reassoc_of% h, const_comp]
  · rw [← app_lift_const_comm, ← ι₀, reassoc_of% Θ₀, NatTrans.comp_app_apply]
  · rw [← app_lift_const_comm, ← ι₁, reassoc_of% Θ₁, NatTrans.comp_app_apply]
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ squareToTopTriangle =
        stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    rw [Equiv.symm_apply_apply, reassoc_of% h, reassoc_of% hτ, source]
    simp only [Category.assoc]
  · have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareToTopTriangle =
        stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    rw [Equiv.symm_apply_apply, reassoc_of% h, reassoc_of% hτ, reassoc_of% σ₀, source,
      reassoc_of% hβε]
  · exact isInvertibleEdge_of_edge_eq (by
      rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc])
      ((hΘi (d.app _ z)).map (source qC g))

/-- **The integral transforms** are the maps naturally equivalent to one of them. -/
theorem isIntegralTransform_iff_areNaturallyEquivalent (hp : IsDeltaMonoidal 1 p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    {Φ Φ' : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ) :
    IsIntegralTransform p qB f g hB hC h Φ' ↔ AreNaturallyEquivalent Φ' Φ :=
  ⟨fun hΦ' => areNaturallyEquivalent_of_isIntegralTransform hp hqB hqC hqE hΦ' hΦ,
    isIntegralTransform_of_areNaturallyEquivalent hp.isCoCartesianFibration
      hqC.isCoCartesianFibration hqE.isCoCartesianFibration hΦ⟩

end FurtherTheory.IntegralTransform
