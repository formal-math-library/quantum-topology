import Canon.Lemmas.FurtherTheory.IntegralTransform.Formula

/-!
# The functor of one kernel

Let `B`, `C` and `E` be monoidal infinity-categories with monoidal functors `hB : B ⥤ E` and
`hC : C ⥤ E`.  The linear functor that an integral transform assigns to a single kernel `K` takes
`b` to the value at `hB b ⊗ K` of a right adjoint of `hC`.

## Main results

* `FurtherTheory.IntegralTransform.exists_isRightAdjointOn_kernel`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

/-- Values of a right adjoint restrict along maps of the parameters. -/
theorem LanglandsStatement.IsRightAdjointOn.comp_left {X X' C D : SSet.{u}} {π : C ⟶ D} {T : X ⟶ D}
    {R : X ⟶ C} (h : IsRightAdjointOn π T R) (g : X' ⟶ X) :
    IsRightAdjointOn π (g ≫ T) (g ≫ R) := by
  obtain ⟨ε, h₀, h₁, hε⟩ := h
  refine ⟨g ▷ Δ[1] ≫ ε, by rw [ι₀_comp_assoc, h₀, Category.assoc], by rw [ι₁_comp_assoc, h₁],
    fun x => ?_⟩
  obtain ⟨v, hv, hb, hh⟩ := hε (g.app _ x)
  refine ⟨v, hv, hb, hh.trans ?_⟩
  rw [← Category.assoc, ← comp_whiskerRight, const_comp]

namespace FurtherTheory.IntegralTransform

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}

/-- The underlying functor of one member of a family of linear functors. -/
theorem lift_const_underlyingFunctor {M N K : SSet.{u}} {r : M ⟶ A} {r' : N ⟶ A}
    (Φ : K ⟶ cocontinuousLinearFunctors.{w} p r r') (x : K _⦋0⦌)
    (hF : IsLinearFunctor p r r' ((homVertexEquiv _ _).symm (Φ.app _ x).1)) :
    lift (𝟙 _) (SSet.const x) ≫ underlyingFunctor Φ = hF.underlying := by
  rw [← cancel_mono (tensoredUnderlying p r').ι, IsLinearFunctor.underlying, fibreMap,
    Subcomplex.lift_ι, Category.assoc, underlyingFunctor_ι, homVertexEquiv_symm_eq_lift_ev,
    lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const,
    MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, const_comp]
  rfl

variable {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} p
    (leftModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)}
  {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
    (deltaUnderlying 1 qE : SSet.{u})}
  {SB : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
    (deltaUnderlying 1 qB : SSet.{u})}
  {SC : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g) : SSet.{u}) ⟶
    (deltaUnderlying 1 qC : SSet.{u})}

/-- **The functor with kernel `K`** takes `b` to the value at `hB b ⊗ K` of a right adjoint of
`hC`. -/
theorem exists_isRightAdjointOn_kernel (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (hT : IsMonoidalProduct qE T)
    (hSB : SB ≫ (deltaUnderlying 1 qB).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qB f)
    (hSC : SC ≫ (deltaUnderlying 1 qC).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC g)
    (K : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
    (hF : IsLinearFunctor p _ _ ((homVertexEquiv _ _).symm (Φ.app _ K).1)) :
    ∃ t, AreNaturallyEquivalent
        ((SB ≫ fibreMap hB hΦ.2.2.1.1 (NDelta.corolla 1)) ≫ lift (𝟙 _) (SSet.const K) ≫ T) t ∧
      LanglandsStatement.IsRightAdjointOn (fibreMap hC h (NDelta.corolla 1)) t
        (hF.underlying ≫ SC) := by
  obtain ⟨t, ht, hR⟩ := exists_isRightAdjointOn hΦ hT hSB hSC
  refine ⟨lift (𝟙 _) (SSet.const K) ≫ t, ?_, ?_⟩
  · have h := ht.comp_left (lift (𝟙 _) (SSet.const K))
    rw [lift_whiskerRight_assoc, Category.id_comp] at h
    rwa [comp_lift_assoc, Category.comp_id, comp_const]
  · have h := hR.comp_left (lift (𝟙 _) (SSet.const K))
    rwa [← Category.assoc, lift_const_underlyingFunctor Φ K hF] at h

end FurtherTheory.IntegralTransform

end
