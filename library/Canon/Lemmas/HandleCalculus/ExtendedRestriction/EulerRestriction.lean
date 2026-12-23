/-
The Euler characteristic theory is the restriction of a once-extended theory.
-/
import Canon.Bordism.EulerTheory
import Canon.HandleCalculus.ExtendedRestriction
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.EndSwap
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Cells
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.EulerHom
import Canon.Lemmas.Morita.EndUnit

/-!
# The Euler characteristic theory is once-extendable

The four-dimensional theory with weight `exp (κ * (χ(W) - χ(N)))` of a bordism `W` to `N` is the
restriction of the Euler characteristic homomorphism to the Morita bicategory over `ℂ`.

## Main results

* `HandleCalculus.isRestrictionOf_eulerTQFT`.
* `HandleCalculus.isOnceExtendable_eulerTQFT`.
-/

open CategoryTheory Bicategory Functor.LaxMonoidal Morita Morita.Alg2 BordismB
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace HandleCalculus

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable (κ : ℂ)

/-- The values of the Euler homomorphism on closed manifolds, as vector spaces. -/
noncomputable abbrev eulerValues : ClosedCells ⥤ ModuleCat.{0} ℂ :=
  OnceExtendedTFT.restriction (eulerHom 2 κ) ⋙ unitValues ℂ

/-- The value of the Euler homomorphism on a closed manifold is `ℂ`. -/
noncomputable def eulerValueIso (f : ClosedCells) :
    (eulerValues κ).obj f ≅ MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℂ) :=
  (endValues ℂ).mapIso
    (show (OnceExtendedTFT.restriction (eulerHom 2 κ)).obj f ≅ 𝟙 (ground ℂ) from
    show 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≅ 𝟙 (ground ℂ) from λ_ _ ≪≫ λ_ _)

/-- The marked element of the value on a closed manifold. -/
noncomputable def eulerValueBase (f : ClosedCells) : (eulerValues κ).obj f :=
  Based.base (f := 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ))

/-- The marked element is the number `1`. -/
theorem eulerValueIso_base (f : ClosedCells) :
    (eulerValueIso κ f).hom (eulerValueBase κ f) = (1 : ℂ) :=
  Preserves.map_base (η := (λ_ (𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ)) ≪≫ λ_ (𝟙 (ground ℂ))).hom)

/-- The marked element spans the value. -/
theorem exists_smul_eulerValueBase (f : ClosedCells) (x : (eulerValues κ).obj f) :
    ∃ a : ℂ, a • eulerValueBase κ f = x := by
  obtain ⟨a, ha⟩ := Cyclic.exists_lsmul (f := 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ)) x
  exact ⟨a, (lsmul_eq (𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ)) a _).symm.trans ha⟩

/-- The value on a bordism scales the marked element by its weight. -/
theorem eulerValues_map_base {f g : ClosedCells} (η : f ⟶ g) :
    (eulerValues κ).map η (eulerValueBase κ f) =
      Complex.exp (κ * cellDefect η) • eulerValueBase κ g := by
  have h : (OnceExtendedTFT.restriction (eulerHom 2 κ)).map η =
      scalarCell (𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ))
        (Complex.exp (κ * cellDefect η)) := by
    change 𝟙 (ground ℂ) ◁ scalarCell (𝟙 (ground ℂ)) (Complex.exp (κ * cellDefect η)) ▷
      𝟙 (ground ℂ) = _
    rw [scalarCell_whiskerRight, scalarCell_whiskerLeft]
  exact congrArg (fun t => (unitValues ℂ).map t (eulerValueBase κ f)) h

/-- The unit comparison gives the marked element. -/
theorem eulerValues_ε :
    ε (eulerValues κ) (1 : ℂ) = eulerValueBase κ (MonoidalCategoryStruct.tensorUnit ClosedCells) :=
  Preserves.map_base (η := (Iso.refl (𝟙 (ground ℂ)) ≪≫ (λ_ (𝟙 (ground ℂ))).symm ≪≫
    whiskerLeftIso (𝟙 (ground ℂ)) (λ_ (𝟙 (ground ℂ))).symm).hom)

/-- The tensor comparison carries marked elements to the marked element. -/
theorem eulerValues_μ (f g : ClosedCells) :
    μ (eulerValues κ) f g (eulerValueBase κ f ⊗ₜ[ℂ] eulerValueBase κ g) =
      eulerValueBase κ (MonoidalCategoryStruct.tensorObj f g) := by
  exact Preserves.map_base
    (η := (α_ (𝟙 (ground ℂ)) (𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ)) _ ≪≫
      whiskerLeftIso (𝟙 (ground ℂ))
        (α_ (𝟙 (ground ℂ)) (𝟙 (ground ℂ)) (𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ)) ≪≫
          whiskerLeftIso (𝟙 (ground ℂ)) ((α_ _ _ _).symm ≪≫
            whiskerRightIso (ρ_ (𝟙 (ground ℂ))) (𝟙 (ground ℂ) ≫ 𝟙 (ground ℂ)) ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm)).hom ≫
      𝟙 (ground ℂ) ◁ (λ_ (𝟙 (ground ℂ))).hom ▷ 𝟙 (ground ℂ))

/-- The value on a bordism, read in `ℂ`, is its weight. -/
theorem eulerValueIso_map_base {f g : ClosedCells} (η : f ⟶ g) :
    (eulerValueIso κ g).hom ((eulerValues κ).map η (eulerValueBase κ f)) =
      (Complex.exp (κ * cellDefect η) : ℂ) :=
  (congrArg (eulerValueIso κ g).hom (eulerValues_map_base κ η)).trans
    (((eulerValueIso κ g).hom.hom.map_smul _ _).trans
      ((congrArg (Complex.exp (κ * cellDefect η) • ·) (eulerValueIso_base κ g)).trans (mul_one _)))

/-- The tensor comparison, read in `ℂ`, carries `1 ⊗ 1` to `1`. -/
theorem eulerValueIso_μ (f g : ClosedCells) :
    (eulerValueIso κ (MonoidalCategoryStruct.tensorObj f g)).hom
        (μ (eulerValues κ) f g (eulerValueBase κ f ⊗ₜ[ℂ] eulerValueBase κ g)) = (1 : ℂ) :=
  (congrArg (eulerValueIso κ _).hom (eulerValues_μ κ f g)).trans (eulerValueIso_base κ _)

/-- The weight of a 2-cell which is the bordism `W` is the weight of `W`. -/
theorem exp_cellDefect_eq_eulerWeight {M N : ClosedOrientedManifold 3} (W : BordismB M N)
    {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {V : TwoBordism f g} {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier}
    {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier} (h : IsCellOfBordism W V eM eN) :
    Complex.exp (κ * ((TwoBordism.Class.mk V).eulerDefect : ℤ)) = eulerWeight κ 0 W := by
  obtain ⟨ψ, -⟩ := h
  have hW : AlgebraicTopology.eulerCharacteristic W.carrier =
      AlgebraicTopology.eulerCharacteristic V.carrier :=
    AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph
  have hN : AlgebraicTopology.eulerCharacteristic N.carrier =
      AlgebraicTopology.eulerCharacteristic g.carrier :=
    AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph eN.toHomeomorph
  rw [TwoBordism.Class.eulerDefect_mk, eulerWeight, hW, hN]
  simp

/-- The Euler characteristic theory with `ℓ = 0` is the restriction of the Euler characteristic
homomorphism. -/
theorem isRestrictionOf_eulerTQFT :
    IsRestrictionOf (eulerTQFT 3 κ 0) (C := symMonBicat.{0} ℂ) (eulerHom 2 κ) (unitValues ℂ) := by
  refine ⟨fun _ f _ _ => eulerValueIso κ f, ?_, ?_, ?_⟩
  · intro M N f g eM eN hM hN W V hWV
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, rfl⟩ := exists_smul_eulerValueBase κ f x
    refine ((LinearMap.map_smul _ a _).trans ?_).trans (LinearMap.map_smul _ a _).symm
    refine congrArg (a • ·) ?_
    change (eulerValueIso κ g).hom ((eulerValues κ).map (X := f) (Y := g) (TwoBordism.Class.mk V)
        (eulerValueBase κ f)) =
      eulerWeight κ 0 W • ((eulerValueIso κ f).hom (eulerValueBase κ f) : ℂ)
    exact (eulerValueIso_map_base κ (f := f) (g := g) (TwoBordism.Class.mk V)).trans
      ((exp_cellDefect_eq_eulerWeight κ W hWV).trans ((mul_one _).symm.trans
        (congrArg (eulerWeight κ 0 W * ·) (eulerValueIso_base κ f).symm)))
  · intro e he
    exact ModuleCat.hom_ext (LinearMap.ext_ring
      ((congrArg (eulerValueIso κ _).hom (eulerValues_ε κ)).trans (eulerValueIso_base κ _)))
  · intro M N f g eM eN hM hN e he _ _
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    obtain ⟨a, rfl⟩ := exists_smul_eulerValueBase κ f x
    obtain ⟨b, rfl⟩ := exists_smul_eulerValueBase κ g y
    have e' : (a • eulerValueBase κ f) ⊗ₜ[ℂ] (b • eulerValueBase κ g) =
        (a * b) • (eulerValueBase κ f ⊗ₜ[ℂ] eulerValueBase κ g) :=
      TensorProduct.smul_tmul_smul a b _ _
    refine (congrArg _ e').trans (((LinearMap.map_smul _ _ _).trans ?_).trans
      ((LinearMap.map_smul _ _ _).symm.trans (congrArg _ e').symm))
    refine congrArg ((a * b) • ·) ?_
    change (eulerValueIso κ (MonoidalCategoryStruct.tensorObj f g)).hom
        (μ (eulerValues κ) f g (eulerValueBase κ f ⊗ₜ[ℂ] eulerValueBase κ g)) =
      ((eulerValueIso κ f).hom (eulerValueBase κ f) : ℂ) *
        ((eulerValueIso κ g).hom (eulerValueBase κ g) : ℂ)
    exact (eulerValueIso_μ κ f g).trans ((one_mul (1 : ℂ)).symm.trans
      (congrArg₂ (· * ·) (eulerValueIso_base κ f).symm (eulerValueIso_base κ g).symm))

/-- The Euler characteristic theory with `ℓ = 0` is once-extendable to the Morita bicategory. -/
theorem isOnceExtendable_eulerTQFT :
    IsOnceExtendable (eulerTQFT 3 κ 0) (symMonBicat.{0} ℂ) := by
  have := endValues_isEquivalence ℂ
  have : (unitValues ℂ).Faithful := inferInstanceAs (endValues ℂ).Faithful
  exact ⟨unitValues ℂ, inferInstance, inferInstanceAs (endValues ℂ).Full, this,
    .inl ⟨fun V => Functor.EssSurj.mem_essImage (F := endValues ℂ) V⟩,
    fun f g => by
      rw [endSwap_eq _ (unitValues ℂ) _ (unitorsIso ℂ)]
      exact endValues_map_endSwap ℂ f g,
    eulerHom 2 κ, isRestrictionOf_eulerTQFT κ⟩

end HandleCalculus
