/-
The structure maps of the enveloping algebra of a Lie bialgebra over the power series ring.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingDerivation
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingMaps
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Universal

/-!
# Structure maps of the enveloping algebra over the power series ring

The enveloping algebra `A` of a Lie bialgebra `V` over `k⟦ħ⟧` has a comultiplication and a counit
for which the elements of `V` are primitive, an antipode, and a co-Poisson bracket that extends the
cobracket of `V`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Enveloping.comul`, `FurtherTheorems.EtingofKazhdan.Enveloping.counit`,
  `FurtherTheorems.EtingofKazhdan.Enveloping.antipode`,
  `FurtherTheorems.EtingofKazhdan.Enveloping.cobracket`,
  `FurtherTheorems.EtingofKazhdan.Enveloping.maps`.
-/

universe u v

open CategoryTheory MonoidalCategory FormalHom
open scoped TensorProduct PowerSeries MonObj

namespace FurtherTheorems.EtingofKazhdan

section Inclusion

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {K : Type*} [CommRing K] (E : Realisation C K) {A : C} [MonObj A]

/-- The morphism `x ↦ x ⊗ 1` in a realisation. -/
@[simp]
theorem Realisation.map_inl (x : E.obj A) : E.map (inl A) x = E.pair x 1 := by
  simp [inl, Realisation.one_def]

/-- The morphism `x ↦ 1 ⊗ x` in a realisation. -/
@[simp]
theorem Realisation.map_inr (x : E.obj A) : E.map (inr A) x = E.pair 1 x := by
  simp [inr, Realisation.one_def]

end Inclusion

variable {k : Type u} [CommRing k] {A : SeriesModule.{u, v} k} [MonObj A]

namespace Enveloping

variable [Algebra ℚ k] {V : SeriesModule.{u, v} k} [LieBialgObj V] (P : Enveloping V A)

include P in
/-- The inclusion turns the bracket into the commutator, on formal series. -/
theorem map_incl_lie (x y : (seriesRealisation k).obj V) :
    (seriesRealisation k).map P.incl ⁅x, y⁆ =
      (seriesRealisation k).map P.incl x * (seriesRealisation k).map P.incl y -
        (seriesRealisation k).map P.incl y * (seriesRealisation k).map P.incl x := by
  rw [Realisation.lie_def, ← Realisation.map_comp, P.isLieHom, Realisation.map_comp,
    Realisation.map_tensorHom, Realisation.map_sub, Realisation.map_comp, Realisation.map_braiding,
    Realisation.mul_def, Realisation.mul_def]

/-- The diagonal `x ↦ x ⊗ 1 + 1 ⊗ x` turns the bracket into the commutator. -/
theorem isLieHom_diagonal : IsLieHom (P.incl ≫ inl A + P.incl ≫ inr A) :=
  series_hom_ext_pair fun x y => by
    simp only [Realisation.map_comp, Realisation.map_add, Realisation.map_sub,
      Realisation.map_tensorHom, Realisation.map_braiding, Realisation.map_inl, Realisation.map_inr,
      ← Realisation.mul_def, ← Realisation.lie_def, P.map_incl_lie, mul_add, add_mul,
      Realisation.pair_mul_pair, mul_one, one_mul, map_sub]
    abel

/-- The comultiplication of the enveloping algebra. -/
noncomputable def comul : A ⟶ A ⊗ A :=
  (P.exists_lift P.isLieHom_diagonal).choose

instance : IsMonHom P.comul :=
  (P.exists_lift P.isLieHom_diagonal).choose_spec.1

/-- The elements of the Lie bialgebra are primitive. -/
theorem incl_comul : P.incl ≫ P.comul = P.incl ≫ inl A + P.incl ≫ inr A :=
  (P.exists_lift P.isLieHom_diagonal).choose_spec.2

omit [Algebra ℚ k] in
/-- The zero morphism to the unit object turns the bracket into the commutator. -/
theorem isLieHom_zero : IsLieHom (0 : V ⟶ 𝟙_ (SeriesModule.{u, v} k)) := by
  rw [IsLieHom, Limits.comp_zero, MonoidalPreadditive.tensor_zero, Limits.zero_comp]

/-- The counit of the enveloping algebra. -/
noncomputable def counit : A ⟶ 𝟙_ (SeriesModule.{u, v} k) :=
  (P.exists_lift isLieHom_zero).choose

instance : IsMonHom P.counit :=
  (P.exists_lift isLieHom_zero).choose_spec.1

/-- The counit vanishes on the Lie bialgebra. -/
theorem incl_counit : P.incl ≫ P.counit = 0 :=
  (P.exists_lift isLieHom_zero).choose_spec.2

/-- The antipode of the enveloping algebra. -/
noncomputable def antipode : A ⟶ A :=
  (P.exists_map (P.toAlg.toLinearMap ∘ₗ UniversalEnvelopingAlgebra.hopfAlgebra.antipode _ _)).choose

/-- The antipode is that of the enveloping algebra of the Lie algebra of formal series. -/
theorem map_antipode (x) : (seriesRealisation k).map P.antipode (P.toAlg x) =
    P.toAlg (UniversalEnvelopingAlgebra.hopfAlgebra.antipode _ _ x) :=
  (P.exists_map (P.toAlg.toLinearMap ∘ₗ
    UniversalEnvelopingAlgebra.hopfAlgebra.antipode _ _)).choose_spec x

/-- The antipode reverses products. -/
theorem mul_antipode :
    μ[A] ≫ P.antipode = (β_ A A).hom ≫ (P.antipode ⊗ₘ P.antipode) ≫ μ[A] :=
  P.hom_ext_pair fun x y => by
    rw [Realisation.map_comp, ← Realisation.mul_def, ← map_mul P.toAlg, map_antipode,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, map_mul P.toAlg, Realisation.map_comp,
      Realisation.map_braiding, Realisation.map_comp, Realisation.map_tensorHom, map_antipode,
      map_antipode, ← Realisation.mul_def]

/-- The antipode fixes the unit. -/
theorem one_antipode : η[A] ≫ P.antipode = η[A] :=
  series_hom_ext_one <| by
    rw [Realisation.map_comp, ← Realisation.one_def, ← map_one P.toAlg, map_antipode,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one]

/-- The antipode changes the sign of the elements of the Lie bialgebra. -/
theorem incl_antipode : P.incl ≫ P.antipode = -P.incl :=
  series_map_injective fun v => by
    rw [Realisation.map_comp, ← realise_ι, map_antipode,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι, map_neg, realise_ι, Realisation.map_neg]

/-- The adjoint action of the Lie bialgebra on tensors `t` is the commutator with the
comultiplication. -/
theorem lie_comul (x : (seriesRealisation k).obj V) (t : (seriesRealisation k).obj (V ⊗ V)) :
    (seriesRealisation k).map (((α_ V V V).inv ≫ LieBialgObj.bracket ▷ V +
        swapLeft V V V ≫ V ◁ LieBialgObj.bracket) ≫ (P.incl ⊗ₘ P.incl))
      ((seriesRealisation k).pair x t) =
      (seriesRealisation k).map (P.incl ≫ P.comul) x *
          (seriesRealisation k).map (P.incl ⊗ₘ P.incl) t -
        (seriesRealisation k).map (P.incl ⊗ₘ P.incl) t *
          (seriesRealisation k).map (P.incl ≫ P.comul) x := by
  refine LinearMap.congr_fun (series_linearMap_ext_pair
    (F := (seriesRealisation k).map _ ∘ₗ (seriesRealisation k).pair x)
    (G := (LinearMap.mulLeft k⟦X⟧ ((seriesRealisation k).map (P.incl ≫ P.comul) x) -
      LinearMap.mulRight k⟦X⟧ ((seriesRealisation k).map (P.incl ≫ P.comul) x)) ∘ₗ
        (seriesRealisation k).map (P.incl ⊗ₘ P.incl)) fun a b => ?_) t
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, incl_comul, Realisation.map_comp, Realisation.map_add,
    Realisation.map_associator_inv, Realisation.map_whiskerRight, Realisation.map_swapLeft,
    Realisation.map_whiskerLeft, Realisation.map_tensorHom, ← Realisation.lie_def, map_incl_lie,
    Realisation.map_inl, Realisation.map_inr, add_mul, mul_add, Realisation.pair_mul_pair, one_mul,
    mul_one, map_sub,
    LinearMap.sub_apply, map_add]
  abel

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The cobracket of the Lie bialgebra extends to a derivation along the comultiplication. -/
theorem exists_cobracket : ∃ d : A ⟶ A ⊗ A,
    μ[A] ≫ d = (d ⊗ₘ P.comul + P.comul ⊗ₘ d) ≫ μ[A ⊗ A] ∧
      P.incl ≫ d = LieBialgObj.cobracket ≫ (P.incl ⊗ₘ P.incl) := by
  obtain ⟨D, hD, hD'⟩ := exists_env_derivation (((seriesRealisation k).algHom P.comul).comp P.toAlg)
    ((seriesRealisation k).map (LieBialgObj.cobracket ≫ (P.incl ⊗ₘ P.incl))) fun x y => by
      have h1 := congrArg (fun f => (seriesRealisation k).map (f ≫ (P.incl ⊗ₘ P.incl))
        ((seriesRealisation k).pair x y)) (LieBialgObj.cocycle (L := V))
      simp only [Category.assoc, Preadditive.sub_comp, Category.id_comp] at h1
      rw [Realisation.map_comp, ← Realisation.lie_def, Realisation.map_sub,
        Realisation.map_comp _ (V ◁ _), Realisation.map_whiskerLeft,
        Realisation.map_comp _ (β_ V V).hom, Realisation.map_braiding,
        Realisation.map_comp _ (V ◁ _), Realisation.map_whiskerLeft, lie_comul, lie_comul] at h1
      rw [h1, Ring.lie_def, Ring.lie_def, AlgHom.comp_apply, AlgHom.comp_apply, realise_ι,
        realise_ι, Realisation.algHom_apply, Realisation.algHom_apply]
      simp only [Realisation.map_comp]
  obtain ⟨d, hd⟩ := P.exists_map D
  change ∀ x, (seriesRealisation k).map d (P.toAlg x) = D x at hd
  refine ⟨d, P.hom_ext_pair fun x y => ?_, series_map_injective fun v => ?_⟩
  · rw [Realisation.map_comp, ← Realisation.mul_def, ← map_mul P.toAlg, hd, hD,
      Realisation.map_comp, Realisation.map_add, Realisation.map_tensorHom,
      Realisation.map_tensorHom, map_add, ← Realisation.mul_def, ← Realisation.mul_def, hd, hd]
    rfl
  · rw [Realisation.map_comp, ← realise_ι, hd, hD']

/-- The co-Poisson bracket of the enveloping algebra. -/
noncomputable def cobracket : A ⟶ A ⊗ A :=
  P.exists_cobracket.choose

/-- The co-Poisson bracket is a derivation along the comultiplication. -/
theorem mul_cobracket :
    μ[A] ≫ P.cobracket = (P.cobracket ⊗ₘ P.comul + P.comul ⊗ₘ P.cobracket) ≫ μ[A ⊗ A] :=
  P.exists_cobracket.choose_spec.1

/-- The co-Poisson bracket extends the cobracket of the Lie bialgebra. -/
theorem incl_cobracket : P.incl ≫ P.cobracket = LieBialgObj.cobracket ≫ (P.incl ⊗ₘ P.incl) :=
  P.exists_cobracket.choose_spec.2

/-- The structure maps of the enveloping algebra. -/
@[simps]
noncomputable def maps : HopfMaps A where
  mul := μ[A]
  one := η[A]
  comul := P.comul
  counit := P.counit
  antipode := P.antipode
  antipodeInv := P.antipode
  cobracket := P.cobracket

end Enveloping

end FurtherTheorems.EtingofKazhdan
