/-
Multiples of natural isomorphisms from fusions of vacuum sectors to vacuum sectors.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ScalarFusion
import Canon.Lemmas.FurtherNotions.ConformalNets.VacuumFusionObjects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations

/-!
# Multiples of natural isomorphisms of sectors

The fusion of the vacuum sectors of two nonzero defects over a net of scalars is not zero, so that
an isomorphism from it is none of its other multiples.

## Main results

* `FurtherNotions.ConformalNets.eq_of_smul_eq`: over the line and a nonzero defect two numbers that give
  the same multiple are equal.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConformalNets.TrivialOperations (smulHom)
open scoped InnerProductSpace TensorProduct

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The multiple by one. -/
theorem smulHom_one {X Y : SectorObj} (f : X ⟶ Y) : smulHom 1 f = f :=
  SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (one_smul ℂ _)

section Natural

variable {O : Operations} {A B C : FiniteNet} {V : DefectObj ⥤ SectorObj}
  {K : DefectPairs ⥤ DefectObj} {W : RightWhiskerPairs ⥤ SectorObj}
  {P : DefectPairs ⥤ RightWhiskerPairs}

/-- The components of a natural isomorphism are injective. -/
theorem injective_of_heq (hV : IsVacuumFunctor O V) (hK : IsDefectFusionFunctor O.fusion K)
    (hW : IsRightWhiskerFunctor O W)
    (h₁ : P ⋙ StrictPullback.π₁ _ _ = StrictPullback.π₁ _ _ ⋙ V)
    (h₂ : P ⋙ StrictPullback.π₂ _ _ = StrictPullback.π₂ _ _) {c : P ⋙ W ≅ K ⋙ V} {D : Defect A B}
    {E : Defect B C}
    {f : (⟨A, C, O.comp D E, O.comp D E, O.whiskerRight (O.vacuum D) E⟩ : SectorObj) ⟶
      ⟨A, C, O.comp D E, O.comp D E, O.vacuum (O.comp D E)⟩}
    (h : HEq (c.hom.app ⟨⟨A, B, D⟩, ⟨B, C, E⟩, rfl⟩) f) : Function.Injective f.toCLM := by
  have key {X Y X' Y' : SectorObj} {g : X ≅ Y} {f : X' ⟶ Y'} (e : X = X' ∧ Y = Y')
      (h : HEq g.hom f) : Function.Injective f.toCLM := by
    obtain ⟨hX, hY⟩ := e
    subst hX hY
    obtain rfl := eq_of_heq h
    exact Function.LeftInverse.injective (g := g.inv.toCLM) fun v =>
      DFunLike.congr_fun (congrArg SectorHom.toCLM g.hom_inv_id) v
  exact key (g := c.app _) (VacuumFusion.obj_eq hV hK hW h₁ h₂ D E) h

/-- The fusion of the vacuum sectors of two nonzero defects over a net of scalars is not zero. -/
theorem exists_ne_zero (O : Operations) (hB : IsScalar (B.net.alg gluingInterval).alg)
    [Nontrivial (B.net.alg gluingInterval).space] (D : Defect A B) (E : Defect B C)
    [Nontrivial (D.net.alg BiInterval.standard).space]
    [Nontrivial (E.net.alg BiInterval.standard).space] :
    ∃ v : (O.whiskerRight (O.vacuum D) E).sector.space, v ≠ 0 := by
  obtain ⟨e, hn⟩ := IsScalar.exists_norm_eq_one (O.middle B)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one (O.standard D)
  obtain ⟨w, hw⟩ := IsScalar.exists_norm_eq_one (O.standard E)
  let c := O.rightFusion (O.vacuum D) E
  have key (x : (O.vacuum D).sector.firstBimodule.space)
      (y : (O.vacuum E).sector.secondBimodule.space) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      ‖hB.tensorIsometry c.product e hn (x ⊗ₜ y)‖ = 1 := by
    rw [LinearIsometry.norm_map, TensorProduct.norm_tmul, hx, hy, one_mul]
  have hv' : ‖O.vacuumIso D v‖ = 1 := (LinearIsometryEquiv.norm_map _ v).trans hv
  have hw' : ‖O.vacuumIso E w‖ = 1 := (LinearIsometryEquiv.norm_map _ w).trans hw
  exact ⟨c.iso _, fun h => one_ne_zero <| (key _ _ hv' hw').symm.trans
    ((LinearIsometryEquiv.norm_map c.iso _).symm.trans (norm_eq_zero.2 h))⟩

/-- **Two numbers that give the same multiple are equal**, over the line and a nonzero defect. -/
theorem eq_of_smul_eq (hV : IsVacuumFunctor O V) (hK : IsDefectFusionFunctor O.fusion K)
    (hW : IsRightWhiskerFunctor O W)
    (h₁ : P ⋙ StrictPullback.π₁ _ _ = StrictPullback.π₁ _ _ ⋙ V)
    (h₂ : P ⋙ StrictPullback.π₂ _ _ = StrictPullback.π₂ _ _) {c : P ⋙ W ≅ K ⋙ V}
    {D : Defect A FiniteNet.trivial} [Nontrivial (D.net.alg BiInterval.standard).space]
    {f : (⟨A, _, _, _, O.whiskerRight (O.vacuum D) Line.defect⟩ : SectorObj) ⟶
      ⟨A, _, _, _, O.vacuum (O.comp D Line.defect)⟩}
    (h : HEq (c.hom.app ⟨⟨A, _, D⟩, ⟨_, _, Line.defect⟩, rfl⟩) f) {z w : ℂ}
    (hf : ∀ v, z • f.toCLM v = w • f.toCLM v) : z = w := by
  obtain ⟨v, hv⟩ := exists_ne_zero O TrivialOperations.isScalar_middle D Line.defect
  exact smul_left_injective ℂ ((map_ne_zero_iff _ (injective_of_heq hV hK hW h₁ h₂ h)).2 hv) (hf v)

end Natural

end FurtherNotions.ConformalNets
