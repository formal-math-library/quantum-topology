/-
The dual of a fusion 2-category along a condensable algebra.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.ConnectedAlgebra
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.AlgAnisotropy
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DualFusion
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Duals

/-!
# The dual of a fusion 2-category along a condensable algebra

A fusion 2-category acts on the augmented objects over a condensable algebra `L` of the
endomorphisms of its unit, and the dual of this module is a fusion 2-category. Evaluation at the
free augmented object `J` embeds the endomorphisms of the unit of the dual into the centre of the
endomorphisms of `J`. There they centralize the orbits of the endomorphisms of the given unit,
which generate; so the endomorphisms of `J` are no larger than the `L`-modules.

* `FurtherProofs.EmergentFermions.exists_dual_of_isCondensable`: the statement.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat HigherFusion HigherFusion.Reduction

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  {MC : MonoidalBicategory M}

/-- **The dual of a fusion 2-category along a condensable algebra `L` of the endomorphisms of the
unit.** It is a fusion 2-category, and the endomorphisms of its unit sit in the centre of a fusion
category, no larger than the `L`-modules, where they centralize the endomorphisms of the unit of
the given 2-category. -/
theorem exists_dual_of_isCondensable (hM : IsFusionTwoCategory k MC)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (L : EndMonoidal MC.tensorUnit.unit) [MonObj L]
    (hL : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ; IsCondensable k L) :
    letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
    haveI := isFusion_endUnit hM
    ∃ (_ : (algModule MC (monadMul L) (monadUnit L)).IsLinear k)
      (R : FreeRetraction k (algModule MC (monadMul L) (monadUnit L)))
      (_ : LocallyLinear k (LinearModuleEnd k (algModule MC (monadMul L) (monadUnit L)))),
      IsFiniteSemisimpleTwoCategory (algMonad L).Alg k ∧
      (algModule MC (monadMul L) (monadUnit L)).IsIndecomposable ∧
      HasAdjoints R.sect ∧ HasAdjoints R.retr ∧
      (∃ u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget,
        ModuleTwoFunctor.IsBiadjunction (F := R.free) (G := R.forget) u R.retr) ∧
      IsFusionTwoCategory k
        (LinearModuleEnd.monoidal k (algModule MC (monadMul L) (monadUnit L))) ∧
      ∃ (E : Type v) (_ : Category.{w} E) (_ : Preadditive E) (_ : Linear k E)
        (_ : MonoidalCategory E) (_ : IsFusion k E)
        (Φ : EndMonoidal MC.tensorUnit.unit ⥤ DrinfeldCenter E) (_ : Φ.Braided)
        (G : EndMonoidal (LinearModuleEnd.tensorUnit k
          (algModule MC (monadMul L) (monadUnit L))).unit ⥤ DrinfeldCenter E) (_ : G.Monoidal),
        (Φ ⋙ DrinfeldCenter.forget E).Additive ∧ (Φ ⋙ DrinfeldCenter.forget E).Linear k ∧
        G.Full ∧ G.Faithful ∧
        (G ⋙ DrinfeldCenter.forget E).Additive ∧ (G ⋙ DrinfeldCenter.forget E).Linear k ∧
        FPdimCat k E * FPdim L ≤ FPdimCat k (EndMonoidal MC.tensorUnit.unit) ∧
        ∀ γ D, Centralize (Φ.obj γ) (G.obj D) := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  have hfus := isFusion_endUnit hM
  obtain ⟨z, Sp, R, hJ, hgen, hfree, hforget, hs, hr, hu⟩ :=
    exists_freeRetraction_alg hM θ L hL
  let AN := algModule MC (monadMul L) (monadUnit L)
  let J := freeAlg MC.tensorUnit (monadMul L) (monadUnit L) Sp θ (endSwap_monadMul θ L hL)
  have hlin : AN.IsLinear k := algModule_isLinear _ _ k hM.isLinear
  have hN := isFiniteSemisimpleTwoCategory_alg hM L
  have hind := isIndecomposable_algModule hM θ L hL
  have : Simple (𝟙 J) := hJ
  have hD := R.isFusionTwoCategory_linearEnd (J := J) hN hs hr hgen
    (R.exists_dualPairs_linearEnd hM.isLinear hM.isFiniteSemisimpleTwoCategory.hasAdjoints hr hu
      (fun x => hM.exists_rightDual x) hN hs)
  have hloc := R.locallyLinear_linearEnd hN.isFiniteSemisimple
  refine ⟨hlin, R, hloc, hN, hind, hs, hr, hu, hD, ?_⟩
  have hC := hM.isFiniteSemisimpleTwoCategory
  have := hM.simple_unit
  -- evaluation at the free augmented object is fully faithful
  obtain ⟨R₀, ⟨r₀⟩⟩ := exists_objectGenerator hC
  have hpt : Nonempty (PointRetraction J (R.free.obj MC.tensorUnit.unit)) := by
    rw [hfree]
    exact nonempty_pointRetraction_unit AN J
  have hz : Retract (𝟙 z) (Sp.G ≫ Sp.F) := ⟨Sp.s, Sp.r, Sp.s_r⟩
  have hJ' : ∃ (l : MC.tensorUnit.unit ⟶ R.forget.obj J)
      (r : R.forget.obj J ⟶ MC.tensorUnit.unit),
      Nonempty (Retract (𝟙 (R.forget.obj J)) (r ≫ l)) := by
    rw [hforget]
    exact ⟨Sp.F, Sp.G, ⟨hz⟩⟩
  obtain ⟨l, r, ⟨e⟩⟩ := hJ'
  let pr := fun m => (R.nonempty_pointRetraction r₀ hpt.some m).some
  have hfaith := evalUnit_faithful k AN pr
  have hfull := evalUnit_full k AN pr (fun c g => R.exists_retract_actHom l r e R₀ c g)
  -- the orbit functor
  have := monoidalPreadditive_end (B := M) k MC.tensorUnit.unit
  have := monoidalLinear_end (B := M) k MC.tensorUnit.unit
  have hE := isFusion_end (k := k) hN J
  obtain ⟨Φ, hΦb, hΦ, hcent⟩ := exists_braided_orbit_centralize AN J k θ
  have := orbitFunctor_additive (k := k) AN J
  have := orbitFunctor_linear (k := k) AN J
  have hadd : (Φ ⋙ DrinfeldCenter.forget _).Additive := by rw [hΦ]; infer_instance
  have hlinear : (Φ ⋙ DrinfeldCenter.forget _).Linear k := by
    revert hadd
    rw [hΦ]
    infer_instance
  refine ⟨EndMonoidal J, inferInstance, inferInstance, inferInstance, inferInstance, hE, Φ, hΦb,
    evalUnit k AN J, inferInstance, hadd, hlinear, hfull, hfaith, ?_, ?_, ?_, hcent⟩
  · exact ⟨fun {_ _ _ _} => rfl⟩
  · exact ⟨fun _ _ => rfl⟩
  · have := monoidalPreadditive_end (B := (algMonad L).Alg) k J
    have := monoidalLinear_end (B := (algMonad L).Alg) k J
    have : Φ.Additive := ⟨fun {_ _ _ _} => (DrinfeldCenter.forget _).map_injective
      (hadd.map_add.trans (DrinfeldCenter.forget _).map_add.symm)⟩
    have : Φ.Linear k := ⟨fun f c => (DrinfeldCenter.forget _).map_injective
      ((hlinear.map_smul f c).trans ((DrinfeldCenter.forget _).map_smul c _).symm)⟩
    obtain ⟨a₀, _, ha₀, hdim⟩ := exists_condensable_of_central k Φ
    have hsurj : ∀ Y : EndMonoidal J, Simple Y → ∃ (b : EndMonoidal MC.tensorUnit.unit)
        (f : (Φ ⋙ DrinfeldCenter.forget _).obj b ⟶ Y), f ≠ 0 := by
      intro Y hY
      rw [hΦ]
      exact exists_orbit_to_ne_zero MC _ _ Sp θ (endSwap_monadMul θ L hL) (k := k) Y
        (id_nonzero Y)
    rw [FPdimCat_eq_mul_FPdim_of_surjective k (Φ ⋙ DrinfeldCenter.forget _) a₀ hdim hsurj]
    refine mul_le_mul_of_nonneg_left (FPdim_le_of_finrank_le k fun S => ?_)
      (zero_le_one.trans (one_le_FPdimCat_of_isFusion k (EndMonoidal J)))
    rw [hdim S, hΦ]
    exact finrank_hom_le_finrank_orbit MC _ _ Sp θ (endSwap_monadMul θ L hL)
      (MonObj.one_mul (X := L)) S

end FurtherProofs.EmergentFermions

end
