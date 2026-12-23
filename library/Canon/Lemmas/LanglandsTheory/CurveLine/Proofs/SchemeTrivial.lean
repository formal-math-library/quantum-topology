import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentValues
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Mathlib.RingTheory.PicardGroup

/-!
# Idempotent lines on a scheme are trivial

A crystal on a scheme with homology in degree zero alone at the points of finite type, an
invertible module there, which is its own square, is the structure crystal.

## Main results

* `LanglandsTheory.CrystalPoint.sheafClass_eq_one_of_idempotent_lines`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack TensorProduct

noncomputable section

namespace LanglandsTheory.CrystalPoint

/-- Invertibility of a module passes along an isomorphism of rings. -/
private theorem invertible_of_ringEquiv {A B M : Type*} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module B M] [Module A M] (e : A ≃+* B) (he : ∀ (a : A) (m : M), a • m = e a • m)
    [Module.Invertible A M] : Module.Invertible B M := by
  let := e.toRingHom.toAlgebra
  have : IsScalarTower A B M := ⟨fun a b m => by
    rw [Algebra.smul_def, mul_smul, he]
    rfl⟩
  refine Module.Invertible.congr (R := B) (M := B ⊗[A] M)
    { LinearMap.liftBaseChange B (LinearMap.id : M →ₗ[A] M) with
      invFun := fun m => 1 ⊗ₜ[A] m
      left_inv := fun t => ?_
      right_inv := fun m => by simp }
  induction t with
  | zero => simp
  | tmul b m =>
    obtain ⟨a, rfl⟩ := e.surjective b
    have h : e a = a • (1 : B) := (mul_one _).symm.trans (Algebra.smul_def a (1 : B)).symm
    dsimp only
    rw [show (LinearMap.liftBaseChange B (LinearMap.id : M →ₗ[A] M)).toFun (e a ⊗ₜ[A] m) =
      e a • m by simp, ← he, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← h]
  | add t t' ht ht' =>
    simp only [LinearMap.toFun_eq_coe] at ht ht' ⊢
    rw [map_add, TensorProduct.tmul_add, ht, ht']

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The algebra of a point of finite type is discrete. -/
theorem homologyVanishes_unit_finiteTypePoints
    (F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌) (z : CrystalPoint
      (schemePrestack X)) {m : ℤ} (hm : 0 < m) :
    (SemifreeModule.unit (sheafPair F (dgPoint z)).alg.1.obj).toDGModule.HomologyVanishes m := by
  have key : (sheafPair F (dgPoint z)).alg = resolvedObj k z.alg :=
    (alg_sheafPair F (dgPoint z)).trans (congrArg algebraOf (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((Prestack.isPullback_dgPoints (schemePrestack X).deRham).lift_snd _ _
        (toDeRham_proj _)) (op ⦋0⦌)) (nerveEquiv.symm z)))
  rw [key]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  exact (SemifreeModule.homologyVanishes_unit_iff _).2 fun a ha hd =>
    CommDGAlgCat.mem_homogeneousBoundaries.1 (mem_homogeneousBoundaries_resolvedAlgebras k z.alg
      (by omega) ⟨a, CommDGAlgCat.mem_homogeneousCycles.2 ⟨ha, hd⟩⟩)

/-- **An idempotent crystal on a scheme that is a line at the points of finite type is the
structure crystal.** -/
theorem sheafClass_eq_one_of_idempotent_lines (hT : InfinityCat.IsEquivalence (toAnimated k))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass F * sheafClass F = sheafClass F)
    (hc : ∀ z : CrystalPoint (schemePrestack X), Algebra.FiniteType k z.alg →
      ∀ a, ∀ n : ℤ, n ≠ 0 →
        ((valueTuple (schemePrestack X).deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n)
    (hinv : ∀ z : CrystalPoint (schemePrestack X), Algebra.FiniteType k z.alg →
      Module.Invertible z.alg ((modules F).obj z).module) :
    sheafClass F = 1 := by
  refine LanglandsTheory.sheafClass_eq_one_of_idempotent_lines
    (isEquivalence_restrict_ofReductionPoint X hT) h (fun p m hm => ?_) (fun p m hm => ?_)
    fun p => ?_
  all_goals
    obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective p
    have hp : (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm z) =
        dgPoint ((ofReductionPoint X).obj z) :=
      congrArg ((toDgPoints _).app _) (ComposableArrows.ext₀ rfl)
    rw [hp]
  · exact homologyVanishes_unit_finiteTypePoints F ((ofReductionPoint X).obj z) hm
  · have := hc ((ofReductionPoint X).obj z) z.1.property
    rw [← tuple_sheafPair] at this
    exact this 0 m hm
  · let w := (ofReductionPoint X).obj z
    have := hinv w z.1.property
    exact invertible_of_ringEquiv (A := w.alg) (B := ((modules F).obj w).ring)
      (M := ((modules F).obj w).module)
      (CommAlgCat.algEquivOfIso (modulesRingIso F w)).toRingEquiv fun _ _ => rfl

end LanglandsTheory.CrystalPoint

end
