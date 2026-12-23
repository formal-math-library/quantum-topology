/-
No category is both Tannakian and super-Tannakian.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.TransparentTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.SignedTrace
import Mathlib.RepresentationTheory.Tannaka

/-!
# Tannakian and super-Tannakian categories exclude each other

A braided linear category in characteristic zero is not equivalent both to the representations of a
finite group and to those of a finite supergroup with a nontrivial parity element.

* `CategoryTheory.IsTannakian.not_isSuperTannakian`
-/

universe w v u

open FurtherProofs.EmergentFermions TensorCat

namespace CategoryTheory

/-- No category is both Tannakian and super-Tannakian, in characteristic zero. The signed trace of
the identity of the regular representation is the trace of the parity element, which is zero, but
without signs it is a dimension. -/
theorem IsTannakian.not_isSuperTannakian {k : Type w} [Field k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (h : IsTannakian k C) : ¬ IsSuperTannakian k C := by
  rintro ⟨G, _, _, u, hu, hu2, e, _, hl, hb⟩
  obtain ⟨H, _, _, d, _, _⟩ := h
  classical
  have := Fintype.ofFinite G
  have h2 : u ^ 2 = 1 := hu2 ▸ pow_orderOf_eq_one u
  have h1 : u ≠ 1 := fun h => by simp [h] at hu2
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨h2⟩
  let E : C ≌ FDRep.Super k G u := e
  let _ : E.functor.Braided := { toMonoidal := (inferInstance : e.functor.Monoidal), braided := hb }
  let _ := inverseBraided E
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  have : E.functor.Additive := this
  have : E.functor.Linear k := hl
  have : E.inverse.Linear k := E.inverseLinear k
  let F : FDRep.Super k G u ⥤ FDRep k H := E.inverse ⋙ d.functor
  let X : FDRep k G := FDRep.of (TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G))
  have hF := @trace_map k _ G H _ _ u hu 1 (Subgroup.one_mem _) _ ((pow_two u).symm.trans h2)
    (one_mul 1) F (inferInstance : F.Monoidal) (inferInstance : F.Linear k) (fun X Y => by
      rw [FurtherTheory.superBraiding_one]
      exact Functor.LaxBraided.braided (F := F) X Y) X (𝟙 X)
  have h3 : LinearMap.trace k (G → k) (TannakaDuality.FiniteGroup.leftRegular u) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k G), Matrix.trace]
    exact Finset.sum_eq_zero fun g _ => by simp [h1]
  have h4 : LinearMap.trace k (F.obj X) LinearMap.id = 0 := by
    refine Eq.trans (congrArg _ (LinearMap.ext fun v => Eq.symm ?_)) (hF.trans h3)
    exact (congr($(F.map_id X).hom.hom.hom ((F.obj X).ρ 1 v))).trans
      (LinearMap.congr_fun (map_one (F.obj X).ρ) v)
  rw [LinearMap.trace_id, Nat.cast_eq_zero, Module.finrank_eq_zero_iff_of_free] at h4
  have h5 : 𝟙 X = 0 := F.map_injective (Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext
    fun v => h4.elim _ _)))
  exact one_ne_zero (congrFun congr($(h5).hom.hom.hom (1 : G → k)) 1)

end CategoryTheory
