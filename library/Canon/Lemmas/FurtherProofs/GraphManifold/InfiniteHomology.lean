/-
Spaces with a map to the circle that winds around a loop have infinite first homology.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.CircleDegree
import Canon.Manifold3.RationalHomologySphere

/-!
# Maps to the circle and the order of the first homology

A map to the circle gives an integral class of degree one.  If the first homology is finite, this
class vanishes, and the map winds around no loop.

## Main result

* `GraphManifold.firstHomologyOrder_eq_zero_of_degree_ne_zero`
-/

universe u

namespace FurtherProofs.GraphManifold

variable {Y : Type u} [TopologicalSpace Y]

/-- A map to the circle kills the loops of a space with finite first homology. -/
theorem map_eq_one_of_firstHomologyOrder_ne_zero (h : Manifold3.firstHomologyOrder Y ≠ 0)
    (F : C(Y, Circle)) (y : Y) (p : FundamentalGroup Y y) : FundamentalGroup.map F y p = 1 := by
  have hfin := Nat.finite_of_card_ne_zero h
  let ψ : ModuleCat.of ℤ (ULift.{u} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let G : C(Y, ULift.{u} Circle) := ⟨fun y => ⟨F y⟩, by fun_prop⟩
  let D : C(ULift.{u} Circle, Circle) := ⟨ULift.down, by fun_prop⟩
  have : PathConnectedSpace (ULift.{u} Circle) :=
    (Equiv.ulift.symm.surjective).pathConnectedSpace continuous_uliftUp
  obtain ⟨N, hN, h1⟩ := (isOfFinAddOrder_of_finite
    (Hurewicz.loopClass ψ y (Additive.ofMul p))).exists_nsmul_eq_zero
  have h2 : Hurewicz.loopClass ψ (G y) (Additive.ofMul (FundamentalGroup.map G y p ^ N)) = 0 := by
    rw [ofMul_pow, map_nsmul]
    have h3 := Hurewicz.loopClass_map ψ G y (Additive.ofMul p)
    rw [toMul_ofMul] at h3
    rw [← h3, ← map_nsmul, h1, map_zero]
  rw [Hurewicz.loopClass_eq_zero_iff] at h2
  have h4 := Abelianization.commutator_subset_ker
    ((Circle.fundamentalGroupEquiv (F y)).toMonoidHom.comp (FundamentalGroup.map D (G y))) h2
  rw [MonoidHom.mem_ker, map_pow] at h4
  have h5 : FundamentalGroup.map D (G y) (FundamentalGroup.map G y p) =
      FundamentalGroup.map F y p := by
    induction p using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [← h5]
  exact (MulEquiv.map_eq_one_iff (Circle.fundamentalGroupEquiv (F y))).1
    ((pow_eq_one_iff_left hN.ne').1 h4)

/-- **A space with a map to the circle that winds around a loop has infinite first homology.** -/
theorem firstHomologyOrder_eq_zero_of_degree_ne_zero {F : C(Y, Circle)} {γ : C(Circle, Y)}
    (h : Circle.degree (F.comp γ) ≠ 0) : Manifold3.firstHomologyOrder Y = 0 := by
  by_contra h0
  have : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  obtain ⟨φ, hφ⟩ := Circle.exists_lift_of_forall_map_eq_one (F.comp γ) 1 fun p => by
    refine Eq.trans ?_ (map_eq_one_of_firstHomologyOrder_ne_zero h0 F (γ 1)
      (FundamentalGroup.map γ 1 p))
    induction p using Path.Homotopic.Quotient.ind with | mk γ => rfl
  refine h (Circle.degree_eq_of_lift (F := fun t => φ (Circle.exp t)) (by fun_prop)
    (fun t => hφ _) (t := 0) ?_)
  rw [zero_add, Circle.exp_two_pi, Circle.exp_zero, Int.cast_zero, zero_mul, add_zero]

end FurtherProofs.GraphManifold
