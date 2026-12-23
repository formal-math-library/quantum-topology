/-
The turns of functions to the circle along loops and the classes of one-cocycles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.SphereCocycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.HalfClassFibre.TorsionFreeQuotient
import Canon.Lemmas.SingularCohomology.One

/-!
# Turns along loops

On the simplex of a loop the turns of a map to the circle are its winding number.  On a space
homeomorphic to a handlebody every one-cocycle has on the loops the windings of a map to the
circle.

## Main results

* `SpinorCocycle.factorCochain_ofPath`: the turns on a loop.
* `SpinorCocycle.exists_circleMap_of_cocycle`: cocycles of a handlebody.
-/

open Set AlgebraicTopology SingularSimplex Bruschlinsky
open scoped unitInterval Real

noncomputable section

namespace FurtherProofs.RationalSurgery.SpinorCocycle

variable {X : Type} [TopologicalSpace X]

/-- The class of a loop in the abelianised fundamental group. -/
@[reducible] def loopAb {x : X} (γ : Path x x) : Additive (Abelianization (FundamentalGroup X x)) :=
  Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- On the simplex of a loop the turns of a map to the circle are its winding number. -/
theorem factorCochain_ofPath (c : C(X, Circle)) {x : X} (γ : Path x x) :
    factorCochain (fun y => (c y : ℂ)) (ofPath γ) = loopPairing x (cls c) (loopAb γ) := by
  set f : stdSimplex ℝ (Fin 2) → ℂ := (fun y => (c y : ℂ)) ∘ toMap (ofPath γ)
  have hf : Continuous f :=
    continuous_subtype_val.comp (c.continuous.comp (toMap (ofPath γ)).continuous)
  have h0 : ∀ t, f t ≠ 0 := fun t => Circle.coe_ne_zero _
  obtain ⟨l, hl, hle⟩ := exists_log hf h0
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hv0 : toMap (ofPath γ) (stdSimplex.vertex 0) = x := by
    rw [toMap_ofPath]
    simp [stdSimplex.vertex]
  have hv1 : toMap (ofPath γ) (stdSimplex.vertex 1) = x := by
    rw [toMap_ofPath]
    simp [stdSimplex.vertex]
  have hcast := cast_factorCochain (c := fun y => (c y : ℂ)) hf h0
  rw [hv0, hv1, sub_self, sub_zero, logTurn_eq hl hle] at hcast
  let e := stdSimplexHomeomorphUnitInterval
  let Γ : C(I, ℝ) := ⟨fun t => (l (e.symm t)).im,
    Complex.continuous_im.comp (hl.comp e.symm.continuous)⟩
  have hΓ : ∀ t, Circle.exp (Γ t) = c (γ t) := fun t => by
    refine Subtype.ext ?_
    have h := hle (e.symm t)
    have hn : (l (e.symm t)).re = 0 := by
      have := congrArg (fun z : ℂ => ‖z‖) h
      simpa [Complex.norm_exp, f, Circle.norm_coe, Real.exp_eq_one_iff] using this
    have ht : toMap (ofPath γ) (e.symm t) = γ t := by
      rw [toMap_ofPath]
      exact congrArg γ (e.apply_symm_apply t)
    rw [show (c (γ t) : ℂ) = f (e.symm t) by simp [f, ht], ← h, Circle.coe_exp]
    congr 1
    exact Complex.ext (by simpa [Γ] using hn.symm) (by simp [Γ])
  symm
  show Multiplicative.toAdd (Circle.fundamentalGroupEquiv (c x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map c.continuous)))) = _
  rw [(Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map c.continuous) Γ (fun t => hΓ t)
    (factorCochain (fun y => (c y : ℂ)) (ofPath γ))).2 ?_]
  · rfl
  have h1 : e.symm 1 = stdSimplex.vertex 1 := e.injective
    ((e.apply_symm_apply 1).trans stdSimplexHomeomorphUnitInterval_one.symm)
  have h2 : e.symm 0 = stdSimplex.vertex 0 := e.injective
    ((e.apply_symm_apply 0).trans stdSimplexHomeomorphUnitInterval_zero.symm)
  show (l (e.symm 1)).im = (l (e.symm 0)).im + _
  rw [h1, h2, hcast]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- Maps to the circle with equal windings along the loops at one point have one class. -/
theorem eq_of_loopPairing_loopAb [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x : X}
    {a b : H1 X} (h : ∀ γ : Path x x, loopPairing x a (loopAb γ) = loopPairing x b (loopAb γ)) :
    a = b := by
  rw [← sub_eq_zero]
  refine eq_zero_of_loopPairing_eq_zero x _ fun z => ?_
  have e : loopPairing x a = loopPairing x b := addMonoidHom_ext_of fun q => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q)
    have hq : q = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by rw [hγ]
    rw [hq]
    exact h γ
  rw [map_sub, AddMonoidHom.sub_apply, e, sub_self]

/-- **Cocycles of a handlebody**: their values on loops are the windings of a map to the
circle. -/
theorem exists_circleMap_of_cocycle [PathConnectedSpace X] {g : ℕ}
    (e : X ≃ₜ Manifold3.handlebody g) (x : X) {a : singularCochain X ℤ 1}
    (ha : singularCoboundary ℤ X ℤ 1 a = 0) :
    ∃ b : C(X, Circle), ∀ γ : Path x x, a (ofPath γ) = loopPairing x (cls b) (loopAb γ) := by
  let φ : SingularCochain.oneCocycles X ℤ :=
    ⟨a, (singularCocycles_one_eq ℤ X ℤ).le (mem_singularCocycles_iff.2 ha)⟩
  let θ : Additive (Abelianization (FundamentalGroup X x)) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight (SingularCochain.loopHom x φ)))
  obtain ⟨w, hw⟩ := SeibergWitten.exists_loopPairing_eq e x θ
  obtain ⟨b, rfl⟩ := cls_surjective w
  exact ⟨b, fun γ => (DFunLike.congr_fun hw (loopAb γ)).symm⟩

end FurtherProofs.RationalSurgery.SpinorCocycle
