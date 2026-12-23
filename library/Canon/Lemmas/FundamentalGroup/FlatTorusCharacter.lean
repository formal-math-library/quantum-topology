/-
Characters of the first homology of the torus.
-/
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Characters of the first homology group of the torus

For every element `a` of a commutative group some character of `H₁(ℝᵈ⁺¹ / ℤᵈ⁺¹)` takes exactly
the powers of `a` as values: it is `a` raised to the winding number of the first coordinate.

## Main results

* `Manifold.FlatTorus.exists_monoidHom_homology_eq_zpow`: the character.
-/

open AlgebraicTopology

namespace Manifold.FlatTorus

/-- For every element `a` of a commutative group there is a character of the first homology of
the torus that takes the value `a` and only powers of `a`. -/
theorem exists_monoidHom_homology_eq_zpow {d : ℕ} {A : Type*} [CommGroup A] (a : A) :
    ∃ φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus (d + 1)))) →* A,
      (∃ g, φ g = a) ∧ ∀ g, ∃ k : ℤ, φ g = a ^ k := by
  have := pathConnectedSpace (d + 1)
  let w : FundamentalGroup (FlatTorus (d + 1)) 0 →* Multiplicative ℤ :=
    (Pi.evalMonoidHom (fun _ : Fin (d + 1) => Multiplicative ℤ) 0).comp
      (windingEquiv (d + 1)).toMonoidHom
  let f : Abelianization (FundamentalGroup (FlatTorus (d + 1)) 0) →* A :=
    Abelianization.lift ((zpowersHom A a).comp w)
  let e := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (0 : FlatTorus (d + 1))
  let φ : Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus (d + 1)))) →* A :=
    f.comp (AddMonoidHom.toMultiplicativeLeft e.symm.toAddMonoidHom)
  have hφ : ∀ p : FundamentalGroup (FlatTorus (d + 1)) 0,
      φ (Multiplicative.ofAdd (e (Additive.ofMul (Abelianization.of p)))) =
        a ^ Multiplicative.toAdd (w p) := fun p => by
    show f (Additive.toMul (e.symm (e (Additive.ofMul (Abelianization.of p))))) = _
    rw [e.symm_apply_apply, toMul_ofMul, Abelianization.lift_apply_of]
    rfl
  refine ⟨φ, ⟨_, (hφ ((windingEquiv (d + 1)).symm
    (Pi.mulSingle 0 (Multiplicative.ofAdd (1 : ℤ))))).trans ?_⟩, fun g => ?_⟩
  · simp [w]
  · obtain ⟨c, hc⟩ := e.surjective (Multiplicative.toAdd g)
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    refine ⟨Multiplicative.toAdd (w p), ?_⟩
    rw [← hφ p, show Abelianization.of p = Additive.toMul c from hp, ofMul_toMul, hc,
      ofAdd_toAdd]

end Manifold.FlatTorus
