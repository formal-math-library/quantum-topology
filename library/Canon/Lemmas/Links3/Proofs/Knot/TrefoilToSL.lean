import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Links3.Knot.TrefoilModular

/-!
# The homomorphism of the trefoil group to `SL(2, ℤ)`

The group `⟨x, y | x² = y³⟩` of the trefoil is mapped to `SL(2, ℤ)` to tell meridians apart.  This
homomorphism is `Published3.trefoilToSL`.

## Main result

* `Published3.Links.TrefoilToSL.existsUnique_toSL_eq`.
-/

namespace Published3.Links.TrefoilToSL

/-- **The trefoil group and `SL(2, ℤ)`.**  Exactly one isomorphism of the two copies of the group
`⟨x, y | x² = y³⟩` sends generators to generators, and it carries the one homomorphism to
`SL(2, ℤ)` to the other. -/
theorem existsUnique_toSL_eq :
    ∃! e : PresentedGroup {FreeGroup.zpowRelator 2 3} ≃* TorusKnotGroup 2 3,
      (e (PresentedGroup.of 0) = TorusKnotGroup.a 2 3 ∧
        e (PresentedGroup.of 1) = TorusKnotGroup.b 2 3) ∧
      ∀ g, trefoilToSL (e g) = Knot.TrefoilMeridian.toSL g := by
  refine ⟨MulEquiv.refl (PresentedGroup {FreeGroup.zpowRelator 2 3}), ⟨⟨rfl, rfl⟩, fun g => ?_⟩,
    fun e he => MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun i => ?_)⟩
  · refine DFunLike.congr_fun (f := trefoilToSL)
      (TorusKnotGroup.hom_ext (ψ := Knot.TrefoilMeridian.toSL) ?_ ?_) g
    · exact (TorusKnotGroup.lift_a _ _ _).trans Knot.TrefoilMeridian.toSL_of_zero.symm
    · exact ((TorusKnotGroup.lift_b _ _ _).trans (by decide +kernel)).trans
        Knot.TrefoilMeridian.toSL_of_one.symm
  · fin_cases i
    exacts [he.1.1, he.1.2]

end Published3.Links.TrefoilToSL
