import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.Rank

/-!
# The rank of a map over an integral scheme

## Main results

* `FurtherNotions.StableMap.finrank_iso_comp`: an isomorphism of the source does not change the rank.
* `FurtherNotions.StableMap.finrank_apply_of_isOpenImmersion`: an open immersion has rank one.
* `FurtherNotions.StableMap.finrank_eq_zero`: the rank vanishes outside of the closure of the image.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace FurtherNotions.StableMap

variable {X X' Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- An isomorphism of the source does not change the rank of a map. -/
theorem finrank_iso_comp (e : X' ≅ X) (y : Y) : (e.hom ≫ f).finrank y = f.finrank y := by
  obtain ⟨V, hV, hy, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  rw [finrank_eq_sectionsRank _ hV hy, finrank_eq_sectionsRank _ hV hy]
  let := (f.app V).hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(X', e.hom ⁻¹ᵁ f ⁻¹ᵁ V) := ((e.hom ≫ f).app V).hom.toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _)
    (asIso (e.hom.app (f ⁻¹ᵁ V))).commRingCatIsoToRingEquiv (RingHom.ext fun r => ?_)).symm
  exact ConcreteCategory.congr_hom (Scheme.Hom.comp_app e.hom f V) r

/-- An open immersion has rank one at the points of its image. -/
theorem finrank_apply_of_isOpenImmersion [IsOpenImmersion f] (x : X) : f.finrank (f x) = 1 := by
  obtain ⟨V, hV, hx, hle⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := f.opensRange)
    ⟨x, rfl⟩
  rw [finrank_eq_sectionsRank f hV hx]
  have := f.isIso_app V hle
  have : Nonempty V := ⟨⟨f x, hx⟩⟩
  let := (f.app V).hom.toAlgebra
  exact (LinearEquiv.ofBijective (Algebra.linearMap Γ(Y, V) Γ(X, f ⁻¹ᵁ V))
    (ConcreteCategory.bijective_of_isIso (f.app V))).finrank_eq.symm.trans
      (Module.finrank_self _)

/-- The rank of a map vanishes at a point outside of the closure of its image. -/
theorem finrank_eq_zero {y : Y} (hy : y ∉ closure (Set.range f)) : f.finrank y = 0 := by
  obtain ⟨V, hV, hyV, hle⟩ := exists_isAffineOpen_mem_and_subset (x := y)
    (U := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩) hy
  rw [finrank_eq_sectionsRank f hV hyV]
  have h : f ⁻¹ᵁ V = ⊥ := eq_bot_iff.2 fun x hx => hle hx (subset_closure ⟨x, rfl⟩)
  have : Subsingleton Γ(X, f ⁻¹ᵁ V) := by
    rw [h]
    infer_instance
  have : Nonempty V := ⟨⟨y, hyV⟩⟩
  let := (f.app V).hom.toAlgebra
  exact Module.finrank_zero_of_subsingleton

end FurtherNotions.StableMap
