import Canon.Lemmas.LanglandsStatement.Whittaker.ProportionalIsos
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoIdentification
import Canon.Lemmas.SatakeTheory.ArcOrbits.TorusSeries

/-!
# The choice of an identification with the torus bundle `ρ(ω)`

Two identifications of a torus bundle with `ρ(ω)` give, for every simple root, isomorphisms of its
line with `ω` that differ by a constant. These constants are the values of the simple roots at one
point of the torus.

## Main results

* `LanglandsStatement.RhoIdentification.exists_torusPoint`: the point of the torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SatakeTheory

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {θ θ' : CanonicalSquareRoot C.hom}

/-- **The choice of an identification is harmless**: the isomorphisms that another one gives at the
simple roots are the first ones times the values of the roots at a point of the torus. -/
theorem RhoIdentification.exists_torusPoint (hG : IsReductive k H)
    (i : RhoIdentification P.toBorelTorus θ F) (j : RhoIdentification P.toBorelTorus θ' F) :
    ∃ t : AddMonoidAlgebra k X →ₐ[k] k, ∀ α ∈ P.simpleRoots,
      ∀ κ κ' : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom,
        i.IsRootIso κ → j.IsRootIso κ' → ∀ (U : C.left.Opens) s,
          κ'.hom.app U s = (show Γ(C.left, U) from algebraMap k (overSections C.hom U)
            (t (AddMonoidAlgebra.single α 1))) • κ.hom.app U s := by
  choose κ hκ hκu using fun α : P.simpleRoots => i.existsUnique_isRootIso hG α.2
  choose κ' hκ' hκu' using fun α : P.simpleRoots => j.existsUnique_isRootIso hG α.2
  have hL (α : P.simpleRoots) :
      (F.associatedBundle (FDComod.character k α.1)).IsInvertible :=
    (StatementNotions.isInvertible_of_rank_one
      (isLocallyFreeOfRank_one_canonicalBundle C.hom)).of_iso (κ α).symm
  choose u hu using fun α => exists_units_app_eq_smul C.hom (hL α) (κ α) (κ' α)
  obtain ⟨ξ, hξ⟩ := HeckeSlices.exists_powerSeries_character hG P.toBorelTorus
    (fun α => PowerSeries.C (u α).1) fun α => (u α).isUnit.map PowerSeries.C
  let t : AddMonoidAlgebra k X →ₐ[k] k := AddMonoidAlgebra.lift k k X
    ((PowerSeries.constantCoeff (R := k)).toMonoidHom.comp ξ)
  have ht (α : P.simpleRoots) : t (AddMonoidAlgebra.single α.1 1) = (u α).1 := by simp [t, hξ α]
  refine ⟨t, fun α hα η η' h h' U s => ?_⟩
  rw [hκu ⟨α, hα⟩ η h, hκu' ⟨α, hα⟩ η' h']
  exact (hu ⟨α, hα⟩ U s).trans (by rw [← ht])

end LanglandsStatement

end
