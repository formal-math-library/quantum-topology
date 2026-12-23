import Canon.Bridge.Proofs.FactorizationHomology.Existence.Underlying
import Canon.Published2.MarkedInterval

/-!
# The module category of the surface of a gluing pattern

The proofs on moduli algebras work with the surface of a gluing pattern and its marked interval.
`FactorizationHomology.Bridge.ModuleOfPattern` says of a module category with an object that it is
the factorization homology of this surface for a given functor on families of surfaces, and of the
functor that this induces on surfaces.  The official `Published2.MarkedInterval.IsPointedModule`
says the same of every surface with a marked interval, for some functor.

## Main results

* `Published2.Links.MarkedInterval.moduleOfPattern_iff`: for a given functor.
* `Published2.Links.MarkedInterval.exists_moduleOfPattern_iff`: for some functor.
-/

universe w

open CategoryTheory MonoidalCategory PrTensor InfinityCat FactorizationHomology
open FactorizationHomology.Bridge

namespace Published2.Links.MarkedInterval

variable {k : Type w} [Field k] {A M : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} {n : ℕ} {P : Surface.GluingPattern n} {O : M.carrier}

/-- For a functor `𝔽` on families of surfaces and a functor `F` on surfaces, the notion of the
proofs says that `F` is the restriction of `𝔽`, that the module category is the official one of
the marked interval for `𝔽`, and that the object is the official distinguished object for `𝔽`. -/
theorem moduleOfPattern_iff {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2})} :
    ModuleOfPattern θ P 𝔽 F M O ↔
      F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 ∧
        IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{w + 1} P).2 A θ M ∧
        IsDistinguishedObject 𝔽 (GluingPattern.markedInterval.{w + 1} P).1 M O := by
  refine ⟨fun h => ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩, fun ⟨hF, hM, hO⟩ => ?_⟩
  obtain ⟨F', h⟩ := exists_moduleOfPattern P O hM hO
  obtain rfl : F = F' := (cancel_mono (underlying (PrOp.proj k)).ι).1 (hF.trans h.1.symm)
  exact h

/-- A module category with an object is, in the sense of the proofs, that of the surface of a gluing
pattern for some functor exactly when it is officially the factorization homology of this surface
with its marked interval, for all locally finitely presentable coefficients over a field. -/
theorem exists_moduleOfPattern_iff :
    (∃ 𝔽 F, ModuleOfPattern θ P 𝔽 F M O) ↔
      Published2.MarkedInterval.IsPointedModule (GluingPattern.markedInterval.{w + 1} P).2 A θ M
        O := by
  refine ⟨fun ⟨𝔽, F, h⟩ => ⟨𝔽, h.2.2.2⟩, fun ⟨𝔽, hM, hO⟩ => ?_⟩
  exact ⟨𝔽, exists_moduleOfPattern P O hM hO⟩

end Published2.Links.MarkedInterval
