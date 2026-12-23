import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas

/-!
# The group of a web

The group of the quotient stack of a web is a product of groups of invertible matrices. So it has a
universal point over an integral domain, and it is connected.

## Main results

* `WebsterWilliamson.Web.existsUnique_mapGroup`: the universal point.
* `WebsterWilliamson.Web.hasConnectedGroup`: the group is connected.
* `WebsterWilliamson.Web.isConnectedCover_fromSpace`: the space is a connected cover.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ} (k : Type)

/-- The coordinate ring of a product of groups of block diagonal matrices is an integral domain. -/
theorem blockSubgroup.isDomain_coordinateRing {ι : Type} [Fintype ι] (b : ι → Fin N → Fin N)
    [Field k] : IsDomain (CoordinateRing b k) := by
  obtain ⟨f, -, -⟩ := existsUnique_map_universal (k := k) b (B := k) 1
  have := f.toRingHom.domain_nontrivial
  have h := IsLocalization.Away.algebraMap_isUnit (S := CoordinateRing b k) (determinant b k)
  exact IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors fun h' ↦
    h.ne_zero ((congrArg (algebraMap _ (CoordinateRing b k)) h').trans (map_zero _)))

namespace Web

variable (W : Web N)

/-- The group of a web has a universal point. -/
theorem existsUnique_mapGroup [Fintype W.Edge] [CommRing k] (B : Type) [CommRing B] [Algebra k B]
    (y : (W.stack k).Group B) : ∃! f : blockSubgroup.CoordinateRing W.edge k →ₐ[k] B,
      mapGroup (S := W.stack k) f (blockSubgroup.universal W.edge k) = y :=
  blockSubgroup.existsUnique_map_universal W.edge y

/-- The group of a web is connected. -/
theorem hasConnectedGroup [Finite W.Edge] [Field k] : (W.stack k).HasConnectedGroup := by
  intro L _ _ t
  let := Fintype.ofFinite W.Edge
  obtain ⟨a, ha, -⟩ := W.existsUnique_mapGroup L L 1
  obtain ⟨b, hb, -⟩ := W.existsUnique_mapGroup L L t
  exact ⟨blockSubgroup.CoordinateRing W.edge L, _, blockSubgroup.isDomain_coordinateRing L _,
    inferInstance, IsScalarTower.toAlgHom k L _, blockSubgroup.universal W.edge L,
    a.restrictScalars k, b.restrictScalars k, AlgHom.ext a.commutes, AlgHom.ext b.commutes, ha, hb⟩

/-- The space of a web is a connected cover of the quotient stack. -/
theorem isConnectedCover_fromSpace [Finite W.Edge] [Field k] (F : Type) [CommRing F] [Algebra k F] :
    (W.stack k).fromSpace.IsConnectedCover F :=
  let := Fintype.ofFinite W.Edge
  QuotientStack.isConnectedCover_fromSpace (W.existsUnique_mapGroup k) (W.hasConnectedGroup k) F

end Web

end WebsterWilliamson
