/-
The homology of closed three-orbifolds with data of instanton homology.
-/
import Canon.Lemmas.GaugeAnalysis.CubePages
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.SingularCube.OfMatrices

/-!
# The homology of a slice

The chains of a slice are the free group on its generators, and the differential counts
trajectories.

## Main definitions

* `FurtherProofs.Orbifold.FloerSlice.Chain`: the chain group.
* `FurtherProofs.Orbifold.FloerSlice.boundary`: the differential.
* `FurtherProofs.Orbifold.FloerSlice.homology`: the homology.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.nonempty_homology_equiv_int`: slices with one generator.
* `FurtherProofs.Orbifold.FloerSlice.isChainHom_ofMatrix`: chain maps.
-/

open Matrix SingularInstanton GaugeAnalysis.CubePages

noncomputable section

namespace FurtherProofs.Orbifold.FloerSlice

open SingularCube (ofMatrix ofMatrix_apply)

variable (N : FloerSlice)

/-- The chain group. -/
abbrev Chain : Type := N.Generator →₀ ℤ

/-- The differential as an endomorphism of the chain group. -/
def boundary : N.Chain →+ N.Chain := ofMatrix N.differential

/-- The homology. -/
def homology : AddCommGrpCat := homologyOfBoundary N.boundary

instance : Module.Finite ℤ N.homology := by
  have : Module.Finite ℤ N.boundary.ker :=
    .of_injective N.boundary.ker.subtype.toIntLinearMap Subtype.val_injective
  exact .of_surjective (QuotientAddGroup.mk' (N.boundary.range.addSubgroupOf
    N.boundary.ker)).toIntLinearMap (QuotientAddGroup.mk'_surjective _)

variable {N} {K : FloerSlice}

/-- The homology of a slice with one generator. -/
theorem nonempty_homology_equiv_int (h : Nat.card N.Generator = 1) :
    Nonempty (N.homology ≃+ ℤ) := by
  obtain ⟨s, hs⟩ := Nat.card_eq_one_iff_exists.1 h
  have h1 : N.boundary = 0 := AddMonoidHom.ext fun c => Finsupp.ext fun y =>
    (ofMatrix_apply _ c y).trans <| Finset.sum_eq_zero fun x _ => by
      rw [hs x, hs y, N.differential_self, mul_zero]
  have : Subsingleton N.Generator := ⟨fun x y => (hs x).trans (hs y).symm⟩
  let f : N.Chain →+ N.homology := (classOf N.boundary).comp
    ((AddMonoidHom.id _).codRestrict _ fun c => DFunLike.congr_fun h1 c)
  refine ⟨(AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun c hc => ?_, fun x => ?_⟩
    ).symm.trans (Finsupp.uniqueAddEquiv s)⟩
  · obtain ⟨y, hy⟩ := classOf_eq_zero_iff.1 hc
    exact hy.symm.trans (DFunLike.congr_fun h1 y)
  · obtain ⟨c, rfl⟩ := classOf_surjective _ x
    exact ⟨c.1, rfl⟩

theorem coe_ofMatrix {S S' : Type*} [Fintype S] [Finite S'] (A : Matrix S S' ℤ) (c : S →₀ ℤ) :
    ⇑(ofMatrix A c) = c ᵥ* A :=
  funext fun _ => ofMatrix_apply A c _

/-- A matrix which commutes with the differentials is a map of chains. -/
theorem isChainHom_ofMatrix {A : Matrix N.Generator K.Generator ℤ}
    (hA : N.differential * A = A * K.differential) :
    IsChainHom N.boundary K.boundary (ofMatrix A) := fun c => DFunLike.coe_injective <| by
  rw [boundary, boundary, coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, vecMul_vecMul,
    vecMul_vecMul, hA]

end FurtherProofs.Orbifold.FloerSlice
