import Canon.Lemmas.FurtherNotions.CollarBundles
import Canon.Lemmas.FurtherNotions.GluedExcision.Monoidal
import Canon.FurtherNotions.CollarPreimages

/-!
# The preimage functor of a function with values in an interval

Let `f` be a function on a finitary manifold `W` that is a bundle over the interior of an interval
`J`, and let the preimages of the disks in `J` be finitary. Then `f` has exactly one preimage
functor. It is symmetric monoidal and sends isotopy equivalences to equivalences, so that it is a
symmetric monoidal functor on the ∞-category of disks in `J`.

## Main results

* `ComparisonTheorems.IntervalModules.existsUnique_isPreimageFunctor_iff`
* `ComparisonTheorems.IntervalModules.IsPreimageFunctor.isSymMonFunctor_and_isLocallyConstant`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Set InfinityCat FactorizationHomology FurtherTheory
  FurtherNotions

namespace ComparisonTheorems.IntervalModules

variable {n : ℕ} {J : Set ℝ} {W : Type u} [TopologicalSpace W] {f : C(W, ℝ)}

/-- **The preimage functor.** A function `f` with values in an interval `J` that is more than a
point has a preimage functor exactly when it is a bundle of manifolds over the interior of `J` and
the preimages of the disks in `J` are finitary, and there is only one. -/
theorem existsUnique_isPreimageFunctor_iff (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    (hf : ∀ x, f x ∈ J) :
    (∃! F : ((IntervalOp.{u} J).1 ⟶ (GluedMfldOp.{u} n).1) ×
        (nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1),
      IsPreimageFunctor n J f F.1 F.2) ↔
    (∀ t : interior J, ∃ (Y : Type u) (_ : TopologicalSpace Y)
      (e : Bundle.Trivialization Y ((interior J).restrictPreimage f)),
        IsCollarGluing.IsManifold (n - 1) Y ∧ t ∈ e.baseSet) ∧
      IsGluedManifold n W ∧ ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U) := by
  constructor
  · rintro ⟨F, ⟨-, -, -, hb, hW, hU, -, -⟩, -⟩
    exact ⟨hb, hW, hU⟩
  · rintro ⟨hb, hW, hU⟩
    refine ⟨⟨_, _⟩, ⟨hJ, hJ', hf, hb, hW, hU, rfl, rfl⟩, ?_⟩
    rintro ⟨P, c⟩ ⟨-, -, -, -, _, _, hP, hc⟩
    exact Prod.ext hP hc

variable {P : (IntervalOp.{u} J).1 ⟶ (GluedMfldOp.{u} n).1}
  {c : nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1}

/-- **The preimage functor is a symmetric monoidal functor on the ∞-category of disks in `J`**: it
sends disjoint unions to disjoint unions, and isotopy equivalences to equivalences. -/
theorem IsPreimageFunctor.isSymMonFunctor_and_isLocallyConstant
    (h : IsPreimageFunctor n J f P c) :
    IsSymMonFunctor (IntervalOp J).2 (GluedMfldOp n).2 P ∧ IntervalOp.IsLocallyConstant J P := by
  obtain ⟨hJ, -, hfJ, hb, hW, hf, rfl, -⟩ := h
  obtain ⟨Y, _, e, he⟩ := exists_homeomorph_prod isOpen_interior hJ.interior
    fun t => let ⟨Y, _, e, _, ht⟩ := hb t; ⟨Y, _, e, ht⟩
  exact ⟨GluedExcision.isSymMonFunctor_preimageMap (P := finitaryClass n)
      (M := ⟨TopCat.of W, hW⟩) f hf,
    fun U V h => GluedExcision.isInvertibleEdge_map_preimageMap (P := finitaryClass n)
      (M := ⟨TopCat.of W, hW⟩) hf hJ (fun x => congrArg Subtype.val (he x)) hfJ h⟩

end ComparisonTheorems.IntervalModules
