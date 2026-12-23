/-
The weighted signature of an invariant open piece of a closed manifold.
-/
import Canon.Lemmas.CassonGordon.Signature.Weighted
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.ClassRepresentation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.MiddlePairing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.ReverseOrientation

/-!
# The weighted signature of an invariant open piece

Let an open subspace `Y` sit invariantly in two closed manifolds with actions of `G` which
agree on the cohomology of `Y`.  The weighted forms have one signature on the classes with
compact support in the two images of `Y`.  In particular a piece with a symmetry that reverses
the orientation and commutes with the action on cohomology has signature zero.

## Main results

* `AlgebraicTopology.Oriented.signatureOn_classesIn_eq_of_isOpenEmbedding`.
* `AlgebraicTopology.Oriented.signatureOn_classesIn_eq_zero_of_reversing`.
-/

open Set Pointwise Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {k : ℕ} {ι : C(Y, M)}

/-- The pull-back along an open embedding from the classes with compact support in the image to
those of the source. -/
def restrictClasses (hι : IsOpenEmbedding ι) (k : ℕ) :
    classesIn (range ι) k →ₗ[ℚ] classesIn (univ : Set Y) k :=
  ((singularCohomologyB.map ℚ ℚ k ι).domRestrict _).codRestrict _ fun x => by
    obtain ⟨φ, hφ, h⟩ := exists_mk_eq_of_mem_classesIn x.2
    rw [LinearMap.domRestrict_apply, h, cocycleClass, singularCohomologyB.map_mk]
    exact mk_mem_classesIn (singularCochainMap_mem_compactSupportCocycles_of_subset hι hφ)

/-- Every class with compact support of the source is such a pull-back. -/
theorem restrictClasses_surjective [T2Space M] (hι : IsOpenEmbedding ι) :
    Function.Surjective (restrictClasses hι k) := fun y => by
  obtain ⟨φ', hφ', hy⟩ := exists_mk_eq_of_mem_classesIn y.2
  obtain ⟨φ, hφ, h⟩ := exists_mem_compactSupportCocycles_range_sub_mem hι hφ'
  refine ⟨⟨_, mk_mem_classesIn hφ⟩, Subtype.ext ?_⟩
  rw [hy]
  exact singularCohomologyB.mk_eq_mk_iff.2 h

namespace Oriented

variable [T2Space Y] [T2Space M] [CompactSpace M] {n : ℕ} {O' : singularChain Y n → Y → Prop}
  {O : singularChain M n → M → Prop}

/-- The pull-back keeps the form. -/
theorem middlePairing_restrictClasses (hι : IsOpenEmbedding ι) (hO' : IsOrientation O')
    (hO : IsOrientation O) (hor : MapsOrientation ι O' O) (hk : k + k = n) (he : Even k)
    (x y : classesIn (range ι) k) :
    middlePairing hO' hk he (restrictClasses hι k x) (restrictClasses hι k y) =
      selfPairing hO hk (x : singularCohomologyB ℚ M ℚ k) y := by
  obtain ⟨φ, hφ, hx⟩ := exists_mk_eq_of_mem_classesIn x.2
  obtain ⟨ψ, hψ, hy⟩ := exists_mk_eq_of_mem_classesIn y.2
  have key : ∀ (z : classesIn (range ι) k) {θ : singularCochain M ℚ k}
    (hθ : θ ∈ compactSupportCocycles (range ι) k),
      (z : singularCohomologyB ℚ M ℚ k) =
        cocycleClass (show θ ∈ singularCocyclesB ℚ M ℚ k from hθ.2) →
      restrictClasses hι k z = supportedClass k
        ⟨_, singularCochainMap_mem_compactSupportCocycles_of_subset hι hθ⟩ := by
    intro z θ hθ hz
    refine Subtype.ext ?_
    change singularCohomologyB.map ℚ ℚ k ι (z : singularCohomologyB ℚ M ℚ k) = _
    rw [hz]
    rfl
  rw [key x hφ hx, key y hψ hy, middlePairing_apply, hx, hy, selfPairing_mk]
  exact cupPairing_singularCochainMap_of_isOpenEmbedding hι hO' hO hor hk hφ.2 hψ

variable {G : Type} [CommGroup G] [Fintype G] [MulAction G M] [ContinuousConstSMul G M]
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [MulAction G M']
  [ContinuousConstSMul G M'] {O₂ : singularChain M' n → M' → Prop} {ι' : C(Y, M')}

/-- **Invariance of the weighted signature of a piece.**  Two invariant copies of an open `Y` in
closed manifolds, with actions which agree on the cohomology of `Y`. -/
theorem signatureOn_classesIn_eq_of_isOpenEmbedding (hn : n ≠ 0) (hk : k + k = n) (he : Even k)
    (hO' : IsOrientation O') (hO : IsOrientation O) (hO₂ : IsOrientation O₂)
    (hι : IsOpenEmbedding ι) (hor : MapsOrientation ι O' O)
    (hι' : IsOpenEmbedding ι') (hor' : MapsOrientation ι' O' O₂)
    (hinv : ∀ g : G, g • range ι = range ι) (hinv' : ∀ g : G, g • range ι' = range ι')
    (hcomm : ∀ (g : G), ∀ x ∈ classesIn (range ι) k, ∀ x' ∈ classesIn (range ι') k,
      singularCohomologyB.map ℚ ℚ k ι x = singularCohomologyB.map ℚ ℚ k ι' x' →
      singularCohomologyB.map ℚ ℚ k ι (cohomologyRep G M k g x) =
        singularCohomologyB.map ℚ ℚ k ι' (cohomologyRep G M' k g x'))
    (w : MonoidAlgebra ℚ G) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn (classesIn (range ι) k) =
      ((selfPairing hO₂ hk).weighted (cohomologyRep G M' k) w).signatureOn
        (classesIn (range ι') k) := by
  classical
  have := finiteDimensional_middle hO hn hk
  have := finiteDimensional_middle hO₂ hn hk
  let W : Submodule ℚ (classesIn (range ι) k × classesIn (range ι') k) :=
    LinearMap.eqLocus ((restrictClasses hι k).comp (LinearMap.fst ℚ _ _))
      ((restrictClasses hι' k).comp (LinearMap.snd ℚ _ _))
  refine LinearMap.BilinForm.signatureOn_eq_of_pullback _ _
    (p := (classesIn (range ι) k).subtype.comp ((LinearMap.fst ℚ _ _).comp W.subtype))
    (p' := (classesIn (range ι') k).subtype.comp ((LinearMap.snd ℚ _ _).comp W.subtype))
    ?_ ?_ ?_
  · refine le_antisymm (by rintro _ ⟨q, rfl⟩; exact q.1.1.2) fun x hx => ?_
    obtain ⟨x', hx'⟩ := restrictClasses_surjective hι' (restrictClasses hι k ⟨x, hx⟩)
    exact ⟨⟨(⟨x, hx⟩, x'), hx'.symm⟩, rfl⟩
  · refine le_antisymm (by rintro _ ⟨q, rfl⟩; exact q.1.2.2) fun x hx => ?_
    obtain ⟨x', hx'⟩ := restrictClasses_surjective hι (restrictClasses hι' k ⟨x, hx⟩)
    exact ⟨⟨(x', ⟨x, hx⟩), hx'⟩, rfl⟩
  · rintro ⟨⟨x, x'⟩, hq⟩
    have hq' : restrictClasses hι k x = restrictClasses hι' k x' := hq
    change (selfPairing hO hk).weighted _ w (x : singularCohomologyB ℚ M ℚ k) x =
      (selfPairing hO₂ hk).weighted _ w (x' : singularCohomologyB ℚ M' ℚ k) x'
    rw [LinearMap.BilinForm.weighted_apply, LinearMap.BilinForm.weighted_apply]
    conv_lhs => rw [← MonoidAlgebra.sum_single_eq w]
    conv_rhs => rw [← MonoidAlgebra.sum_single_eq w]
    simp only [map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
    have hgx : cohomologyRep G M k g x ∈ classesIn (range ι) k :=
      by have h := cohomologyRep_mem_classesIn g x.2; rwa [hinv g] at h
    have hgx' : cohomologyRep G M' k g x' ∈ classesIn (range ι') k :=
      by have h := cohomologyRep_mem_classesIn g x'.2; rwa [hinv' g] at h
    rw [← middlePairing_restrictClasses hι hO' hO hor hk he x ⟨_, hgx⟩,
      ← middlePairing_restrictClasses hι' hO' hO₂ hor' hk he x' ⟨_, hgx'⟩, hq']
    refine congrArg _ (Subtype.ext ?_)
    exact hcomm g x x.2 x' x'.2 (congrArg Subtype.val hq')

/-- **A symmetric piece.**  An invariant open piece with a homeomorphism which reverses the
orientation and commutes with the action on the cohomology of the piece has signature zero. -/
theorem signatureOn_classesIn_eq_zero_of_reversing (hn : n ≠ 0) (hk : k + k = n) (he : Even k)
    (hO' : IsOrientation O') (hO : IsOrientation O) (hι : IsOpenEmbedding ι)
    (hor : MapsOrientation ι O' O) (r : Y ≃ₜ Y)
    (hr : MapsOrientation (ι.comp (r : C(Y, Y))) O' fun z x => O (-z) x)
    (hinv : ∀ g : G, g • range ι = range ι)
    (hcomm : ∀ (g : G), ∀ x ∈ classesIn (range ι) k, ∀ x' ∈ classesIn (range ι) k,
      singularCohomologyB.map ℚ ℚ k ι x = singularCohomologyB.map ℚ ℚ k (ι.comp r) x' →
      singularCohomologyB.map ℚ ℚ k ι (cohomologyRep G M k g x) =
        singularCohomologyB.map ℚ ℚ k (ι.comp r) (cohomologyRep G M k g x'))
    (w : MonoidAlgebra ℚ G) :
    ((selfPairing hO hk).weighted (cohomologyRep G M k) w).signatureOn
      (classesIn (range ι) k) = 0 := by
  have hrange : range (ι.comp (r : C(Y, Y))) = range ι := by
    ext y
    exact ⟨fun ⟨a, h⟩ => ⟨r a, h⟩, fun ⟨a, h⟩ => ⟨r.symm a, by simp [h]⟩⟩
  have h := signatureOn_classesIn_eq_of_isOpenEmbedding hn hk he hO' hO (hO.reverse hn) hι hor
    (ι' := ι.comp (r : C(Y, Y))) (hι.comp r.isOpenEmbedding) hr hinv
    (fun g => by rw [hrange]; exact hinv g)
    (fun g x hx x' hx' h => hcomm g x hx x' (hrange ▸ hx') h) w
  rw [hrange, selfPairing_reverse hO] at h
  have hneg : (-selfPairing hO hk).weighted (cohomologyRep G M k) w =
      -(selfPairing hO hk).weighted (cohomologyRep G M k) w := rfl
  rw [hneg, LinearMap.BilinForm.signatureOn_neg] at h
  omega

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
