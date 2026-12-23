import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.FibreProductPushforward
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.PointwisePushforward
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SliceProjection

/-!
# Pushforward of sheaves along maps with perfect slices

Let `v : K ⟶ S` and `z : L ⟶ K` be left fibrations and let the sheaves of a family of modules on
the base change of `z` to every slice of `K` be compactly generated, with the dualisable ones as
compact objects.  Then pullback along `z` has a right adjoint, which is pointwise, preserves small
colimits and satisfies the projection formula; nothing is asked of the sheaves on `K` and on `L`
(Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `FurtherTheorems.PerfectTransforms.exists_adjunction_of_isStronglyInitial`: over affine parameters.
* `FurtherTheorems.PerfectTransforms.exists_pushforward_of_perfect_slices`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat InfinityCat.FamilySheaves InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.Operators
open scoped Cardinal

namespace FurtherTheorems.PerfectTransforms

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p) {v : K ⟶ S}

include hp in
/-- Pullback from parameters with a strongly initial vertex to ones with perfect sheaves has a
right adjoint that preserves small colimits. -/
theorem exists_adjunction_of_isStronglyInitial [Quasicategory K] {c : K _⦋0⦌}
    (hc : IsStronglyInitial c) (z : L ⟶ K)
    (hL : InfinityCat.IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family (z ≫ v))))
    (hLd : ∀ x : (underlying (sheaves hp.family (z ≫ v)).proj : SSet.{u + 1}) _⦋0⦌,
      IsDualisable (sheaves hp.family (z ≫ v)).proj x → SSet.IsCardinalCompact.{u} ℵ₀ x) :
    ∃ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
      (_ : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨hK, hKd⟩ := hp.sheaves_perfect_of_isStronglyInitial v hc
  have : Quasicategory (underlyingSSet (sheaves hp.family v)) := hK.1
  have : Quasicategory (underlyingSSet (sheaves hp.family (z ≫ v))) := hL.1
  obtain ⟨G, ⟨adj⟩⟩ :=
    hK.exists_adjunction hL _ (hp.preservesSmallColimits_pullbackFunctor z rfl)
  obtain ⟨A, -, hA, hAdet⟩ := hK.exists_detectsInvertible
  obtain ⟨B, _, hB, hBdet⟩ := hL.exists_detectsInvertible
  exact ⟨G, adj, adj.preservesSmallColimits_of_detectsInvertible (hp.isStableCategory_sheaves v)
    (hp.isStableCategory_sheaves _) hK.2.1 hL.2.1 hK.2.2.1 hL.2.2.1 hA
    (fun s hs => hLd _ (Operators.isDualisable_map
      (isSymmetricMonoidalFunctor_pullback hp.family z rfl) (hKd s (hA s hs)))) hAdet B hB hBdet⟩

variable (hS : HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
  (hv : leftFibrations v) {z : L ⟶ K} (hz : leftFibrations z) [Quasicategory K]

include hS hv hz in
/-- **Pushforward along a map with perfect slices** is pointwise, preserves small colimits and
satisfies the projection formula. -/
theorem exists_pushforward_of_perfect_slices
    (h : ∀ c : K _⦋0⦌, ∃ (U L' : SSet.{u + 1}) (g : U ⟶ K) (a : L' ⟶ L) (f : L' ⟶ U)
      (_ : IsPullback a f z g) (x : U _⦋0⦌), leftFibrations g ∧ g.app _ x = c ∧
        IsStronglyInitial x ∧
        InfinityCat.IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family (f ≫ g ≫ v))) ∧
        ∀ y : (underlying (sheaves hp.family (f ≫ g ≫ v)).proj : SSet.{u + 1}) _⦋0⦌,
          SSet.IsCardinalCompact.{u} ℵ₀ y ↔
            IsDualisable (sheaves hp.family (f ≫ g ≫ v)).proj y) :
    ∃ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
      (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
      HasPointwisePushforward p v z ∧ SSet.PreservesSmallColimits.{u} G.hom ∧
        SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback hp.family z (rfl : z ≫ v = z ≫ v)) adj := by
  have key : ∀ c : K _⦋0⦌, ∃ (U L' : SSet.{u + 1}) (g : U ⟶ K) (a : L' ⟶ L) (f : L' ⟶ U)
      (_ : IsPullback a f z g) (x : U _⦋0⦌), leftFibrations g ∧ g.app _ x = c ∧
        IsStronglyInitial x ∧ HasPointwisePushforward p (g ≫ v) f ∧
          ∃ (G' : underlyingQCat (sheaves hp.family (f ≫ g ≫ v)) ⟶
              underlyingQCat (sheaves hp.family (g ≫ v)))
            (adj' : InfinityCat.Adjunction
              (pullbackFunctor hp.family f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)) G'),
            SSet.PreservesSmallColimits.{u} G'.hom ∧ SatisfiesProjectionFormula
              (isSymmetricMonoidalFunctor_pullback hp.family f (rfl : f ≫ g ≫ v = _)) adj' := by
    intro c
    obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hL, hLd⟩ := h c
    have := hg.innerFibration
    have : Quasicategory U := quasicategory_of_innerFibration g
    have hgv : leftFibrations (g ≫ v) := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv
    have hf : leftFibrations f :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq hz
    obtain ⟨hU, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial (g ≫ v) hx
    obtain ⟨G, adj, hG⟩ :=
      exists_adjunction_of_isStronglyInitial hp hx f hL fun y => (hLd y).2
    exact ⟨U, L', g, a, f, hsq, x, hg, hgx, hx,
      hp.hasPointwisePushforward_of_perfect hgv hf hL (fun y => (hLd y).1) adj hG hU hUd
        (IsModuleFamily.isAffineMorphism_slice_slice hS hgv hx), G, adj, hG,
      hp.satisfiesProjectionFormula_sheaves f rfl hU hUd adj hG⟩
  obtain ⟨G, adj, hext, hG⟩ := hp.exists_cocontinuous_pushforward_of_slices fun c => by
    obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf, G', adj', hG', -⟩ := key c
    exact ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf, G', adj', hG'⟩
  refine ⟨G, adj, hext, hG, SatakeTheory.satisfiesProjectionFormula_of_slices hp hext adj fun c => ?_⟩
  obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, -, -, G', adj', -, hpf⟩ := key c
  exact ⟨U, L', g, a, f, hsq, x, hg, hgx, G', adj', hpf⟩

end FurtherTheorems.PerfectTransforms
