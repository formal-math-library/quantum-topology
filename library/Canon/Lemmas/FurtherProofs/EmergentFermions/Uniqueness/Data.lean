/-
The uniqueness of the data of a fusion 2-category with emergent fermions.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.Groups
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.NormalComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.ObjectComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.Scalars
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.TensorEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.TensorLift

/-!
# The data of a fusion 2-category compare

Let a fusion 2-category be presented by two data over one Ising category. Then the groups of the
data are isomorphic, and the functor of this isomorphism carries the one presentation to the other.
It has a comparison of the tensor products, which can be brought into normal form. So the charges,
the twists and the scalars of the data compare, and the presentations agree along this comparison.

* `FurtherProofs.EmergentFermions.FermionDatum.exists_comparison_areTensorEquivalent`
-/

universe w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion
open CategoryTheory.Pseudofunctor.StrongTrans (postWhisker)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDatum

open FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {d d' : FermionDatum}

/-- **Presentations of a fusion 2-category agree along a comparison of their data.** -/
theorem exists_comparison_areTensorEquivalent (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD)
    (p : d.Presentation P MD) (p' : d'.Presentation P MD) : ∃ E : d.Comparison d',
      AreTensorEquivalent p.homomorphism.toMonoidalHomomorphismData
        (SymBicatComp.compMonoidal (E.homomorphism P).toMonoidalHomomorphismData
          p'.homomorphism.toMonoidalHomomorphismData) := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨φ, hφ, he⟩ := exists_mulEquiv hF p p'
  let J := relabel F φ.toMonoidHom hφ
  have : ∀ a b, (J.mapFunctor a b).IsEquivalence := isEquivalence_mapFunctor_relabel φ.injective
  have := p.isEquivalence_mapFunctor
  have := p'.isEquivalence_mapFunctor
  have := p.locallyLinear
  have : ∀ a b, ((J.comp p'.functor).mapFunctor a b).IsEquivalence := fun a b =>
    inferInstanceAs (J.mapFunctor a b ⋙ p'.functor.mapFunctor _ _).IsEquivalence
  have : (J.comp p'.functor).LocallyLinear ℂ := ⟨fun _ _ => p'.locallyLinear.map₂_add _ _,
    fun _ _ => p'.locallyLinear.map₂_smul _ _⟩
  obtain ⟨τ, hτ⟩ := exists_trans_of_objects hF d.ne_one hD.isFiniteSemisimpleTwoCategory p.functor
    (J.comp p'.functor) fun k => he k.elt
  let K := p.homomorphism.toMonoidalHomomorphismData
  let K' := p'.homomorphism.toMonoidalHomomorphismData
  have : ∀ a b, (K'.toPseudofunctor.mapFunctor a b).IsEquivalence := p'.isEquivalence_mapFunctor
  obtain ⟨Λ, s, hs⟩ := exists_liftedComparison (K := K) (P := K') (J := J) τ hτ
  have e₀ : (⟨1⟩ : FermionDelooping F d'.involution) = J.obj ⟨1⟩ := congrArg _ (map_one φ).symm
  let e : Bicategory.Equivalence (⟨1⟩ : FermionDelooping F d'.involution) (J.obj ⟨1⟩) := e₀ ▸ .id _
  obtain ⟨ω, hω, -⟩ := exists_liftedAssoc (K := K) (P := K') hτ hs e
  obtain ⟨r, σ, m, hr, hσ, hm⟩ := exists_normalComparison P hF d.ne_one φ.injective hω
  obtain ⟨s', hs'⟩ := exists_changedSquare (K := K) (P := K') τ σ s hs m hm
  have hτ' (a) : Bicategory.IsEquivalence ((τ ≫ postWhisker σ K'.toPseudofunctor).app a) :=
    (hτ a).comp (isEquivalence_map K'.toPseudofunctor (hσ a))
  obtain ⟨ω', hω', ⟨T⟩⟩ := exists_liftedAssoc (K := K) (P := K')
    (χ := comparison P φ.toMonoidHom hφ r) hτ' hs' e
  obtain ⟨hc, S, rfl, hS, hS'⟩ := exists_comparisonScalars P hF hr hω' d.isPentagonScalar
    d'.isPentagonScalar d.isCocycle d'.isCocycle
    (T.hta1 hτ' p.homomorphism.hta1 p'.homomorphism.hta1)
  let E : d.Comparison d' := ⟨φ, hφ, r, hc, S, hS, hS'⟩
  exact ⟨E, TensorOver.areTensorEquivalent (H := (E.homomorphism P).toMonoidalHomomorphismData)
    ⟨T.square, T.over_χ, T.over_ω⟩ hτ'⟩

end FurtherProofs.EmergentFermions.FermionDatum
