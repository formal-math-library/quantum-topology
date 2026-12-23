/-
The universal connection at a vector, as a family of torsors on the punctured line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified.Components
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalConnectionFamily

/-!
# The family of the universal connection at a vector

A vector `x` of the Lie algebra with values in `R` gives, by the universal connection, trivial
torsors over the values in `R` of the points of the punctured line with maps between them: a family
of torsors. When the form `a` of `x` has square zero its trivialisation has the form `a dt/t`.

## Main definitions

* `LanglandsStatement.ProjectiveLine.universalFamily`

## Main results

* `LanglandsStatement.ProjectiveLine.isConnectionForm_universalFamily`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra HopfAlgebra.AffineTorsor WithConv
open scoped TensorProduct LaurentPolynomial

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] (x : (pointReduction k H (CommAlgCat.of k R)).ker)

attribute [local instance] algebraRatOf

/-- **The universal connection at a vector, on the points of the punctured line.** -/
def universalFamily : TorsorFamily H R (puncturedFinitePoints (k := k)) where
  torsor z := trivial k H (R ⊗[k] z.obj.alg)
  isLocallyTrivial z := isLocallyTrivial_trivial ((values R).obj z.obj)
  map f :=
    classifyingTrivialMap k H ((universalConnection k H).map ((constantLiftedFunctor x).map f))
  map_id z := congrArg (fun m : ((constantLiftedFunctor x ⋙ universalConnection k H ⋙
      torsorClassifyingFunctor k H).obj z) ⟶ _ ↦ m.map.toAlgHom)
    ((constantLiftedFunctor x ⋙ universalConnection k H ⋙ torsorClassifyingFunctor k H).map_id z)
  map_comp {z _ v} f g := congrArg (fun m : ((constantLiftedFunctor x ⋙ universalConnection k H ⋙
      torsorClassifyingFunctor k H).obj z) ⟶ (constantLiftedFunctor x ⋙ universalConnection k H ⋙
      torsorClassifyingFunctor k H).obj v ↦ m.map.toAlgHom)
    ((constantLiftedFunctor x ⋙ universalConnection k H ⋙ torsorClassifyingFunctor k H).map_comp
      f g)

/-- **At a vector of square zero it is the connection `d + a dt/t`** in the trivialisation. -/
theorem isConnectionForm_universalFamily [Algebra ℚ R]
    (hx : (tangentVector x).form * (tangentVector x).form = 0) :
    IsConnectionForm
      (T := (universalFamily x).torsor (TorsorFamily.chartPt isChartPoint_puncturedTaut))
      ((universalFamily x).chartDeriv isChartPoint_puncturedTaut).toLinearMap
      (trivialisation k H (R ⊗[k] (puncturedTaut k).alg))
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) (tangentVector x).form) := by
  set hτ : IsChartPoint puncturedFinitePoints (puncturedTaut k) := isChartPoint_puncturedTaut
  obtain ⟨D, P₀, res, c₀, hD, -, -⟩ :=
    TorsorFamily.exists_derivation_isPrimitive_punctured (k := k)
  obtain ⟨P, φ, ξ, hξa, hξ⟩ := exists_chartConnection_pureForm hD
    (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) (tangentVector x)
  rw [hξa] at hξ
  obtain ⟨e, he, hnat⟩ := exists_universalConnection_familyObj_hom x P hx hξ
  let α : universalFamily x ⟶ P.familyObj hτ := ⟨e, hnat⟩
  let i := TorsorFamily.isoOfHom α
  let z₀ := TorsorFamily.chartPt hτ
  have hP : IsConnectionForm ((P.familyObj hτ).chartDeriv hτ).toLinearMap
      ((P.toChartValue hτ).mapTrivialisation φ)
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) (tangentVector x).form) :=
    (map_deriv_iff_isConnectionForm (P.deriv_algebraMap hτ hD)
      (((P.familyObj hτ).chartConnection hτ).deriv_algebraMap hτ hD) hξ (P.toChartValue hτ)).1
        (P.toChartValue_deriv hτ)
  have hS : IsConnectionForm ((universalFamily x).chartDeriv hτ).toLinearMap
      ((i.inv.app z₀).mapTrivialisation ((P.toChartValue hτ).mapTrivialisation φ))
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) (tangentVector x).form) :=
    (map_deriv_iff_isConnectionForm
      (((P.familyObj hτ).chartConnection hτ).deriv_algebraMap hτ hD)
      (((universalFamily x).chartConnection hτ).deriv_algebraMap hτ hD) hP (i.inv.app z₀)).1
        ((TorsorFamily.fromFamily hτ).map i.inv).map_deriv
  have ht : (i.inv.app z₀).mapTrivialisation ((P.toChartValue hτ).mapTrivialisation φ) =
      trivialisation k H (R ⊗[k] (puncturedTaut k).alg) := by
    refine (congrArg (i.inv.app z₀).mapTrivialisation (Eq.trans ?_ (he z₀).symm)).trans
      (AffineTorsor.Hom.ext ?_)
    · rfl
    · exact (AlgHom.comp_assoc _ _ _).symm.trans
        ((congrArg (fun t ↦ AlgHom.comp t _) (congrArg
          (fun β : universalFamily x ⟶ universalFamily x ↦ (β.app z₀).toAlgHom)
          i.hom_inv_id)).trans (AlgHom.id_comp _))
  exact ht ▸ hS

end LanglandsStatement.ProjectiveLine

end
