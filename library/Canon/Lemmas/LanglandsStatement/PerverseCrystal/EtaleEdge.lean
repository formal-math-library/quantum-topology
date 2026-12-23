import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.LanglandsTheory.HalfTwist.RootedPoints

/-!
# Étale algebra maps are carried by edges of dg points

Let the algebra of a dg point `w` of the de Rham prestack of `Y` have reduced `H₀`.  An étale map
out of the algebra of the point under `w` lifts to a flat map of semifree algebras, and so a
morphism of points over it is carried by an edge out of `w`.

## Main results

* `LanglandsStatement.toPointAlgebraEquiv`: `H₀` as the algebra of the point.
* `LanglandsStatement.exists_edge_of_etale`: the edge.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace LanglandsStatement

open DerivedGeometry ClassicalPrestack Prestack LanglandsTheory.RootedPoints
open CommDGAlgCat (IsFlatMap homologyZeroMap)

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : ClassicalPrestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {w : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}

/-- At a dg point whose algebra has reduced `H₀` this is the algebra of the point. -/
def toPointAlgebraEquiv (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
    [IsReduced R.1.homologyZero] : R.1.homologyZero ≃+* Y.p.obj (classicalPointAt w) :=
  RingEquiv.ofBijective (toPointAlgebra hw)
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (le_bot_iff.1
      ((toPointAlgebra_spec hw).2.1.trans (nilradical_eq_zero _).le)), (toPointAlgebra_spec hw).1⟩

/-- **An étale map of algebras out of a dg point with reduced `H₀` is carried by an edge** over a
flat map of semifree algebras.  If the algebra of `w` has no other homology, that of `y` has none
either. -/
theorem exists_edge_of_etale (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
    [IsReduced R.1.homologyZero] {c : Y.obj} [IsReduced (Y.p.obj c)] (m : classicalPointAt w ⟶ c)
    (hm : (Y.p.map m).hom.toRingHom.Etale) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
      (y : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) (e : Edge w y) (i : c ≅ classicalPointAt y),
      (dgPoints.algebra Y.deRham).app _ y = algebraVertex S ∧
        (dgPoints.algebra Y.deRham).app _ e.edge = (algebraEdge φ).edge ∧
        m ≫ i.hom = classicalHom e ∧ IsFlatMap φ ∧ IsReduced S.1.homologyZero ∧
          ∀ q, Subsingleton (R.1.homologyModule q) → Subsingleton (S.1.homologyModule q) := by
  let ρ := toPointAlgebraEquiv hw
  have hm' : ((Y.p.map m).hom.toRingHom.comp ρ.toRingHom).Etale :=
    RingHom.Etale.respectsIso.2 _ ρ hm
  obtain ⟨n, f, E, F, j, hj, hF, P, -⟩ := CommDGAlgCat.exists_standard_model _ hm'
  let S : {R : CommDGAlgCat.{u} k // IsSemifree R} := ⟨E, P.isSemifree R.2⟩
  obtain ⟨y, e, he⟩ := exists_dgPoints_edge (S := S) hw F
  have hy : (dgPoints.algebra Y.deRham).app _ y = algebraVertex S :=
    (e.map (dgPoints.algebra Y.deRham)).tgt_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 0) he).trans (algebraEdge _).tgt_eq)
  have hE : IsReduced E.homologyZero := isReduced_of_injective j.symm j.symm.injective
  have hS : IsReduced S.1.homologyZero := hE
  let σ := toPointAlgebraEquiv hy
  have hσ (r : Y.p.obj (classicalPointAt w)) :
      σ (j ((Y.p.map m).hom r)) = (Y.p.map (classicalHom e)).hom r := by
    obtain ⟨r, rfl⟩ := ρ.surjective r
    have h₁ : (Y.p.map (classicalHom e)).hom (toPointAlgebra hw r) =
        toPointAlgebra hy (homologyZeroMap F r) :=
      map_classicalHom_toPointAlgebra (R := R) (T := S) e F hw hy he r
    have h₂ : j ((Y.p.map m).hom (ρ r)) = homologyZeroMap F r := hj r
    rw [h₂]
    exact h₁.symm
  let g : Y.p.obj c ≅ Y.p.obj (classicalPointAt y) :=
    CommAlgCat.isoMk (AlgEquiv.ofRingEquiv (f := j.trans σ) fun r => by
      refine (congrArg (fun t => σ (j t)) ((Y.p.map m).hom.commutes r).symm).trans ?_
      exact (hσ _).trans ((Y.p.map (classicalHom e)).hom.commutes r))
  obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := Y.existsUnique_factor m (c := classicalPointAt y) (classicalHom e)
    g.hom (CommAlgCat.hom_ext (AlgHom.ext hσ))
  have : IsIso (Y.p.map χ) := hχ ▸ inferInstance
  have := Y.isStronglyCocartesian χ
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map χ) χ
  exact ⟨S, F, y, e, asIso χ, hy, he, hc, hF, hE, fun q _ =>
    LinearMap.IsSemilinearBaseChange.subsingleton_target (hF.2 q)⟩

end LanglandsStatement

end
