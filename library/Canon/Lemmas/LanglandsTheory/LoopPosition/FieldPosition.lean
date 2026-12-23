import Canon.Lemmas.LanglandsTheory.LoopPosition.OpenPosition

/-!
# The position at the field points over an open part

Over a non-empty open part of a family of points of the Grassmannian of one point every point over
a field has after an extension the shape of one dominant position, and every rational point has
that position.

## Main results

* `LanglandsTheory.exists_open_fieldPosition`: the statement in the prestack of points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra InfinityCat LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Over a non-empty open part of a family all field points have one dominant position.** -/
theorem exists_open_fieldPosition (hH : IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
    (a : (grassmannianGerbe k H X 0).obj) [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)] :
    ∃ g : (grassmannianGerbe k H X 0).p.obj a, g ≠ 0 ∧ ∃ l : Λ →+ ℤ, P.IsDominant l ∧
      (∀ (b : (grassmannianGerbe k H X 0).obj) (f : a ⟶ b),
        IsField ((grassmannianGerbe k H X 0).p.obj b) →
        ((grassmannianGerbe k H X 0).p.map f).hom g ≠ 0 →
        ∃ (c : (grassmannianGerbe k H X 0).obj) (_ : b ⟶ c),
          IsField ((grassmannianGerbe k H X 0).p.obj c) ∧ HasPositionShape c.obj P l) ∧
      ∀ (b : (grassmannianGerbe k H X 0).obj) (f : a ⟶ b),
        Nonempty ((grassmannianGerbe k H X 0).p.obj b ≅ CommAlgCat.of k k) →
        IsUnit (((grassmannianGerbe k H X 0).p.map f).hom g) → b.obj.HasPosition P l := by
  have : IsDomain a.obj.point.chain.algebra := ‹_›
  have : Algebra.FiniteType k a.obj.point.chain.algebra := ‹_›
  obtain ⟨g, hg, l, hl, hrat, hshape⟩ := exists_open_position hH P a.property
  refine ⟨g, hg, l, hl, fun b f hb hne => ?_, fun b f hk hu => hrat b.obj f.hom hk ?_⟩
  · let Y := grassmannianGerbe k H X 0
    let _ : Field (Y.p.obj b) := hb.toField
    let K := AlgebraicClosure (Y.p.obj b : Type u)
    let j : Y.p.obj b ⟶ CommAlgCat.of k K :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Y.p.obj b : Type u) K)
    obtain ⟨c, m, hm⟩ := Y.exists_lift b j
    have hc : Y.p.obj c = CommAlgCat.of k K := IsHomLift.codomain_eq Y.p j m
    let e := eqToIso hc
    refine ⟨c, m, (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K),
      hshape c.obj (f.hom ≫ m.hom) K ⟨e⟩ fun h => hne ?_⟩
    have hfac : Y.p.map m ≫ e.hom = j := by
      simp [e, IsHomLift.fac' Y.p j m]
    have hz : (Y.p.map m).hom ((Y.p.map f).hom g) = 0 := h
    refine (algebraMap (Y.p.obj b : Type u) K).injective (Eq.trans ?_ (map_zero _).symm)
    refine Eq.trans (congrArg (fun q : Y.p.obj b ⟶ CommAlgCat.of k K =>
      q.hom ((Y.p.map f).hom g)) hfac).symm ?_
    exact (congrArg e.hom.hom hz).trans (map_zero _)
  · obtain ⟨e⟩ := hk
    have : Nontrivial ((grassmannianGerbe k H X 0).p.obj b) :=
      (CommAlgCat.algEquivOfIso e).toEquiv.nontrivial
    exact hu.ne_zero

end LanglandsTheory

end
