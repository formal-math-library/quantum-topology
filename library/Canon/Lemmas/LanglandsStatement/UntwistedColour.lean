import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.LanglandsTheory.HalfTwist.FreeNegation
import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoops
import Canon.Lemmas.LanglandsStatement.GlobalTupleExamples

/-!
# Sheaves on the global spaces without the twist of the colours

The ground ring at one colour of Hecke kind and zero at the other positions of a tuple gives a sheaf
on the global spaces that is half-twisted on the curve, as it is zero there.  At this colour the
changes of the sign of a root act trivially, so the sheaf is not in the automorphic family.

## Main results

* `LanglandsStatement.exists_point_colour`: the points over a colour.
* `LanglandsStatement.isHalfTwistedOnCurve_slotSheaf`
* `LanglandsStatement.slotSheaf_unitAt_colour_notMem`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
  LanglandsStatement.GrassmannianValueFixtures
open CategoryTheory.DiscretePresheaf (exists_pullback_vertex)
open LanglandsSpectral (partAt localOperations localAlgebras)

noncomputable section

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A chain with roots over the identity of a colour is that of a point over this colour. -/
theorem exists_point_colour (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (a : Fin (σ.obj 0).index.card) (R : (DGAlgebra k) _⦋0⦌) (A : RootedChainPoint.{u, u + 1} k H X)
    (hρ : A.chain.operation = (SubOperation.toOperation σ).obj (vertexPart σ a))
    (hA : A.chain.algebra = ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) :
      ComposableArrows _ 0).left) :
    ∃ w : (partPoints (localOperations k H X) σ) _⦋0⦌,
      partAt (localOperations k H X) σ w 0 = vertexPart σ a ∧
        (pullback.snd _ _ ≫ localAlgebras k H X).app _ w = R := by
  obtain ⟨z, hz, -⟩ := exists_pullback_vertex (reducedChains (k := k))
    (nerveMap (RootedChainPoint.toBase k H X))
    (ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (vertexPart σ a)),
      (toAnimated k).app _ R) (ComposableArrows.mk₀ A)
    (ComposableArrows.ext₀ (Prod.ext hρ.symm hA.symm))
  obtain ⟨v, hv, hR⟩ := exists_pullback_vertex (automorphicPoints.toAlgebras k H X) (toAnimated k)
    z R (congrArg Prod.snd hz)
  obtain ⟨w, hw, hw'⟩ := exists_point_vertexPart (localOperations k H X) σ a v
    ((congrArg (fun z => ((automorphicPoints.toOperation k H X).app _ z).obj 0) hv).trans
      (congrArg (fun z => (z.1 : ComposableArrows _ 0).obj 0) hz))
  exact ⟨w, hw, (congrArg ((localAlgebras k H X).app _) hw').trans hR⟩

/-- The operation of a point over a part of a tuple is that of the part. -/
theorem localOperations_snd (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (v : (partPoints (localOperations k H X) σ) _⦋0⦌) :
    ((localOperations k H X).app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ))
      (localOperations k H X)).app _ v) : ComposableArrows FactorisationOperation.{u + 1} 0).left =
        (SubOperation.toOperation σ).obj (partAt (localOperations k H X) σ v 0) :=
  congrArg (fun φ => (φ.app _ v : ComposableArrows FactorisationOperation.{u + 1} 0).left)
    (pullback.condition (f := nerveMap (SubOperation.toOperation σ))
      (g := localOperations k H X)).symm

variable [CharZero k] {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {Y : HeckeActionOperad.{u + 1}}

/-- A sheaf that is zero at the module is half-twisted on the curve. -/
theorem isHalfTwistedOnCurve_slotSheaf {M : Slot Y → AlgebraSection k}
    (h : M .module = zeroModules k) : IsHalfTwistedOnCurve χ hχ (slotSheaf χ hχ Y M) :=
  fun e he hloop => isNegationEdge_tupleSection _ _ _ e he hloop.2.1
    ((congrArg M (slot_root_of_loop χ hχ (ComposableArrows.mk₀ Y) e hloop)).trans h)

/-- **The ground ring at a colour of Hecke kind** is not in the family, where a chain with roots
lies over the identity of this colour. -/
theorem slotSheaf_unitAt_colour_notMem {a : Fin Y.points.index.card}
    (ha : (Y.points.colour a).isHecke = true) (A : RootedChainPoint.{u, u + 1} k H X)
    (hρ : A.chain.operation = ⟨Y.points, Y.points, 𝟙 _, a⟩)
    (hA : A.chain.algebra = reducedGround k) :
    slotSheaf χ hχ Y (unitAt (.colour a)) ∉ (globalAutomorphicFamily χ hχ).obj _ := fun hx => by
  have h := ((vertex_mem_fullSubcomplex_iff _).1 hx).2
  rw [keep_slotSheaf] at h
  let σ : ComposableArrows FactorisationOperad.{u + 1} 0 := ComposableArrows.mk₀ Y ⋙ algebraPart
  let R := algebraVertex (groundSemifree k)
  let x := tupleSheaf (localOperations k H X) (localAlgebras k H X) σ
    fun _ b => unitAt (k := k) (Y := Y) (.colour a) (.colour b)
  let β := pullback.snd (nerveMap (SubOperation.toOperation σ)) (localOperations k H X) ≫
    localAlgebras k H X
  -- at the points over the colour the module is the algebra
  have hval : ∀ {n : ℕ} (w : (partPoints (localOperations k H X) σ) _⦋n⦌),
      partAt (localOperations k H X) σ w 0 = vertexPart σ a →
        x.2.1.app _ w = (unitSection k).app _ (β.app _ w) :=
    fun w hw => congrArg (fun s : AlgebraSection k => s.map.app _ _)
      ((congrArg (fun p : SubOperation FactorisationOperad.toFinPtd σ =>
        unitAt (k := k) (Y := Y) (.colour a) (.colour p.root)) hw).trans (if_pos rfl))
  -- so it stays the ground ring along a change of sign
  obtain ⟨v, hv, hR⟩ := exists_point_colour σ a R A hρ hA
  obtain ⟨e, he, hq, hloop⟩ := LanglandsTheory.exists_isNegationLoop_part x v <| by
    refine (congrArg (fun ρ => (FactorisationOperation.colour ρ).isHecke)
      (localOperations_snd σ v)).trans ?_
    rw [hv]
    exact ha
  have he₀ : partAt (localOperations k H X) σ e 0 = vertexPart σ a :=
    (partAt_zero_map _ σ (SimplexCategory.δ 1).op e).symm.trans
      ((congrArg (fun w => partAt (localOperations k H X) σ w 0) he).trans hv)
  have hβ : β.app _ e = (DGAlgebra k).σ 0 R := by
    refine Eq.trans (b := (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 (β.app _ e))) hloop.2.1 ?_
    exact congrArg _ ((NatTrans.naturality_apply β (SimplexCategory.δ (1 : Fin 2)).op e).symm.trans
      ((congrArg (β.app _) he).trans hR))
  have key : ∀ {R' : (DGAlgebra k) _⦋0⦌} {m : (moduleFamily k) _⦋0⦌} {n : (moduleFamily k) _⦋1⦌}
      (_ : R' = R) (_ : m = (unitSection k).app _ R)
      (_ : n = (moduleFamily k).σ 0 ((unitSection k).app _ R)),
      ¬ Prestack.IsNegationEdge R' m n := by
    rintro _ _ _ rfl rfl rfl
    rw [unitSection_algebraVertex]
    exact LanglandsTheory.not_isNegationEdge_free k
  refine key ((congrArg (β.app _) he).trans hR) ?_ ?_ (h e hq hloop)
  · exact (congrArg (x.2.1.app _) he).trans ((hval v hv).trans (congrArg _ hR))
  · exact (hval e he₀).trans ((congrArg _ hβ).trans
      (SSet.σ_naturality_apply (unitSection k) (0 : Fin 1) R))

end LanglandsStatement

end
