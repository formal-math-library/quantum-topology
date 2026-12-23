import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsStatement.TupleSheafFixtures

/-!
# The pullback of sheaves on tuples to the local Hecke spaces

Over colours of base kind the half-twist asks nothing, as no part has a root, so the pullback of
the sheaves on tuples lands in the half-twisted crystals, over the same operators.  It sends the
sheaf of a section to the sheaf of that section, and a tuple with a colour of Hecke kind carries
no sheaf of its domain.

## Main results

* `LanglandsTheory.automorphicPullback_mem`: the pullback lands in the half-twisted crystals.
* `LanglandsTheory.automorphicPullback_proj`: it lies over the operators.
* `LanglandsTheory.automorphicPullback_tupleObject`: its value on the sheaf of a section.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat AlgebraicGeometry

namespace LanglandsTheory

open LanglandsStatement LanglandsStatement.GrassmannianValueFixtures
  LanglandsStatement.TupleSheafFixtures

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A sheaf over colours of base kind is half-twisted: no loop changes the sign of a root. -/
theorem isHalfTwisted_of_forall_base (y : (localHeckeSheaves k H X) _⦋0⦌)
    (hy : ∀ a, ((y.1.obj 0).colour a).isHecke = false) : IsHalfTwisted y := by
  intro e _ he
  obtain ⟨-, -, A, f, hf, hz⟩ := he
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let q := pullback.fst (nerveMap (SubOperation.toOperation y.1)) ω
  let r := pullback.snd (nerveMap (SubOperation.toOperation y.1)) ω
  let p₀ : SubOperation FactorisationOperad.toFinPtd y.1 :=
    (q.app _ e : ComposableArrows _ 1).left
  have h₁ := congrArg ComposableArrows.left
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation y.1)) (g := ω)) (op ⦋1⦌)) e)
  have h₂ := congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 1 => c.left.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌))
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ (r.app _ e)))
  have h₃ := congrArg (fun c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 =>
    c.left.chain.operation) hz
  have hA : (SubOperation.toOperation y.1).obj p₀ = A.chain.operation := h₁.trans (h₂.trans h₃)
  have hh := hf.1.some.isHecke
  rw [← hA] at hh
  obtain ⟨a, l, t, _, _, root⟩ := p₀
  obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact absurd ((hy root).symm.trans hh) Bool.false_ne_true

omit [CharZero k] [IsProper X.hom] in
/-- The colours of a vertex of the sheaves on tuples are of base kind. -/
theorem colour_isHecke_eq_false (x : (tupleSheaves X : SSet.{u + 1}) _⦋0⦌) (a) :
    ((x.1.1.obj 0).colour a).isHecke = false := by
  have h := x.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h a

/-- **Membership**: each simplex of sheaves on tuples pulls back to one of half-twisted
crystals. -/
theorem automorphicPullback_mem (Δ : SimplexCategoryᵒᵖ)
    (x : (tupleSheaves X : SSet.{u + 1}).obj Δ) :
    (automorphicPullback H X).app Δ x ∈ (automorphicFamily k H X).obj Δ := by
  intro v
  change IsHalfTwisted ((localHeckeSheaves k H X).map v.op ((automorphicPullback H X).app Δ x))
  rw [← NatTrans.naturality_apply (automorphicPullback H X) v.op x]
  exact isHalfTwisted_of_forall_base _
    (colour_isHecke_eq_false ((tupleSheaves X : SSet.{u + 1}).map v.op x))

/-- The pullback lies over the operators. -/
theorem automorphicPullback_proj :
    automorphicPullback H X ≫
        sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X) =
      (tupleSheaves X).ι ≫
        sheafFamily.proj (operationTuples.toOperation X) (operationTuples.toAlgebras X) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (sheafFamily.pullback_proj _ _ _))

/-- The pullback factors through the half-twisted crystals, over the operators. -/
theorem exists_lift_automorphicPullback :
    ∃ g : (tupleSheaves X : SSet.{u + 1}) ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      g ≫ (automorphicFamily k H X).ι = automorphicPullback H X ∧
        g ≫ automorphicFamily.proj k H X = (tupleSheaves X).ι ≫
          sheafFamily.proj (operationTuples.toOperation X) (operationTuples.toAlgebras X) := by
  refine ⟨⟨fun Δ => TypeCat.ofHom fun x =>
      ⟨(automorphicPullback H X).app Δ x, automorphicPullback_mem Δ x⟩,
    fun {U V} φ => ?_⟩, rfl, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact NatTrans.naturality_apply (automorphicPullback H X) φ x
  · exact automorphicPullback_proj (H := H)

/-- The sheaf of a section pulls back to the sheaf of that section. -/
theorem automorphicPullback_tupleObject (s : AlgebraSection k)
    (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (h : tupleObject X s σ ∈ (tupleSheaves X).obj _) :
    (automorphicPullback H X).app _ ⟨tupleObject X s σ, h⟩ = sectionObject H X s σ := by
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change InfinityCat.partPoints.map _ _ σ ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ s.map = _
  rw [InfinityCat.partPoints.map, pullback.lift_snd_assoc, Category.assoc, dgPointsOverMap,
    pullback.lift_snd_assoc]

omit [CharZero k] [IsProper X.hom] in
/-- Over colours of base kind the sheaf of a section is in the domain. -/
theorem tupleObject_mem (s : AlgebraSection k) (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (hσ : ∀ a, ((σ.obj 0).colour a).isHecke = false) :
    tupleObject X s σ ∈ (tupleSheaves X).obj _ := fun v => by
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact hσ

omit [CharZero k] [IsProper X.hom] in
/-- A colour of Hecke kind puts the sheaf outside the domain. -/
theorem tupleObject_not_mem (s : AlgebraSection k)
    (σ : ComposableArrows FactorisationOperad.{u + 1} 0) {a}
    (ha : ((σ.obj 0).colour a).isHecke = true) :
    tupleObject X s σ ∉ (tupleSheaves X).obj _ := fun h => by
  have h0 := h (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h0
  exact Bool.false_ne_true ((h0 a).symm.trans ha)

omit [IsProper X.hom] in
variable (k X) in
/-- Some sheaf on tuples is outside the domain. -/
theorem exists_not_mem_tupleSheaves :
    ∃ y : (sheafFamily (operationTuples.toOperation X) (operationTuples.toAlgebras X)) _⦋0⦌,
      y ∉ (tupleSheaves X).obj _ :=
  ⟨_, tupleObject_not_mem (X := X) (unitModules k) (ComposableArrows.mk₀
    (FactorisationOperad.single (FactorisationColour.whole.{u + 1} 0 true))) (a := (0 : Fin 1)) rfl⟩

end LanglandsTheory

end
