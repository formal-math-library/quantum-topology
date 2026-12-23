import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.MixedSections.CartesianEdges

/-!
# CoCartesian edges between Cartesian sections

The results on Cartesian edges between coCartesian sections, for the opposite fibration.

## Main results

* `InfinityCat.isCoCartesianEdge_value_of_descends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S A B C : SSet.{u}} {q : X ⟶ S}

/-- The double opposite of a coCartesian fibration is one. -/
theorem IsCoCartesianFibration.op_op (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (opFunctor.map (opFunctor.map q)) :=
  hq.of_isPullback (t := opFunctorCompOpFunctorIso.hom.app X)
    (g := opFunctorCompOpFunctorIso.hom.app S)
    (IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality q).symm⟩)

/-- **CoCartesian values spread.** Let `f` be a homotopy between Cartesian sections on `A` and let
sections descend along `B ⟶ A` and `C ⟶ A` at both ends.  If the values of `f` on `B` are
coCartesian, so are those on `C`, as soon as the coCartesian transport on `C` of the start of `f` is
a Cartesian section. -/
theorem isCoCartesianEdge_value_of_descends [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) (i : B ⟶ A) (j : C ⟶ A) {f : A ⊗ Δ[1] ⟶ X}
    (hf : IsCartesianAlong q f)
    (hi : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, MarkedPair.Descends (opFunctor.map q)
      (opFunctor.map (MarkedPair.baseAt (f ≫ q) t)) (opFunctor.map i))
    (hj : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, MarkedPair.Descends (opFunctor.map q)
      (opFunctor.map (MarkedPair.baseAt (f ≫ q) t)) (opFunctor.map j))
    (hB : ∀ b : B _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const (i.app _ b)) (𝟙 Δ[1]) ≫ f)))
    (H : ∀ u : C ⊗ Δ[1] ⟶ X, u ≫ q = j ▷ Δ[1] ≫ f ≫ q → ι₀ ≫ u = j ≫ ι₀ ≫ f →
      (∀ k : C _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u))) →
        ∀ a : C _⦋1⦌, SSet.IsCartesianEdge q ((ι₁ ≫ u).app _ a)) (c : C _⦋0⦌) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const (j.app _ c)) (𝟙 Δ[1]) ≫ f)) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  -- the ends of the opposite of a homotopy
  have hend : ∀ {Y : SSet.{u}} (φ : A ⊗ Δ[1] ⟶ Y) (t : (Δ[1] : SSet.{u}) _⦋0⦌),
      ∃ t' : (Δ[1] : SSet.{u}) _⦋0⦌, lift (𝟙 A.op) (SSet.const t) ≫ opStdFamily A ⦋1⦌ ≫
        opFunctor.map φ = opFunctor.map (lift (𝟙 A) (SSet.const t') ≫ φ) := fun φ t => by
    obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [opStdFamily_one]
    fin_cases ε
    · refine ⟨stdSimplex.obj₀Equiv.symm 1, ?_⟩
      change ι₀ ≫ opCylinder A ≫ _ = opFunctor.map (ι₁ ≫ φ)
      rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp]
    · refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
      change ι₁ ≫ opCylinder A ≫ _ = opFunctor.map (ι₀ ≫ φ)
      rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp]
  have hbase : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, ∃ t' : (Δ[1] : SSet.{u}) _⦋0⦌,
      MarkedPair.baseAt ((opStdFamily A ⦋1⦌ ≫ opFunctor.map f) ≫ opFunctor.map q) t =
        opFunctor.map (MarkedPair.baseAt (f ≫ q) t') := fun t => by
    rw [MarkedPair.baseAt, Category.assoc, ← Functor.map_comp]
    exact hend (f ≫ q) t
  have key := isCartesianEdge_value_of_descends hq' hq.op_op (opFunctor.map i) (opFunctor.map j)
    (f := opStdFamily A ⦋1⦌ ≫ opFunctor.map f)
    (fun e w => by
      obtain ⟨w', hw'⟩ := hend f w
      rw [← lift_id_const_app_one]
      have h := isCoCartesianEdge_op_of_isCartesianEdge (hf (opObjEquiv e) w')
      rw [← lift_id_const_app_one] at h
      exact cast (congrArg (fun φ : A.op ⟶ X.op => IsCoCartesianEdge (opFunctor.map q) (φ.app _ e))
        hw'.symm) h)
    (fun t => by
      obtain ⟨t', ht'⟩ := hbase t
      rw [ht']
      exact hi t')
    (fun t => by
      obtain ⟨t', ht'⟩ := hbase t
      rw [ht']
      exact hj t')
    (fun b => by
      obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective b
      refine cast (congrArg (SSet.IsCartesianEdge _) (component_opStdFamily f (i.app _ b)).symm) ?_
      exact isCartesianEdge_op_of_isCoCartesianEdge (hB b))
    (fun u' hu hu₁ hue a => by
      obtain ⟨u, rfl⟩ := exists_opStdFamily_comp_eq (A := C) (B := X) u'
      have h := isCoCartesianEdge_op_of_isCartesianEdge (H u (opStdFamily_comp_injective (by
          rw [Functor.map_comp, ← Category.assoc, hu, Category.assoc, ← Functor.map_comp,
            reassoc_of% whiskerRight_opStdFamily, ← Functor.map_comp]))
        (opFunctor.map_injective (by
          rw [opStdFamily_one, opStdFamily_one, reassoc_of% ι₁_opCylinder,
            reassoc_of% ι₁_opCylinder, ← Functor.map_comp, ← Functor.map_comp,
            ← Functor.map_comp] at hu₁
          exact hu₁))
        (fun k => isCoCartesianEdge_of_op_op ((isCartesianEdge_iff_isCoCartesianEdge_op _).1
          (cast (congrArg (SSet.IsCartesianEdge _) (component_opStdFamily u k))
            (hue (opObjEquiv.symm k))))) (opObjEquiv a))
      have e : opFunctor.map (ι₁ ≫ u) = ι₀ ≫ opStdFamily C ⦋1⦌ ≫ opFunctor.map u := by
        rw [opStdFamily_one, reassoc_of% ι₀_opCylinder, ← Functor.map_comp]
      exact cast (congrArg (fun φ : C.op ⟶ X.op => IsCoCartesianEdge (opFunctor.map q) (φ.app _ a))
        e) h) (opObjEquiv.symm c)
  replace key := cast (congrArg (SSet.IsCartesianEdge _) (component_opStdFamily f (j.app _ c))) key
  exact isCoCartesianEdge_of_op_op ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 key)

end InfinityCat
