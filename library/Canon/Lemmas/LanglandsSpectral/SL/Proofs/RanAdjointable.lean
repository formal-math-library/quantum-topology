import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FunctorAdjointable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEnlargements
import Canon.Lemmas.LanglandsSpectral.SL.Ran.TupleLoci
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable

/-!
# The Ran space is universally left adjointable

For a proper scheme `X` the map taking the entries of tuples is universally left adjointable: over
a finite set of points its fibre is covered by closed pieces.  As the tuples reach all finite sets
and the powers of `X` are universally left adjointable over the point, so is the Ran space, and
with it every projection `S × Ran X ⟶ S` (Gaitsgory, *Contractibility of the space of rational
maps*, Section 1.5).

## Main results

* `LanglandsSpectral.isUniversallyLeftAdjointable_rangeMarks`
* `LanglandsSpectral.isUniversallyLeftAdjointable_toPoint_ranSpace`
* `LanglandsSpectral.isUniversallyLeftAdjointable_prodFst_ranSpace`
* `LanglandsSpectral.isUniversallyLeftAdjointable_ranEnlargements_fst`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- **Taking the entries of tuples is universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_rangeMarks (ι : Type u) [Finite ι] [Nonempty ι] :
    IsUniversallyLeftAdjointable ((functorDeRham k).map (rangeMarks X ι)) := by
  refine isUniversallyLeftAdjointable_functorDeRham_of_baseChange _ fun A hA T => ?_
  obtain ⟨S, T₀, hT₀⟩ := exists_finiteSubsets_descends X T
  have hR : Algebra.FiniteType k ((ReducedPoints.diagram A).obj S) :=
    ReducedPoints.finiteType_diagram A S
  have hR' : IsReduced ((ReducedPoints.diagram A).obj S) := ReducedPoints.isReduced_diagram A S
  refine ⟨_, T₀, _, hT₀, _, _, _, isPullback_tupleLocusFibre X ι T₀, ?_⟩
  obtain ⟨J, R', π, q, hπ, hq, hsurj, hloc⟩ := exists_pieces_tupleLocusFibre X ι T₀
  refine isUniversallyLeftAdjointable_of_pieces q _ (fun j => ?_) (fun j => ?_)
    fun B _ p => hsurj B p
  · refine isUniversallyLeftAdjointable_functorDeRham_of_baseChange _ fun B hB p => ?_
    obtain ⟨S', p₀, hp₀⟩ := exists_tupleFibre_descends X ι hR T₀ p
    obtain ⟨B', θ, h₀, hθ, sq⟩ := hloc j _ p₀
    exact ⟨_, p₀, _, hp₀, _, _, _, sq, isUniversallyLeftAdjointable_deRhamMap_coyoneda
      (ReducedPoints.finiteType_diagram B S') (ReducedPoints.isReduced_diagram B S') θ
      (RingHom.Finite.of_surjective _ hθ)⟩
  · rw [← (functorDeRham k).map_comp, hq j]
    exact isUniversallyLeftAdjointable_deRhamMap_coyoneda hR hR' (π j)
      (RingHom.Finite.of_surjective _ (hπ j))

/-- **The Ran space is universally left adjointable over the point.** -/
theorem isUniversallyLeftAdjointable_toPoint_ranSpace :
    IsUniversallyLeftAdjointable (toPoint (ranSpace X)) := by
  refine isUniversallyLeftAdjointable_of_pieces
    (fun n : ULift.{u} ℕ => rangeMarks X (ULift.{u} (Fin (n.down + 1))))
    (toPoint (ranSpace X)) (fun n => isUniversallyLeftAdjointable_rangeMarks X _) (fun n => ?_)
    fun B _ T => ?_
  · have := quasicategory_dgAlgebra k
    have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    let ι := ULift.{u} (Fin (n.down + 1))
    have := isIso_elementsToDeRham (tupleMarks X ι).hom
    let e : tuplesDeRham X ι ⟶ (functorDeRham k).obj (marks (algebraPoints X) ι) :=
      ObjectProperty.homMk (elementsToDeRham (tupleMarks X ι).hom)
    have : IsIso ((Over.forget _).map e.hom) := this
    have : IsIso e.hom := isIso_of_reflects_iso e.hom (Over.forget _)
    have : IsIso ((ObjectProperty.ι _).map e) := this
    have : IsIso e := isIso_of_fully_faithful (ObjectProperty.ι _) e
    exact (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine ι).of_square
      (a := inv e) (b := 𝟙 _)
      (isPointwiseEquivalence_of_rlp
        (have : IsIso (Hom.points (inv e)) :=
          inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (inv e)))
        MorphismProperty.rlp_of_isIso _ _))
      (isPointwiseEquivalence_id _) (hom_ext_point _ _)
  · have : Finite T.1 := T.2.1.to_subtype
    have : Nonempty T.1 := T.2.2.to_subtype
    obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin T.1
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2
      (Fin.pos_iff_nonempty.2 ⟨f (Classical.arbitrary _)⟩)
    let e : ULift.{u} (Fin (n + 1)) ≃ T.1 := Equiv.ulift.trans f.symm
    refine ⟨ULift.up n, fun i => (e i).1, Subtype.ext ?_⟩
    change Set.range (Subtype.val ∘ e) = T.1
    rw [e.surjective.range_comp, Subtype.range_coe]

/-- **The projections from products with the Ran space are universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_prodFst_ranSpace (S : Prestack k) :
    IsUniversallyLeftAdjointable (Prestack.prod.fst S (ranSpace X)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_toPoint_ranSpace X).of_isPullback
    (a := Prestack.prod.snd S (ranSpace X)) (g := toPoint S) (ranSpace X).property
    (IsPullback.of_hasPullback S.proj (ranSpace X).proj).flip

/-- The first member of a pair is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_ranEnlargements_fst (S : Prestack k) :
    IsUniversallyLeftAdjointable (ranEnlargements S X).fst := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (isUniversallyLeftAdjointable_prodFst_ranSpace X S).of_isPullback
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) S.proj (ranSpace X).proj
      (ranSpace X).property)
    (isPullback_timesDeRham_prod S (finiteSubsets (algebraPoints X))
      (finiteSubsets (algebraPoints X)))

end LanglandsSpectral

end
