import Canon.InfinityCat.CoherentNerve
import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.FurtherNotions.InfinityFoundations.SliceUnder

/-!
# The fibres of a left fibration

The space that `leftFibrationFibre` gives at a vertex is the fibre product with this vertex.  So it
is the left mapping space for the slice under an object, and a left fibration is a trivial fibration
exactly when all of these spaces are contractible.

See more: Lurie, *Higher topos theory*, Lemma 2.1.3.4.

## Main results

* `InfinityFoundations.isPullback_pullbackOver`: pullbacks of left fibrations are fibre products.
* `InfinityFoundations.nonempty_leftFibrationFibre_slice_iso`: the fibres of `C_{x/} ⟶ C`.
* `InfinityFoundations.trivialFibrations_iff_leftFibrationFibre`: contractible fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace InfinityFoundations

variable {S T : SSet.{u}}

/-- The pullback of a map over `S` along `f : T ⟶ S` is a fibre product. -/
theorem isPullback_pullbackOver (f : T ⟶ S) (X : Over S) :
    IsPullback ((fibreProduct f X).ι ≫ fst X.left T) (pullbackOver f X).hom X.hom f := by
  refine IsPullback.of_forall_isPullback_app fun n ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun p q h ↦ ?_, fun x t h ↦ ⟨⟨(x, t), h⟩, rfl, rfl⟩⟩
  · ext p
    exact p.2
  · exact Subtype.ext (Prod.ext h.1 h.2)

/-- **The fibre over `y` of the slice under `x`** is the left mapping space from `x` to `y`. -/
theorem nonempty_leftFibrationFibre_slice_iso {C : SSet.{u}} [Quasicategory C] (x y : C _⦋0⦌) :
    Nonempty ((EnrichedFunctor.obj ((leftFibrationFibre y).app _
      ((CoherentNerve.ofNerve (SSet.LFib C)).app (op ⦋0⦌) (ComposableArrows.mk₀
        ⟨Over.mk (sliceUnderVertexForget x),
          FurtherNotions.SliceUnder.leftFibrations_sliceUnderVertexForget x⟩))) ⟨⟨0⟩⟩).obj ≅
      leftMappingSpace x y) :=
  ⟨(isPullback_pullbackOver (SSet.const y : Δ[0] ⟶ C)
    (Over.mk (sliceUnderVertexForget x))).isoPullback⟩

/-- A left fibration is a trivial fibration exactly when its pullbacks to the vertices of the base
are contractible. -/
theorem trivialFibrations_iff_pullbackOver {X : Over S} (hX : leftFibrations X.hom) :
    trivialFibrations X.hom ↔
      ∀ s, trivialFibrations (toUnit (pullbackOver (SSet.const s : Δ[0] ⟶ S) X).left) := by
  have h0 (s : S _⦋0⦌) :
      trivialFibrations (toUnit (pullbackOver (SSet.const s : Δ[0] ⟶ S) X).left) ↔
      trivialFibrations (pullbackOver (SSet.const s : Δ[0] ⟶ S) X).hom := by
    have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ (isTerminalTensorUnit (C := SSet.{u})) _
    rw [← toUnit_unique ((pullbackOver (SSet.const s : Δ[0] ⟶ S) X).hom ≫ toUnit _) (toUnit _)]
    exact MorphismProperty.cancel_right_of_respectsIso
      (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
  simp only [h0]
  refine ⟨fun h s ↦ MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) (isPullback_pullbackOver _ X) h,
    fun h ↦ hX.rlp_monomorphisms_of_fibres fun t n u hu ↦ ?_⟩
  have hp := isPullback_pullbackOver (SSet.const t : Δ[0] ⟶ S) X
  have sq : CommSq (hp.lift u (stdSimplex.isTerminalObj₀.from _) (by rw [hu, comp_const])) ∂Δ[n].ι
      (pullbackOver (SSet.const t : Δ[0] ⟶ S) X).hom (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨⟨l, hl, -⟩⟩ := (h t ∂Δ[n].ι (MorphismProperty.monomorphisms.infer_property _)).sq_hasLift
    sq |>.exists_lift
  exact ⟨l ≫ (fibreProduct (SSet.const t) X).ι ≫ fst _ _,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans (hp.lift_fst _ _ _)),
    (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hp.w).trans
      ((Category.assoc _ _ _).symm.trans (comp_const _ _)))⟩

/-- **A left fibration is a trivial fibration exactly when its fibres are contractible.** -/
theorem trivialFibrations_iff_leftFibrationFibre (v : (leftFibrationCategory S) _⦋0⦌) :
    trivialFibrations (EnrichedFunctor.obj v ⟨⟨0⟩⟩).obj.hom ↔ ∀ s, trivialFibrations
      (toUnit (EnrichedFunctor.obj ((leftFibrationFibre s).app _ v) ⟨⟨0⟩⟩).obj) :=
  trivialFibrations_iff_pullbackOver (EnrichedFunctor.obj v ⟨⟨0⟩⟩).property

end InfinityFoundations
