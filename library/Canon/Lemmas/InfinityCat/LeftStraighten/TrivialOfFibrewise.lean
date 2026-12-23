import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison

/-!
# A left fibration that is a fibrewise equivalence is a trivial fibration

Let `π` be a left fibration between left fibrations over a base that is a weak equivalence on
their fibres.  Over each vertex of the base it is then a Kan fibration and a weak equivalence, so
its fibres are contractible and it is a trivial fibration.

See more: Lurie, *Higher topos theory*, Lemma 2.1.3.4.

## Main results

* `SSet.leftFibrations.rlp_monomorphisms_of_fibrewise_isWeakEquivalence`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet.modelCategoryQuillen

namespace SSet.leftFibrations

/-- A left fibration over a base that is a weak equivalence on fibres is a trivial fibration. -/
theorem rlp_monomorphisms_of_fibrewise_isWeakEquivalence {X Y B : SSet.{u}} {p : X ⟶ B}
    {q : Y ⟶ B} {π : X ⟶ Y} (hπ : leftFibrations π) (hq : leftFibrations q) (h : π ≫ q = p)
    (hfib : ∀ b : B _⦋0⦌,
      HigherCat.IsWeakEquivalence (pullbackFibreMap π h (const (X := Δ[0]) b))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp π := by
  refine hπ.rlp_monomorphisms_of_fibres fun t n u hu => ?_
  let c : (Δ[0] : SSet.{u}) ⟶ B := const (q.app _ t)
  let πb : pullback p c ⟶ pullback q c := pullbackFibreMap π h c
  have sq : IsPullback (pullback.fst p c) πb π (pullback.fst q c) := by
    refine IsPullback.of_bot ?_ (pullbackFibreMap_fst π h c).symm (IsPullback.of_hasPullback q c)
    rw [pullbackFibreMap_snd, h]
    exact IsPullback.of_hasPullback p c
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      inferInstance
  have hc' : leftFibrations (pullback.snd q c) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback q c) hq
  have := hc'.fibration_of_kanComplex
  have : KanComplex (pullback q c) :=
    CobordismProgram.kanComplex_of_fibration (pullback.snd q c)
  have hπb : leftFibrations πb := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    sq hπ
  have := hπb.fibration_of_kanComplex
  have htriv := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (hfib (q.app _ t)) ∂Δ[n].ι
    (MorphismProperty.monomorphisms.infer_property _)
  let pt : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z ↦ SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hc : ∀ {Z : SSet.{u}} (a : Z ⟶ Δ[0]), a ≫ c = const (q.app _ t) :=
    fun a ↦ comp_const a _
  have hcond : (u ≫ π) ≫ q = pt _ ≫ c := by rw [hu, const_comp, hc]
  have hu₀ : u ≫ p = pt _ ≫ c := by rw [← h, ← hcond, Category.assoc]
  let τ : (Δ[n] : SSet.{u}) ⟶ pullback q c :=
    pullback.lift (const t) (pt _) (by rw [const_comp, hc])
  have sq' : CommSq (pullback.lift u (pt _) hu₀) ∂Δ[n].ι πb τ := ⟨by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackFibreMap_fst, pullback.lift_fst_assoc, hu,
        pullback.lift_fst, comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq'.lift ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [sq'.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, sq.w, sq'.fac_right_assoc, pullback.lift_fst]

end SSet.leftFibrations
