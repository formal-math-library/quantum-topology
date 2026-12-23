import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.InertLift
import Canon.Lemmas.InfinityCat.LMLinear.InertEdges
import Canon.Lemmas.InfinityCat.LMLinear.MemberDetection
import Canon.Lemmas.SSet.UliftUniverse

/-!
# The morphisms of `LM^⊗` over which a functor preserves coCartesian edges

Let `F` be a functor over `LM^⊗` between left-tensored infinity-categories that preserves inert
edges.  The morphisms `g` of `LM^⊗` such that `F` preserves the coCartesian edges over `g` contain
the inert ones and are closed under composition.  If they contain every morphism to a single letter,
then `F` preserves all coCartesian edges.

## Main results

* `InfinityCat.LMLinear.keptMorphisms_comp`: composites.
* `InfinityCat.LMLinear.isCoCartesianEdge_app_of_letters`: reduction to single letters.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open FoundationalLemmas.LocalizationFibre (isCocartesianEdge_iff)

namespace InfinityCat.LMLinear

variable {O O' : SSet.{u}} (q : O ⟶ lmNerve.{u}) (q' : O' ⟶ lmNerve.{u}) (F : O ⟶ O')

/-- The morphisms `g` of `LM^⊗` such that `F` preserves the coCartesian edges over `g`. -/
def keptMorphisms : MorphismProperty LM := fun _ _ g =>
  ∀ f : O _⦋1⦌, q.app _ f = lmEdge g → IsCoCartesianEdge q f → IsCoCartesianEdge q' (F.app _ f)

variable {q q' F}

/-- A left-tensored infinity-category is a coCartesian fibration over `LM^⊗`. -/
theorem isCoCartesianFibration_of_isLeftTensored (hq : SSet.IsLeftTensored q) :
    IsCoCartesianFibration q :=
  ⟨⟨hq.1.1⟩, fun z g hg => by
    obtain ⟨e, he₁, he, hec⟩ := hq.1.2 z g hg
    exact ⟨e, he₁, he, (isCocartesianEdge_iff _ _).1 hec⟩⟩

/-- Two edges, the second of which starts where the first one ends, have a composite. -/
theorem exists_composite [Quasicategory O] {e f : O _⦋1⦌} (h : O.δ 0 e = O.δ 1 f) :
    ∃ t : O _⦋2⦌, O.δ 2 t = e ∧ O.δ 0 t = f := by
  obtain ⟨t, ht, -⟩ := exists_simplex_of_innerFibration (m := 0) (terminal.from O) 1
    (by decide) (by decide) ![f, f, e] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> simp_all) ((terminal.from O).app _ (O.σ 0 f))
    (fun j hj => SSet.yonedaEquiv.symm.injective (terminalIsTerminal.hom_ext _ _))
  exact ⟨t, ht 2 (by decide), ht 0 (by decide)⟩

/-- Every edge of `LM^⊗` is that of a morphism. -/
theorem exists_eq_lmEdge (e : lmNerve.{u} _⦋1⦌) : ∃ (x y : LM) (g : x ⟶ y), e = lmEdge g := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨x, y, g, rfl⟩

/-- The morphisms over which `F` preserves coCartesian edges are closed under composition. -/
theorem keptMorphisms_comp (hq : IsCoCartesianFibration q) (hq' : InnerFibration q') {x y z : LM}
    {g : x ⟶ y} {h : y ⟶ z} (hg : keptMorphisms q q' F g) (hh : keptMorphisms q q' F h) :
    keptMorphisms q q' F (g ≫ h) := by
  intro f hf hfc
  obtain ⟨a, ha₁, ha, hac⟩ := hq.2 (O.δ 1 f) (lmEdge g) (by
    rw [SSet.δ_naturality_apply, hf]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  obtain ⟨T, hT₂, hT₁, hT⟩ := hac.exists_two_simplex f ha₁.symm
    (ULift.up (ComposableArrows.mk₂ g h)) ((congrArg ULift.up (nerve.δ₂_mk₂_eq g h)).trans ha.symm)
    ((congrArg ULift.up (nerve.δ₁_mk₂_eq g h)).trans hf.symm)
  have := hq.1
  rw [← hT₁, SSet.δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq' (F.app _ T) ?_ ?_
  · rw [← SSet.δ_naturality_apply, hT₂]
    exact hg a ha hac
  · rw [← SSet.δ_naturality_apply]
    refine hh _ ?_ (IsCoCartesianEdge.second_of_triangle hq.1 T (hT₂.symm ▸ hac) (hT₁.symm ▸ hfc))
    rw [SSet.δ_naturality_apply, hT]
    exact congrArg ULift.up (nerve.δ₀_mk₂_eq g h)

/-- **Reduction to single letters.**  A functor over `LM^⊗` that preserves inert edges and the
coCartesian edges over the morphisms to a single letter preserves all coCartesian edges. -/
theorem isCoCartesianEdge_app_of_letters (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    (hF : F ≫ q' = q) (hin : ∀ e, IsInertOver (q ≫ lmProj) e → IsInertOver (q' ≫ lmProj) (F.app _ e))
    (h : ∀ {x y : LM} (g : x ⟶ y), y.n = 1 → keptMorphisms q q' F g) {f : O _⦋1⦌}
    (hf : IsCoCartesianEdge q f) : IsCoCartesianEdge q' (F.app _ f) := by
  have hq₀ := isCoCartesianFibration_of_isLeftTensored hq
  have hq₁ := isCoCartesianFibration_of_isLeftTensored hq'
  have hF' : F ≫ q' ≫ lmProj = q ≫ lmProj := by rw [← Category.assoc, hF]
  have := SSet.quasicategory_of_innerFibrations_finPointedNerve _ hq.2.1.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (q ≫ lmProj).app _ (O.δ 0 f) = finStarVertex n := by
    obtain ⟨x, y, g, hg⟩ := exists_eq_lmEdge (q.app _ f)
    refine ⟨y.n, ?_⟩
    rw [NatTrans.comp_app_apply, SSet.δ_naturality_apply, hg]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  choose r hr₁ hr hrc using fun i => hq.2.1.2.1 (O.δ 0 f) (finStarEdge (FinPointed.proj n i))
    (FinPointed.inert_proj n i) (hn.symm ▸ congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have hri (i) : IsInertOver (q ≫ lmProj) (r i) := ⟨by rw [hr]; exact FinPointed.inert_proj n i, hrc i⟩
  choose A hA₂ hA₀ using fun i => exists_composite (hr₁ i).symm
  refine isCoCartesianEdge_of_members (pO := lmProj) (n := n) hq₁ hq'.2.1 hq'.2.2 ?_
    (fun i => F.app _ (A i)) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [← SSet.δ_naturality_apply, ← NatTrans.comp_app_apply, hF', hn]
  · rw [← SSet.δ_naturality_apply, hA₂]
  · rw [← SSet.δ_naturality_apply, hA₀]
    exact (hin _ (hri i)).2
  · rw [← SSet.δ_naturality_apply, hA₀, ← NatTrans.comp_app_apply, hF', hr]
  · rw [← SSet.δ_naturality_apply]
    obtain ⟨x, y, g, hg⟩ := exists_eq_lmEdge (q.app _ (O.δ 1 (A i)))
    refine h g ?_ _ hg (IsCoCartesianEdge.long_of_triangle hq₀.1 (A i) ((hA₂ i).symm ▸ hf)
      ((hA₀ i).symm ▸ ((isInertOver_comp_iff _).1 (hri i)).2))
    have h₀ : O.δ 0 (O.δ 1 (A i)) = O.δ 0 (r i) := (δ_comp_δ_self_apply (S := O)
      (i := (0 : Fin 2)) (A i)).symm.trans (congrArg (O.δ 0) (hA₀ i))
    have hy : lmVertex.{u} y = q.app _ (O.δ 0 (r i)) := by
      rw [← h₀, SSet.δ_naturality_apply, hg]
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    have h₁ : lmProj.app _ (lmVertex y) = finStarVertex 1 := by
      rw [hy, ← NatTrans.comp_app_apply, SSet.δ_naturality_apply, hr]
      exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    exact congrArg (fun v : finPointedNerve.{u} _⦋0⦌ => v.down.obj 0) h₁

end InfinityCat.LMLinear
