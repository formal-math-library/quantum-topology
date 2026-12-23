import Canon.InfinityCat.LeftModuleFamily
import Canon.Lemmas.FurtherNotions.ModuleTensor.UnmarkedEdges

/-!
# Modules are weak enrichments

A module over a symmetric monoidal infinity-category is a weak enrichment of its objects over the
set without points: the coCartesian edges that only forget points are Cartesian over the algebra,
and every family of acting objects occurs with every object.

## Main results

* `InfinityCat.IsCommutativeModule.isWeakEnrichment`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The map that forgets all the points is inert. -/
theorem NMarked.isInertEdge_forgetEdge (n : ℕ) : NFin.IsInertEdge
    ((nerveMap MarkedFin.withMarked).app _ (NMarked.forgetEdge.{u} Unit n).edge) := fun j => by
  change ∃! i : Fin (n + 1),
    MarkedPos.keepMap (fun _ : Fin n => (MarkedPos.base : MarkedPos Unit 0)) i = some j
  simp only [MarkedPos.keepMap]
  refine ⟨Fin.last n, Fin.lastCases_last.trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun i hi => ?_⟩
  induction i using Fin.lastCases with
  | last => rfl
  | cast i => exact nomatch Fin.lastCases_castSucc i ▸ hi

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- A map of marked sets that keeps each point at most once sends no point to the marked one. -/
theorem isUnmarkedEdge_of_isInertEdge (g : (NMarked.{u} Unit) _⦋1⦌)
    (hg : NFin.IsInertEdge ((nerveMap MarkedFin.withMarked).app _ g)) :
    FurtherNotions.IsUnmarkedEdge g := by
  intro i hi
  obtain ⟨_, _, hu⟩ := hg (Fin.last _)
  refine (Fin.castSucc_lt_last i).ne ((hu i.castSucc ?_).trans (hu (Fin.last _) ?_).symm)
  · change MarkedPos.keepMap _ i.castSucc = _
    rw [MarkedPos.keepMap, Fin.lastCases_castSucc]
    exact congrArg MarkedPos.keep hi
  · change MarkedPos.keepMap _ (Fin.last _) = _
    rw [MarkedPos.keepMap, Fin.lastCases_last]
    rfl

/-- An edge of the base lifts with given ends if its last vertex is final over the base. -/
theorem IsFinalOver.exists_edge_lift {Z S : SSet.{u}} {π : Z ⟶ S} {x y : Z _⦋0⦌}
    (hx : IsFinalOver π x) (b : S _⦋1⦌) (h₁ : S.δ 1 b = π.app _ y) (h₀ : S.δ 0 b = π.app _ x) :
    ∃ g : Z _⦋1⦌, Z.δ 1 g = y ∧ Z.δ 0 g = x ∧ π.app _ g = b := by
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one y x
  obtain ⟨l, hl, hlb⟩ := hx 0 σ (SSet.yonedaEquiv.symm b) (by
    refine ((boundary_ι_comp_eq_iff (σ ≫ π) _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    fin_cases i
    · exact h₀.trans (congrArg _ hσ₁.symm)
    · exact h₁.trans (congrArg _ hσ₀.symm)) hσ₁
  refine ⟨SSet.yonedaEquiv l, ?_, ?_, ?_⟩
  · rw [(boundary_ι_comp_eq_iff σ l).1 hl 1, yonedaEquiv_zero, comp_app,
      ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    exact hσ₀
  · rw [(boundary_ι_comp_eq_iff σ l).1 hl 0, yonedaEquiv_zero, comp_app,
      ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    exact hσ₁
  · rw [← SSet.yonedaEquiv_comp, hlb, Equiv.apply_symm_apply]

/-- A module over a symmetric monoidal infinity-category is a weak enrichment. -/
theorem IsCommutativeModule.isWeakEnrichment (h : IsCommutativeModule q s r) :
    IsWeakEnrichment q s r := by
  refine ⟨h.comp_eq, h.isSymmetricMonoidal, h.isIsofibration, fun x g hg hx => ?_,
    fun n c x hc hx => ?_⟩
  · obtain ⟨e, he₁, he₂, he⟩ := h.isCoCartesianFibration.2 x g hx
    exact ⟨e, he₁, he₂, he, h.isCoCartesianEdge_map e he,
      (isCartesianEdge_iff_isCoCartesianEdge_op e).1
        (FurtherNotions.isCartesianEdge_toAlgebraOver h he
          (he₂ ▸ isUnmarkedEdge_of_isInertEdge g hg))⟩
  · have hv : q.app _ (r.app _ x) = NFin.pt 0 := by
      refine (congrArg (fun φ : M ⟶ _ => φ.app _ x) h.comp_eq).trans ?_
      exact (congrArg (NMarked.collapse.app _) hx).trans (ComposableArrows.ext₀ rfl)
    let g := (NMarked.forgetEdge.{u} Unit n).edge
    obtain ⟨ε, hε₁, hε₀, hε⟩ := (h.isFinalOver_algebra_zero _ hv).exists_edge_lift (y := c)
      (NMarked.collapse.app _ g) (by
        rw [← δ_naturality_apply, hc]
        exact (congrArg (NMarked.collapse.app _) (NMarked.forgetEdge Unit n).src_eq).trans
          (ComposableArrows.ext₀ rfl)) (by
        rw [← δ_naturality_apply, hv]
        exact (congrArg (NMarked.collapse.app _) (NMarked.forgetEdge Unit n).tgt_eq).trans
          (ComposableArrows.ext₀ rfl))
    obtain ⟨b, hb₁, hb₂⟩ := Types.exists_of_isPullback
      ((IsPullback.of_hasPullback q (NMarked.collapse : NMarked.{u} Unit ⟶ _)).map
        ((evaluation _ _).obj (op ⦋1⦌))) ε g hε
    have hb₁ : (pullback.fst q NMarked.collapse).app _ b = ε := hb₁
    have hb₂ : (pullback.snd q NMarked.collapse).app _ b = g := hb₂
    have hfst : ∀ {d} (y : M.obj d), (pullback.fst q NMarked.collapse).app _
        (h.toAlgebraOver.app _ y) = r.app _ y := fun y =>
      congrArg (fun φ : M ⟶ _ => φ.app _ y) (pullback.lift_fst r s h.comp_eq)
    have hsnd : ∀ {d} (y : M.obj d), (pullback.snd q NMarked.collapse).app _
        (h.toAlgebraOver.app _ y) = s.app _ y := fun y =>
      congrArg (fun φ : M ⟶ _ => φ.app _ y) h.toAlgebraOver_snd
    obtain ⟨e, he₀, heb, he⟩ := FurtherNotions.exists_isCoCartesianEdge_end h x b
      (app_ext_of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) (by
        rw [δ_naturality_apply, hb₁, hε₀, hfst]) (by
        rw [δ_naturality_apply, hb₂, hsnd, hx]
        exact (NMarked.forgetEdge Unit n).tgt_eq))
      (by rw [hb₂]; exact fun i hi => nomatch hi)
      (by
        rw [hb₁]
        refine h.isSymmetricMonoidal.isCoCartesianFibration.isCoCartesianEdge_of_isFinalOver
          fun y hy => h.isFinalOver_algebra_zero y
            (hy.trans ((congrArg (q.app _) hε₀).trans hv)))
    refine ⟨e, ?_, he₀, ?_, he⟩
    · rw [δ_naturality_apply, ← hfst, heb, hb₁, hε₁]
    · rw [← hsnd, heb, hb₂]

end InfinityCat
