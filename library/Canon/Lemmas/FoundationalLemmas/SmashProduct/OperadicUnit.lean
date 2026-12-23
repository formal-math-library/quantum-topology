import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.FinPointedArrows

/-!
# An ∞-operad with a unit object that is not symmetric monoidal

The ∞-operad `E₀`, the nerve of the idle maps of finite pointed sets, has a single colour and this
colour is a unit object: the edge `⟨0⟩ → ⟨1⟩` is coCartesian. It is not a symmetric monoidal
∞-category, as the fold `⟨2⟩ → ⟨1⟩` has no lift.

## Main results

* `FoundationalLemmas.SmashProduct.isMonoidalUnitObject_ezeroPoint`
* `FoundationalLemmas.SmashProduct.not_isSymmetricMonoidal_ezero`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace FoundationalLemmas.SmashProduct

/-- The structure map of the ∞-operad `E₀`. -/
abbrev ezeroProj : (arrowsSubcomplex.{u} FinPointed.idle : SSet.{u}) ⟶ finPointedNerve.{u} :=
  (arrowsSubcomplex.{u} FinPointed.idle).ι

/-- The object `⟨1⟩` of `E₀`. -/
def ezeroOne : (arrowsSubcomplex.{u} FinPointed.idle : SSet.{u}) _⦋0⦌ :=
  ⟨finStarVertex 1, arrowsSubcomplex.vertex_mem FinPointed.idle_id _⟩

/-- The colour of `E₀`. -/
def ezeroPoint : (underlyingCategory ezeroProj.{u}) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm ezeroOne.{u}) (𝟙 _) (by
    apply yonedaEquiv.injective
    rw [Category.id_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
    rfl) : Δ[0] ⟶ underlyingCategory ezeroProj.{u})

/-- The colour of `E₀` lies at `⟨1⟩`. -/
theorem underlyingι_ezeroPoint :
    (underlyingι ezeroProj.{u}).app _ ezeroPoint = ezeroOne := by
  rw [ezeroPoint, ← yonedaEquiv_comp, underlyingι, pullback.lift_fst]
  exact Equiv.apply_symm_apply _ _

/-- A map from a finite pointed set with at most one point besides the base point is idle. -/
theorem idle_of_subsingleton {a b : FinPointed} (h : Subsingleton (Fin a)) (f : a ⟶ b) :
    FinPointed.idle f := by
  intro j i i' hi hi'
  match i, i', hi, hi' with
  | none, _, hi, _ => exact absurd (f.hom.map_point.symm.trans hi) (Option.some_ne_none j).symm
  | some _, none, _, hi' =>
    exact absurd (f.hom.map_point.symm.trans hi') (Option.some_ne_none j).symm
  | some k, some k', _, _ => exact congrArg some (h.elim k k')

/-- The colour of `E₀` is a unit object: the edge `⟨0⟩ → ⟨1⟩` is coCartesian. -/
theorem isMonoidalUnitObject_ezeroPoint :
    IsMonoidalUnitObject ezeroProj.{u} ((underlyingι ezeroProj).app _ ezeroPoint) := by
  refine ⟨⟨finStarEdge (FinPointed.fold 0), (arrowsSubcomplex.mem_one_iff FinPointed.idle_id _).2
    fun j i _ hi _ => ?_⟩, ?_, rfl, ?_⟩
  · match i, hi with
    | none, hi =>
      exact absurd ((FinPointed.fold 0).hom.map_point.symm.trans hi) (Option.some_ne_none j).symm
    | some k, _ => exact k.elim0
  · exact arrowsSubcomplex.isCocartesianEdge_ι FinPointed.idle_id _
      (arrowsSubcomplex.cancel_of_simplex (P := fun _ b _ => Subsingleton (Fin b))
        (fun _ g hb _ => idle_of_subsingleton hb g) (finStarEdge (FinPointed.fold 0))
        (inferInstanceAs (Subsingleton (Fin 1))))
  · rw [underlyingι_ezeroPoint]
    exact Subtype.ext (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- `E₀` is not a symmetric monoidal ∞-category: the fold `⟨2⟩ → ⟨1⟩` has no lift. -/
theorem not_isSymmetricMonoidal_ezero :
    ¬ IsSymmetricMonoidalInfinityCategory ezeroProj.{u} := by
  rintro ⟨h, -⟩
  obtain ⟨e, -, he, -⟩ := h.2 ⟨finStarVertex 2, arrowsSubcomplex.vertex_mem FinPointed.idle_id _⟩
    (finStarEdge (FinPointed.fold 2)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  have hf : FinPointed.idle (finStarEdge.{u} (FinPointed.fold 2)).down.hom := by
    rw [← he]
    exact arrowsSubcomplex.hom_of_mem_one e.2
  exact (show (0 : Fin 2) ≠ 1 by decide)
    (Option.some.inj (hf (0 : Fin 1) (some (0 : Fin 2)) (some (1 : Fin 2)) rfl rfl))

end FoundationalLemmas.SmashProduct

end
