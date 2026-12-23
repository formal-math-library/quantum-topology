import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianAlongRho
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Maps of infinity-operads are detected at the points

Let a category over pointed finite sets have coCartesian arrows over the `ρ^i` out of every object.
A map from its nerve to a symmetric monoidal infinity-category is a map of infinity-operads as soon
as it sends these arrows to coCartesian edges.

## Main results

* `InfinityCat.isCoCartesianEdge_of_comp_eq_id`: over a faithful functor the arrows with a section
  are coCartesian.
* `InfinityCat.IsSymmetricMonoidal.isOperadMap_of_rho`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- Over a faithful functor the arrows with a section are coCartesian. -/
theorem isCoCartesianEdge_of_comp_eq_id {E B : Type u} [Category.{0} E] [Category.{0} B]
    (P : E ⥤ B) [P.Faithful] {x y : E} {f : x ⟶ y} {r : y ⟶ x} (h : r ≫ f = 𝟙 y) :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff P f).2 fun z g w hw ↦ by
    have hr : P.map (r ≫ g) = w := by
      rw [P.map_comp, ← hw, ← P.map_comp_assoc, h, P.map_id, Category.id_comp]
    exact ⟨r ≫ g, ⟨hr, P.map_injective ((P.map_comp _ _).trans ((congrArg _ hr).trans hw))⟩,
      fun g' hg' ↦ P.map_injective (hg'.1.trans hr.symm)⟩

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Q : Type u} [Category.{0} Q] {g : Q ⥤ FinPtd.{u}}

/-- **Maps of infinity-operads are detected at the points.** -/
theorem IsSymmetricMonoidal.isOperadMap_of_rho (hq : IsSymmetricMonoidal q) {F : nerve Q ⟶ V}
    (hF : F ≫ q = nerveMap g)
    (h : ∀ (b : Q) (j : Fin (g.obj b).card), ∃ (c : Q) (r : b ⟶ c),
      (nerveMap g).app (op ⦋1⦌) (ComposableArrows.mk₁ r) = (NFin.rho _ j).edge ∧
        IsCoCartesianEdge (nerveMap g) (ComposableArrows.mk₁ r) ∧
        IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ r))) :
    IsOperadMap (nerveMap g) q F := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hFq {d : SimplexCategoryᵒᵖ} (x : (nerve Q).obj d) :
      q.app d (F.app d x) = (nerveMap g).app d x :=
    congrArg (fun φ : nerve Q ⟶ NFin.{u} ↦ φ.app d x) hF
  refine ⟨hF, fun e he ↦ ⟨(hFq e).symm ▸ he.1, ?_⟩⟩
  obtain ⟨b, c, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine hq.isCoCartesianEdge_of_rho ((nerve.edgeMk f).map F) (n := (g.obj c).card)
    ((hFq _).trans (ComposableArrows.ext₀ rfl)) fun j ↦ ?_
  obtain ⟨d, r, hr, hrg, hrF⟩ := h c j
  obtain ⟨i, hi, hi'⟩ := he.1 j
  obtain ⟨d', r', hr', hrg', hrF'⟩ := h b i
  have hfr : (nerveMap g).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ r)) = (NFin.rho _ i).edge := by
    have key {z z' : FinPtd.{u}} {a : g.obj c ⟶ z} {a' : g.obj c ⟶ z'}
        (ha : ComposableArrows.mk₁ a = ComposableArrows.mk₁ a') :
        ComposableArrows.mk₁ (g.map f ≫ a) = ComposableArrows.mk₁ (g.map f ≫ a') := by
      obtain rfl : z = z' := Functor.congr_obj ha 1
      rw [Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective ha)]
    have e : g.map f ≫ FinPtd.rho _ j = FinPtd.rho _ i := funext fun k ↦ by
      change (g.map f k).bind (FinPtd.rho _ j) = _
      by_cases hk : g.map f k = some j
      · rw [hk, hi' k hk]
        exact (if_pos rfl).trans (if_pos rfl).symm
      · refine Eq.trans (Option.eq_none_iff_forall_ne_some.2 fun a ha ↦ ?_)
          (if_neg fun h : k = i ↦ hk (h ▸ hi)).symm
        obtain ⟨j', hj', ha⟩ := Option.bind_eq_some_iff.1 ha
        exact Option.some_ne_none a (ha.symm.trans (if_neg fun h : j' = j ↦ hk (h ▸ hj')))
    rw [nerveMap_app_mk₁] at hr ⊢
    exact (congrArg ComposableArrows.mk₁ (g.map_comp f r)).trans ((key hr).trans
      (congrArg ComposableArrows.mk₁ e))
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f r _).2 rfl
  have hi₀ := innerFibration_of_quasicategory_nerve (nerveMap g)
  refine ⟨_, (nerve.edgeMk r).map F, (nerve.edgeMk (f ≫ r)).map F, hrF, (hFq _).trans hr,
    ⟨s.map F⟩, IsCoCartesianEdge.app_of_same_source hi₀ ‹_› F ?_ hrg'
      ((nerve.edgeMk (f ≫ r)).src_eq.trans (nerve.edgeMk r').src_eq.symm) (hr'.trans hfr.symm) hrF'⟩
  have := IsCoCartesianEdge.long_of_triangle hi₀ s.simplex (s.d₂ ▸ he.2) (s.d₀ ▸ hrg)
  rwa [s.d₁] at this

end InfinityCat
