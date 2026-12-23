import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.SectionKan.Chart
import Canon.Lemmas.InfinityCat.SectionKan.LastVertexStage

/-!
# The chart over the maps that keep the last vertex

For `r : M ⟶ A` left tensored and a section `α` of `A` there is a family of sections over `α` on
the maps that keep the last vertex, indexed by the objects over the value of `α` at the point and
equal to them there, whose edges are coCartesian over the base change along `α` (compare Lurie,
*Higher algebra*, Remark 4.2.2.19 and Corollary 4.2.4.8).

## Main results

* `InfinityCat.SectionKan.exists_lastVertexChart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SectionKan

open LastVertexStage

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **The chart over the maps that keep the last vertex.** -/
theorem exists_lastVertexChart (hr : IsLeftTensored p r) (α : NDelta.{u} 1 ⟶ A)
    (hα : α ≫ p = 𝟙 _) :
    ∃ G : nerve Bot.{u} ⊗ (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) : SSet.{u}) ⟶
        pullback r (nerveMap base.{u} ≫ α),
      G ≫ pullback.snd r (nerveMap base.{u} ≫ α) = fst _ _ ∧
      lift (SSet.const (nerveEquiv.symm point.{u})) (𝟙 _) ≫ G ≫
          pullback.fst r (nerveMap base.{u} ≫ α) =
        (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌))).ι ∧
      (∀ (e : (nerve Bot.{u}) _⦋1⦌)
          (x : (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge (pullback.snd r (nerveMap base.{u} ≫ α))
          (G.app _ (e, (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) : SSet.{u}).σ 0 x))) ∧
      ∀ (e : (nerve Bot.{u}) _⦋1⦌)
          (x : (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge p ((nerveMap base.{u} ≫ α).app _ e) → IsCoCartesianEdge (r ≫ p)
          ((G ≫ pullback.fst r (nerveMap base.{u} ≫ α)).app _
            (e, (fibre r (α.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌)) : SSet.{u}).σ 0 x)) := by
  let θ : base.{u} ⟶ (Functor.const Bot.{u}).obj (base.obj point) :=
    { app := fun t => base.map (toPoint.app t)
      naturality := fun s _ _ => (base.map_comp _ _).symm.trans
        ((congrArg base.map (Subsingleton.elim (α := s ⟶ point) _ _)).trans
          (Category.comp_id _).symm) }
  refine exists_chart (D := (DeltaN.{u} 1)ᵒᵖ) (p := p) (j := nerveMap base.{u}) hr.isIsofibration
    hr.isDeltaMonoidal.isCoCartesianFibration hr.isCoCartesianFibration hr.isCoCartesianEdge_map
    (o := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (nerveHomotopy θ) (ι₀_nerveHomotopy θ)
    ((ι₁_nerveHomotopy θ).trans (nerveMap_const _)) (fun t => ?_) α hα
    (nerveEquiv.symm point.{u}) rfl ?_
  · obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨⟨X, i, h⟩, hi⟩ := t
    obtain ⟨I, rfl⟩ : ∃ I, X = op (DeltaN.of.{u} I) := ⟨X.unop.shape, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, I = fun _ => ⦋n⦌ :=
      ⟨(I 0).len, funext fun k => congrArg I (Subsingleton.elim k 0)⟩
    obtain ⟨F, hF, hFe⟩ := hr.segal n
    refine ⟨NDelta.lastVertexEdge n, F, ?_, hF, hFe⟩
    refine Eq.trans ?_ (component_nerveHomotopy θ _).symm
    rfl
  · refine (component_nerveHomotopy θ point).trans ?_
    have h : toPoint.app point.{u} = 𝟙 point := Subsingleton.elim (α := point ⟶ point) _ _
    refine (congrArg ComposableArrows.mk₁ ((congrArg base.map h).trans (base.map_id _))).trans ?_
    exact congrArg Edge.edge (nerve.edgeMk_id (C := (DeltaN.{u} 1)ᵒᵖ) (base.obj point))

end InfinityCat.SectionKan
