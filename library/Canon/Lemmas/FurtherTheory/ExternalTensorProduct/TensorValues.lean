import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.FurtherTheory.QCModule.ActionValues
import Canon.Lemmas.InfinityCat.CoCartesianTargets

/-!
# Values of the tensor product of a monoidal infinity-category

An object over `[2]` of a monoidal infinity-category is a pair of objects.  The targets of the
coCartesian edges out of it that keep the first object, keep the second one and join the two are
the two objects and their tensor product.

## Main results

* `FurtherTheory.ModuleObjects.vertexIso_of_isMonoidalProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory.ModuleObjects

variable {A B C : SSet.{u}}

/-- A functor of two variables keeps equivalences. -/
theorem vertexIso_app_pairs (T : A ⊗ B ⟶ C) {a b : A _⦋0⦌} {x y : B _⦋0⦌} (h : A.VertexIso a b)
    (h' : B.VertexIso x y) : C.VertexIso (T.app _ (a, x)) (T.app _ (b, y)) :=
  ⟨(vertexIso_app_pair (lift (snd B A) (fst B A) ≫ T) x h).some ≪≫ (vertexIso_app_pair T b h').some⟩

/-- **Values of the tensor product.**  Out of one object over `[2]`, let `e₀` and `e₁` be
coCartesian edges that keep the first and the second object, and `e₂` one that joins the two.  Then
the end of `e₂` is the tensor product of the ends of `e₀` and `e₁`. -/
theorem vertexIso_of_isMonoidalProduct {q : B ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT : IsMonoidalProduct q T) {e₀ e₁ e₂ : B _⦋1⦌}
    (h₀ : IsCoCartesianEdge q e₀) (h₁ : IsCoCartesianEdge q e₁) (h₂ : IsCoCartesianEdge q e₂)
    (hq₀ : q.app _ e₀ = (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)).edge)
    (hq₁ : q.app _ e₁ = (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)).edge)
    (hq₂ : q.app _ e₂ = (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge)
    (hs₁ : B.δ 1 e₁ = B.δ 1 e₀) (hs₂ : B.δ 1 e₂ = B.δ 1 e₀)
    {a₀ a₁ a₂ : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌} (ha₀ : B.δ 0 e₀ = a₀.1)
    (ha₁ : B.δ 0 e₁ = a₁.1) (ha₂ : B.δ 0 e₂ = a₂.1) :
    (deltaUnderlying 1 q : SSet.{u}).VertexIso (T.app _ (a₀, a₁)) a₂ := by
  obtain ⟨hq, F₀, F₁, D, G, hF₀, hF₁, hD, hG, -, hT⟩ := hT
  have := quasicategory_nDelta_one.{u}
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  have := quasicategory_fibre q (NDelta.pt.{u} fun _ : Fin 1 => ⦋2⦌)
  let z : (fibre q (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) _⦋0⦌ :=
    ⟨B.δ 1 e₀, (vertex_mem_fibre_iff _ _ _).2 (by
      rw [δ_naturality_apply, hq₀]
      exact (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)).src_eq)⟩
  have key : ∀ {g : SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋2⦌) (NDelta.corolla 1)} {F e a},
      IsAssociatedFunctor q g F → IsCoCartesianEdge q e → q.app _ e = g.edge →
      B.δ 1 e = B.δ 1 e₀ → B.δ 0 e = a.1 →
      (deltaUnderlying 1 q : SSet.{u}).VertexIso (F.app _ z) a := by
    intro g F e a hF he hqe hs ha
    obtain ⟨e', h₁', h₀', hq', hc'⟩ := hF.exists_isCoCartesianEdge z
    exact hc.nonempty_iso_of_isCoCartesianEdge hc' he (hqe.trans hq'.symm) (hs.trans h₁'.symm)
      h₀' ha
  obtain ⟨i₀⟩ := vertexIso_app_pairs T (key hF₀ h₀ hq₀ rfl ha₀) (key hF₁ h₁ hq₁ hs₁ ha₁)
  obtain ⟨i₁⟩ := vertexIso_app ((hT.comp_left (lift F₀ F₁))) z
  obtain ⟨i₂⟩ := vertexIso_app ((hG.comp_right D)) z
  obtain ⟨i₃⟩ := key hD h₂ hq₂ hs₂ ha₂
  exact ⟨i₀.symm ≪≫ i₁.symm ≪≫ i₂.symm ≪≫ i₃⟩

end FurtherTheory.ModuleObjects
