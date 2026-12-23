import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueInvariance
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective

/-!
# Values of right adjoints in triangles

A triangle of an infinity-category over `E` compares two edges to one object.  If its side is the
image of an edge over `C`, and both edges give values of a right adjoint of `hC`, that side is
invertible; if the side is invertible, both edges give such values as soon as one does.

## Main results

* `FurtherTheorems.PerfectTransforms.isInvertibleEdge_of_triangle`
* `FurtherTheorems.PerfectTransforms.isRightAdjointValue_of_triangle`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.PerfectTransforms

variable {C E L N : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E}
  {h : hC ≫ qE = qC} {P : L ⟶ N} {c : L ⟶ C} {d : N ⟶ E}

/-- A triangle whose side is an image is a square between two edges to one object. -/
theorem exists_square_of_triangle (hP : P ≫ d = c ≫ hC)
    (hd : d ≫ qE = SSet.const (NDelta.corolla 1)) {x w : L _⦋0⦌} {y : N _⦋0⦌} {α : Edge x w}
    {e₁ : Edge (P.app _ w) y} {e₀ : Edge (P.app _ x) y} (s : Edge.CompStruct (α.map P) e₁ e₀) :
    ∃ S : Δ[1] ⊗ Δ[1] ⟶ E, S ≫ qE = SSet.const (NDelta.corolla 1) ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S =
          (SSet.yonedaEquiv.symm α.edge ≫ c) ≫ hC ∧
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S = SSet.const (d.app _ y) ∧
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S =
          SSet.yonedaEquiv.symm (d.app _ e₀.edge) ∧
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S =
          SSet.yonedaEquiv.symm (d.app _ e₁.edge) := by
  let τ : Δ[2] ⟶ N := SSet.yonedaEquiv.symm s.simplex
  have hδ : ∀ i : Fin 3, stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm (N.δ i s.simplex) :=
    fun i => yonedaEquiv_symm_δ i _
  have key : ∀ (i : Fin 3) (j : Δ[1] ⟶ Δ[1] ⊗ Δ[1]), j ≫ overObjects.collapse = stdSimplex.δ i →
      j ≫ overObjects.collapse ≫ τ ≫ d = SSet.yonedaEquiv.symm (d.app _ (N.δ i s.simplex)) :=
    fun i j hj => by rw [reassoc_of% hj, reassoc_of% hδ, SSet.yonedaEquiv_symm_comp]
  refine ⟨overObjects.collapse ≫ τ ≫ d, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hd, comp_const, comp_const]
  · rw [key 2 _ (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l <;> rfl)), s.d₂, Category.assoc, ← hP, SSet.yonedaEquiv_symm_comp]
    rfl
  · have e : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        overObjects.collapse = SSet.const (stdSimplex.obj₀Equiv.symm 2) :=
      SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    have hy : τ.app _ (stdSimplex.obj₀Equiv.symm 2) = y := by
      have := congrArg (fun f : Δ[1] ⟶ N => f.app _ (stdSimplex.obj₀Equiv.symm 1)) (hδ 0)
      refine Eq.trans ?_ (this.trans ((δ_zero_yonedaEquiv _).symm.trans ?_))
      · exact congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      · rw [Equiv.apply_symm_apply, s.d₀, e₁.tgt_eq]
    rw [reassoc_of% e, const_comp]
    exact congrArg (fun z => SSet.const (d.app _ z)) hy
  · rw [key 1 _ (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l <;> rfl)), s.d₁]
  · rw [key 0 _ (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l <;> rfl)), s.d₀]

/-- A side between two values of a right adjoint is invertible. -/
theorem isInvertibleEdge_of_triangle [InnerFibration qE] [InnerFibration qC]
    (hP : P ≫ d = c ≫ hC) (hd : d ≫ qE = SSet.const (NDelta.corolla 1))
    (hc : c ≫ qC = SSet.const (NDelta.corolla 1)) {x w : L _⦋0⦌} {y : N _⦋0⦌} {α : Edge x w}
    {e₁ : Edge (P.app _ w) y} {e₀ : Edge (P.app _ x) y} (s : Edge.CompStruct (α.map P) e₁ e₀)
    (h₀ : IsRightAdjointValue hC h (c.app _ x) (d.app _ e₀.edge))
    (h₁ : IsRightAdjointValue hC h (c.app _ w) (d.app _ e₁.edge)) :
    IsInvertibleEdge (α.map c) := by
  obtain ⟨S, hS, s₀, s₁, t₀, t₁⟩ := exists_square_of_triangle hP hd s
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (isInvertibleEdge_of_isRightAdjointValue
    h₀ h₁ (SSet.yonedaEquiv.symm α.edge ≫ c) S _ (by rw [Category.assoc, hc, comp_const]) hS s₀ s₁
    ?_ ?_ t₀ t₁)
  · rw [Edge.mk'_edge, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl
  · refine (δ_one_yonedaEquiv _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact (α.map c).src_eq
  · refine (δ_zero_yonedaEquiv _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact (α.map c).tgt_eq

/-- An object with an invertible side to a value of a right adjoint is one. -/
theorem isRightAdjointValue_of_triangle [InnerFibration qE] [InnerFibration qC]
    (hP : P ≫ d = c ≫ hC) (hd : d ≫ qE = SSet.const (NDelta.corolla 1))
    (hc : c ≫ qC = SSet.const (NDelta.corolla 1)) {x w : L _⦋0⦌} {y : N _⦋0⦌} {α : Edge x w}
    {e₁ : Edge (P.app _ w) y} {e₀ : Edge (P.app _ x) y} (s : Edge.CompStruct (α.map P) e₁ e₀)
    (hα : IsInvertibleEdge (α.map c))
    (h₁ : IsRightAdjointValue hC h (c.app _ w) (d.app _ e₁.edge)) :
    IsRightAdjointValue hC h (c.app _ x) (d.app _ e₀.edge) := by
  obtain ⟨S, hS, s₀, s₁, t₀, t₁⟩ := exists_square_of_triangle hP hd s
  refine h₁.of_square (SSet.yonedaEquiv.symm α.edge ≫ c) S _
    (by rw [Category.assoc, hc, comp_const]) hS s₀ s₁ ?_ ?_ t₀ t₁
    (isInvertibleEdge_of_edge_eq (f' := Edge.mk' _) ?_ hα)
  · refine (δ_one_yonedaEquiv _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact (α.map c).src_eq
  · refine (δ_zero_yonedaEquiv _).symm.trans ?_
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    exact (α.map c).tgt_eq
  · rw [Edge.mk'_edge, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl

end FurtherTheorems.PerfectTransforms
